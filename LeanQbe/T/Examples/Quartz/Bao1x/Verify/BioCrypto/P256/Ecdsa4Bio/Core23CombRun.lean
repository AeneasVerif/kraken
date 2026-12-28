/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23Comb
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 `COMB_RUN_4C` Macro Proof (`Ecdsa4Bio.Core23CombRun`)

Verifies the full signed 2×4 comb scalar-multiplication macro `COMB_RUN_4C 288, 296` for
**BOTH Core 2 (`0x08b6 .. 0x0920`, private `x18`) and Core 3 (`0x0990 .. 0x09fa`, private `x19`)**:
Step-0 `xyzzMmaddMont` (`j = 7`) followed by 7 Horner iterations (`j = 6 .. 0`) of
`bc_dbl` + 2× `comb4c_madd_step`, with constant PC trace `comb4cRunPcs cid`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_cr {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem xyzzPt_eq {a b : XyzzPt} (hX : a.X = b.X) (hY : a.Y = b.Y)
    (hZZ : a.ZZ = b.ZZ) (hZZZ : a.ZZZ = b.ZZZ) : a = b := by
  cases a; cases b; cases hX; cases hY; cases hZZ; cases hZZZ; rfl

private theorem bv32_slt_zero_false_cr {m : Nat} (hm : m < 2 ^ 31) :
    (BitVec.ofNat 32 m).slt 0#32 = false := by
  apply Bool.eq_false_iff.mpr; intro h
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)] at h
  simp only [show 2 * m < 2 ^ 32 by omega, ↓reduceIte] at h
  omega

private theorem combTable_extract' (addr : BitVec 32)
    (tbl : Fin 8 → List (BitVec 32) × List (BitVec 32)) (i : Fin 8) :
    ∃ Q : Mem 32 → Prop, CombTableAt addr tbl =
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val)) (tbl i).1 ⋆
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val) + 32#32) (tbl i).2 ⋆ Q := by
  let f : Fin 8 → Mem 32 → Prop := fun j =>
    WordsAt (addr + BitVec.ofNat 32 (64 * j.val)) (tbl j).1 ⋆
    WordsAt (addr + BitVec.ofNat 32 (64 * j.val) + 32#32) (tbl j).2
  have hex : ∀ (l : List (Fin 8)), i ∈ l →
      ∃ Q, l.foldr (fun j acc => f j ⋆ acc) Std.ExtHashMap.emp = f i ⋆ Q := by
    intro l hm; induction l with
    | nil => cases hm
    | cons y ys ih =>
      rcases List.mem_cons.mp hm with rfl | hy
      · exact ⟨_, rfl⟩
      · obtain ⟨Q, hQ⟩ := ih hy
        exact ⟨f y ⋆ Q, by dsimp only [List.foldr]; rw [hQ]; ac_rfl⟩
  obtain ⟨Q, hQ⟩ := hex (List.finRange 8) (List.mem_finRange i)
  exact ⟨Q, by rw [CombTableAt]; exact hQ⟩

/-! ## 1. Pure Montgomery XYZZ Horner Specification for `COMB_RUN_4C` -/

/-- Polymorphic tail-recursive `Nat` iterator (avoids `Nat.brecOn` unfolding of `step`). -/
noncomputable def iterStep {α : Type} (step : Nat → α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterStep step k (step k x)

private theorem iterStep_succ {α : Type} (step : Nat → α → α) (k : Nat) (x : α) :
    iterStep step (k + 1) x = iterStep step k (step k x) := rfl

private theorem iterStep_one {α : Type} (step : Nat → α → α) (x : α) :
    iterStep step 1 x = step 0 x := rfl

/-- Single Horner iteration of `COMB_RUN_4C`: double `P`, add `hi(j+8)`, add `lo(j)`. -/
noncomputable def comb4cStepPt (cid : CoreId) (w0 w1 : BitVec 32) (j : Nat) (P : XyzzPt) : XyzzPt :=
  let P1 := xyzzDblMont P
  let hi := combLookupMont cid w0 w1 (j + 8)
  let P2 := xyzzMaddMont P1 hi.1 hi.2
  let lo := combLookupMont cid w0 w1 j
  xyzzMaddMont P2 lo.1 lo.2

/-- Horner loop for `j` down to `0` (`n` remaining iterations). -/
noncomputable def comb4cLoopPt (cid : CoreId) (w0 w1 : BitVec 32) (n : Nat) (P : XyzzPt) : XyzzPt :=
  iterStep (comb4cStepPt cid w0 w1) n P

/-- Full Phase-1 `COMB_RUN_4C` Montgomery XYZZ output point `Q_cid`. -/
noncomputable def comb4cRunPt (cid : CoreId) (w0 w1 : BitVec 32) : XyzzPt :=
  let hi7 := combLookupMont cid w0 w1 15
  let lo7 := combLookupMont cid w0 w1 7
  comb4cLoopPt cid w0 w1 7 (xyzzMmaddMont hi7.1 hi7.2 lo7.1 lo7.2)

/-! ## 2. Exact Decoded Instruction Streams for `COMB_RUN_4C` (Core 2 & Core 3) -/

noncomputable def combStep0Load (jVal : Int64) : List (Nat × Instr) :=
  [ (4, ⟨.LW .a0 ⟨.sp, .int64 288⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 292⟩⟩)
  , (2, ⟨.ADDI .a2 .x0 (.int64 jVal)⟩) ]

noncomputable def combLutSetup (dstOff tblOff : Int64) : List (Nat × Instr) :=
  [ (2, if dstOff = 0 then ⟨.ADD .a0 .x0 .sp⟩ else ⟨.ADDI .a0 .sp (.int64 dstOff)⟩)
  , (2, ⟨.LUI .a1 (.int64 1)⟩), (4, ⟨.ADDI .a1 .a1 (.int64 tblOff)⟩) ]

noncomputable def combLoopHiLoad : List (Nat × Instr) :=
  [ (4, ⟨.LW .a0 ⟨.sp, .int64 288⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 292⟩⟩)
  , (4, ⟨.LW .a2 ⟨.sp, .int64 296⟩⟩), (2, ⟨.ADDI .a2 .a2 (.int64 8)⟩) ]

noncomputable def combLoopLoLoad : List (Nat × Instr) :=
  [ (4, ⟨.LW .a0 ⟨.sp, .int64 288⟩⟩), (4, ⟨.LW .a1 ⟨.sp, .int64 292⟩⟩)
  , (4, ⟨.LW .a2 ⟨.sp, .int64 296⟩⟩) ]

noncomputable def combLoopDec : List (Nat × Instr) :=
  [ (4, ⟨.LW .a3 ⟨.sp, .int64 296⟩⟩), (2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)
  , (4, ⟨.SW .a3 ⟨.sp, .int64 296⟩⟩) ]

noncomputable def combInitJ : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a3 .x0 (.int64 6)⟩), (4, ⟨.SW .a3 ⟨.sp, .int64 296⟩⟩) ]

noncomputable def c23BcMmaddOff (cid : CoreId) : Int64 := if cid = 2 then -1498 else -1422
noncomputable def c23BcDblOff (cid : CoreId) : Int64 := if cid = 2 then -1536 else -1460

noncomputable def combLoopIterPcs (cid : CoreId) : List (BitVec 32) :=
  let r := combRunBase cid
  [BitVec.ofNat 32 (2 * (r + 28)), BitVec.ofNat 32 (2 * (r + 30))] ++ bcRunPcs bcDblProg ++
  blockPcs 0#32 (2 * (r + 31)) combLoopHiLoad ++ [BitVec.ofNat 32 (2 * (r + 38))] ++
  combMaddStepPcs cid ++ blockPcs 0#32 (2 * (r + 39)) combLoopLoLoad ++
  [BitVec.ofNat 32 (2 * (r + 45))] ++ combMaddStepPcs cid ++
  blockPcs 0#32 (2 * (r + 46)) combLoopDec ++ [BitVec.ofNat 32 (2 * (r + 51))]

noncomputable def comb4cRunPcs (cid : CoreId) : List (BitVec 32) :=
  let r := combRunBase cid
  blockPcs 0#32 (2 * r) (combStep0Load 15) ++ [BitVec.ofNat 32 (2 * (r + 5))] ++
  combExtractPcs cid ++ blockPcs 0#32 (2 * (r + 6)) (combLutSetup 0 (-848)) ++
  [BitVec.ofNat 32 (2 * (r + 10))] ++ lut8CnegPcs ++
  blockPcs 0#32 (2 * (r + 11)) (combStep0Load 7) ++ [BitVec.ofNat 32 (2 * (r + 16))] ++
  combExtractPcs cid ++ blockPcs 0#32 (2 * (r + 17)) (combLutSetup 128 (-1360)) ++
  [BitVec.ofNat 32 (2 * (r + 21))] ++ lut8CnegPcs ++
  [BitVec.ofNat 32 (2 * (r + 22)), BitVec.ofNat 32 (2 * (r + 24))] ++ bcRunPcs bcMmaddProg ++
  blockPcs 0#32 (2 * (r + 25)) combInitJ ++
  (List.replicate 7 (combLoopIterPcs cid)).flatten

private theorem c23_combRun_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    let r := combRunBase cid
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop r) (combStep0Load 15) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 5))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -304 else -450))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r +
      6)) (combLutSetup 0 (-848)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 10))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -862 else -1080))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 11)) (combStep0Load 7) =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 16))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -326 else -472))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r +
      17)) (combLutSetup 128 (-1360)) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 21))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -884 else -1102))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 22))
      [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcMmaddOff cid))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 24))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -854 else -1072))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 25)) combInitJ = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 28))
      [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcDblOff cid))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 30))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -866 else -1084))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 31)) combLoopHiLoad =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 38))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -326 else -472))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 39)) combLoopLoLoad =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 45))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -340 else -486))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 46)) combLoopDec = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (r + 51))
      [(4, ⟨.BGE .a3 .x0 (.int64 (-46))⟩)] = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 3. Horner Loop Lemma (`j = 6 .. 0`) & Full `comb4cRun_io` -/

private theorem comb4cStepPt_eq (cid : CoreId) (w0 w1 : BitVec 32) (j : Nat) (P : XyzzPt) :
    xyzzMaddMont (xyzzMaddMont (xyzzDblMont P)
      (combLookupMont cid w0 w1 (j + 8)).1 (combLookupMont cid w0 w1 (j + 8)).2)
      (combLookupMont cid w0 w1 j).1 (combLookupMont cid w0 w1 j).2 =
    comb4cStepPt cid w0 w1 j P := rfl

private theorem comb4cLoopPt_one (cid : CoreId) (w0 w1 : BitVec 32) (P : XyzzPt) :
    comb4cLoopPt cid w0 w1 1 P =
      xyzzMaddMont (xyzzMaddMont (xyzzDblMont P)
        (combLookupMont cid w0 w1 8).1 (combLookupMont cid w0 w1 8).2)
        (combLookupMont cid w0 w1 0).1 (combLookupMont cid w0 w1 0).2 :=
  iterStep_one (comb4cStepPt cid w0 w1) P

private theorem comb4cLoopPt_step (cid : CoreId) (w0 w1 : BitVec 32) (m : Nat) (P Q : XyzzPt)
    (hQ : Q = xyzzMaddMont (xyzzMaddMont (xyzzDblMont P)
      (combLookupMont cid w0 w1 (m + 1 + 8)).1 (combLookupMont cid w0 w1 (m + 1 + 8)).2)
      (combLookupMont cid w0 w1 (m + 1)).1 (combLookupMont cid w0 w1 (m + 1)).2) :
    comb4cLoopPt cid w0 w1 (m + 1) Q = comb4cLoopPt cid w0 w1 (m + 2) P :=
  (congrArg (comb4cLoopPt cid w0 w1 (m + 1)) hQ).trans
    (iterStep_succ (comb4cStepPt cid w0 w1) (m + 1) P).symm

private theorem comb4cLoopIter_dblHi_io {cid : CoreId} (hcid : cid = 2 ∨
  cid = 3) (k : Nat) (hk : k ≤ 6)
    {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * (combRunBase cid + 28)))
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let r := combRunBase cid
    let pcs :=
      [BitVec.ofNat 32 (2 * (r + 28)), BitVec.ofNat 32 (2 * (r + 30))] ++ bcRunPcs bcDblProg ++
      blockPcs 0#32 (2 * (r + 31)) combLoopHiLoad ++ [BitVec.ofNat 32 (2 * (r + 38))] ++
        combMaddStepPcs cid
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := xyzzMaddMont (xyzzDblMont P)
      (combLookupMont cid w0 w1 (k + 8)).1 (combLookupMont cid w0 w1 (k + 8)).2
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [.fifoPush cid u, .fifoPop cid u] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (r + 39)) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      (⟨evalWords32 (s' 0) % p256, evalWords32 (s' 1) % p256,
        evalWords32 (s' 2) % p256, evalWords32 (s' 3) % p256⟩ : XyzzPt) = Q ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro r pcs P Q
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cDblOff, cJalDbl, cHiLd, cJalHi, _, _, _, _⟩ :=
    c23_combRun_chks cid hcid
  let bcDblOff32 := (c23BcDblOff cid).toBitVec.setWidth 32
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cDblOff (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 30)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = bcDblOff32) (by
      refine sl_addi (v := bcDblOff32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
        by rw [hq1]; rget_simp; exact hsp, by rw [hq1]; rget_simp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  have htgtDbl : (0#32 + BitVec.ofNat 32 (2 * (r + 30))) +
      (if cid = 2 then (-866 : Int64) else (-1084 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * 712) := by rcases hcid with rfl | rfl <;> decide
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalDbl (tgtOff := 2 * 712) htgtDbl (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  have hDblAl : isAligned .W16 (bcDblOff32 + 0x1000#32) = true := by
    rcases hcid with rfl | rfl <;>
    decide
  have hraDblEven : (0#32 + BitVec.ofNat 32 (2 * (r + 30)) + 2#32).getLsbD 0 = false := by
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c3, sh3, ks3, s1, r0_1, r1_1, m0_1, m1_1, m2_1, u1, hE3, hR3, hpc3, hs1Len, hs1Mod,
    hsp3, _, hdm3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    bcRun_io (bcOff := bcDblOff32) (ra := 0#32 + BitVec.ofNat 32 (2 * (r + 30)) + 2#32)
      (R := Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
      hcid bcDblProg hR2 hloc2 hpc2 hspAl hDblAl hraDblEven hslotNe0 hsLen
      (by rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp; exact ha0_1)
      (by rw [hr2]; rget_simp)
      (by rw [hdm2, hdm1]; dsimp only [bcDblOff32]; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh2f, hsh1f]; exact hfEmpty)
  have hloc3 := bioLocalSramDom_of_iff hloc2 hdom3
  have hpc3' : ks3.pc = pcAt 0#32 (2 * (r + 31)) := by
    rw [hpc3]
    rcases hcid with rfl | rfl <;> decide
  have h288Al : isAligned .W32 (sp + 288#32) = true := isAligned_w32_add hspAl 288 (by decide)
  have h292Al : isAligned .W32 (sp + 292#32) = true := isAligned_w32_add hspAl 292 (by decide)
  have h296Al : isAligned .W32 (sp + 296#32) = true := isAligned_w32_add hspAl 296 (by decide)
  have hk8 : BitVec.ofNat 32 k + (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 (k + 8) := by
    rw [show (8 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 8 from rfl, ← BitVec.ofNat_add]
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 hpc3' cHiLd (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 38)) ∧ ms.data.dmem = ks3.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = w0 ∧
      ms.data.regs.get .a1 = w1 ∧ ms.data.regs.get .a2 = BitVec.ofNat 32 (k + 8)) (by
      unfold combLoopHiLoad
      refine sl_lw (v := w0)
        (R := Slots8 sp s1 ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0_1).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_1).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0_1).At (sp - 20#32)) ⋆
            Eq ((UInt32.ofBitVec m1_1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2_1).At (sp - 12#32)) ⋆
          HalfwordsAt (bcDblOff32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by
          rw [hsp3]; exact (congrFun (by ac_rfl) _).mp hdm3)
            (by rw [hsp3]; exact h288Al) fun q1 hq1 => ?_
      refine sl_lw (v := w1)
        (R := Slots8 sp s1 ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0_1).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_1).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0_1).At (sp - 20#32)) ⋆
            Eq ((UInt32.ofBitVec m1_1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2_1).At (sp - 12#32)) ⋆
          HalfwordsAt (bcDblOff32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp3]; exact (congrFun (by ac_rfl) _).mp hdm3)
        (by rw [hq1]; rget_simp; rw [hsp3]; exact h292Al) fun q2 hq2 => ?_
      refine sl_lw (v := BitVec.ofNat 32 k)
        (R := Slots8 sp s1 ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec r0_1).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_1).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0_1).At (sp - 20#32)) ⋆
            Eq ((UInt32.ofBitVec m1_1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2_1).At (sp - 12#32)) ⋆
          HalfwordsAt (bcDblOff32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq2, hq1]; rget_simp; rw [hsp3]; exact (congrFun (by ac_rfl) _).mp hdm3)
        (by rw [hq2, hq1]; rget_simp; rw [hsp3]; exact h296Al) fun q3 hq3 => ?_
      refine sl_addi (v := BitVec.ofNat 32 (k + 8))
        (by rw [hq3]; rget_simp; exact hk8) fun q4 hq4 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
        by rw [hq4, hq3, hq2, hq1]; rget_simp; exact hsp3,
        by rw [hq4, hq3, hq2, hq1]; rget_simp, by rw [hq4, hq3, hq2]; rget_simp,
        by rw [hq4]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc3 (by intro a; rw [hdm4])
  have htgtHi : (0#32 + BitVec.ofNat 32 (2 * (r + 38))) +
      (if cid = 2 then (-326 : Int64) else (-472 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * (combBase cid + 22)) := by rcases hcid with rfl | rfl <;> decide
  have hevMadd : (0#32 + BitVec.ofNat 32 (2 * (combBase cid + 22))).toNat % 2 = 0 := by
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalHi (tgtOff := 2 * (combBase cid + 22)) htgtHi hevMadd
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc3
    (by intro a; rw [hdm5, hdm4])
  have hraHiEven : (0#32 + BitVec.ofNat 32 (2 * (r + 38)) + 2#32).getLsbD 0 = false := by
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c6, sh6, ks6, s2, r0_2, r1_2, m0_2, m1_2, m2_2, u2, hE6, hR6, hpc6, hs2Len,
    hs2X, hs2Y, hs2ZZ, hs2ZZZ, hsp6, _, hdm6, hf6, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
    comb4cMaddStep_io (w0 := w0) (w1 := w1) (j := k + 8) (ra :=
      0#32 + BitVec.ofNat 32 (2 * (r + 38)) + 2#32)
      (R := Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
        HalfwordsAt (bcDblOff32 + 0x1000#32) (encodeBc bcDblProg) ⋆ R)
      hcid hR5 hloc5 hpc5 hspAl hraHiEven (by omega) hslotNe0 hs1Len
      (by rw [hr5]; rget_simp; exact hsp4) (by rw [hr5]; rget_simp; exact ha0_4)
      (by rw [hr5]; rget_simp; exact ha1_4) (by rw [hr5]; rget_simp; exact ha2_4)
      (by rw [hr5]; rget_simp)
      (by rw [hdm5, hdm4]; exact (congrFun (by ac_rfl) _).mp hdm3)
      (by rw [hsh5f, hsh4f]; exact hf3)
  have hpc6' : ks6.pc = pcAt 0#32 (2 * (r + 39)) := by
    rw [hpc6]
    rcases hcid with rfl | rfl <;> decide
  have hDbl := evalBcMod_bcDbl (fun i => evalWords32 (s i) % p256)
  simp only [Nat.mod_mod] at hDbl
  have hP1 : (⟨evalWords32 (s1 0) % p256, evalWords32 (s1 1) % p256,
      evalWords32 (s1 2) % p256, evalWords32 (s1 3) % p256⟩ : XyzzPt) =
      xyzzDblMont ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
        evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩ :=
    xyzzPt_eq ((hs1Mod 0).trans hDbl.1) ((hs1Mod 1).trans hDbl.2.1)
      ((hs1Mod 2).trans hDbl.2.2.1) ((hs1Mod 3).trans hDbl.2.2.2)
  have hPe : (⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩ : XyzzPt) = P := rfl
  rw [hPe] at hP1
  have hP2 : (⟨evalWords32 (s2 0) % p256, evalWords32 (s2 1) % p256,
      evalWords32 (s2 2) % p256, evalWords32 (s2 3) % p256⟩ : XyzzPt) =
      xyzzMaddMont ⟨evalWords32 (s1 0) % p256, evalWords32 (s1 1) % p256,
        evalWords32 (s1 2) % p256, evalWords32 (s1 3) % p256⟩
        (combLookupMont cid w0 w1 (k + 8)).1 (combLookupMont cid w0 w1 (k + 8)).2 :=
    xyzzPt_eq hs2X hs2Y hs2ZZ hs2ZZZ
  rw [hP1] at hP2
  have hE := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6
  have h28 : blockPcs 0#32 (2 * (r + 28)) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcDblOff cid))⟩)] =
      [BitVec.ofNat 32 (2 * (r + 28))] := by simp only [blockPcs, BitVec.zero_add]
  have hPcs : ((((blockPcs 0#32 (2 * (r + 28)) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcDblOff cid))⟩)] ++
      [BitVec.ofNat 32 (2 * (r + 30))]) ++ bcRunPcs bcDblProg) ++
      blockPcs 0#32 (2 * (r + 31)) combLoopHiLoad) ++ [BitVec.ofNat 32 (2 * (r + 38))]) ++
      combMaddStepPcs cid = pcs := by
    rw [h28, show [BitVec.ofNat 32 (2 * (r + 28))] ++ [BitVec.ofNat 32 (2 * (r + 30))] =
      [BitVec.ofNat 32 (2 * (r + 28)), BitVec.ofNat 32 (2 * (r + 30))] from rfl]
  have hf6o' : ∀ f : FifoId, f ≠ cid → sh6.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hf6o f hf, hsh5f, hsh4f, hf3o f hf, hsh2f, hsh1f]
  have hev6' : sh6.eventBits = shared₀.eventBits := by rw [hev6, hsh5e, hsh4e, hev3, hsh2e, hsh1e]
  have hfl6' : sh6.filter = shared₀.filter := by rw [hfl6, hsh5fl, hsh4fl, hfl3, hsh2fl, hsh1fl]
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm2, hdm1]
  have hdom6' : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
    by rw [hdom6 a, hdm5, hdm4, d3 a]
  have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
  have f3 : sh3.filter = shared₀.filter := by rw [hfl3, f2]
  have hoff6' : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh6 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdm4, d3 a]) (by rw [hsh5fl, hsh4fl, f3])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (by rw [hsh4fl, f3])
        (bioOffDmemPreserved_trans'' d3 f3
          (bioOffDmemPreserved_trans'' (fun a => by rw [hdm2, hdm1]) f2
            (bioOffDmemPreserved_trans'' (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3)
          hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, s2, r0_2, r1_2, m0_2, m1_2, m2_2, (sh6.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (hE clks (by rw [hPcs]; exact hlen)) hPcs) hfEmpty hf6 hf6o' hev6' hfl6',
    hR6, hpc6', hs2Len, hP2, hsp6,
      by dsimp only [bcDblOff32] at hdm6; exact (congrFun (by ac_rfl) _).mp hdm6,
    hf6, hf6o', hev6', hfl6', hdom6', hoff6'⟩

private theorem comb4cLoopIter_loDec_io {cid : CoreId} (hcid : cid = 2 ∨
  cid = 3) (k : Nat) (hk : k ≤ 6)
    {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * (combRunBase cid + 39)))
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let r := combRunBase cid
    let pcs := blockPcs 0#32 (2 * (r + 39)) combLoopLoLoad ++ [BitVec.ofNat 32 (2 * (r + 45))] ++
      combMaddStepPcs cid ++ blockPcs 0#32 (2 * (r + 46)) combLoopDec ++
        [BitVec.ofNat 32 (2 * (r + 51))]
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := xyzzMaddMont P (combLookupMont cid w0 w1 k).1 (combLookupMont cid w0 w1 k).2
    let jNext : BitVec 32 := if k == 0 then 0xffffffff#32 else BitVec.ofNat 32 (k - 1)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [.fifoPush cid u, .fifoPop cid u] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if k == 0 then 2 * (r + 53) else 2 * (r + 28)) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      (⟨evalWords32 (s' 0) % p256, evalWords32 (s' 1) % p256,
        evalWords32 (s' 2) % p256, evalWords32 (s' 3) % p256⟩ : XyzzPt) = Q ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jNext).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro r pcs P Q jNext
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLoLd, cJalLo, cDec, cBge⟩ :=
    c23_combRun_chks cid hcid
  have h288Al : isAligned .W32 (sp + 288#32) = true := isAligned_w32_add hspAl 288 (by decide)
  have h292Al : isAligned .W32 (sp + 292#32) = true := isAligned_w32_add hspAl 292 (by decide)
  have h296Al : isAligned .W32 (sp + 296#32) = true := isAligned_w32_add hspAl 296 (by decide)
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, hsp7, ha0_7, ha1_7, ha2_7⟩, _, hoff7⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLoLd (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 45)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = w0 ∧
      ms.data.regs.get .a1 = w1 ∧ ms.data.regs.get .a2 = BitVec.ofNat 32 k) (by
      unfold combLoopLoLoad
      refine sl_lw (v := w0)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by
          rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
            (by rw [hsp]; exact h288Al) fun q1 hq1 => ?_
      refine sl_lw (v := w1)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hq1]; rget_simp; rw [hsp]; exact h292Al) fun q2 hq2 => ?_
      refine sl_lw (v := BitVec.ofNat 32 k)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq2, hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hq2, hq1]; rget_simp; rw [hsp]; exact h296Al) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp,
        by rw [hq3, hq2, hq1]; rget_simp, by rw [hq3, hq2]; rget_simp,
        by rw [hq3]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm7])
  have htgtLo : (0#32 + BitVec.ofNat 32 (2 * (r + 45))) +
      (if cid = 2 then (-340 : Int64) else (-486 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * (combBase cid + 22)) := by rcases hcid with rfl | rfl <;> decide
  have hevMadd : (0#32 + BitVec.ofNat 32 (2 * (combBase cid + 22))).toNat % 2 = 0 := by
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hr8, hdm8, _, hoff8⟩ :=
    step_pureJal hR7 hloc7 hpc7 cJalLo (tgtOff := 2 * (combBase cid + 22)) htgtLo hevMadd
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm8, hdm7])
  have hraLoEven : (0#32 + BitVec.ofNat 32 (2 * (r + 45)) + 2#32).getLsbD 0 = false := by
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c9, sh9, ks9, s3, r0_3, r1_3, m0_3, m1_3, m2_3, u3, hE9, hR9, hpc9, hs3Len,
    hs3X, hs3Y, hs3ZZ, hs3ZZZ, hsp9, _, hdm9, hf9, hf9o, hev9, hfl9, hdom9, hoff9⟩ :=
    comb4cMaddStep_io (w0 := w0) (w1 := w1) (j := k) (ra :=
      0#32 + BitVec.ofNat 32 (2 * (r + 45)) + 2#32)
      (R := Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆ R)
      hcid hR8 hloc8 hpc8 hspAl hraLoEven (by omega) hslotNe0 hsLen
      (by rw [hr8]; rget_simp; exact hsp7) (by rw [hr8]; rget_simp; exact ha0_7)
      (by rw [hr8]; rget_simp; exact ha1_7) (by rw [hr8]; rget_simp; exact ha2_7)
      (by rw [hr8]; rget_simp)
      (by rw [hdm8, hdm7]; exact (congrFun (by ac_rfl) _).mp hmem)
      (by rw [hsh8f, hsh7f]; exact hfEmpty)
  have hloc9 := bioLocalSramDom_of_iff hloc8 hdom9
  have hpc9' : ks9.pc = pcAt 0#32 (2 * (r + 46)) := by
    rw [hpc9]
    rcases hcid with rfl | rfl <;> decide
  let jDec : BitVec 32 := BitVec.ofNat 32 k + (-1 : Int64).toBitVec.setWidth 32
  obtain ⟨c10, sh10, ks10, hE10, hR10, ⟨hpc10, hdm10, hsp10, ha3_10⟩, hdom10, hoff10⟩ :=
    step_pureSL hR9 hloc9 hpc9' cDec (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 51)) ∧
      (ms.data.dmem =⋆ Slots8 sp s3 ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jDec).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0_3).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_3).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0_3).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1_3).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2_3).At (sp - 12#32)) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a3 = jDec) (by
      unfold combLoopDec
      refine sl_lw (v := BitVec.ofNat 32 k)
        (R := Slots8 sp s3 ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec r0_3).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_3).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0_3).At (sp - 20#32)) ⋆
            Eq ((UInt32.ofBitVec m1_3).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2_3).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by
          rw [hsp9]; exact (congrFun (by ac_rfl) _).mp hdm9)
            (by rw [hsp9]; exact h296Al) fun q1 hq1 => ?_
      refine sl_addi (v := jDec) (by rw [hq1]; rget_simp; rfl) fun q2 hq2 => ?_
      refine sl_sw (old := UInt32.ofBitVec (BitVec.ofNat 32 k))
        (R := Slots8 sp s3 ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec r0_3).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_3).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0_3).At (sp - 20#32)) ⋆
            Eq ((UInt32.ofBitVec m1_3).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2_3).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq2, hq1]; rget_simp; rw [hsp9]; exact (congrFun (by ac_rfl) _).mp hdm9)
        (by rw [hq2, hq1]; rget_simp; rw [hsp9]; exact h296Al) fun d1 hd1 => ?_
      rw [show q2.get .sp + (296 : Int64).toBitVec.setWidth 32 =
        sp + 296#32 by rw [hq2, hq1]; rget_simp; rw [hsp9]; rfl,
          show q2.get .a3 = jDec by rw [hq2]; rget_simp] at hd1
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), (congrFun (by ac_rfl) _).mp hd1,
        by rw [hq2, hq1]; rget_simp; exact hsp9, by rw [hq2]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
  have hloc10 := bioLocalSramDom_of_iff hloc9 hdom10
  have htgtLoop : (0#32 + BitVec.ofNat 32 (2 * (r + 51))) + (-46 : Int64).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * (r + 28)) := by rcases hcid with rfl | rfl <;> decide
  have hevLoop : (0#32 + BitVec.ofNat 32 (2 * (r + 28))).toNat % 2 = 0 := by
    rcases hcid with
    rfl | rfl <;> decide
  obtain ⟨c11, sh11, ks11, hE11, hR11, hpc11, hd11, _, hoff11⟩ :=
    step_pureBge hR10 hloc10 hpc10 cBge (tgtOff := 2 * (r + 28)) htgtLoop hevLoop
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  have hP3 : (⟨evalWords32 (s3 0) % p256, evalWords32 (s3 1) % p256,
      evalWords32 (s3 2) % p256, evalWords32 (s3 3) % p256⟩ : XyzzPt) = Q :=
    xyzzPt_eq hs3X hs3Y hs3ZZ hs3ZZZ
  have hE := coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE7 hE8) hE9) hE10) hE11
  have hPcs : (((blockPcs 0#32 (2 * (r + 39)) combLoopLoLoad ++ [BitVec.ofNat 32 (2 * (r + 45))]) ++
      combMaddStepPcs cid) ++ blockPcs 0#32 (2 * (r + 46)) combLoopDec) ++
      [BitVec.ofNat 32 (2 * (r + 51))] = pcs := by
    simp only [pcs, List.append_assoc]
  have hf11 : (sh11.fifos.get cid).entries = [] := by rw [hsh11f, hsh10f]; exact hf9
  have hf11o : ∀ f : FifoId, f ≠ cid → sh11.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hsh11f, hsh10f, hf9o f hf, hsh8f, hsh7f]
  have hev11 : sh11.eventBits = shared₀.eventBits := by rw [hsh11e, hsh10e, hev9, hsh8e, hsh7e]
  have hfl11 : sh11.filter = shared₀.filter := by rw [hsh11fl, hsh10fl, hfl9, hsh8fl, hsh7fl]
  have d9 : ∀ a, a ∈ ks9.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom9 a, hdm8, hdm7]
  have hdom11 : ∀ a, a ∈ ks11.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hd11, hdom10 a, d9 a]
  have f8 : sh8.filter = shared₀.filter := by rw [hsh8fl, hsh7fl]
  have f9 : sh9.filter = shared₀.filter := by rw [hfl9, f8]
  have hoff11' : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh11 :=
    bioOffDmemPreserved_trans'' (fun a => by rw [hdom10 a, d9 a]) (by rw [hsh10fl, f9])
      (bioOffDmemPreserved_trans'' d9 f9
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm8, hdm7]) f8
          (bioOffDmemPreserved_trans'' (fun a =>
            by rw [hdm7]) hsh7fl hoff7 hoff8) hoff9) hoff10) hoff11
  have hpc11' : ks11.pc = pcAt 0#32 (if k == 0 then 2 * (r + 53) else 2 * (r + 28)) ∧
      jDec = jNext := by
    cases k with
    | zero =>
      have hjNeg : jDec = 0xffffffff#32 := by decide
      refine ⟨?_, hjNeg⟩
      rewrite [hpc11, ha3_10, hjNeg, RegFile.get_x0,
        show (!(0xffffffff#32 : BitVec 32).slt 0#32) = false from rfl,
        ite_eq_right Bool.false_ne_true, show ((0 == 0) : Bool) = true from rfl, ite_eq_left rfl]
      exact pcAt_eq_cr (by omega)
    | succ m =>
      have hjEq : jDec = BitVec.ofNat 32 m := by
        dsimp only [jDec]
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      have hNonNeg : (BitVec.ofNat 32 m).slt 0#32 = false := bv32_slt_zero_false_cr (by omega)
      have hne0 : ((m + 1 == 0) : Bool) = false := beq_false_of_ne (Nat.succ_ne_zero m)
      refine ⟨?_,
        by dsimp only [jNext]; rw [hne0, ite_eq_right Bool.false_ne_true,
            Nat.add_sub_cancel]; exact hjEq⟩
      rw [hpc11, ha3_10, hjEq, RegFile.get_x0, hNonNeg, hne0,
        show (!false) = true from rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  rw [hpc11'.2] at hdm10
  exact ⟨c11, sh11, ks11, s3, r0_3, r1_3, m0_3, m1_3, m2_3, u3,
    fun clks hlen => coreIoExec_castPcs (hE clks (by rw [hPcs]; exact hlen)) hPcs,
    hR11, hpc11'.1, hs3Len, hP3, by rw [hd11]; exact hsp10, by rw [hd11]; exact hdm10,
    hf11, hf11o, hev11, hfl11, hdom11, hoff11'⟩

private theorem comb4cLoopIter_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) (k : Nat) (hk : k ≤ 6)
    {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * (combRunBase cid + 28)))
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 k)).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := comb4cStepPt cid w0 w1 k P
    let jNext : BitVec 32 := if k == 0 then 0xffffffff#32 else BitVec.ofNat 32 (k - 1)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combLoopIterPcs cid).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (combLoopIterPcs cid)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if k == 0 then 2 * (combRunBase cid + 53) else 2 * (combRunBase cid +
        28)) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jNext).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro P Q jNext
  obtain ⟨c1, sh1, ks1, s1, r0_1, r1_1, m0_1, m1_1, m2_1, u1, hE1, hR1, hpc1, hs1Len, hP1,
    hsp1, hdm1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
    comb4cLoopIter_dblHi_io (R :=
      R) hcid k hk hrel₀ hlocal₀ hpc₀ hspAl hslotNe0 hsLen hsp hmem hfEmpty
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, s2, r0_2, r1_2, m0_2, m1_2, m2_2, u2, hE2, hR2, hpc2, hs2Len, hP2,
    hsp2, hdm2, hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    comb4cLoopIter_loDec_io
      (R := HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        R)
      hcid k hk hR1 hloc1 hpc1 hspAl hslotNe0 hs1Len hsp1
      ((congrFun (by ac_rfl) _).mp hdm1) hf1
  have hP3 : (⟨evalWords32 (s2 0) % p256, evalWords32 (s2 1) % p256,
      evalWords32 (s2 2) % p256, evalWords32 (s2 3) % p256⟩ : XyzzPt) = Q := by
    rw [hP2, hP1]; exact comb4cStepPt_eq cid w0 w1 k P
  have hPcs : ([BitVec.ofNat 32 (2 * (combRunBase cid + 28)),
    BitVec.ofNat 32 (2 * (combRunBase cid + 30))] ++
      bcRunPcs bcDblProg ++ blockPcs 0#32 (2 * (combRunBase cid + 31)) combLoopHiLoad ++
      [BitVec.ofNat 32 (2 * (combRunBase cid + 38))] ++ combMaddStepPcs cid) ++
      (blockPcs 0#32 (2 * (combRunBase cid + 39)) combLoopLoLoad ++
        [BitVec.ofNat 32 (2 * (combRunBase cid + 45))] ++
      combMaddStepPcs cid ++ blockPcs 0#32 (2 * (combRunBase cid + 46)) combLoopDec ++
      [BitVec.ofNat 32 (2 * (combRunBase cid + 51))]) = combLoopIterPcs cid := by
    simp only [combLoopIterPcs, List.append_assoc]
  have hf2o' : ∀ f : FifoId, f ≠ cid → sh2.fifos.get f = shared₀.fifos.get f := fun f hf =>
    (hf2o f hf).trans (hf1o f hf)
  have hev2' := hev2.trans hev1
  have hfl2' := hfl2.trans hfl1
  exact ⟨c2, sh2, ks2, s2, r0_2, r1_2, m0_2, m1_2, m2_2, (sh2.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (coreIoExec_chain hE1 hE2 clks (by rw [hPcs]; exact hlen)) hPcs)
      hfEmpty hf2 hf2o' hev2' hfl2',
    hR2, hpc2, hs2Len, congrArg XyzzPt.X hP3, congrArg XyzzPt.Y hP3,
    congrArg XyzzPt.ZZ hP3, congrArg XyzzPt.ZZZ hP3,
    hsp2, by dsimp only [jNext]; exact (congrFun (by ac_rfl) _).mp hdm2, hf2, hf2o', hev2', hfl2',
    fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

private theorem comb4cLoop_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) (n : Nat) (hn : 1 ≤ n ∧
  n ≤ 7)
    {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * (combRunBase cid + 28)))
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (n - 1))).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := comb4cLoopPt cid w0 w1 n P
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30),
        clks.length = ((List.replicate n (combLoopIterPcs cid)).flatten).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (List.replicate n (combLoopIterPcs cid)).flatten) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (combRunBase cid + 53)) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  induction n generalizing r0Old r1Old m0 m1 m2 s core₀ shared₀ ks₀ with
  | zero => omega
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at hmem
    obtain ⟨c1, sh1, ks1, s1, r0_1, r1_1, m0_1, m1_1, m2_1, u1, hE1, hR1, hpc1, hs1Len,
      hs1X, hs1Y, hs1ZZ, hs1ZZZ, hsp1, hdm1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
      comb4cLoopIter_io hcid k (by omega) hrel₀ hlocal₀ hpc₀ hspAl hslotNe0 hsLen hsp hmem hfEmpty
    cases k with
    | zero =>
      have hPcs1 : combLoopIterPcs cid = (List.replicate 1 (combLoopIterPcs cid)).flatten := by
        simp only [List.replicate_one, List.flatten_singleton]
      exact ⟨c1, sh1, ks1, s1, r0_1, r1_1, m0_1, m1_1, m2_1, u1,
        fun clks hlen => coreIoExec_castPcs (hE1 clks (by rw [hPcs1]; exact hlen)) hPcs1,
        hR1, hpc1, hs1Len,
        hs1X.trans (congrArg XyzzPt.X (comb4cLoopPt_one cid w0 w1 _).symm),
        hs1Y.trans (congrArg XyzzPt.Y (comb4cLoopPt_one cid w0 w1 _).symm),
        hs1ZZ.trans (congrArg XyzzPt.ZZ (comb4cLoopPt_one cid w0 w1 _).symm),
        hs1ZZZ.trans (congrArg XyzzPt.ZZZ (comb4cLoopPt_one cid w0 w1 _).symm),
        hsp1, hdm1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩
    | succ m =>
      have hne0 : ((m + 1 == 0) : Bool) = false := beq_false_of_ne (Nat.succ_ne_zero m)
      rw [hne0, ite_eq_right Bool.false_ne_true] at hpc1 hdm1
      have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
      obtain ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, uF, hEF, hRF, hpcF, hsFLen,
        hsFX, hsFY, hsFZZ, hsFZZZ, hspF, hdmF, hfF, hfFo, hevF, hflF, hdomF, hoffF⟩ :=
        ih (by omega) hR1 hloc1 hpc1 hs1Len hsp1 hdm1 hf1
      have hChain := coreIoExec_chain hE1 hEF
      have hPcs : combLoopIterPcs cid ++ (List.replicate (m + 1) (combLoopIterPcs cid)).flatten =
          (List.replicate (m + 2) (combLoopIterPcs cid)).flatten := by
        simp only [List.replicate_succ, List.flatten_cons]
      have hfFo' : ∀ f : FifoId, f ≠ cid → shF.fifos.get f = shared₀.fifos.get f := fun f hf =>
        (hfFo f hf).trans (hf1o f hf)
      have hevF' : shF.eventBits = shared₀.eventBits := hevF.trans hev1
      have hflF' : shF.filter = shared₀.filter := hflF.trans hfl1
      have hP1 : (⟨evalWords32 (s1 0) % p256, evalWords32 (s1 1) % p256,
          evalWords32 (s1 2) % p256, evalWords32 (s1 3) % p256⟩ : XyzzPt) =
          comb4cStepPt cid w0 w1 (m + 1) ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
            evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩ := by
        cases hQ : comb4cStepPt cid w0 w1 (m + 1) ⟨evalWords32 (s 0) % p256,
          evalWords32 (s 1) % p256,
          evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
        rw [hQ] at hs1X hs1Y hs1ZZ hs1ZZZ; dsimp only at hs1X hs1Y hs1ZZ hs1ZZZ
        rw [hs1X, hs1Y, hs1ZZ, hs1ZZZ]
      have hRec := comb4cLoopPt_step cid w0 w1 m _ _ hP1
      exact ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, (shF.fifos.get cid).lastRead,
        fun clks hlen => coreIoExec_collapse_privFifo
          (coreIoExec_castPcs (hChain clks (by rw [hPcs]; exact hlen)) hPcs)
          hfEmpty hfF hfFo' hevF' hflF',
        hRF, hpcF, hsFLen,
        hsFX.trans (congrArg XyzzPt.X hRec), hsFY.trans (congrArg XyzzPt.Y hRec),
        hsFZZ.trans (congrArg XyzzPt.ZZ hRec), hsFZZZ.trans (congrArg XyzzPt.ZZZ hRec),
        hspF, hdmF, hfF, hfFo', hevF', hflF',
        fun a => (hdomF a).trans (hdom1 a),
        bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoffF⟩

private theorem comb4cRun_step0ab_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp w0 w1 jOld r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * combRunBase cid))
    (hspAl : isAligned .W32 sp = true)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) :
    let r := combRunBase cid
    let pcs := (((((((((((blockPcs 0#32 (2 * r) (combStep0Load 15) ++
      [BitVec.ofNat 32 (2 * (r + 5))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (r + 6)) (combLutSetup 0 (-848))) ++
      [BitVec.ofNat 32 (2 * (r + 10))]) ++ lut8CnegPcs) ++
      blockPcs 0#32 (2 * (r + 11)) (combStep0Load 7)) ++
      [BitVec.ofNat 32 (2 * (r + 16))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (r + 17)) (combLutSetup 128 (-1360))) ++
      [BitVec.ofNat 32 (2 * (r + 21))]) ++ lut8CnegPcs)
    ∃ (c12 : BioCoreState) (sh12 : BioSharedState) (ks12 : MachineState 32)
      (sB : Fin 8 → List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks c12 sh12 [] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c12 sh12 ks12 ∧
      ks12.pc = pcAt 0#32 (2 * (r + 22)) ∧
      (∀ i : Fin 8, (sB i).length = 8) ∧
      evalWords32 (sB 0) % p256 = (combLookupMont cid w0 w1 15).1 ∧
      evalWords32 (sB 1) % p256 = (combLookupMont cid w0 w1 15).2 ∧
      evalWords32 (sB 4) % p256 = (combLookupMont cid w0 w1 7).1 ∧
      evalWords32 (sB 5) % p256 = (combLookupMont cid w0 w1 7).2 ∧
      ks12.data.regs.get .sp = sp ∧
      (ks12.data.dmem =⋆ Slots8 sp sB ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      sh12.fifos = shared₀.fifos ∧ sh12.eventBits = shared₀.eventBits ∧
      sh12.filter = shared₀.filter ∧
      (∀ a, a ∈ ks12.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh12 := by
  intro r pcs
  obtain ⟨cLd15, cJalE1, cSetHi, cJalL1, cLd7, cJalE2, cSetLo, cJalL2, _, _, _,
    _, _, _, _, _, _, _, _⟩ := c23_combRun_chks cid hcid
  have h288Al : isAligned .W32 (sp + 288#32) = true := isAligned_w32_add hspAl 288 (by decide)
  have h292Al : isAligned .W32 (sp + 292#32) = true := isAligned_w32_add hspAl 292 (by decide)
  -- Step 0a: hi(7) -> S0..S1
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLd15 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 5)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = w0 ∧
      ms.data.regs.get .a1 = w1 ∧ ms.data.regs.get .a2 = 15#32) (by
      unfold combStep0Load
      refine sl_lw (v := w0)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 +
            0x1000#32) (encodeBc bcMmaddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by
          rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
            (by rw [hsp]; exact h288Al) fun q1 hq1 => ?_
      refine sl_lw (v := w1)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 +
            0x1000#32) (encodeBc bcMmaddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hq1]; rget_simp; rw [hsp]; exact h292Al) fun q2 hq2 => ?_
      refine sl_addi (v := 15#32) (by rw [hq2, hq1]; rget_simp; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp, by rw [hq3, hq2, hq1]; rget_simp,
        by rw [hq3, hq2]; rget_simp, by rw [hq3]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  have htgtE1 : (0#32 + BitVec.ofNat 32 (2 * (r + 5))) +
      (if cid = 2 then (-304 : Int64) else (-450 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * combBase cid) := by rcases hcid with rfl | rfl <;> decide
  have hevE : (0#32 + BitVec.ofNat 32 (2 * combBase cid)).toNat % 2 = 0 := by
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalE1 (tgtOff := 2 * combBase cid) htgtE1 hevE
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  rcases hEx1 : comb4cExtract w0 w1 15#32 with ⟨idx1, mask1⟩
  have hIdx1Lt : idx1 < 8 := by have h := comb4cExtract_idx_lt w0 w1 15#32; rw [hEx1] at h; exact h
  have hC1 := comb4cExtract_io (w0 := w0) (w1 := w1) (j := 15#32)
    (ra := 0#32 + BitVec.ofNat 32 (2 * (r + 5)) + 2#32)
    hcid hR2 hloc2 hpc2 (by rcases hcid with rfl | rfl <;> decide)
    (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact ha1_1)
    (by rw [hr2]; rget_simp; exact ha2_1) (by rw [hr2]; rget_simp)
  rw [hEx1] at hC1
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, ha2_3, ht2_3, hsp3, _, _, hoff3⟩ := hC1
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3, hdm2, hdm1])
  have hsp3' : ks3.data.regs.get .sp = sp := by rw [hsp3, hr2]; rget_simp; exact hsp1
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4, ht2_4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3
      (by rw [hpc3]; rcases hcid with rfl | rfl <;> decide) cSetHi (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 10)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = sp ∧ ms.data.regs.get .a1 = 0x0cb0#32 ∧
      ms.data.regs.get .a2 = BitVec.ofNat 32 idx1 ∧ ms.data.regs.get .t2 = mask1) (by
      unfold combLutSetup
      refine sl_add (v := sp) (by rw [RegFile.get_x0, BitVec.zero_add]; exact hsp3') fun q1 hq1 =>
        ?_
      refine sl_lui (v := 0x1000#32) rfl fun q2 hq2 => ?_
      refine sl_addi (v := 0x0cb0#32) (by rw [hq2]; rget_simp; decide) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), hdm3.trans (hdm2.trans hdm1),
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp3', by rw [hq3, hq2, hq1]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact ha2_3,
        by rw [hq3, hq2, hq1]; rget_simp; exact ht2_3⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm4])
  have htgtL1 : (0#32 + BitVec.ofNat 32 (2 * (r + 10))) +
      (if cid = 2 then (-862 : Int64) else (-1080 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 0x056c := by rcases hcid with rfl | rfl <;> decide
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalL1 (tgtOff := 0x056c) htgtL1 (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm5, hdm4])
  let e1 := c23TblHi cid ⟨idx1, hIdx1Lt⟩
  have hE1L := c23CombEntry_len cid hcid 812 (Or.inr rfl) ⟨idx1, hIdx1Lt⟩
  have hE1Y := c23Tbl_y_lt_p256 cid hcid 812 (Or.inr rfl) ⟨idx1, hIdx1Lt⟩
  obtain ⟨Qhi, hQhi⟩ := combTable_extract' 0x0cb0#32 (c23TblHi cid) ⟨idx1, hIdx1Lt⟩
  have hSlots01 : Slots8 sp s = WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆
      (WordsAt (sp + 64#32) (s 2) ⋆ WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 128#32) (s 4) ⋆
       WordsAt (sp + 160#32) (s 5) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) :=
         by
    dsimp only [Slots8]; ac_rfl
  obtain ⟨c6, sh6, ks6, resY1, hE6, hR6, hpc6, hresY1L, hresY1E, hdm6, hsp6, _, hdom6, hoff6⟩ :=
    lut8Cneg_io (tbl := 0x0cb0#32) (ra := 0#32 + BitVec.ofNat 32 (2 * (r + 10)) + 2#32) (negMask :=
      mask1)
      (R := (WordsAt (sp + 64#32) (s 2) ⋆ WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 128#32) (s 4) ⋆
        WordsAt (sp + 160#32) (s 5) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ Qhi ⋆ R)
      (sharedCurveImg_subimage_text hcid) hR5 hloc5 (by rw [hpc5]; decide)
      hspAl (by decide) (by rcases hcid with rfl | rfl <;> decide) hIdx1Lt (hsLen 0) (hsLen 1)
      hE1L.1 hE1L.2 hE1Y
      (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
      (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; exact ht2_4)
      (by rw [hr5]; rget_simp)
      (by
        rw [hdm5, hdm4]; have h :=
          hmem; rw [hSlots01, hQhi] at h; dsimp only [c23TblHi] at h; exact (congrFun
          (by ac_rfl) _).mp h)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  let sA := slotsUpdate (slotsUpdate s 0 e1.1) 1 resY1
  have hsALen : ∀ i : Fin 8, (sA i).length = 8 := fun i => by
    dsimp only [sA, slotsUpdate]; by_cases h1 : i = 1
    · simp [h1, hresY1L]
    · by_cases h0 : i = 0
      · simp [h0]; exact hE1L.1
      · simp [h1, h0, hsLen i]
  have hdm6' : ks6.data.dmem =⋆ Slots8 sp sA ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R := by
    have hSA : Slots8 sp sA = WordsAt sp e1.1 ⋆ WordsAt (sp + 32#32) resY1 ⋆
        (WordsAt (sp + 64#32) (s 2) ⋆ WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 128#32) (s 4) ⋆
         WordsAt (sp + 160#32) (s 5) ⋆ WordsAt (sp + 192#32) (s 6) ⋆
           WordsAt (sp + 224#32) (s 7)) := by
      simp only [Slots8, sA, slotsUpdate, Fin.reduceEq, ↓reduceIte]; ac_rfl
    rw [hSA, hQhi]; dsimp only [e1, c23TblHi]; exact (congrFun (by ac_rfl) _).mp hdm6
  have hsp6' : ks6.data.regs.get .sp = sp := by rw [hsp6, hr5]; rget_simp; exact hsp4
  -- Step 0b: lo(7) -> S4..S5
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, hsp7, ha0_7, ha1_7, ha2_7⟩, _, hoff7⟩ :=
    step_pureSL hR6 hloc6 (by rw [hpc6]; rcases hcid with rfl | rfl <;> decide) cLd7 (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 16)) ∧ ms.data.dmem = ks6.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = w0 ∧
      ms.data.regs.get .a1 = w1 ∧ ms.data.regs.get .a2 = 7#32) (by
      unfold combStep0Load
      refine sl_lw (v := w0)
        (R := Slots8 sp sA ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 +
            0x1000#32) (encodeBc bcMmaddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by
          rw [hsp6']; exact (congrFun (by ac_rfl) _).mp hdm6')
            (by rw [hsp6']; exact h288Al) fun q1 hq1 => ?_
      refine sl_lw (v := w1)
        (R := Slots8 sp sA ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
          Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
            Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 +
            0x1000#32) (encodeBc bcMmaddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp6']; exact (congrFun (by ac_rfl) _).mp hdm6')
        (by rw [hq1]; rget_simp; rw [hsp6']; exact h292Al) fun q2 hq2 => ?_
      refine sl_addi (v := 7#32) (by rw [hq2, hq1]; rget_simp; rfl) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp6', by rw [hq3, hq2, hq1]; rget_simp,
        by rw [hq3, hq2]; rget_simp, by rw [hq3]; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  have hloc7 : BioLocalSramDom ks7.data.dmem := bioLocalSramDom_of_iff hloc6 (by intro a; rw [hdm7])
  have htgtE2 : (0#32 + BitVec.ofNat 32 (2 * (r + 16))) +
      (if cid = 2 then (-326 : Int64) else (-472 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * combBase cid) := by rcases hcid with rfl | rfl <;> decide
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hr8, hdm8, _, hoff8⟩ :=
    step_pureJal hR7 hloc7 hpc7 cJalE2 (tgtOff := 2 * combBase cid) htgtE2 hevE
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem := bioLocalSramDom_of_iff hloc6
    (by intro a; rw [hdm8, hdm7])
  rcases hEx2 : comb4cExtract w0 w1 7#32 with ⟨idx2, mask2⟩
  have hIdx2Lt : idx2 < 8 := by have h := comb4cExtract_idx_lt w0 w1 7#32; rw [hEx2] at h; exact h
  have hC2 := comb4cExtract_io (w0 := w0) (w1 := w1) (j := 7#32)
    (ra := 0#32 + BitVec.ofNat 32 (2 * (r + 16)) + 2#32)
    hcid hR8 hloc8 hpc8 (by rcases hcid with rfl | rfl <;> decide)
    (by rw [hr8]; rget_simp; exact ha0_7) (by rw [hr8]; rget_simp; exact ha1_7)
    (by rw [hr8]; rget_simp; exact ha2_7) (by rw [hr8]; rget_simp)
  rw [hEx2] at hC2
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hdm9, ha2_9, ht2_9, hsp9, _, _, hoff9⟩ := hC2
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  have hloc9 : BioLocalSramDom ks9.data.dmem := bioLocalSramDom_of_iff hloc6
    (by intro a; rw [hdm9, hdm8, hdm7])
  have hsp9' : ks9.data.regs.get .sp = sp := by rw [hsp9, hr8]; rget_simp; exact hsp7
  obtain ⟨c10, sh10, ks10, hE10, hR10, ⟨hpc10, hdm10, hsp10, ha0_10, ha1_10, ha2_10, ht2_10⟩, _,
    hoff10⟩ :=
    step_pureSL hR9 hloc9
      (by rw [hpc9]; rcases hcid with rfl | rfl <;> decide) cSetLo (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 21)) ∧ ms.data.dmem = ks6.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = sp + 128#32 ∧
        ms.data.regs.get .a1 = 0x0ab0#32 ∧
      ms.data.regs.get .a2 = BitVec.ofNat 32 idx2 ∧ ms.data.regs.get .t2 = mask2) (by
      unfold combLutSetup
      refine sl_addi (v := sp + 128#32) (by rw [hsp9']; rfl) fun q1 hq1 => ?_
      refine sl_lui (v := 0x1000#32) rfl fun q2 hq2 => ?_
      refine sl_addi (v := 0x0ab0#32) (by rw [hq2]; rget_simp; decide) fun q3 hq3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), hdm9.trans (hdm8.trans hdm7),
        by rw [hq3, hq2, hq1]; rget_simp; exact hsp9', by rw [hq3, hq2, hq1]; rget_simp,
        by rw [hq3]; rget_simp, by rw [hq3, hq2, hq1]; rget_simp; exact ha2_9,
        by rw [hq3, hq2, hq1]; rget_simp; exact ht2_9⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
  have hloc10 : BioLocalSramDom ks10.data.dmem := bioLocalSramDom_of_iff hloc6
    (by intro a; rw [hdm10])
  have htgtL2 : (0#32 + BitVec.ofNat 32 (2 * (r + 21))) +
      (if cid = 2 then (-884 : Int64) else (-1102 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 0x056c := by rcases hcid with rfl | rfl <;> decide
  obtain ⟨c11, sh11, ks11, hE11, hR11, hpc11, hr11, hdm11, _, hoff11⟩ :=
    step_pureJal hR10 hloc10 hpc10 cJalL2 (tgtOff := 0x056c) htgtL2 (by decide)
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  have hloc11 : BioLocalSramDom ks11.data.dmem := bioLocalSramDom_of_iff hloc6
    (by intro a; rw [hdm11, hdm10])
  let e2 := c23TblLo cid ⟨idx2, hIdx2Lt⟩
  have hE2L := c23CombEntry_len cid hcid 684 (Or.inl rfl) ⟨idx2, hIdx2Lt⟩
  have hE2Y := c23Tbl_y_lt_p256 cid hcid 684 (Or.inl rfl) ⟨idx2, hIdx2Lt⟩
  obtain ⟨Qlo, hQlo⟩ := combTable_extract' 0x0ab0#32 (c23TblLo cid) ⟨idx2, hIdx2Lt⟩
  have hSlots45 : Slots8 sp sA = WordsAt (sp + 128#32) (sA 4) ⋆
    WordsAt (sp + 128#32 + 32#32) (sA 5) ⋆
      (WordsAt sp (sA 0) ⋆ WordsAt (sp + 32#32) (sA 1) ⋆ WordsAt (sp + 64#32) (sA 2) ⋆
       WordsAt (sp + 96#32) (sA 3) ⋆ WordsAt (sp + 192#32) (sA 6) ⋆
         WordsAt (sp + 224#32) (sA 7)) := by
    have h160 : sp + 128#32 + 32#32 = sp + 160#32 := by rw [BitVec.add_assoc]; rfl
    rw [h160]; dsimp only [Slots8]; ac_rfl
  obtain ⟨c12, sh12, ks12, resY2, hE12, hR12, hpc12, hresY2L, hresY2E, hdm12, hsp12, _, hdom12,
    hoff12⟩ :=
    lut8Cneg_io (tbl := 0x0ab0#32) (ra := 0#32 + BitVec.ofNat 32 (2 * (r + 21)) + 2#32) (negMask :=
      mask2)
      (R := (WordsAt sp (sA 0) ⋆ WordsAt (sp + 32#32) (sA 1) ⋆ WordsAt (sp + 64#32) (sA 2) ⋆
        WordsAt (sp + 96#32) (sA 3) ⋆ WordsAt (sp + 192#32) (sA 6) ⋆ WordsAt (sp + 224#32) (sA 7)) ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
        CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ Qlo ⋆ R)
      (sharedCurveImg_subimage_text hcid) hR11 hloc11 (by rw [hpc11]; decide)
      (isAligned_w32_add hspAl 128 (by decide)) (by decide)
        (by rcases hcid with rfl | rfl <;> decide)
      hIdx2Lt (hsALen 4) (hsALen 5) hE2L.1 hE2L.2 hE2Y
      (by rw [hr11]; rget_simp; exact ha0_10) (by rw [hr11]; rget_simp; exact ha1_10)
      (by rw [hr11]; rget_simp; exact ha2_10) (by rw [hr11]; rget_simp; exact ht2_10)
      (by rw [hr11]; rget_simp)
      (by
        rw [hdm11, hdm10]; have h :=
          hdm6'; rw [hSlots45, hQlo] at h; dsimp only [c23TblLo] at h; exact (congrFun
          (by ac_rfl) _).mp h)
  have ⟨hsh12f, hsh12e, hsh12fl⟩ := coreIoExec_comm_nil hE12
  have hloc12 := bioLocalSramDom_of_iff hloc11 hdom12
  let sB := slotsUpdate (slotsUpdate sA 4 e2.1) 5 resY2
  have hsBLen : ∀ i : Fin 8, (sB i).length = 8 := fun i => by
    dsimp only [sB, slotsUpdate]; by_cases h5 : i = 5
    · simp [h5, hresY2L]
    · by_cases h4 : i = 4
      · simp [h4]; exact hE2L.1
      · simp [h5, h4, hsALen i]
  have hdm12' : ks12.data.dmem =⋆ Slots8 sp sB ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R := by
    have hSB : Slots8 sp sB = WordsAt (sp + 128#32) e2.1 ⋆ WordsAt (sp + 128#32 + 32#32) resY2 ⋆
        (WordsAt sp (sA 0) ⋆ WordsAt (sp + 32#32) (sA 1) ⋆ WordsAt (sp + 64#32) (sA 2) ⋆
         WordsAt (sp + 96#32) (sA 3) ⋆ WordsAt (sp + 192#32) (sA 6) ⋆
           WordsAt (sp + 224#32) (sA 7)) := by
      have h160 : sp + 128#32 + 32#32 = sp + 160#32 := by rw [BitVec.add_assoc]; rfl
      rw [h160]; simp only [Slots8, sB, slotsUpdate, Fin.reduceEq, ↓reduceIte]; ac_rfl
    rw [hSB, hQlo]; dsimp only [e2, c23TblLo]; exact (congrFun (by ac_rfl) _).mp hdm12
  have hsp12' : ks12.data.regs.get .sp = sp := by rw [hsp12, hr11]; rget_simp; exact hsp10
  have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
      (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
      (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
      (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
      bioOffDmemPreserved_trans'' hd hf h1 h2
  have f2 : sh2.filter = shared₀.filter := by rw [hsh2fl, hsh1fl]
  have f3 : sh3.filter = shared₀.filter := by rw [hsh3fl, f2]
  have f4 : sh4.filter = shared₀.filter := by rw [hsh4fl, f3]
  have f5 : sh5.filter = shared₀.filter := by rw [hsh5fl, f4]
  have f6 : sh6.filter = shared₀.filter := by rw [hsh6fl, f5]
  have f7 : sh7.filter = shared₀.filter := by rw [hsh7fl, f6]
  have f8 : sh8.filter = shared₀.filter := by rw [hsh8fl, f7]
  have f9 : sh9.filter = shared₀.filter := by rw [hsh9fl, f8]
  have f10 : sh10.filter = shared₀.filter := by rw [hsh10fl, f9]
  have f11 : sh11.filter = shared₀.filter := by rw [hsh11fl, f10]
  have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom6 a, hdm5, hdm4]
  have h06 := htr (fun a => by rw [hdm5, hdm4]) f5 (htr (fun a => by rw [hdm4]) f4
    (htr (fun a => by rw [hdm3, hdm2, hdm1]) f3 (htr (fun a => by rw [hdm2, hdm1]) f2
      (htr (fun a => by rw [hdm1]) hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6
  have h12 := htr (fun a => by rw [hdm11, hdm10, d6 a]) f11 (htr (fun a => by rw [hdm10, d6 a]) f10
    (htr (fun a => by rw [hdm9, hdm8, hdm7, d6 a]) f9 (htr (fun a => by rw [hdm8, hdm7, d6 a]) f8
      (htr (fun a =>
        by rw [hdm7, d6 a]) f7 (htr d6 f6 h06 hoff7) hoff8) hoff9) hoff10) hoff11) hoff12
  have hE12All := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
        (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7) hE8) hE9) hE10) hE11) hE12
  exact ⟨c12, sh12, ks12, sB, hE12All, hR12,
    by rw [hpc12]; rcases hcid with rfl | rfl <;> decide, hsBLen,
    by simp only [sB, sA, slotsUpdate, Fin.reduceEq, ↓reduceIte, combLookupMont, hEx1]; rfl,
    by simp only [sB, sA, slotsUpdate, Fin.reduceEq, ↓reduceIte, combLookupMont, hEx1,
        hresY1E]; rfl,
    by simp only [sB, slotsUpdate, Fin.reduceEq, ↓reduceIte, combLookupMont, hEx2]; rfl,
    by simp only [sB, slotsUpdate, ↓reduceIte, combLookupMont, hEx2, hresY2E]; rfl,
    hsp12', hdm12',
    by rw [hsh12f, hsh11f, hsh10f, hsh9f, hsh8f, hsh7f, hsh6f, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f],
    by rw [hsh12e, hsh11e, hsh10e, hsh9e, hsh8e, hsh7e, hsh6e, hsh5e, hsh4e, hsh3e, hsh2e, hsh1e],
    by rw [hsh12fl, f11], fun a => by rw [hdom12 a, hdm11, hdm10, d6 a], h12⟩

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `COMB_RUN_4C 288, 296`.** -/
theorem comb4cRun_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp w0 w1 jOld r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * combRunBase cid))
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
      Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let Q := comb4cRunPt cid w0 w1
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (comb4cRunPcs cid).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (comb4cRunPcs cid)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (combRunBase cid + 53)) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, cMmOff, cJalMm, cInitJ, _, _, _, _, _, _, _, _⟩ :=
    c23_combRun_chks cid hcid
  let r := combRunBase cid
  have h296Al : isAligned .W32 (sp + 296#32) = true := isAligned_w32_add hspAl 296 (by decide)
  obtain ⟨c12, sh12, ks12, sB, hE12All, hR12, hpc12, hsBLen, hSB0, hSB1, hSB4, hSB5, hsp12',
      hdm12', hsh12f, hsh12e, hsh12fl, d12, h12⟩ :=
    comb4cRun_step0ab_io hcid hrel₀ hlocal₀ hpc₀ hspAl hsLen hsp hmem
  have hloc12 : BioLocalSramDom ks12.data.dmem := bioLocalSramDom_of_iff hlocal₀ d12
  -- Step 0c: CALL_BC bc_mmadd + j = 6
  let bcMmOff32 := (c23BcMmaddOff cid).toBitVec.setWidth 32
  obtain ⟨c13, sh13, ks13, hE13, hR13, ⟨hpc13, hdm13, hsp13, ha0_13⟩, _, hoff13⟩ :=
    step_pureSL hR12 hloc12 hpc12 cMmOff (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 24)) ∧ ms.data.dmem = ks12.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = bcMmOff32) (by
      refine sl_addi (v := bcMmOff32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
        by rw [hq1]; rget_simp; exact hsp12', by rw [hq1]; rget_simp⟩, ?_⟩
      simp only [fetchPcsOfLeak, blockPcs, List.nil_append])
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
  have hloc13 : BioLocalSramDom ks13.data.dmem := bioLocalSramDom_of_iff hloc12
    (by intro a; rw [hdm13])
  have htgtMm : (0#32 + BitVec.ofNat 32 (2 * (r + 24))) +
      (if cid = 2 then (-854 : Int64) else (-1072 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * 712) := by rcases hcid with rfl | rfl <;> decide
  obtain ⟨c14, sh14, ks14, hE14, hR14, hpc14, hr14, hdm14, _, hoff14⟩ :=
    step_pureJal hR13 hloc13 hpc13 cJalMm (tgtOff := 2 * 712) htgtMm (by decide)
  have ⟨hsh14f, hsh14e, hsh14fl⟩ := coreIoExec_comm_nil hE14
  have hloc14 : BioLocalSramDom ks14.data.dmem := bioLocalSramDom_of_iff hloc12
    (by intro a; rw [hdm14, hdm13])
  obtain ⟨c15, sh15, ks15, sC, r0C, r1C, m0C, m1C, m2C, uC, hE15, hR15, hpc15, hsCLen, hsCMod,
    hsp15, _, hdm15, hf15, hf15o, hev15, hfl15, hdom15, hoff15⟩ :=
    bcRun_io (bcOff := bcMmOff32) (ra := 0#32 + BitVec.ofNat 32 (2 * (r + 24)) + 2#32)
      (R := Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
        Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
      hcid bcMmaddProg hR14 hloc14 hpc14 hspAl (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) hslotNe0 hsBLen
      (by rw [hr14]; rget_simp; exact hsp13) (by rw [hr14]; rget_simp; exact ha0_13)
      (by rw [hr14]; rget_simp)
      (by rw [hdm14, hdm13]; dsimp only [bcMmOff32]; exact (congrFun (by ac_rfl) _).mp hdm12')
      (by rw [hsh14f, hsh13f, hsh12f]; exact hfEmpty)
  have hloc15 := bioLocalSramDom_of_iff hloc14 hdom15
  obtain ⟨c16, sh16, ks16, hE16, hR16, ⟨hpc16, hdm16, hsp16⟩, hdom16, hoff16⟩ :=
    step_pureSL hR15 hloc15
      (by rw [hpc15]; rcases hcid with rfl | rfl <;> decide) cInitJ (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (r + 28)) ∧
      (ms.data.dmem =⋆ Slots8 sp sC ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec 6#32).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0C).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1C).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0C).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1C).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2C).At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆
        (HalfwordsAt (bcMmOff32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆ R)) ∧
      ms.data.regs.get .sp = sp) (by
      unfold combInitJ
      refine sl_addi (v := 6#32) (by rget_simp; rfl) fun q1 hq1 => ?_
      refine sl_sw (old := UInt32.ofBitVec jOld)
        (R := Slots8 sp sC ⋆ Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆
          Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
          Eq ((UInt32.ofBitVec r0C).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1C).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0C).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1C).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2C).At (sp - 12#32)) ⋆
          HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
          HalfwordsAt (bcMmOff32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hq1]; rget_simp; rw [hsp15]; exact (congrFun (by ac_rfl) _).mp hdm15)
        (by rw [hq1]; rget_simp; rw [hsp15]; exact h296Al) fun d1 hd1 => ?_
      rw [show q1.get .sp + (296 : Int64).toBitVec.setWidth 32 =
        sp + 296#32 by rw [hq1]; rget_simp; rw [hsp15]; rfl,
          show q1.get .a3 = 6#32 by rw [hq1]; rget_simp] at hd1
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), (congrFun (by ac_rfl) _).mp hd1,
        by rw [hq1]; rget_simp; exact hsp15⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh16f, hsh16e, hsh16fl⟩ := coreIoExec_comm_nil hE16
  have hloc16 := bioLocalSramDom_of_iff hloc15 hdom16
  -- Step 1..7: 7-iteration Horner loop
  obtain ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, uF, hEF, hRF, hpcF, hsFLen,
    hsFX, hsFY, hsFZZ, hsFZZZ, hspF, hdmF, hfF, hfFo, hevF, hflF, hdomF, hoffF⟩ :=
    comb4cLoop_io hcid 7 ⟨by decide, Nat.le_refl 7⟩
      (R := HalfwordsAt (bcMmOff32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆ R)
      hR16 hloc16 hpc16 hspAl hslotNe0 hsCLen hsp16 hdm16 (by rw [hsh16f]; exact hf15)
  -- Algebraic step: sC 0..3 = xyzzMmaddMont (hi(7)) (lo(7))
  have hMm := evalBcMod_bcMmadd (fun i => evalWords32 (sB i) % p256)
  simp only [Nat.mod_mod] at hMm
  have hPC : (⟨evalWords32 (sC 0) % p256, evalWords32 (sC 1) % p256,
      evalWords32 (sC 2) % p256, evalWords32 (sC 3) % p256⟩ : XyzzPt) =
      xyzzMmaddMont (combLookupMont cid w0 w1 15).1 (combLookupMont cid w0 w1 15).2
        (combLookupMont cid w0 w1 7).1 (combLookupMont cid w0 w1 7).2 := by
    rw [← hSB0, ← hSB1, ← hSB4, ← hSB5]
    exact xyzzPt_eq ((hsCMod 0).trans hMm.1) ((hsCMod 1).trans hMm.2.1)
      ((hsCMod 2).trans hMm.2.2.1) ((hsCMod 3).trans hMm.2.2.2)
  have hQeq : comb4cLoopPt cid w0 w1 7 ⟨evalWords32 (sC 0) % p256, evalWords32 (sC 1) % p256,
      evalWords32 (sC 2) % p256, evalWords32 (sC 3) % p256⟩ = comb4cRunPt cid w0 w1 :=
    congrArg (comb4cLoopPt cid w0 w1 7) hPC
  have hEpre := coreIoExec_chain_nilR (coreIoExec_chain_nilL (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR hE12All hE13) hE14) hE15) hE16
  have hEall := coreIoExec_chain hEpre hEF
  have h22 : blockPcs 0#32 (2 * (r + 22)) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcMmaddOff cid))⟩)] =
      [BitVec.ofNat 32 (2 * (r + 22))] := by simp only [blockPcs, BitVec.zero_add]
  have hPcs : (((((((((((((((blockPcs 0#32 (2 * (combRunBase cid)) (combStep0Load 15) ++
      [BitVec.ofNat 32 (2 * (r + 5))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (combRunBase cid + 6)) (combLutSetup 0 (-848))) ++
      [BitVec.ofNat 32 (2 * (r + 10))]) ++ lut8CnegPcs) ++
      blockPcs 0#32 (2 * (combRunBase cid + 11)) (combStep0Load 7)) ++
      [BitVec.ofNat 32 (2 * (r + 16))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (combRunBase cid + 17)) (combLutSetup 128 (-1360))) ++
      [BitVec.ofNat 32 (2 * (r + 21))]) ++ lut8CnegPcs) ++
      blockPcs 0#32 (2 * (combRunBase cid + 22)) [(4,
        ⟨.ADDI .a0 .x0 (.int64 (c23BcMmaddOff cid))⟩)]) ++
      [BitVec.ofNat 32 (2 * (r + 24))]) ++ bcRunPcs bcMmaddProg) ++
      blockPcs 0#32 (2 * (combRunBase cid + 25)) combInitJ) ++
      (List.replicate 7 (combLoopIterPcs cid)).flatten = comb4cRunPcs cid := by
    rw [h22]; simp only [comb4cRunPcs, r, List.append_assoc]
    rw [show [BitVec.ofNat 32 (2 * (combRunBase cid + 22)),
      BitVec.ofNat 32 (2 * (combRunBase cid + 24))] =
      [BitVec.ofNat 32 (2 * (combRunBase cid + 22))] ++
        [BitVec.ofNat 32 (2 * (combRunBase cid + 24))] from rfl]
    simp only [List.append_assoc]
  have hfFo' : ∀ f : FifoId, f ≠ cid → shF.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hfFo f hf, hsh16f, hf15o f hf, hsh14f, hsh13f, hsh12f]
  have hevF' : shF.eventBits = shared₀.eventBits := by
    rw [hevF, hsh16e, hev15, hsh14e, hsh13e, hsh12e]
  have hflF' : shF.filter = shared₀.filter := by
    rw [hflF, hsh16fl, hfl15, hsh14fl, hsh13fl, hsh12fl]
  have hdomAll : ∀ a, a ∈ ksF.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by
    rw [hdomF a, hdom16 a, hdom15 a, hdm14, hdm13, d12 a]
  have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem shared₀ shF := by
    have htr := fun {dm₁ : Mem 32} {sh₁ sh₂ : BioSharedState}
        (hd : ∀ a, a ∈ dm₁ ↔ a ∈ ks₀.data.dmem) (hf : sh₁.filter = shared₀.filter)
        (h1 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh₁)
        (h2 : bioOffDmemPreserved cid dm₁ sh₁ sh₂) =>
        bioOffDmemPreserved_trans'' hd hf h1 h2
    have f13 : sh13.filter = shared₀.filter := by rw [hsh13fl, hsh12fl]
    have f14 : sh14.filter = shared₀.filter := by rw [hsh14fl, f13]
    have f15 : sh15.filter = shared₀.filter := by rw [hfl15, f14]
    have d15 : ∀ a, a ∈ ks15.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom15 a, hdm14, hdm13, d12 a]
    have h16 := htr d15 f15 (htr (fun a => by rw [hdm14, hdm13, d12 a]) f14
      (htr (fun a => by rw [hdm13, d12 a]) f13 (htr d12 hsh12fl h12 hoff13) hoff14) hoff15) hoff16
    exact htr (fun a => by rw [hdom16 a, d15 a]) (by rw [hsh16fl, f15]) h16 hoffF
  exact ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, (shF.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs)
      hfEmpty hfF hfFo' hevF' hflF',
    hRF, hpcF, hsFLen,
    hsFX.trans (congrArg XyzzPt.X hQeq), hsFY.trans (congrArg XyzzPt.Y hQeq),
    hsFZZ.trans (congrArg XyzzPt.ZZ hQeq), hsFZZZ.trans (congrArg XyzzPt.ZZZ hQeq),
    hspF, by dsimp only [bcMmOff32] at hdmF; exact (congrFun
              (by ac_rfl) _).mp hdmF, hfF, hfFo', hevF', hflF', hdomAll, hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
