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

local notation:max "bv32 " n:arg => BitVec.ofNat 32 n
local notation:max "pc2 " h:arg => pcAt 0#32 (2 * h)

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

local macro "sl_pcs" : tactic =>
  `(tactic| simp only [fetchPcsOfLeak_append, fetchPcsOfLeak, blockPcs,
    List.cons_append, List.nil_append])

local macro "ec_m " m:term : tactic =>
  `(tactic| (change (_ ⋆ _) $m; ecancel))

private abbrev chkS (cid : CoreId) (h : Nat) (b : List (Nat × Instr)) : Prop :=
  checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h) b = true

private theorem pcAt_eq_cr {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem bioOff_eq {cid : CoreId} {m0 m1 : Mem 32} {sh0 sh1 sh2 : BioSharedState}
    (hm : m1 = m0) (hf : sh1.filter = sh0.filter)
    (h1 : bioOffDmemPreserved cid m0 sh0 sh1) (h2 : bioOffDmemPreserved cid m1 sh1 sh2) :
    bioOffDmemPreserved cid m0 sh0 sh2 :=
  bioOffDmemPreserved_trans'' (by intro a; rw [hm]) hf h1 h2

private theorem sl_lw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd bReg imm v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd v →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + bv32 off) sz,
                 .load (rf.get bReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LW rd ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_lw (by rw [ha]; exact hmem) (by rw [ha]; exact hal) hk

private theorem sl_sw_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rs2 bReg imm old v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a) (hv : rf.get rs2 = v)
    (hmem : dm =⋆ Eq ((UInt32.ofBitVec old).At a) ⋆ R) (hal : isAligned .W32 a = true)
    (hk : ∀ dm' : Mem 32, (dm' =⋆ Eq ((UInt32.ofBitVec v).At a) ⋆ R) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf, dm', csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + bv32 off) sz,
                 .store (rf.get bReg + imm.toBitVec.setWidth 32) .W32]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.SW rs2 ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_sw (old := UInt32.ofBitVec old) (by rw [ha]; exact hmem) (by rw [ha]; exact hal)
    fun dm' h => hk dm' (by rw [ha, hv] at h; exact h)

private theorem xyzzPt_eq {a b : XyzzPt} (hX : a.X = b.X) (hY : a.Y = b.Y)
    (hZZ : a.ZZ = b.ZZ) (hZZZ : a.ZZZ = b.ZZZ) : a = b := by
  cases a
  cases b
  cases hX
  cases hY
  cases hZZ
  cases hZZZ
  rfl

private theorem bv32_slt_zero_false_cr {m : Nat} (hm : m < 2 ^ 31) :
    (bv32 m).slt 0#32 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)] at h
  simp only [show 2 * m < 2 ^ 32 by omega, ↓reduceIte] at h
  omega

private theorem combTable_extract' (addr : BitVec 32)
    (tbl : Fin 8 → List (BitVec 32) × List (BitVec 32)) (i : Fin 8) :
    ∃ Q : Mem 32 → Prop, CombTableAt addr tbl =
      WordsAt (addr + bv32 (64 * i.val)) (tbl i).1 ⋆
      WordsAt (addr + bv32 (64 * i.val) + 32#32) (tbl i).2 ⋆ Q := by
  let f : Fin 8 → Mem 32 → Prop := fun j =>
    WordsAt (addr + bv32 (64 * j.val)) (tbl j).1 ⋆
    WordsAt (addr + bv32 (64 * j.val) + 32#32) (tbl j).2
  have hex : ∀ (l : List (Fin 8)), i ∈ l →
      ∃ Q, l.foldr (fun j acc => f j ⋆ acc) Std.ExtHashMap.emp = f i ⋆ Q := by
    intro l hm
    induction l with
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
  [bv32 (2 * (r + 28)), bv32 (2 * (r + 30))] ++ bcRunPcs bcDblProg ++
  blockPcs 0#32 (2 * (r + 31)) combLoopHiLoad ++ [bv32 (2 * (r + 38))] ++
  combMaddStepPcs cid ++ blockPcs 0#32 (2 * (r + 39)) combLoopLoLoad ++
  [bv32 (2 * (r + 45))] ++ combMaddStepPcs cid ++
  blockPcs 0#32 (2 * (r + 46)) combLoopDec ++ [bv32 (2 * (r + 51))]

noncomputable def comb4cRunPcs (cid : CoreId) : List (BitVec 32) :=
  let r := combRunBase cid
  blockPcs 0#32 (2 * r) (combStep0Load 15) ++ [bv32 (2 * (r + 5))] ++
  combExtractPcs cid ++ blockPcs 0#32 (2 * (r + 6)) (combLutSetup 0 (-848)) ++
  [bv32 (2 * (r + 10))] ++ lut8CnegPcs ++
  blockPcs 0#32 (2 * (r + 11)) (combStep0Load 7) ++ [bv32 (2 * (r + 16))] ++
  combExtractPcs cid ++ blockPcs 0#32 (2 * (r + 17)) (combLutSetup 128 (-1360)) ++
  [bv32 (2 * (r + 21))] ++ lut8CnegPcs ++
  [bv32 (2 * (r + 22)), bv32 (2 * (r + 24))] ++ bcRunPcs bcMmaddProg ++
  blockPcs 0#32 (2 * (r + 25)) combInitJ ++
  (List.replicate 7 (combLoopIterPcs cid)).flatten

private theorem c23_combRun_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    let r := combRunBase cid
    chkS cid r (combStep0Load 15) ∧
    chkS cid (r + 5) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -304 else -450))⟩)] ∧
    chkS cid (r + 6) (combLutSetup 0 (-848)) ∧
    chkS cid (r + 10) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -862 else -1080))⟩)] ∧
    chkS cid (r + 11) (combStep0Load 7) ∧
    chkS cid (r + 16) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -326 else -472))⟩)] ∧
    chkS cid (r + 17) (combLutSetup 128 (-1360)) ∧
    chkS cid (r + 21) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -884 else -1102))⟩)] ∧
    chkS cid (r + 22) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcMmaddOff cid))⟩)] ∧
    chkS cid (r + 24) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -854 else -1072))⟩)] ∧
    chkS cid (r + 25) combInitJ ∧
    chkS cid (r + 28) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcDblOff cid))⟩)] ∧
    chkS cid (r + 30) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -866 else -1084))⟩)] ∧
    chkS cid (r + 31) combLoopHiLoad ∧
    chkS cid (r + 38) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -326 else -472))⟩)] ∧
    chkS cid (r + 39) combLoopLoLoad ∧
    chkS cid (r + 45) [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -340 else -486))⟩)] ∧
    chkS cid (r + 46) combLoopDec ∧
    chkS cid (r + 51) [(4, ⟨.BGE .a3 .x0 (.int64 (-46))⟩)] := by
  rcases hcid with rfl | rfl <;> repeat' (first | apply And.intro | decide +kernel)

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
    (hQ : Q = comb4cStepPt cid w0 w1 (m + 1) P) :
    comb4cLoopPt cid w0 w1 (m + 1) Q = comb4cLoopPt cid w0 w1 (m + 2) P :=
  (congrArg (comb4cLoopPt cid w0 w1 (m + 1)) hQ).trans
    (iterStep_succ (comb4cStepPt cid w0 w1) (m + 1) P).symm

private theorem comb4cLoopIter_dblHi_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    (k : Nat) (hk : k ≤ 6) {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 (combRunBase cid + 28))
    (hspAl : isAligned .W32 sp = true) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (bv32 k)).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let r := combRunBase cid
    let pcs :=
      [bv32 (2 * (r + 28)), bv32 (2 * (r + 30))] ++ bcRunPcs bcDblProg ++
      blockPcs 0#32 (2 * (r + 31)) combLoopHiLoad ++ [bv32 (2 * (r + 38))] ++ combMaddStepPcs cid
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := xyzzMaddMont (xyzzDblMont P)
      (combLookupMont cid w0 w1 (k + 8)).1 (combLookupMont cid w0 w1 (k + 8)).2
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [.fifoPush cid u, .fifoPop cid u] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 (r + 39) ∧ (∀ i : Fin 8, (s' i).length = 8) ∧
      (⟨evalWords32 (s' 0) % p256, evalWords32 (s' 1) % p256,
        evalWords32 (s' 2) % p256, evalWords32 (s' 3) % p256⟩ : XyzzPt) = Q ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec (bv32 k)).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro r pcs P Q
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cDblOff, cJalDbl, cHiLd, cJalHi, _⟩ :=
    c23_combRun_chks cid hcid
  let bcDblOff32 := (c23BcDblOff cid).toBitVec.setWidth 32
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cDblOff (P := fun ms =>
      ms.pc = pc2 (r + 30) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = bcDblOff32) (by
      refine sl_addi (v := bcDblOff32) (by rget_simp; rfl) (by
        rintro _ rfl
        exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
          by rget_simp; exact hsp, by rget_simp⟩, by sl_pcs⟩))
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalDbl (tgtOff := 2 * 712)
      (by rcases hcid with rfl | rfl <;> decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hdm20 : ks2.data.dmem = ks₀.data.dmem := hdm2.trans hdm1
  obtain ⟨c3, sh3, ks3, s1, r0_1, r1_1, m0_1, m1_1, m2_1, _, hE3, hR3, hpc3, hs1Len, hs1Mod,
    hsp3, _, hdm3, hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
    bcRun_io (bcOff := bcDblOff32) (ra := 0#32 + bv32 (2 * (r + 30)) + 2#32)
      hcid bcDblProg hR2 (hdm20 ▸ hlocal₀) hpc2 hspAl (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) hslotNe0 hsLen
      (by rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp; exact ha0_1)
      (by rw [hr2]; rget_simp) (by rw [hdm20]; dsimp only [bcDblOff32]; ecancel)
      (by rw [hsh2f, hsh1f]; exact hfEmpty)
  have hloc3 := bioLocalSramDom_of_iff (hdm20 ▸ hlocal₀) hdom3
  have hpc3' : ks3.pc = pc2 (r + 31) := by rw [hpc3]; rcases hcid with rfl | rfl <;> decide
  have hk8 : bv32 k + (8 : Int64).toBitVec.setWidth 32 = bv32 (k + 8) := by
    rw [show (8 : Int64).toBitVec.setWidth 32 = bv32 8 from rfl, ← BitVec.ofNat_add]
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 hpc3' cHiLd (P := fun ms =>
      ms.pc = pc2 (r + 38) ∧ ms.data.dmem = ks3.data.dmem ∧ ms.data.regs.get .sp = sp ∧
      ms.data.regs.get .a0 = w0 ∧ ms.data.regs.get .a1 = w1 ∧
      ms.data.regs.get .a2 = bv32 (k + 8)) (by
      unfold combLoopHiLoad
      refine sl_lw_at (v := w0) (by rw [hsp3]; rfl) (by ec_m ks3.data.dmem)
        (isAligned_w32_add hspAl 288 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := w1) (by rget_simp; rw [hsp3]; rfl) (by ec_m ks3.data.dmem)
        (isAligned_w32_add hspAl 292 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := bv32 k) (by rget_simp; rw [hsp3]; rfl) (by ec_m ks3.data.dmem)
        (isAligned_w32_add hspAl 296 (by decide)) ?_
      rintro _ rfl
      refine sl_addi (v := bv32 (k + 8)) (by rget_simp; exact hk8) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl, by rget_simp; exact hsp3,
        by rget_simp, by rget_simp, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 (hdm4 ▸ hloc3) hpc4 cJalHi (tgtOff := 2 * (combBase cid + 22))
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hdm53 : ks5.data.dmem = ks3.data.dmem := hdm5.trans hdm4
  obtain ⟨c6, sh6, ks6, s2, r0_2, r1_2, m0_2, m1_2, m2_2, _, hE6, hR6, hpc6, hs2Len,
    hs2X, hs2Y, hs2ZZ, hs2ZZZ, hsp6, _, hdm6, hf6, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
    comb4cMaddStep_io (w0 := w0) (w1 := w1) (j := k + 8)
      (ra := 0#32 + bv32 (2 * (r + 38)) + 2#32)
      hcid hR5 (hdm53 ▸ hloc3) hpc5 hspAl (by rcases hcid with rfl | rfl <;> decide) (by omega)
      hslotNe0 hs1Len (by rw [hr5]; rget_simp; exact hsp4) (by rw [hr5]; rget_simp; exact ha0_4)
      (by rw [hr5]; rget_simp; exact ha1_4) (by rw [hr5]; rget_simp; exact ha2_4)
      (by rw [hr5]; rget_simp) (by rw [hdm53]; ecancel) (by rw [hsh5f, hsh4f]; exact hf3)
  have hDbl := evalBcMod_bcDbl (fun i => evalWords32 (s i) % p256)
  simp only [Nat.mod_mod] at hDbl
  have hP1 : (⟨evalWords32 (s1 0) % p256, evalWords32 (s1 1) % p256,
      evalWords32 (s1 2) % p256, evalWords32 (s1 3) % p256⟩ : XyzzPt) = xyzzDblMont P :=
    xyzzPt_eq ((hs1Mod 0).trans hDbl.1) ((hs1Mod 1).trans hDbl.2.1)
      ((hs1Mod 2).trans hDbl.2.2.1) ((hs1Mod 3).trans hDbl.2.2.2)
  have hP2 : (⟨evalWords32 (s2 0) % p256, evalWords32 (s2 1) % p256,
      evalWords32 (s2 2) % p256, evalWords32 (s2 3) % p256⟩ : XyzzPt) = Q := by
    have h : (⟨evalWords32 (s2 0) % p256, evalWords32 (s2 1) % p256,
        evalWords32 (s2 2) % p256, evalWords32 (s2 3) % p256⟩ : XyzzPt) =
        xyzzMaddMont ⟨evalWords32 (s1 0) % p256, evalWords32 (s1 1) % p256,
          evalWords32 (s1 2) % p256, evalWords32 (s1 3) % p256⟩
          (combLookupMont cid w0 w1 (k + 8)).1 (combLookupMont cid w0 w1 (k + 8)).2 :=
      xyzzPt_eq hs2X hs2Y hs2ZZ hs2ZZZ
    rw [hP1] at h
    exact h
  have hE := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6
  have hPcs : ((((blockPcs 0#32 (2 * (r + 28)) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcDblOff cid))⟩)] ++
      [bv32 (2 * (r + 30))]) ++ bcRunPcs bcDblProg) ++
      blockPcs 0#32 (2 * (r + 31)) combLoopHiLoad) ++ [bv32 (2 * (r + 38))]) ++
      combMaddStepPcs cid = pcs := by
    simp only [pcs, blockPcs, BitVec.zero_add, List.cons_append, List.nil_append]
  have hf6o' : ∀ f : FifoId, f ≠ cid → sh6.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hf6o f hf, hsh5f, hsh4f, hf3o f hf, hsh2f, hsh1f]
  have hev6' : sh6.eventBits = shared₀.eventBits := by rw [hev6, hsh5e, hsh4e, hev3, hsh2e, hsh1e]
  have hfl6' : sh6.filter = shared₀.filter := by rw [hfl6, hsh5fl, hsh4fl, hfl3, hsh2fl, hsh1fl]
  have d3 : ∀ a, a ∈ ks3.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom3 a, hdm20]
  have f2 : sh2.filter = shared₀.filter := hsh2fl.trans hsh1fl
  have f3 : sh3.filter = shared₀.filter := hfl3.trans f2
  have hoff6' := bioOffDmemPreserved_trans'' (fun a => by rw [hdm53, d3 a])
    (by rw [hsh5fl, hsh4fl, f3])
    (bioOffDmemPreserved_trans'' (fun a => by rw [hdm4, d3 a]) (hsh4fl.trans f3)
      (bioOffDmemPreserved_trans'' d3 f3
        (bioOff_eq hdm20 f2 (bioOff_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6
  exact ⟨c6, sh6, ks6, s2, r0_2, r1_2, m0_2, m1_2, m2_2, (sh6.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (hE clks (hPcs ▸ hlen)) hPcs) hfEmpty hf6 hf6o' hev6' hfl6',
    hR6, by rw [hpc6]; rcases hcid with rfl | rfl <;> decide, hs2Len, hP2, hsp6,
    by dsimp only [bcDblOff32] at hdm6; ecancel, hf6, hf6o', hev6', hfl6',
    fun a => by rw [hdom6 a, hdm53, d3 a], hoff6'⟩

private theorem comb4cLoopIter_loDec_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    (k : Nat) (hk : k ≤ 6) {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 (combRunBase cid + 39))
    (hspAl : isAligned .W32 sp = true) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (bv32 k)).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let r := combRunBase cid
    let pcs := blockPcs 0#32 (2 * (r + 39)) combLoopLoLoad ++ [bv32 (2 * (r + 45))] ++
      combMaddStepPcs cid ++ blockPcs 0#32 (2 * (r + 46)) combLoopDec ++ [bv32 (2 * (r + 51))]
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := xyzzMaddMont P (combLookupMont cid w0 w1 k).1 (combLookupMont cid w0 w1 k).2
    let jNext : BitVec 32 := if k == 0 then 0xffffffff#32 else bv32 (k - 1)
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
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jNext).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro r pcs P Q jNext
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cLoLd, cJalLo, cDec, cBge⟩ :=
    c23_combRun_chks cid hcid
  have h296Al : isAligned .W32 (sp + 296#32) = true := isAligned_w32_add hspAl 296 (by decide)
  obtain ⟨c7, sh7, ks7, hE7, hR7, ⟨hpc7, hdm7, hsp7, ha0_7, ha1_7, ha2_7⟩, _, hoff7⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLoLd (P := fun ms =>
      ms.pc = pc2 (r + 45) ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = sp ∧
      ms.data.regs.get .a0 = w0 ∧ ms.data.regs.get .a1 = w1 ∧ ms.data.regs.get .a2 = bv32 k) (by
      unfold combLoopLoLoad
      refine sl_lw_at (v := w0) (by rw [hsp]; rfl) (by ec_m ks₀.data.dmem)
        (isAligned_w32_add hspAl 288 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := w1) (by rget_simp; rw [hsp]; rfl) (by ec_m ks₀.data.dmem)
        (isAligned_w32_add hspAl 292 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := bv32 k) (by rget_simp; rw [hsp]; rfl) (by ec_m ks₀.data.dmem)
        h296Al ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl, by rget_simp; exact hsp,
        by rget_simp, by rget_simp, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
  obtain ⟨c8, sh8, ks8, hE8, hR8, hpc8, hr8, hdm8, _, hoff8⟩ :=
    step_pureJal hR7 (hdm7 ▸ hlocal₀) hpc7 cJalLo (tgtOff := 2 * (combBase cid + 22))
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hdm80 : ks8.data.dmem = ks₀.data.dmem := hdm8.trans hdm7
  obtain ⟨c9, sh9, ks9, s3, r0_3, r1_3, m0_3, m1_3, m2_3, u3, hE9, hR9, hpc9, hs3Len,
    hs3X, hs3Y, hs3ZZ, hs3ZZZ, hsp9, _, hdm9, hf9, hf9o, hev9, hfl9, hdom9, hoff9⟩ :=
    comb4cMaddStep_io (w0 := w0) (w1 := w1) (j := k) (ra := 0#32 + bv32 (2 * (r + 45)) + 2#32)
      hcid hR8 (hdm80 ▸ hlocal₀) hpc8 hspAl (by rcases hcid with rfl | rfl <;> decide) (by omega)
      hslotNe0 hsLen (by rw [hr8]; rget_simp; exact hsp7) (by rw [hr8]; rget_simp; exact ha0_7)
      (by rw [hr8]; rget_simp; exact ha1_7) (by rw [hr8]; rget_simp; exact ha2_7)
      (by rw [hr8]; rget_simp) (by rw [hdm80]; ecancel) (by rw [hsh8f, hsh7f]; exact hfEmpty)
  have hloc9 := bioLocalSramDom_of_iff (hdm80 ▸ hlocal₀) hdom9
  let jDec : BitVec 32 := bv32 k + (-1 : Int64).toBitVec.setWidth 32
  obtain ⟨c10, sh10, ks10, hE10, hR10, ⟨hpc10, hdm10, hsp10, ha3_10⟩, hdom10, hoff10⟩ :=
    step_pureSL hR9 hloc9 (by rw [hpc9]; rcases hcid with rfl | rfl <;> decide) cDec (P := fun ms =>
      ms.pc = pc2 (r + 51) ∧
      (ms.data.dmem =⋆ Slots8 sp s3 ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jDec).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0_3).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1_3).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0_3).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1_3).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2_3).At (sp - 12#32)) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a3 = jDec) (by
      unfold combLoopDec
      refine sl_lw_at (v := bv32 k) (by rw [hsp9]; rfl) (by ec_m ks9.data.dmem) h296Al ?_
      rintro _ rfl
      refine sl_addi (v := jDec) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_sw_at (old := bv32 k) (v := jDec) (by rget_simp; rw [hsp9]; rfl) (by rget_simp)
        (by ec_m ks9.data.dmem) h296Al fun d1 hd1 => ?_
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), by ecancel,
        by rget_simp; exact hsp9, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh10f, hsh10e, hsh10fl⟩ := coreIoExec_comm_nil hE10
  obtain ⟨c11, sh11, ks11, hE11, hR11, hpc11, hd11, _, hoff11⟩ :=
    step_pureBge hR10 (bioLocalSramDom_of_iff hloc9 hdom10) hpc10 cBge (tgtOff := 2 * (r + 28))
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
  have ⟨hsh11f, hsh11e, hsh11fl⟩ := coreIoExec_comm_nil hE11
  have hE := coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilL (coreIoExec_chain_nilR hE7 hE8) hE9) hE10) hE11
  have hPcs : (((blockPcs 0#32 (2 * (r + 39)) combLoopLoLoad ++ [bv32 (2 * (r + 45))]) ++
      combMaddStepPcs cid) ++ blockPcs 0#32 (2 * (r + 46)) combLoopDec) ++
      [bv32 (2 * (r + 51))] = pcs := by simp only [pcs, List.append_assoc]
  have d9 : ∀ a, a ∈ ks9.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom9 a, hdm80]
  have f8 : sh8.filter = shared₀.filter := hsh8fl.trans hsh7fl
  have f9 : sh9.filter = shared₀.filter := hfl9.trans f8
  have hoff11' := bioOffDmemPreserved_trans'' (fun a => by rw [hdom10 a, d9 a])
    (hsh10fl.trans f9)
    (bioOffDmemPreserved_trans'' d9 f9
      (bioOff_eq hdm80 f8 (bioOff_eq hdm7 hsh7fl hoff7 hoff8) hoff9) hoff10) hoff11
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
      have hjEq : jDec = bv32 m := by
        dsimp only [jDec]
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      have hne0 : ((m + 1 == 0) : Bool) = false := beq_false_of_ne (Nat.succ_ne_zero m)
      refine ⟨?_, by simp [jNext, hne0, hjEq]⟩
      rw [hpc11, ha3_10, hjEq, RegFile.get_x0, bv32_slt_zero_false_cr (by omega), hne0,
        show (!false) = true from rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  rw [hpc11'.2] at hdm10
  exact ⟨c11, sh11, ks11, s3, r0_3, r1_3, m0_3, m1_3, m2_3, u3,
    fun clks hlen => coreIoExec_castPcs (hE clks (hPcs ▸ hlen)) hPcs,
    hR11, hpc11'.1, hs3Len, xyzzPt_eq hs3X hs3Y hs3ZZ hs3ZZZ,
    by rw [hd11]; exact hsp10, by rw [hd11]; exact hdm10,
    by rw [hsh11f, hsh10f]; exact hf9,
    fun f hf => by rw [hsh11f, hsh10f, hf9o f hf, hsh8f, hsh7f],
    by rw [hsh11e, hsh10e, hev9, hsh8e, hsh7e],
    by rw [hsh11fl, hsh10fl, hfl9, hsh8fl, hsh7fl],
    fun a => by rw [hd11, hdom10 a, d9 a], hoff11'⟩

private theorem comb4cLoopIter_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    (k : Nat) (hk : k ≤ 6) {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 (combRunBase cid + 28))
    (hspAl : isAligned .W32 sp = true) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (bv32 k)).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let Q := comb4cStepPt cid w0 w1 k P
    let jNext : BitVec 32 := if k == 0 then 0xffffffff#32 else bv32 (k - 1)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combLoopIterPcs cid).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (combLoopIterPcs cid)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if k == 0 then 2 * (combRunBase cid + 53)
        else 2 * (combRunBase cid + 28)) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec jNext).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  intro P Q jNext
  obtain ⟨c1, sh1, ks1, s1, r0_1, r1_1, m0_1, m1_1, m2_1, _, hE1, hR1, hpc1, hs1Len, hP1,
    hsp1, hdm1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
    comb4cLoopIter_dblHi_io (R := R) hcid k hk hrel₀ hlocal₀ hpc₀ hspAl hslotNe0 hsLen hsp hmem
      hfEmpty
  obtain ⟨c2, sh2, ks2, s2, r0_2, r1_2, m0_2, m1_2, m2_2, _, hE2, hR2, hpc2, hs2Len, hP2,
    hsp2, hdm2, hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    comb4cLoopIter_loDec_io hcid k hk hR1 (bioLocalSramDom_of_iff hlocal₀ hdom1) hpc1 hspAl
      hslotNe0 hs1Len hsp1 (by ecancel) hf1
  have hP3 : (⟨evalWords32 (s2 0) % p256, evalWords32 (s2 1) % p256,
      evalWords32 (s2 2) % p256, evalWords32 (s2 3) % p256⟩ : XyzzPt) = Q := by
    rw [hP2, hP1]
    exact comb4cStepPt_eq cid w0 w1 k P
  have hPcs : ([bv32 (2 * (combRunBase cid + 28)), bv32 (2 * (combRunBase cid + 30))] ++
      bcRunPcs bcDblProg ++ blockPcs 0#32 (2 * (combRunBase cid + 31)) combLoopHiLoad ++
      [bv32 (2 * (combRunBase cid + 38))] ++ combMaddStepPcs cid) ++
      (blockPcs 0#32 (2 * (combRunBase cid + 39)) combLoopLoLoad ++
      [bv32 (2 * (combRunBase cid + 45))] ++ combMaddStepPcs cid ++
      blockPcs 0#32 (2 * (combRunBase cid + 46)) combLoopDec ++
      [bv32 (2 * (combRunBase cid + 51))]) = combLoopIterPcs cid := by
    simp only [combLoopIterPcs, List.append_assoc]
  have hf2o' : ∀ f : FifoId, f ≠ cid → sh2.fifos.get f = shared₀.fifos.get f := fun f hf =>
    (hf2o f hf).trans (hf1o f hf)
  have hev2' := hev2.trans hev1
  have hfl2' := hfl2.trans hfl1
  exact ⟨c2, sh2, ks2, s2, r0_2, r1_2, m0_2, m1_2, m2_2, (sh2.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (coreIoExec_chain hE1 hE2 clks (hPcs ▸ hlen)) hPcs)
      hfEmpty hf2 hf2o' hev2' hfl2',
    hR2, hpc2, hs2Len, congrArg XyzzPt.X hP3, congrArg XyzzPt.Y hP3,
    congrArg XyzzPt.ZZ hP3, congrArg XyzzPt.ZZZ hP3, hsp2, by dsimp only [jNext]; ecancel,
    hf2, hf2o', hev2', hfl2', fun a => (hdom2 a).trans (hdom1 a),
    bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

private theorem comb4cLoop_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    (n : Nat) (hn : 1 ≤ n ∧ n ≤ 7) {sp w0 w1 r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 (combRunBase cid + 28))
    (hspAl : isAligned .W32 sp = true) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec (bv32 (n - 1))).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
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
      ks'.pc = pc2 (combRunBase cid + 53) ∧ (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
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
        fun clks hlen => coreIoExec_castPcs (hE1 clks (hPcs1 ▸ hlen)) hPcs1,
        hR1, hpc1, hs1Len,
        hs1X.trans (congrArg XyzzPt.X (comb4cLoopPt_one cid w0 w1 _).symm),
        hs1Y.trans (congrArg XyzzPt.Y (comb4cLoopPt_one cid w0 w1 _).symm),
        hs1ZZ.trans (congrArg XyzzPt.ZZ (comb4cLoopPt_one cid w0 w1 _).symm),
        hs1ZZZ.trans (congrArg XyzzPt.ZZZ (comb4cLoopPt_one cid w0 w1 _).symm),
        hsp1, hdm1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩
    | succ m =>
      have hne0 : ((m + 1 == 0) : Bool) = false := beq_false_of_ne (Nat.succ_ne_zero m)
      rw [hne0, ite_eq_right Bool.false_ne_true] at hpc1 hdm1
      obtain ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, _, hEF, hRF, hpcF, hsFLen,
        hsFX, hsFY, hsFZZ, hsFZZZ, hspF, hdmF, hfF, hfFo, hevF, hflF, hdomF, hoffF⟩ :=
        ih (by omega) hR1 (bioLocalSramDom_of_iff hlocal₀ hdom1) hpc1 hs1Len hsp1 hdm1 hf1
      have hPcs : combLoopIterPcs cid ++ (List.replicate (m + 1) (combLoopIterPcs cid)).flatten =
          (List.replicate (m + 2) (combLoopIterPcs cid)).flatten := by
        simp only [List.replicate_succ, List.flatten_cons]
      have hfFo' : ∀ f : FifoId, f ≠ cid → shF.fifos.get f = shared₀.fifos.get f := fun f hf =>
        (hfFo f hf).trans (hf1o f hf)
      have hevF' := hevF.trans hev1
      have hflF' := hflF.trans hfl1
      have hP1 : (⟨evalWords32 (s1 0) % p256, evalWords32 (s1 1) % p256,
          evalWords32 (s1 2) % p256, evalWords32 (s1 3) % p256⟩ : XyzzPt) =
          comb4cStepPt cid w0 w1 (m + 1) ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
            evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩ :=
        xyzzPt_eq hs1X hs1Y hs1ZZ hs1ZZZ
      have hRec := comb4cLoopPt_step cid w0 w1 m _ _ hP1
      exact ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, (shF.fifos.get cid).lastRead,
        fun clks hlen => coreIoExec_collapse_privFifo
          (coreIoExec_castPcs (coreIoExec_chain hE1 hEF clks (by rw [hPcs]; exact hlen)) hPcs)
          hfEmpty hfF hfFo' hevF' hflF',
        hRF, hpcF, hsFLen,
        hsFX.trans (congrArg XyzzPt.X hRec), hsFY.trans (congrArg XyzzPt.Y hRec),
        hsFZZ.trans (congrArg XyzzPt.ZZ hRec), hsFZZZ.trans (congrArg XyzzPt.ZZZ hRec),
        hspF, hdmF, hfF, hfFo', hevF', hflF', fun a => (hdomF a).trans (hdom1 a),
        bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoffF⟩

private theorem combStep0Half_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    (h0 : Nat) (jVal : Nat) (dstOff tblOff : Int64) (jalE jalL : Int64)
    (dstAddr tblAddr : BitVec 32) (iX iY : Fin 8)
    (tbl : Fin 8 → List (BitVec 32) × List (BitVec 32))
    (cLd : chkS cid h0 (combStep0Load (.ofNat jVal)))
    (cJalE : chkS cid (h0 + 5) [(2, ⟨.JAL .ra jalE⟩)])
    (cSet : chkS cid (h0 + 6) (combLutSetup dstOff tblOff))
    (cJalL : chkS cid (h0 + 10) [(2, ⟨.JAL .ra jalL⟩)])
    (htgtE : (0#32 + bv32 (2 * (h0 + 5))) + jalE.toBitVec.setWidth 32 =
      0#32 + bv32 (2 * combBase cid))
    (htgtL : (0#32 + bv32 (2 * (h0 + 10))) + jalL.toBitVec.setWidth 32 = 0#32 + bv32 0x056c)
    (hraE_even : (0#32 + bv32 (2 * (h0 + 5)) + 2#32).getLsbD 0 = false)
    (hraE_pc : Int64.ofBitVec ((0#32 + bv32 (2 * (h0 + 5)) + 2#32).zeroExtend 64) = pc2 (h0 + 6))
    (hraL_even : (0#32 + bv32 (2 * (h0 + 10)) + 2#32).getLsbD 0 = false)
    (hraL_pc : Int64.ofBitVec ((0#32 + bv32 (2 * (h0 + 10)) + 2#32).zeroExtend 64) = pc2 (h0 + 11))
    (htblEq : 0x1000#32 + tblOff.toBitVec.setWidth 32 = tblAddr)
    (htblAl : isAligned .W32 tblAddr = true)
    (htblLen : ∀ i : Fin 8, (tbl i).1.length = 8 ∧ (tbl i).2.length = 8)
    (htblY : ∀ i : Fin 8, evalWords32 (tbl i).2 < p256)
    (hNe : iX ≠ iY)
    {sp w0 w1 : BitVec 32} {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hdstEq : sp + dstOff.toBitVec.setWidth 32 = dstAddr)
    (hdstAl : isAligned .W32 dstAddr = true)
    (hSlots : ∀ s' : Fin 8 → List (BitVec 32),
      ∃ Q, Slots8 sp s' = WordsAt dstAddr (s' iX) ⋆ WordsAt (dstAddr + 32#32) (s' iY) ⋆ Q ∧
        ∀ x y, Slots8 sp (slotsUpdate (slotsUpdate s' iX x) iY y) =
          WordsAt dstAddr x ⋆ WordsAt (dstAddr + 32#32) y ⋆ Q)
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 h0) (hspAl : isAligned .W32 sp = true)
    (hsLen : ∀ i : Fin 8, (s i).length = 8) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      CombTableAt tblAddr tbl ⋆ R) :
    let pcs := ((((blockPcs 0#32 (2 * h0) (combStep0Load (.ofNat jVal)) ++ [bv32 (2 * (h0 + 5))]) ++
      combExtractPcs cid) ++ blockPcs 0#32 (2 * (h0 + 6)) (combLutSetup dstOff tblOff)) ++
      [bv32 (2 * (h0 + 10))]) ++ lut8CnegPcs
    let ex := comb4cExtract w0 w1 (bv32 jVal)
    let entry := tbl ⟨ex.1, comb4cExtract_idx_lt w0 w1 (bv32 jVal)⟩
    ∃ (c' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks c' sh' [] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c' sh' ks' ∧
      ks'.pc = pc2 (h0 + 11) ∧ (∀ i : Fin 8, (s' i).length = 8) ∧
      (∀ i : Fin 8, i ≠ iX → i ≠ iY → s' i = s i) ∧
      s' iX = entry.1 ∧
      evalWords32 (s' iY) = feCnegP (evalWords32 entry.2) (ex.2.getLsbD 0) ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        CombTableAt tblAddr tbl ⋆ R) ∧
      sh'.fifos = shared₀.fifos ∧ sh'.eventBits = shared₀.eventBits ∧
      sh'.filter = shared₀.filter ∧ (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh' := by
  intro pcs ex entry
  have hjBv : (Int64.ofNat jVal).toBitVec.setWidth 32 = bv32 jVal := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd jVal (by decide)
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cLd (P := fun ms =>
      ms.pc = pc2 (h0 + 5) ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = sp ∧
      ms.data.regs.get .a0 = w0 ∧ ms.data.regs.get .a1 = w1 ∧
      ms.data.regs.get .a2 = bv32 jVal) (by
      unfold combStep0Load
      refine sl_lw_at (v := w0) (by rw [hsp]; rfl) (by ec_m ks₀.data.dmem)
        (isAligned_w32_add hspAl 288 (by decide)) ?_
      rintro _ rfl
      refine sl_lw_at (v := w1) (by rget_simp; rw [hsp]; rfl) (by ec_m ks₀.data.dmem)
        (isAligned_w32_add hspAl 292 (by decide)) ?_
      rintro _ rfl
      refine sl_addi (v := bv32 jVal) (by rget_simp; exact hjBv) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl, by rget_simp; exact hsp,
        by rget_simp, by rget_simp, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 (hdm1 ▸ hlocal₀) hpc1 cJalE (tgtOff := 2 * combBase cid) htgtE
      (by rcases hcid with rfl | rfl <;> decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hdm20 : ks2.data.dmem = ks₀.data.dmem := hdm2.trans hdm1
  rcases hEx : comb4cExtract w0 w1 (bv32 jVal) with ⟨idx, mask⟩
  have hIdxLt : idx < 8 := by
    have h := comb4cExtract_idx_lt w0 w1 (bv32 jVal)
    rw [hEx] at h
    exact h
  have hC := comb4cExtract_io (w0 := w0) (w1 := w1) (j := bv32 jVal)
    (ra := 0#32 + bv32 (2 * (h0 + 5)) + 2#32) hcid hR2 (hdm20 ▸ hlocal₀) hpc2 hraE_even
    (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact ha1_1)
    (by rw [hr2]; rget_simp; exact ha2_1) (by rw [hr2]; rget_simp)
  rw [hEx] at hC
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, ha2_3, ht2_3, hsp3, _, _, hoff3⟩ := hC
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hdm30 : ks3.data.dmem = ks₀.data.dmem := hdm3.trans hdm20
  have hsp3' : ks3.data.regs.get .sp = sp := by
    rw [hsp3, hr2]
    rget_simp
    exact hsp1
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4, ht2_4⟩, _, hoff4⟩ :=
    step_pureSL hR3 (hdm30 ▸ hlocal₀) (hpc3.trans hraE_pc) cSet (P := fun ms =>
      ms.pc = pc2 (h0 + 10) ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .sp = sp ∧
      ms.data.regs.get .a0 = dstAddr ∧ ms.data.regs.get .a1 = tblAddr ∧
      ms.data.regs.get .a2 = bv32 idx ∧ ms.data.regs.get .t2 = mask) (by
      unfold combLutSetup
      by_cases hd0 : dstOff = 0
      · subst hd0; simp only [↓reduceIte]
        have hdEq : sp = dstAddr := by simpa using hdstEq
        refine sl_add (v := dstAddr) (by rw [RegFile.get_x0, BitVec.zero_add, hsp3', hdEq]) ?_
        rintro _ rfl
        refine sl_lui (v := 0x1000#32) rfl ?_
        rintro _ rfl
        refine sl_addi (v := tblAddr) (by rget_simp; exact htblEq) ?_
        rintro _ rfl
        exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), hdm30, by rget_simp; exact hsp3',
          by rget_simp, by rget_simp, by rget_simp; exact ha2_3, by rget_simp; exact ht2_3⟩,
          by sl_pcs⟩
      · simp only [hd0, ↓reduceIte]
        refine sl_addi (v := dstAddr) (by rw [hsp3']; exact hdstEq) ?_
        rintro _ rfl
        refine sl_lui (v := 0x1000#32) rfl ?_
        rintro _ rfl
        refine sl_addi (v := tblAddr) (by rget_simp; exact htblEq) ?_
        rintro _ rfl
        exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), hdm30, by rget_simp; exact hsp3',
          by rget_simp, by rget_simp, by rget_simp; exact ha2_3, by rget_simp; exact ht2_3⟩,
          by sl_pcs⟩)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 (hdm4 ▸ hlocal₀) hpc4 cJalL (tgtOff := 0x056c) htgtL (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hdm50 : ks5.data.dmem = ks₀.data.dmem := hdm5.trans hdm4
  let e := tbl ⟨idx, hIdxLt⟩
  obtain ⟨Qtbl, hQtbl⟩ := combTable_extract' tblAddr tbl ⟨idx, hIdxLt⟩
  obtain ⟨Qsl, hQsl, hQslUpd⟩ := hSlots s
  rw [hQsl, hQtbl] at hmem
  obtain ⟨c6, sh6, ks6, resY, hE6, hR6, hpc6, hresYL, hresYE, hdm6, hsp6, _, hdom6, hoff6⟩ :=
    lut8Cneg_io (tbl := tblAddr) (ra := 0#32 + bv32 (2 * (h0 + 10)) + 2#32) (negMask := mask)
      (sharedCurveImg_subimage_text hcid) hR5 (hdm50 ▸ hlocal₀) (by rw [hpc5]; decide)
      hdstAl htblAl hraL_even hIdxLt (hsLen iX) (hsLen iY) (htblLen ⟨idx, hIdxLt⟩).1
      (htblLen ⟨idx, hIdxLt⟩).2 (htblY ⟨idx, hIdxLt⟩)
      (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
      (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; exact ht2_4)
      (by rw [hr5]; rget_simp) (by rw [hdm50]; ecancel)
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  let s' := slotsUpdate (slotsUpdate s iX e.1) iY resY
  have hs'Len : ∀ i : Fin 8, (s' i).length = 8 := fun i => by
    dsimp only [s', slotsUpdate]
    split
    · exact hresYL
    · split
      · exact (htblLen ⟨idx, hIdxLt⟩).1
      · exact hsLen i
  have f2 := hsh2fl.trans hsh1fl
  have f3 := hsh3fl.trans f2
  have f4 := hsh4fl.trans f3
  have f5 := hsh5fl.trans f4
  have hoffAll := bioOff_eq hdm50 f5 (bioOff_eq hdm4 f4 (bioOff_eq hdm30 f3
    (bioOff_eq hdm20 f2 (bioOff_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4) hoff5) hoff6
  have hEAll := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6
  exact ⟨c6, sh6, ks6, s', hEAll, hR6, hpc6.trans hraL_pc, hs'Len,
    fun i hix hiy => by simp [s', slotsUpdate, hix, hiy],
    by simp only [s', slotsUpdate, hNe, ↓reduceIte, e, entry, ex, hEx],
    by simp only [s', slotsUpdate, ↓reduceIte, hresYE, entry, ex, hEx],
    by rw [hsp6, hr5]; rget_simp; exact hsp4,
    by rw [hQslUpd, hQtbl]; dsimp only [e]; ecancel,
    by rw [hsh6f, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f],
    by rw [hsh6e, hsh5e, hsh4e, hsh3e, hsh2e, hsh1e],
    hsh6fl.trans f5, fun a => by rw [hdom6 a, hdm50], hoffAll⟩

private theorem comb4cRun_step0ab_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp w0 w1 jOld r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 (combRunBase cid))
    (hspAl : isAligned .W32 sp = true) (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
      HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) :
    let r := combRunBase cid
    let pcs := (((((((((((blockPcs 0#32 (2 * r) (combStep0Load 15) ++
      [bv32 (2 * (r + 5))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (r + 6)) (combLutSetup 0 (-848))) ++
      [bv32 (2 * (r + 10))]) ++ lut8CnegPcs) ++
      blockPcs 0#32 (2 * (r + 11)) (combStep0Load 7)) ++
      [bv32 (2 * (r + 16))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (r + 17)) (combLutSetup 128 (-1360))) ++
      [bv32 (2 * (r + 21))]) ++ lut8CnegPcs)
    ∃ (c12 : BioCoreState) (sh12 : BioSharedState) (ks12 : MachineState 32)
      (sB : Fin 8 → List (BitVec 32)),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks c12 sh12 [] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c12 sh12 ks12 ∧
      ks12.pc = pc2 (r + 22) ∧ (∀ i : Fin 8, (sB i).length = 8) ∧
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
      sh12.filter = shared₀.filter ∧ (∀ a, a ∈ ks12.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh12 := by
  intro r pcs
  obtain ⟨cLd15, cJalE1, cSetHi, cJalL1, cLd7, cJalE2, cSetLo, cJalL2, _⟩ :=
    c23_combRun_chks cid hcid
  have hSl01 : ∀ s' : Fin 8 → List (BitVec 32), ∃ Q,
      Slots8 sp s' = WordsAt sp (s' 0) ⋆ WordsAt (sp + 32#32) (s' 1) ⋆ Q ∧
      ∀ x y, Slots8 sp (slotsUpdate (slotsUpdate s' 0 x) 1 y) =
        WordsAt sp x ⋆ WordsAt (sp + 32#32) y ⋆ Q := fun s' =>
    ⟨WordsAt (sp + 64#32) (s' 2) ⋆ WordsAt (sp + 96#32) (s' 3) ⋆ WordsAt (sp + 128#32) (s' 4) ⋆
      WordsAt (sp + 160#32) (s' 5) ⋆ WordsAt (sp + 192#32) (s' 6) ⋆ WordsAt (sp + 224#32) (s' 7),
      by dsimp only [Slots8]; ac_rfl,
      fun x y => by simp only [Slots8, slotsUpdate, Fin.reduceEq, ↓reduceIte]; ac_rfl⟩
  have hSl45 : ∀ s' : Fin 8 → List (BitVec 32), ∃ Q,
      Slots8 sp s' = WordsAt (sp + 128#32) (s' 4) ⋆ WordsAt (sp + 128#32 + 32#32) (s' 5) ⋆ Q ∧
      ∀ x y, Slots8 sp (slotsUpdate (slotsUpdate s' 4 x) 5 y) =
        WordsAt (sp + 128#32) x ⋆ WordsAt (sp + 128#32 + 32#32) y ⋆ Q := fun s' =>
    have h160 : sp + 128#32 + 32#32 = sp + 160#32 := by
      rw [BitVec.add_assoc]
      rfl
    ⟨WordsAt sp (s' 0) ⋆ WordsAt (sp + 32#32) (s' 1) ⋆ WordsAt (sp + 64#32) (s' 2) ⋆
      WordsAt (sp + 96#32) (s' 3) ⋆ WordsAt (sp + 192#32) (s' 6) ⋆ WordsAt (sp + 224#32) (s' 7),
      by rw [h160]; dsimp only [Slots8]; ac_rfl,
      fun x y => by rw [h160]; simp only [Slots8, slotsUpdate, Fin.reduceEq, ↓reduceIte]; ac_rfl⟩
  obtain ⟨c6, sh6, ks6, sA, hE6, hR6, hpc6, hsAL, _, hsA0, hsA1, hsp6, hdm6, hf6, hev6, hfl6,
    hd6, hoff6⟩ :=
    combStep0Half_io hcid r 15 0 (-848) _ _ sp 0x0cb0#32 0 1 (c23TblHi cid)
      cLd15 cJalE1 cSetHi cJalL1
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      (by decide) (by decide) (fun i => c23CombEntry_len cid hcid 812 (Or.inr rfl) i)
      (fun i => c23Tbl_y_lt_p256 cid hcid 812 (Or.inr rfl) i) (by decide)
      (by simp) hspAl hSl01 hrel₀ hlocal₀ hpc₀ hspAl hsLen hsp (by ecancel)
  obtain ⟨c12, sh12, ks12, sB, hE12, hR12, hpc12, hsBL, hsBKeep, hsB4, hsB5, hsp12, hdm12,
    hf12, hev12, hfl12, hd12, hoff12⟩ :=
    combStep0Half_io hcid (r + 11) 7 128 (-1360) _ _ (sp + 128#32) 0x0ab0#32 4 5 (c23TblLo cid)
      cLd7 cJalE2 cSetLo cJalL2
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      (by decide) (by decide) (fun i => c23CombEntry_len cid hcid 684 (Or.inl rfl) i)
      (fun i => c23Tbl_y_lt_p256 cid hcid 684 (Or.inl rfl) i) (by decide)
      rfl (isAligned_w32_add hspAl 128 (by decide)) hSl45
      hR6 (bioLocalSramDom_of_iff hlocal₀ hd6) hpc6 hspAl hsAL hsp6 (by ecancel)
  have hPcs : ((((blockPcs 0#32 (2 * r) (combStep0Load 15) ++ [bv32 (2 * (r + 5))]) ++
      combExtractPcs cid) ++ blockPcs 0#32 (2 * (r + 6)) (combLutSetup 0 (-848))) ++
      [bv32 (2 * (r + 10))]) ++ lut8CnegPcs ++
      (((((blockPcs 0#32 (2 * (r + 11)) (combStep0Load 7) ++ [bv32 (2 * (r + 11 + 5))]) ++
      combExtractPcs cid) ++ blockPcs 0#32 (2 * (r + 11 + 6)) (combLutSetup 128 (-1360))) ++
      [bv32 (2 * (r + 11 + 10))]) ++ lut8CnegPcs) = pcs := by
    simp only [pcs, List.append_assoc]
  exact ⟨c12, sh12, ks12, sB,
    fun clks hlen => coreIoExec_castPcs (coreIoExec_chain_nilR hE6 hE12 clks (hPcs ▸ hlen)) hPcs,
    hR12, hpc12.trans (pcAt_eq_cr (by omega)), hsBL,
    by rw [hsBKeep 0 (by decide) (by decide), hsA0]; rfl,
    by rw [hsBKeep 1 (by decide) (by decide), hsA1]; rfl,
    by rw [hsB4]; rfl, by rw [hsB5]; rfl,
    hsp12, by ecancel, hf12.trans hf6, hev12.trans hev6, hfl12.trans hfl6,
    fun a => (hd12 a).trans (hd6 a), bioOffDmemPreserved_trans'' hd6 hfl6 hoff6 hoff12⟩

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `COMB_RUN_4C 288, 296`.** -/
theorem comb4cRun_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp w0 w1 jOld r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 (combRunBase cid))
    (hspAl : isAligned .W32 sp = true) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8) (hsp : ks₀.data.regs.get .sp = sp)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
      Eq ((UInt32.ofBitVec jOld).At (sp + 296#32)) ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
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
      ks'.pc = pc2 (combRunBase cid + 53) ∧ (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec w0).At (sp + 288#32)) ⋆ Eq ((UInt32.ofBitVec w1).At (sp + 292#32)) ⋆
        Eq ((UInt32.ofBitVec 0xffffffff#32).At (sp + 296#32)) ⋆
        Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆ Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt ((c23BcDblOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcDblProg) ⋆
        HalfwordsAt ((c23BcMmaddOff cid).toBitVec.setWidth 32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, _, _, _, cMmOff, cJalMm, cInitJ, _⟩ := c23_combRun_chks cid hcid
  let r := combRunBase cid
  obtain ⟨c12, sh12, ks12, sB, hE12All, hR12, hpc12, hsBLen, hSB0, hSB1, hSB4, hSB5, hsp12',
    hdm12', hsh12f, hsh12e, hsh12fl, d12, h12⟩ :=
    comb4cRun_step0ab_io hcid hrel₀ hlocal₀ hpc₀ hspAl hsLen hsp hmem
  have hloc12 := bioLocalSramDom_of_iff hlocal₀ d12
  let bcMmOff32 := (c23BcMmaddOff cid).toBitVec.setWidth 32
  obtain ⟨c13, sh13, ks13, hE13, hR13, ⟨hpc13, hdm13, hsp13, ha0_13⟩, _, hoff13⟩ :=
    step_pureSL hR12 hloc12 hpc12 cMmOff (P := fun ms =>
      ms.pc = pc2 (r + 24) ∧ ms.data.dmem = ks12.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .a0 = bcMmOff32) (by
      refine sl_addi (v := bcMmOff32) (by rget_simp; rfl) (by
        rintro _ rfl
        exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), rfl,
          by rget_simp; exact hsp12', by rget_simp⟩, by sl_pcs⟩))
  have ⟨hsh13f, hsh13e, hsh13fl⟩ := coreIoExec_comm_nil hE13
  obtain ⟨c14, sh14, ks14, hE14, hR14, hpc14, hr14, hdm14, _, hoff14⟩ :=
    step_pureJal hR13 (hdm13 ▸ hloc12) hpc13 cJalMm (tgtOff := 2 * 712)
      (by rcases hcid with rfl | rfl <;> decide) (by decide)
  have ⟨hsh14f, hsh14e, hsh14fl⟩ := coreIoExec_comm_nil hE14
  have hdm14_12 : ks14.data.dmem = ks12.data.dmem := hdm14.trans hdm13
  obtain ⟨c15, sh15, ks15, sC, r0C, r1C, m0C, m1C, m2C, _, hE15, hR15, hpc15, hsCLen, hsCMod,
    hsp15, _, hdm15, hf15, hf15o, hev15, hfl15, hdom15, hoff15⟩ :=
    bcRun_io (bcOff := bcMmOff32) (ra := 0#32 + bv32 (2 * (r + 24)) + 2#32)
      hcid bcMmaddProg hR14 (hdm14_12 ▸ hloc12) hpc14 hspAl
      (by rcases hcid with rfl | rfl <;> decide) (by rcases hcid with rfl | rfl <;> decide)
      hslotNe0 hsBLen (by rw [hr14]; rget_simp; exact hsp13)
      (by rw [hr14]; rget_simp; exact ha0_13) (by rw [hr14]; rget_simp)
      (by rw [hdm14_12]; dsimp only [bcMmOff32]; ecancel)
      (by rw [hsh14f, hsh13f, hsh12f]; exact hfEmpty)
  have hloc15 := bioLocalSramDom_of_iff (hdm14_12 ▸ hloc12) hdom15
  obtain ⟨c16, sh16, ks16, hE16, hR16, ⟨hpc16, hdm16, hsp16⟩, hdom16, hoff16⟩ :=
    step_pureSL hR15 hloc15 (by rw [hpc15]; rcases hcid with rfl | rfl <;> decide) cInitJ
      (P := fun ms => ms.pc = pc2 (r + 28) ∧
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
      refine sl_addi (v := 6#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_sw_at (old := jOld) (v := 6#32) (by rget_simp; rw [hsp15]; rfl) (by rget_simp)
        (by ec_m ks15.data.dmem) (isAligned_w32_add hspAl 296 (by decide)) fun d1 hd1 => ?_
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_cr (by omega), by ecancel,
        by rget_simp; exact hsp15⟩, by sl_pcs⟩)
  have ⟨hsh16f, hsh16e, hsh16fl⟩ := coreIoExec_comm_nil hE16
  obtain ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, _, hEF, hRF, hpcF, hsFLen,
    hsFX, hsFY, hsFZZ, hsFZZZ, hspF, hdmF, hfF, hfFo, hevF, hflF, hdomF, hoffF⟩ :=
    comb4cLoop_io hcid 7 ⟨by decide, Nat.le_refl 7⟩
      (R := HalfwordsAt (bcMmOff32 + 0x1000#32) (encodeBc bcMmaddProg) ⋆ R)
      hR16 (bioLocalSramDom_of_iff hloc15 hdom16) hpc16 hspAl hslotNe0 hsCLen hsp16 hdm16
      (hsh16f ▸ hf15)
  have hMm := evalBcMod_bcMmadd (fun i => evalWords32 (sB i) % p256)
  simp only [Nat.mod_mod] at hMm
  have hQeq : comb4cLoopPt cid w0 w1 7 ⟨evalWords32 (sC 0) % p256, evalWords32 (sC 1) % p256,
      evalWords32 (sC 2) % p256, evalWords32 (sC 3) % p256⟩ = comb4cRunPt cid w0 w1 :=
    congrArg (comb4cLoopPt cid w0 w1 7) (by
      rw [← hSB0, ← hSB1, ← hSB4, ← hSB5]
      exact xyzzPt_eq ((hsCMod 0).trans hMm.1) ((hsCMod 1).trans hMm.2.1)
        ((hsCMod 2).trans hMm.2.2.1) ((hsCMod 3).trans hMm.2.2.2))
  have hEall := coreIoExec_chain (coreIoExec_chain_nilR (coreIoExec_chain_nilL
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE12All hE13) hE14) hE15) hE16) hEF
  have hPcs : (((((((((((((((blockPcs 0#32 (2 * r) (combStep0Load 15) ++ [bv32 (2 * (r + 5))]) ++
      combExtractPcs cid) ++ blockPcs 0#32 (2 * (r + 6)) (combLutSetup 0 (-848))) ++
      [bv32 (2 * (r + 10))]) ++ lut8CnegPcs) ++ blockPcs 0#32 (2 * (r + 11)) (combStep0Load 7)) ++
      [bv32 (2 * (r + 16))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (r + 17)) (combLutSetup 128 (-1360))) ++
      [bv32 (2 * (r + 21))]) ++ lut8CnegPcs) ++
      blockPcs 0#32 (2 * (r + 22)) [(4, ⟨.ADDI .a0 .x0 (.int64 (c23BcMmaddOff cid))⟩)]) ++
      [bv32 (2 * (r + 24))]) ++ bcRunPcs bcMmaddProg) ++
      blockPcs 0#32 (2 * (r + 25)) combInitJ) ++
      (List.replicate 7 (combLoopIterPcs cid)).flatten = comb4cRunPcs cid := by
    simp only [comb4cRunPcs, r, blockPcs, BitVec.zero_add, List.append_assoc,
      List.cons_append, List.nil_append]
  have hfFo' : ∀ f : FifoId, f ≠ cid → shF.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hfFo f hf, hsh16f, hf15o f hf, hsh14f, hsh13f, hsh12f]
  have hevF' : shF.eventBits = shared₀.eventBits := by
    rw [hevF, hsh16e, hev15, hsh14e, hsh13e, hsh12e]
  have hflF' : shF.filter = shared₀.filter := by
    rw [hflF, hsh16fl, hfl15, hsh14fl, hsh13fl, hsh12fl]
  have d15 : ∀ a, a ∈ ks15.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
    by rw [hdom15 a, hdm14_12, d12 a]
  have f13 := hsh13fl.trans hsh12fl
  have f14 := hsh14fl.trans f13
  have f15 := hfl15.trans f14
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdom16 a, d15 a])
    (hsh16fl.trans f15)
    (bioOffDmemPreserved_trans'' d15 f15
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm14_12, d12 a]) f14
        (bioOffDmemPreserved_trans'' (fun a => by rw [hdm13, d12 a]) f13
          (bioOffDmemPreserved_trans'' d12 hsh12fl h12 hoff13) hoff14) hoff15) hoff16) hoffF
  exact ⟨cF, shF, ksF, sF, r0F, r1F, m0F, m1F, m2F, (shF.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (hEall clks (hPcs ▸ hlen)) hPcs) hfEmpty hfF hfFo' hevF' hflF',
    hRF, hpcF, hsFLen,
    hsFX.trans (congrArg XyzzPt.X hQeq), hsFY.trans (congrArg XyzzPt.Y hQeq),
    hsFZZ.trans (congrArg XyzzPt.ZZ hQeq), hsFZZZ.trans (congrArg XyzzPt.ZZZ hQeq),
    hspF, by dsimp only [bcMmOff32] at hdmF; ecancel, hfF, hfFo', hevF', hflF',
    fun a => by rw [hdomF a, hdom16 a, d15 a], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
