/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CmpProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Stack-Frame, `.rodata`, ABI, & Call/Trace Combinators for BaoWeb P-384 (`P384CallKit`)

Shared helper layer keeping all 22 remaining RV32IMAC lifting proofs compact and fast:
1. BitVec alignment, no-wrap, and stack-address arithmetic lemmas.
2. `stackSep` / `P384Region.word` / `fe12Sep` split, merge, and conversion lemmas.
3. `P384Mem` match/unmatch helpers with 5–6 regions and `.rodata`.
4. Direct `p384Step_call_at`, `p384Step_tailcall_at`, `p384Step_jal_at`, and `P384AbiPreserved`
   framing helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. BitVec Alignment, Subtraction, & No-Wrap Helpers -/

theorem bv32_sub_toNat {a : BitVec 32} {k : Nat} (hGe : k ≤ a.toNat) :
    (a - BitVec.ofNat 32 k).toNat = a.toNat - k := by
  have hkLt : k < 2 ^ 32 := Nat.lt_of_le_of_lt hGe a.isLt
  have hkNat : (BitVec.ofNat 32 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]
  have hLe : BitVec.ofNat 32 k ≤ a := by
    rw [BitVec.le_def, hkNat]; exact hGe
  rw [BitVec.toNat_sub_of_le hLe, hkNat]

theorem bv32_sub_align4 {a : BitVec 32} {k : Nat} (hAl : a.toNat % 4 = 0)
    (hkAl : k % 4 = 0) (hGe : k ≤ a.toNat) :
    (a - BitVec.ofNat 32 k).toNat % 4 = 0 := by
  rw [bv32_sub_toNat hGe]; omega

theorem bv32_add_toNat_of_le {a : BitVec 32} {k : Nat} (hLe : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  have hkLt : k < 2 ^ 32 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt, Nat.mod_eq_of_lt hLe]

theorem bv32_add_align4 {a : BitVec 32} {k : Nat} (hAl : a.toNat % 4 = 0)
    (hkAl : k % 4 = 0) (hLe : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat % 4 = 0 := by
  rw [bv32_add_toNat_of_le hLe]; omega

theorem bv32_sub_sub (a : BitVec 32) (n1 n2 : Nat) :
    a - BitVec.ofNat 32 n1 - BitVec.ofNat 32 n2 = a - BitVec.ofNat 32 (n1 + n2) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1
  rw [BitVec.ofNat_add, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem bv32_sub_add_cancel_ofNat (a : BitVec 32) (n : Nat) :
    (a - BitVec.ofNat 32 n) + BitVec.ofNat 32 n = a :=
  BitVec.sub_add_cancel a (BitVec.ofNat 32 n)

theorem bv32_sub_add_sub (a : BitVec 32) (n1 n2 : Nat) :
    (a - BitVec.ofNat 32 (n1 + n2)) + BitVec.ofNat 32 n1 = a - BitVec.ofNat 32 n2 := by
  rw [Nat.add_comm n1 n2, ← bv32_sub_sub a n2 n1, BitVec.sub_add_cancel]

theorem bv32_add_ofNat_assoc (a : BitVec 32) (n1 n2 : Nat) :
    (a + BitVec.ofNat 32 n1) + BitVec.ofNat 32 n2 = a + BitVec.ofNat 32 (n1 + n2) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv32_word_valid_of_sub {sp : BitVec 32} {n : Nat} {ws : Nat → BitVec 32}
    (hAl : sp.toNat % 4 = 0) (hGe : 4 * n ≤ sp.toNat) :
    (P384Region.word (sp - BitVec.ofNat 32 (4 * n)) n ws).Valid := by
  have hSub := bv32_sub_toNat hGe
  have hLt := sp.isLt
  exact ⟨by omega, by omega⟩

theorem bv32_word_valid_of_off {base : BitVec 32} {off n m : Nat} {ws : Nat → BitVec 32}
    (hAl : base.toNat % 4 = 0) (hWrap : base.toNat + 4 * m ≤ 2 ^ 32) (hBnd : off + n ≤ m) :
    (P384Region.word (base + BitVec.ofNat 32 (4 * off)) n ws).Valid := by
  by_cases hn : n = 0
  · subst hn
    by_cases h0 : base.toNat + 4 * off < 2 ^ 32
    · exact ⟨bv32_add_align4 hAl (by omega) h0, by rw [bv32_add_toNat_of_le h0]; omega⟩
    · have hEq : base.toNat + 4 * off = 2 ^ 32 := by omega
      have hZ : base + BitVec.ofNat 32 (4 * off) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, hEq]; decide
      rw [hZ]; exact ⟨by decide, by decide⟩
  · have hLt : base.toNat + 4 * off < 2 ^ 32 := by omega
    exact ⟨bv32_add_align4 hAl (by omega) hLt, by rw [bv32_add_toNat_of_le hLt]; omega⟩

/-! ## 2. Stack, Word-Region, & `Fe12` Splitting / Merging -/

/-- Project the first 12 words of a word-array function as a `Fe12`. -/
noncomputable def wordsToFe12 (ws : Nat → BitVec 32) : Fe12 :=
  fun i => ws i.val

theorem fe12Words_wordsToFe12 {ws : Nat → BitVec 32} {i : Nat} (hi : i < 12) :
    fe12Words (wordsToFe12 ws) i = ws i := by
  simp [fe12Words, wordsToFe12, hi]

theorem wordRegion_eq_fe12Sep (base : BitVec 32) (ws : Nat → BitVec 32) :
    (P384Region.word base 12 ws).asSep = fe12Sep base (wordsToFe12 ws) := by
  unfold fe12Sep
  exact wordRegion_congr (fun i hi => (fe12Words_wordsToFe12 hi).symm)

theorem fe12Sep_eq_wordRegion (base : BitVec 32) (x : Fe12) :
    fe12Sep base x = (P384Region.word base 12 (fe12Words x)).asSep := rfl

/-- Split a word region of size `n1 + n2` into prefix `n1` and suffix `n2`. -/
theorem wordRegion_split_add (base : BitVec 32) (n1 n2 : Nat) (ws : Nat → BitVec 32)
    (hWrap : base.toNat + 4 * (n1 + n2) ≤ 2 ^ 32) :
    (P384Region.word base (n1 + n2) ws).asSep =
      (P384Region.word base n1 ws).asSep ⋆
      (P384Region.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => ws (n1 + i))).asSep := by
  have h := wordRegion_split base (n1 + n2) n1 ws (Nat.le_add_right n1 n2) hWrap
  simpa [Nat.add_sub_cancel_left] using h

/-- Merge two adjacent word regions of sizes `n1` and `n2` into one region of size `n1 + n2`. -/
theorem wordRegion_merge_add (base : BitVec 32) (n1 n2 : Nat)
    (ws1 ws2 : Nat → BitVec 32) (hWrap : base.toNat + 4 * (n1 + n2) ≤ 2 ^ 32) :
    (P384Region.word base n1 ws1).asSep ⋆
      (P384Region.word (base + BitVec.ofNat 32 (4 * n1)) n2 ws2).asSep =
      (P384Region.word base (n1 + n2) (fun i => if i < n1 then ws1 i else ws2 (i - n1))).asSep := by
  rw [wordRegion_split_add base n1 n2 _ hWrap]
  congr 1
  · exact wordRegion_congr (fun i hi => by simp [hi])
  · exact wordRegion_congr (fun i _ => by simp [show ¬(n1 + i < n1) by omega])

/-- Split `stackSep sp (nCal + nFrame) ws` into callee stack `stackSep (sp - 4*nFrame) nCal`
and caller frame `(P384Region.word (sp - 4*nFrame) nFrame)`. -/
theorem stackSep_split (sp : BitVec 32) (nCal nFrame : Nat) (ws : Nat → BitVec 32)
    (hGe : 4 * (nCal + nFrame) ≤ sp.toNat) :
    stackSep sp (nCal + nFrame) ws =
      stackSep (sp - BitVec.ofNat 32 (4 * nFrame)) nCal ws ⋆
      (P384Region.word (sp - BitVec.ofNat 32 (4 * nFrame)) nFrame
        (fun i => ws (nCal + i))).asSep := by
  unfold stackSep
  have hSub := bv32_sub_toNat hGe
  have hWrap : (sp - BitVec.ofNat 32 (4 * (nCal + nFrame))).toNat +
      4 * (nCal + nFrame) ≤ 2 ^ 32 := by
    have := sp.isLt; omega
  rw [wordRegion_split_add _ nCal nFrame ws hWrap]
  have hBase : sp - BitVec.ofNat 32 (4 * (nCal + nFrame)) =
      sp - BitVec.ofNat 32 (4 * nFrame) - BitVec.ofNat 32 (4 * nCal) := by
    rw [bv32_sub_sub, show 4 * nFrame + 4 * nCal = 4 * (nCal + nFrame) by omega]
  rw [hBase, BitVec.sub_add_cancel]

/-- Merge callee stack `stackSep (sp - 4*nFrame) nCal` and caller frame back into
`stackSep sp (nCal + nFrame)`. -/
theorem stackSep_merge (sp : BitVec 32) (nCal nFrame : Nat) (wsCal wsFr : Nat → BitVec 32)
    (hGe : 4 * (nCal + nFrame) ≤ sp.toNat) :
    stackSep (sp - BitVec.ofNat 32 (4 * nFrame)) nCal wsCal ⋆
      (P384Region.word (sp - BitVec.ofNat 32 (4 * nFrame)) nFrame wsFr).asSep =
      stackSep sp (nCal + nFrame)
        (fun i => if i < nCal then wsCal i else wsFr (i - nCal)) := by
  rw [stackSep_split sp nCal nFrame _ hGe]
  congr 1
  · unfold stackSep; exact wordRegion_congr (fun i hi => by simp [hi])
  · exact wordRegion_congr (fun i _ => by simp [show ¬(nCal + i < nCal) by omega])

/-- Exists-form merge returning a fresh `ws'` for postconditions. -/
theorem stackSep_merge_exists {sp : BitVec 32} {nCal nFrame : Nat}
    {wsCal wsFr : Nat → BitVec 32} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hGe : 4 * (nCal + nFrame) ≤ sp.toNat)
    (hMem : dmem =⋆ stackSep (sp - BitVec.ofNat 32 (4 * nFrame)) nCal wsCal ⋆
      ((P384Region.word (sp - BitVec.ofNat 32 (4 * nFrame)) nFrame wsFr).asSep ⋆ frame)) :
    ∃ ws', dmem =⋆ stackSep sp (nCal + nFrame) ws' ⋆ frame := by
  refine ⟨fun i => if i < nCal then wsCal i else wsFr (i - nCal), ?_⟩
  rw [← stackSep_merge sp nCal nFrame wsCal wsFr hGe]
  fperm

/-- Split a 24-word region into two adjacent `fe12Sep` blocks (i.e. `affSep`). -/
theorem wordRegion24_eq_affSep (base : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : base.toNat + 96 ≤ 2 ^ 32) :
    (P384Region.word base 24 ws).asSep =
      affSep base (wordsToFe12 ws) (wordsToFe12 (fun i => ws (12 + i))) := by
  have h := wordRegion_split_add base 12 12 ws (by omega)
  rw [show 12 + 12 = 24 by decide] at h
  rw [h, wordRegion_eq_fe12Sep, wordRegion_eq_fe12Sep]
  rfl

/-- Merge `affSep base x y` into a single 24-word region. -/
theorem affSep_eq_wordRegion24 (base : BitVec 32) (x y : Fe12)
    (hWrap : base.toNat + 96 ≤ 2 ^ 32) :
    affSep base x y =
      (P384Region.word base 24
        (fun i => if i < 12 then fe12Words x i else fe12Words y (i - 12))).asSep := by
  unfold affSep
  rw [fe12Sep_eq_wordRegion, fe12Sep_eq_wordRegion]
  exact wordRegion_merge_add base 12 12 (fe12Words x) (fe12Words y) (by omega)

/-- Split a 36-word region into `jacSep`. -/
theorem wordRegion36_eq_jacSep (base : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : base.toNat + 144 ≤ 2 ^ 32) :
    (P384Region.word base 36 ws).asSep =
      jacSep base (wordsToFe12 ws) (wordsToFe12 (fun i => ws (12 + i)))
        (wordsToFe12 (fun i => ws (24 + i))) := by
  have h1 := wordRegion_split_add base 12 24 ws (by omega)
  have h2 := wordRegion_split_add (base + 48#32) 12 12 (fun i => ws (12 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  have h3 : (P384Region.word (base + 48#32 + 48#32) 12 (fun i => ws (12 + (12 + i)))).asSep =
      fe12Sep (base + 96#32) (wordsToFe12 (fun i => ws (24 + i))) := by
    rw [show base + 48#32 + 48#32 = base + 96#32 by rw [BitVec.add_assoc]; rfl,
      wordRegion_eq_fe12Sep]
    unfold fe12Sep
    exact wordRegion_congr (fun i hi => by
      simp [fe12Words, wordsToFe12, hi, show 12 + (12 + i) = 24 + i by omega])
  change (P384Region.word base (12 + 24) ws).asSep = _
  rw [h1, show (P384Region.word (base + BitVec.ofNat 32 (4 * 12)) 24 (fun i => ws (12 + i))).asSep =
      (P384Region.word (base + 48#32) (12 + 12) (fun i => ws (12 + i))).asSep from rfl,
    h2, wordRegion_eq_fe12Sep, wordRegion_eq_fe12Sep,
    show BitVec.ofNat 32 (4 * 12) = 48#32 from rfl, h3]
  rfl

/-! ## 3. `P384Mem` Match/Unmatch Helpers (With `.rodata` & Up to 5 Regions) -/

private theorem empty_asSep' : P384Region.empty.asSep = Std.ExtHashMap.emp := rfl

theorem p384Mem1Ro_matches {r0 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hv0 : r0.Valid) (hSep : dmem =⋆ r0.asSep ⋆ (P384RodataSep ⋆ frame)) :
    ({ P384Mem.empty with r0 := r0, hasRodata := true }).Matches frame dmem := by
  refine ⟨hv0, trivial, trivial, trivial, trivial, trivial, ?_⟩
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep', ↓reduceIte,
    Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_assoc]
  exact hSep

theorem p384Mem1Ro_unmatch {r0 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : ({ P384Mem.empty with r0 := r0, hasRodata := true }).Matches frame dmem) :
    dmem =⋆ r0.asSep ⋆ (P384RodataSep ⋆ frame) := by
  have hSep := hM.2.2.2.2.2.2
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep', ↓reduceIte,
    Std.ExtHashMap.emp_sep, Std.ExtHashMap.sep_assoc] at hSep
  exact hSep

theorem p384Mem5_matches {r0 r1 r2 r3 r4 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hv0 : r0.Valid) (hv1 : r1.Valid) (hv2 : r2.Valid) (hv3 : r3.Valid) (hv4 : r4.Valid)
    (hSep : dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ (r3.asSep ⋆ (r4.asSep ⋆ frame))))) :
    ({ P384Mem.empty with
      r0 := r0, r1 := r1, r2 := r2, r3 := r3, r4 := r4 }).Matches frame dmem := by
  refine ⟨hv0, hv1, hv2, hv3, hv4, trivial, ?_⟩
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep', Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc]
  exact hSep

theorem p384Mem5_unmatch {r0 r1 r2 r3 r4 : P384Region} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : ({ P384Mem.empty with
      r0 := r0, r1 := r1, r2 := r2, r3 := r3, r4 := r4 }).Matches frame dmem) :
    dmem =⋆ r0.asSep ⋆ (r1.asSep ⋆ (r2.asSep ⋆ (r3.asSep ⋆ (r4.asSep ⋆ frame)))) := by
  have hSep := hM.2.2.2.2.2.2
  simp only [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep', Bool.false_eq_true,
    ↓reduceIte, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] at hSep
  exact hSep

/-! ## 4. Direct Trace & ABI Helpers -/

/-- Execute any statically checked straight-line trace from `st0` with empty memory
(`P384Mem.empty`)
when no memory accesses occur in the block; preserves `dmem` identically! -/
theorem p384Trace_pure {tr : List (BitVec 32 × Nat × Operation)} {st0 : MachineState 32}
    {pc0 pc1 : BitVec 32} {cr1 : CryptoRegsV2}
    (hChk : p384CheckTrace tr)
    (hPc : st0.pc = p384Pc64 pc0)
    (hRun : p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩ =
      some ⟨pc1, cr1, P384Mem.empty⟩) :
    ∃ st1, P384SafeSteps tr.length st0 st1 ∧
      st1.pc = p384Pc64 pc1 ∧
      (∀ r : Reg, st1.data.regs.get r = (cr1.get r).eval) ∧
      st1.data.dmem = st0.data.dmem := by
  have hM0 : (⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩ : P384SymState).Matches
      (Eq st0.data.dmem) st0 := by
    refine ⟨hPc, p384RegsAgree_ofRegFile _ _, trivial, trivial, trivial, trivial, trivial,
      trivial, ?_⟩
    simp [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep', Std.ExtHashMap.emp_sep]
  obtain ⟨st1, hSt, hM1⟩ := p384SymTrace_sound tr hChk hM0 hRun
  have hMem : st1.data.dmem = st0.data.dmem := by
    have hSep := hM1.2.2.2.2.2.2.2.2
    simp [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep',
      Std.ExtHashMap.emp_sep] at hSep
    exact hSep.symm
  exact ⟨st1, hSt, hM1.1, fun r => (hM1.2.1 r).1, hMem⟩

/-- Execute a statically checked straight-line trace with arbitrary `P384Mem` and `frame`. -/
theorem p384Trace_mem {tr : List (BitVec 32 × Nat × Operation)} {st0 : MachineState 32}
    {cs0 cs1 : P384SymState} {frame : Mem 32 → Prop}
    (hChk : p384CheckTrace tr) (hM0 : cs0.Matches frame st0)
    (hRun : p384SymTrace tr cs0 = some cs1) :
    ∃ st1, P384SafeSteps tr.length st0 st1 ∧ cs1.Matches frame st1 :=
  p384SymTrace_sound tr hChk hM0 hRun

/-- Direct 2-step `AUIPC ra, hi; JALR ra, ra, lo` call transfer: sets `ra = pc + 8`, jumps to
`target`, preserves ALL other registers and `dmem`! -/
theorem p384Step_call_at {st0 : MachineState 32} (pc target : BitVec 32) (hi lo : Int64)
    (hPc : st0.pc = p384Pc64 pc)
    (hChk : p384CheckTrace [(pc, 4, .AUIPC .ra (.int64 hi)),
      (pc + 4#32, 4, .JALR .ra .ra (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc + (hi.toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32) &&& ~~~1#32 = target
      := by decide)
    (hTgtAl : target.toNat % 2 = 0 := by decide) :
    ∃ st1, P384SafeSteps 2 st0 st1 ∧
      st1.pc = p384Pc64 target ∧
      st1.data.regs.get .ra = pc + 8#32 ∧
      (∀ r : Reg, r ≠ .ra → st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem = st0.data.dmem := by
  let cr0 := CryptoRegsV2.ofRegFile st0.data.regs
  let cr1 := cr0.set .ra (.val (pc + (hi.toBitVec.setWidth 32 <<< 12)))
  let cr2 := cr1.set .ra (.val (pc + 8#32))
  have hRun : p384SymTrace [(pc, 4, .AUIPC .ra (.int64 hi)),
      (pc + 4#32, 4, .JALR .ra .ra (.int64 lo))] ⟨pc, cr0, P384Mem.empty⟩ =
      some ⟨target, cr2, P384Mem.empty⟩ := by
    have h8 : pc + 4#32 + 4#32 = pc + 8#32 := by rw [BitVec.add_assoc]; rfl
    dsimp only [p384SymTrace, p384SymOp, p384SymAlu, cr0, cr1, cr2]
    simp only [beq_self_eq_true, ↓reduceIte, CryptoRegsV2.get_set, ne_eq, reduceCtorEq,
      not_false_eq_true, and_self, RVal.eval, hTgt, hTgtAl, h8]
  obtain ⟨st1, hSt, hPc1, hRegs1, hMem1⟩ := p384Trace_pure hChk hPc hRun
  refine ⟨st1, hSt, hPc1, ?_, ?_, hMem1⟩
  · simpa [cr2, CryptoRegsV2.get_set, RVal.eval] using hRegs1 .ra
  · intro r hr
    have h := hRegs1 r
    rw [show (cr2.get r) = cr0.get r by
      simp [cr2, cr1, CryptoRegsV2.get_set, Ne.symm hr]] at h
    simpa [cr0, p384Get_ofRegFile, RVal.eval] using h

/-- Direct 2-step `AUIPC t1, hi; JALR x0, t1, lo` tail-call transfer: jumps to `target`,
preserves `ra`, all `a*` args, all callee-saved regs, and `dmem`! -/
theorem p384Step_tailcall_at {st0 : MachineState 32} (pc target : BitVec 32) (hi lo : Int64)
    (hPc : st0.pc = p384Pc64 pc)
    (hChk : p384CheckTrace [(pc, 4, .AUIPC .t1 (.int64 hi)),
      (pc + 4#32, 4, .JALR .x0 .t1 (.int64 lo))] := by decide +kernel)
    (hTgt : ((pc + (hi.toBitVec.setWidth 32 <<< 12)) + lo.toBitVec.setWidth 32) &&& ~~~1#32 = target
      := by decide)
    (hTgtAl : target.toNat % 2 = 0 := by decide) :
    ∃ st1, P384SafeSteps 2 st0 st1 ∧
      st1.pc = p384Pc64 target ∧
      (∀ r : Reg, r ≠ .t1 → st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem = st0.data.dmem := by
  let cr0 := CryptoRegsV2.ofRegFile st0.data.regs
  let cr1 := cr0.set .t1 (.val (pc + (hi.toBitVec.setWidth 32 <<< 12)))
  let cr2 := cr1.set .x0 (.val (pc + 8#32))
  have hRun : p384SymTrace [(pc, 4, .AUIPC .t1 (.int64 hi)),
      (pc + 4#32, 4, .JALR .x0 .t1 (.int64 lo))] ⟨pc, cr0, P384Mem.empty⟩ =
      some ⟨target, cr2, P384Mem.empty⟩ := by
    have h8 : pc + 4#32 + 4#32 = pc + 8#32 := by rw [BitVec.add_assoc]; rfl
    dsimp only [p384SymTrace, p384SymOp, p384SymAlu, cr0, cr1, cr2]
    simp only [beq_self_eq_true, ↓reduceIte, CryptoRegsV2.get_set, ne_eq, reduceCtorEq,
      not_false_eq_true, and_self, RVal.eval, hTgt, hTgtAl, h8]
  obtain ⟨st1, hSt, hPc1, hRegs1, hMem1⟩ := p384Trace_pure hChk hPc hRun
  refine ⟨st1, hSt, hPc1, ?_, hMem1⟩
  intro r hr
  by_cases hx0 : r = .x0
  · subst hx0; rw [RegFile.get_x0, RegFile.get_x0]
  · have h := hRegs1 r
    rw [show cr2.get r = cr0.get r by
      simp [cr2, cr1, CryptoRegsV2.get_set, Ne.symm hr, Ne.symm hx0]] at h
    simpa [cr0, p384Get_ofRegFile, RVal.eval] using h

/-- Direct 1-step `JAL x0, imm` unconditional jump: preserves ALL registers and `dmem`! -/
theorem p384Step_j_at {st0 : MachineState 32} (pc target : BitVec 32) (sz : Nat) (imm : Int64)
    (hPc : st0.pc = p384Pc64 pc)
    (hChk : p384CheckTrace [(pc, sz, .JAL .x0 (.int64 imm))] := by decide +kernel)
    (hTgt : pc + imm.toBitVec.setWidth 32 = target := by decide)
    (hTgtAl : target.toNat % 2 = 0 := by decide)
    (hLo : 0 ≤ (pc.toNat : Int) + imm.toInt := by decide)
    (hHi : (pc.toNat : Int) + imm.toInt < 2 ^ 32 := by decide) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧
      st1.pc = p384Pc64 target ∧
      st1.data.regs = st0.data.regs ∧
      st1.data.dmem = st0.data.dmem := by
  let cr0 := CryptoRegsV2.ofRegFile st0.data.regs
  let cr1 := cr0.set .x0 (.val (pc + BitVec.ofNat 32 sz))
  have hRun : p384SymTrace [(pc, sz, .JAL .x0 (.int64 imm))] ⟨pc, cr0, P384Mem.empty⟩ =
      some ⟨target, cr1, P384Mem.empty⟩ := by
    dsimp only [p384SymTrace, p384SymOp, p384SymAlu, cr0, cr1]
    simp only [beq_self_eq_true, ↓reduceIte, hTgt, hTgtAl, hLo, hHi, decide_true, Bool.and_self]
  obtain ⟨st1, hSt, hPc1, hRegs1, hMem1⟩ := p384Trace_pure hChk hPc hRun
  refine ⟨st1, hSt, hPc1, ?_, hMem1⟩
  apply RegFile.ext
  intro r
  by_cases hx0 : r = .x0
  · subst hx0; rw [RegFile.get_x0, RegFile.get_x0]
  · have h := hRegs1 r
    simp [cr1, cr0, CryptoRegsV2.get_set, Ne.symm hx0, p384Get_ofRegFile, RVal.eval] at h
    exact h

/-- Derive `P384AbiPreserved` from a register agreement predicate when all callee-saved registers
satisfy `rf1.get r = rf0.get r`. -/
theorem p384AbiPreserved_of_ne_t1 {rf0 rf1 : RegFile 32}
    (h : ∀ r : Reg, r ≠ .t1 → rf1.get r = rf0.get r) :
    P384AbiPreserved rf0 rf1 :=
  fun r hr => h r (fun he => by subst he; cases hr)

theorem p384AbiPreserved_of_ne_ra {rf0 rf1 : RegFile 32}
    (h : ∀ r : Reg, r ≠ .ra → rf1.get r = rf0.get r) :
    P384AbiPreserved rf0 rf1 :=
  fun r hr => h r (fun he => by subst he; cases hr)

/-! ## 5. O(1) Checkpoint Combinators & Callee-Saved Record Projection -/

/-- Exact 15-register RV32I callee-saved snapshot (`sp`, `gp`, `tp`, `s0`–`s11`). -/
structure P384Callee where
  sp : BitVec 32
  gp : BitVec 32
  tp : BitVec 32
  s0 : BitVec 32
  s1 : BitVec 32
  s2 : BitVec 32
  s3 : BitVec 32
  s4 : BitVec 32
  s5 : BitVec 32
  s6 : BitVec 32
  s7 : BitVec 32
  s8 : BitVec 32
  s9 : BitVec 32
  s10 : BitVec 32
  s11 : BitVec 32

def p384CalleeOfRf (rf : RegFile 32) : P384Callee :=
  ⟨rf.get .sp, rf.get .gp, rf.get .tp,
   rf.get .s0, rf.get .s1, rf.get .s2, rf.get .s3, rf.get .s4, rf.get .s5,
   rf.get .s6, rf.get .s7, rf.get .s8, rf.get .s9, rf.get .s10, rf.get .s11⟩

def p384CalleeOfSym (cr : CryptoRegsV2) : P384Callee :=
  ⟨(cr.get .sp).eval, (cr.get .gp).eval, (cr.get .tp).eval,
   (cr.get .s0).eval, (cr.get .s1).eval, (cr.get .s2).eval, (cr.get .s3).eval,
   (cr.get .s4).eval, (cr.get .s5).eval, (cr.get .s6).eval, (cr.get .s7).eval,
   (cr.get .s8).eval, (cr.get .s9).eval, (cr.get .s10).eval, (cr.get .s11).eval⟩

theorem p384CalleeOfRf_eq_of_agree {m : P384Mem} {cr : CryptoRegsV2} {rf : RegFile 32}
    (hA : p384RegsAgree m cr rf) :
    p384CalleeOfRf rf = p384CalleeOfSym cr := by
  unfold p384CalleeOfRf p384CalleeOfSym
  rw [(hA .sp).1, (hA .gp).1, (hA .tp).1,
      (hA .s0).1, (hA .s1).1, (hA .s2).1, (hA .s3).1, (hA .s4).1, (hA .s5).1,
      (hA .s6).1, (hA .s7).1, (hA .s8).1, (hA .s9).1, (hA .s10).1, (hA .s11).1]

theorem p384CalleeOfRf_eq_of_abi {rf0 rf1 : RegFile 32} (h : P384AbiPreserved rf0 rf1) :
    p384CalleeOfRf rf1 = p384CalleeOfRf rf0 := by
  unfold p384CalleeOfRf
  rw [h .sp rfl, h .gp rfl, h .tp rfl,
      h .s0 rfl, h .s1 rfl, h .s2 rfl, h .s3 rfl, h .s4 rfl, h .s5 rfl,
      h .s6 rfl, h .s7 rfl, h .s8 rfl, h .s9 rfl, h .s10 rfl, h .s11 rfl]

theorem p384AbiPreserved_of_calleeEq {rf0 rf1 : RegFile 32}
    (h : p384CalleeOfRf rf1 = p384CalleeOfRf rf0) :
    P384AbiPreserved rf0 rf1 := by
  intro r hr
  cases r with
  | x2 => exact congrArg P384Callee.sp h
  | x3 => exact congrArg P384Callee.gp h
  | x4 => exact congrArg P384Callee.tp h
  | x8 => exact congrArg P384Callee.s0 h
  | x9 => exact congrArg P384Callee.s1 h
  | x18 => exact congrArg P384Callee.s2 h
  | x19 => exact congrArg P384Callee.s3 h
  | x20 => exact congrArg P384Callee.s4 h
  | x21 => exact congrArg P384Callee.s5 h
  | x22 => exact congrArg P384Callee.s6 h
  | x23 => exact congrArg P384Callee.s7 h
  | x24 => exact congrArg P384Callee.s8 h
  | x25 => exact congrArg P384Callee.s9 h
  | x26 => exact congrArg P384Callee.s10 h
  | x27 => exact congrArg P384Callee.s11 h
  | _ => cases hr

/-- O(1) checkpoint trace runner: evaluates `p384SymTrace tr cs0` ONCE via `.map proj = some out`
so `cs1` becomes an opaque FVar and `isDefEq` never re-unfolds the trace! -/
theorem p384Trace_checkpoint {α : Type} {tr : List (BitVec 32 × Nat × Operation)}
    {st0 : MachineState 32} {cs0 : P384SymState} {frame : Mem 32 → Prop}
    (hChk : p384CheckTrace tr) (hM0 : cs0.Matches frame st0)
    (proj : P384SymState → α) (out : α)
    (hRun : (p384SymTrace tr cs0).map proj = some out) :
    ∃ (cs1 : P384SymState) (st1 : MachineState 32),
      P384SafeSteps tr.length st0 st1 ∧ cs1.Matches frame st1 ∧ proj cs1 = out := by
  cases hT : p384SymTrace tr cs0 with
  | none => rw [hT] at hRun; cases hRun
  | some cs1 =>
    rw [hT] at hRun
    injection hRun with hEq
    obtain ⟨st1, hSt, hM1⟩ := p384SymTrace_sound tr hChk hM0 hT
    exact ⟨cs1, st1, hSt, hM1, hEq⟩

/-- Pure (memory-free) O(1) checkpoint trace runner preserving `dmem` identically! -/
theorem p384Trace_pure_checkpoint {α : Type} {tr : List (BitVec 32 × Nat × Operation)}
    {st0 : MachineState 32} {pc0 pc1 : BitVec 32}
    (hChk : p384CheckTrace tr) (hPc : st0.pc = p384Pc64 pc0)
    (proj : CryptoRegsV2 → α) (out : α)
    (hRun : (p384SymTrace tr ⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩).map
      (fun cs => (cs.mem, cs.pc, proj cs.regs)) = some (P384Mem.empty, pc1, out)) :
    ∃ (regs1 : CryptoRegsV2) (st1 : MachineState 32),
      P384SafeSteps tr.length st0 st1 ∧
      st1.pc = p384Pc64 pc1 ∧
      (∀ r : Reg, st1.data.regs.get r = (regs1.get r).eval) ∧
      proj regs1 = out ∧
      st1.data.dmem = st0.data.dmem := by
  have hM0 : (⟨pc0, CryptoRegsV2.ofRegFile st0.data.regs, P384Mem.empty⟩ : P384SymState).Matches
      (Eq st0.data.dmem) st0 := by
    refine ⟨hPc, p384RegsAgree_ofRegFile _ _, trivial, trivial, trivial, trivial, trivial,
      trivial, ?_⟩
    simp [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep', Std.ExtHashMap.emp_sep]
  obtain ⟨⟨pc1', regs1, mem1⟩, st1, hSt, ⟨hPc1, hRegs1, hMem1⟩, hEq⟩ :=
    p384Trace_checkpoint hChk hM0 (fun cs => (cs.mem, cs.pc, proj cs.regs))
      (P384Mem.empty, pc1, out) hRun
  have hMEq : mem1 = P384Mem.empty := congrArg Prod.fst hEq
  have hPcEq : pc1' = pc1 := congrArg (fun x => x.2.1) hEq
  have hOutEq : proj regs1 = out := congrArg (fun x => x.2.2) hEq
  subst hMEq; subst hPcEq
  have hDmem : st1.data.dmem = st0.data.dmem := by
    have hSep := hMem1.2.2.2.2.2.2
    simp [P384Mem.asSep, P384Mem.roSep, P384Mem.empty, empty_asSep',
      Std.ExtHashMap.emp_sep] at hSep
    exact hSep.symm
  exact ⟨regs1, st1, hSt, hPc1, fun r => (hRegs1 r).1, hOutEq, hDmem⟩

/-- Helper extracting a word region's `words` function from `P384Region`. -/
def p384RegionWords (fallback : Nat → BitVec 32) : P384Region → (Nat → BitVec 32)
  | .word _ _ ws => ws
  | _ => fallback

/-- Helper extracting `r0` word array after a checkpoint when `r0` is a `.word` region. -/
theorem p384Mem1_word_unmatch {m : P384Mem} {base : BitVec 32} {n : Nat}
    {ws0 : Nat → BitVec 32} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : m.Matches frame dmem)
    (hEq : m = { P384Mem.empty with r0 := .word base n (p384RegionWords ws0 m.r0) }) :
    dmem =⋆ (P384Region.word base n (p384RegionWords ws0 m.r0)).asSep ⋆ frame := by
  rw [hEq] at hM
  exact p384Mem1_unmatch hM

/-- Helper extracting `(r0, r1)` word arrays after a checkpoint. -/
theorem p384Mem2_word_unmatch {m : P384Mem} {b0 b1 : BitVec 32} {n0 n1 : Nat}
    {w0 w1 : Nat → BitVec 32} {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : m.Matches frame dmem)
    (hEq : m = { P384Mem.empty with
      r0 := .word b0 n0 (p384RegionWords w0 m.r0),
      r1 := .word b1 n1 (p384RegionWords w1 m.r1) }) :
    dmem =⋆ (P384Region.word b0 n0 (p384RegionWords w0 m.r0)).asSep ⋆
      ((P384Region.word b1 n1 (p384RegionWords w1 m.r1)).asSep ⋆ frame) := by
  rw [hEq] at hM
  exact p384Mem2_unmatch hM

/-- O(1) 1-word-region checkpoint trace runner (for prologues, epilogues, & stack-frame blocks). -/
theorem p384Trace_mem1_checkpoint {α : Type} {tr : List (BitVec 32 × Nat × Operation)}
    {st0 : MachineState 32} {pc0 pc1 base : BitVec 32} {nWords : Nat}
    {cr0 : CryptoRegsV2} {ws0 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hChk : p384CheckTrace tr)
    (hM0 : (⟨pc0, cr0, { P384Mem.empty with r0 := .word base nWords ws0 }⟩ : P384SymState).Matches
      frame st0)
    (proj : CryptoRegsV2 → (Nat → BitVec 32) → α) (out : α)
    (hRun : (p384SymTrace tr ⟨pc0, cr0, { P384Mem.empty with r0 := .word base nWords ws0 }⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, ⟨.word b nw w, r1, r2, r3, r4, r5, hro⟩⟩ =>
          some (pc, b, nw, r1, r2, r3, r4, r5, hro, proj regs w)
        | _ => none) =
      some (some (pc1, base, nWords, .empty, .empty, .empty, .empty, .empty, false, out))) :
    ∃ (regs1 : CryptoRegsV2) (w1 : Nat → BitVec 32) (st1 : MachineState 32),
      P384SafeSteps tr.length st0 st1 ∧
      st1.pc = p384Pc64 pc1 ∧
      p384RegsAgree { P384Mem.empty with r0 := .word base nWords w1 } regs1 st1.data.regs ∧
      (st1.data.dmem =⋆ (P384Region.word base nWords w1).asSep ⋆ frame) ∧
      proj regs1 w1 = out := by
  obtain ⟨⟨pc', regs1, ⟨r0, r1, r2, r3, r4, r5, hro⟩⟩, st1, hSt, ⟨hPc1, hAg1, hMem1⟩, hOut⟩ :=
    p384Trace_checkpoint hChk hM0
      (fun cs => match cs with
        | ⟨pc, regs, ⟨.word b nw w, r1, r2, r3, r4, r5, hro⟩⟩ =>
          some (pc, b, nw, r1, r2, r3, r4, r5, hro, proj regs w)
        | _ => none)
      (some (pc1, base, nWords, .empty, .empty, .empty, .empty, .empty, false, out)) hRun
  cases r0 with
  | empty | byte _ _ _ => cases hOut
  | word b1 nw1 w1 =>
    injection hOut with hTup
    have hPcE : pc' = pc1 := congrArg Prod.fst hTup
    have hBE : b1 = base := congrArg (fun x => x.2.1) hTup
    have hNE : nw1 = nWords := congrArg (fun x => x.2.2.1) hTup
    have hR1 : r1 = .empty := congrArg (fun x => x.2.2.2.1) hTup
    have hR2 : r2 = .empty := congrArg (fun x => x.2.2.2.2.1) hTup
    have hR3 : r3 = .empty := congrArg (fun x => x.2.2.2.2.2.1) hTup
    have hR4 : r4 = .empty := congrArg (fun x => x.2.2.2.2.2.2.1) hTup
    have hR5 : r5 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.1) hTup
    have hRo : hro = false := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hTup
    have hPr : proj regs1 w1 = out := congrArg (fun x => x.2.2.2.2.2.2.2.2.2) hTup
    subst hPcE; subst hBE; subst hNE; subst hR1
    subst hR2; subst hR3; subst hR4; subst hR5; subst hRo
    exact ⟨regs1, w1, st1, hSt, hPc1, hAg1, p384Mem1_unmatch hMem1, hPr⟩

/-- O(1) 2-word-region checkpoint trace runner. -/
theorem p384Trace_mem2_checkpoint {α : Type} {tr : List (BitVec 32 × Nat × Operation)}
    {st0 : MachineState 32} {pc0 pc1 b0 b1 : BitVec 32} {n0 n1 : Nat}
    {cr0 : CryptoRegsV2} {w0 w1 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hChk : p384CheckTrace tr)
    (hM0 : (⟨pc0, cr0, { P384Mem.empty with r0 := .word b0 n0 w0, r1 := .word b1 n1 w1 }⟩ :
      P384SymState).Matches frame st0)
    (proj : CryptoRegsV2 → (Nat → BitVec 32) → (Nat → BitVec 32) → α) (out : α)
    (hRun : (p384SymTrace tr ⟨pc0, cr0,
        { P384Mem.empty with r0 := .word b0 n0 w0, r1 := .word b1 n1 w1 }⟩).map
      (fun cs => match cs with
        | ⟨pc, regs, ⟨.word x0 m0 f0, .word x1 m1 f1, r2, r3, r4, r5, hro⟩⟩ =>
          some (pc, x0, m0, x1, m1, r2, r3, r4, r5, hro, proj regs f0 f1)
        | _ => none) =
      some (some (pc1, b0, n0, b1, n1, .empty, .empty, .empty, .empty, false, out))) :
    ∃ (regs1 : CryptoRegsV2) (f0 f1 : Nat → BitVec 32) (st1 : MachineState 32),
      P384SafeSteps tr.length st0 st1 ∧
      st1.pc = p384Pc64 pc1 ∧
      p384RegsAgree { P384Mem.empty with r0 := .word b0 n0 f0, r1 := .word b1 n1 f1 }
        regs1 st1.data.regs ∧
      (st1.data.dmem =⋆ (P384Region.word b0 n0 f0).asSep ⋆
        ((P384Region.word b1 n1 f1).asSep ⋆ frame)) ∧
      proj regs1 f0 f1 = out := by
  obtain ⟨⟨pc', regs1, ⟨r0, r1, r2, r3, r4, r5, hro⟩⟩, st1, hSt, ⟨hPc1, hAg1, hMem1⟩, hOut⟩ :=
    p384Trace_checkpoint hChk hM0
      (fun cs => match cs with
        | ⟨pc, regs, ⟨.word x0 m0 f0, .word x1 m1 f1, r2, r3, r4, r5, hro⟩⟩ =>
          some (pc, x0, m0, x1, m1, r2, r3, r4, r5, hro, proj regs f0 f1)
        | _ => none)
      (some (pc1, b0, n0, b1, n1, .empty, .empty, .empty, .empty, false, out)) hRun
  cases r0 with
  | empty | byte _ _ _ => cases hOut
  | word x0 m0 f0 =>
    cases r1 with
    | empty | byte _ _ _ => cases hOut
    | word x1 m1 f1 =>
      injection hOut with hTup
      have hPcE : pc' = pc1 := congrArg Prod.fst hTup
      have hX0 : x0 = b0 := congrArg (fun x => x.2.1) hTup
      have hM0E : m0 = n0 := congrArg (fun x => x.2.2.1) hTup
      have hX1 : x1 = b1 := congrArg (fun x => x.2.2.2.1) hTup
      have hM1E : m1 = n1 := congrArg (fun x => x.2.2.2.2.1) hTup
      have hR2 : r2 = .empty := congrArg (fun x => x.2.2.2.2.2.1) hTup
      have hR3 : r3 = .empty := congrArg (fun x => x.2.2.2.2.2.2.1) hTup
      have hR4 : r4 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.1) hTup
      have hR5 : r5 = .empty := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hTup
      have hRo : hro = false := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hTup
      have hPr : proj regs1 f0 f1 = out := congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hTup
      subst hPcE; subst hX0; subst hM0E; subst hX1; subst hM1E
      subst hR2; subst hR3; subst hR4; subst hR5; subst hRo
      exact ⟨regs1, f0, f1, st1, hSt, hPc1, hAg1, p384Mem2_unmatch hMem1, hPr⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
