/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23BcRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23CurveShared
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 Signed 2×4 Comb & `sl_xyzz_madd` (`Ecdsa4Bio.Core23Comb`)

Verifies the shared 4-core signed 2×4 comb scalar multiplication pipeline for **BOTH Core 2
(`bits 128..191`, private `x18`) and Core 3 (`bits 192..255`, private `x19`)**:
1. `comb4cExtract_io` (`0x0790` on C2, `0x07d8` on C3): 17-insn constant-time 4-tooth signed
   digit extractor (`idx ∈ [0, 7]`, `negMask ∈ {0, 0xffffffff}`).
2. `comb4cMaddStep_io` (`0x07bc` on C2, `0x0804` on C3): table lookup + `lut8_cneg` + 17-op
   straight-line `sl_xyzz_madd` linked directly to `P256CurveMath.xyzzMaddMont`.
3. `comb4cRun_io` (`COMB_RUN_4C`, `0x08b6..0x091c` on C2, `0x0990..0x09f6` on C3): Step-0
   `bc_mmadd` + 7-iteration `bc_dbl` + 2× `comb4c_madd_step` → Montgomery XYZZ `Q_cid`.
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

private theorem pcAt_eq_cb {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

theorem sharedCurveImg_subimage_text {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) :
    SubImageAt (c23TextBytes cid) sharedCurveImg 0#32 0x0518#32 := by
  have hslice : ((c23TextWords cid).drop 326).take 51 = sharedCurveWords := by
    rcases hcid with rfl | rfl <;> decide +kernel
  have hfit : 4 * (c23TextWords cid).length < 2 ^ 32 := by
    rw [c23TextWords_length]; rcases hcid with rfl | rfl <;> decide
  have hlen : 326 + sharedCurveWords.length ≤ (c23TextWords cid).length := by
    rw [c23TextWords_length, sharedCurveWords_length]
    rcases hcid with rfl | rfl <;> decide
  exact subImageAt_of_wordSlice (w0 := 326) hfit hlen
    (by rw [sharedCurveWords_length]; exact hslice)

/-! ## 1. 8-Entry Affine Comb Tables (`tbl_lo` @ `0x0ab0`, `tbl_hi` @ `0x0cb0`) -/

/-- Exact 8-entry affine comb table (16 words = 64 B per entry = 512 B total). -/
noncomputable def CombTableAt (addr : BitVec 32) (tbl : Fin 8 →
  List (BitVec 32) × List (BitVec 32)) :
    Mem 32 → Prop :=
  (List.finRange 8).foldr
    (fun i acc =>
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val)) (tbl i).1 ⋆
      WordsAt (addr + BitVec.ofNat 32 (64 * i.val) + 32#32) (tbl i).2 ⋆ acc)
    Std.ExtHashMap.emp

private theorem combTable_extract (addr : BitVec 32)
    (tbl : Fin 8 → List (BitVec 32) × List (BitVec 32)) (i : Fin 8) :
    ∃ Q, CombTableAt addr tbl =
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

/-- Extract entry `i : Fin 8` from a 128-word `.rodata` comb table slice of `c23ImemWords cid`. -/
noncomputable def c23CombEntry (cid : CoreId) (tblWordOff : Nat) (i : Fin 8) :
    List (BitVec 32) × List (BitVec 32) :=
  (((c23ImemWords cid).drop (tblWordOff + 16 * i.val)).take 8,
   ((c23ImemWords cid).drop (tblWordOff + 16 * i.val + 8)).take 8)

noncomputable def c23TblLo (cid : CoreId) : Fin 8 → List (BitVec 32) × List (BitVec 32) :=
  c23CombEntry cid 684

noncomputable def c23TblHi (cid : CoreId) : Fin 8 → List (BitVec 32) × List (BitVec 32) :=
  c23CombEntry cid 812

theorem c23CombEntry_len (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (off : Nat) (hoff : off = 684 ∨ off = 812) (i : Fin 8) :
    (c23CombEntry cid off i).1.length = 8 ∧ (c23CombEntry cid off i).2.length = 8 := by
  have hL : (c23ImemWords cid).length = 940 := by
    rw [c23ImemWords_length]; rcases hcid with rfl | rfl <;> decide
  have hi := i.isLt
  rcases hcid with rfl | rfl <;> rcases hoff with rfl | rfl <;>
    (simp only [c23CombEntry, List.length_take, List.length_drop, hL]; omega)

private theorem c23Tbl_y_lt_c2_lo : ∀ j : Fin 8, evalWords32 (c23CombEntry 2 684 j).2 < p256 := by
  decide +kernel
private theorem c23Tbl_y_lt_c2_hi : ∀ j : Fin 8, evalWords32 (c23CombEntry 2 812 j).2 < p256 := by
  decide +kernel
private theorem c23Tbl_y_lt_c3_lo : ∀ j : Fin 8, evalWords32 (c23CombEntry 3 684 j).2 < p256 := by
  decide +kernel
private theorem c23Tbl_y_lt_c3_hi : ∀ j : Fin 8, evalWords32 (c23CombEntry 3 812 j).2 < p256 := by
  decide +kernel

theorem c23Tbl_y_lt_p256 (cid : CoreId) (hcid : cid = 2 ∨ cid = 3)
    (off : Nat) (hoff : off = 684 ∨ off = 812) (i : Fin 8) :
    evalWords32 (c23CombEntry cid off i).2 < p256 := by
  rcases hcid with rfl | rfl <;> rcases hoff with rfl | rfl
  · exact c23Tbl_y_lt_c2_lo i
  · exact c23Tbl_y_lt_c2_hi i
  · exact c23Tbl_y_lt_c3_lo i
  · exact c23Tbl_y_lt_c3_hi i

/-! ## 2. `comb4c_extract` (`0x0790` on C2, `0x07d8` on C3) -/

noncomputable def combBase (cid : CoreId) : Nat := if cid = 2 then 968 else 1004
noncomputable def combRunBase (cid : CoreId) : Nat := if cid = 2 then 1115 else 1224

/-- Pure 4-tooth signed comb digit extractor matching `comb4c_extract`. -/
noncomputable def comb4cExtract (w0 w1 : BitVec 32) (j : BitVec 32) : Nat × BitVec 32 :=
  let s0 := w0 >>> (j.toNat % 32)
  let b0 := s0 &&& 1#32
  let b1 := ((s0 >>> 16) &&& 1#32) <<< 1
  let s1 := w1 >>> (j.toNat % 32)
  let b2 := (s1 &&& 1#32) <<< 2
  let raw := (b0 ||| b1) ||| b2
  let mask := ((s1 >>> 16) &&& 1#32) + (-1 : Int64).toBitVec.setWidth 32
  let idx := (raw ^^^ mask) &&& 7#32
  (idx.toNat, mask)

theorem comb4cExtract_idx_lt (w0 w1 j : BitVec 32) : (comb4cExtract w0 w1 j).1 < 8 := by
  dsimp only [comb4cExtract]
  have h : (((((w0 >>> (j.toNat % 32) &&& 1#32) ||| ((w0 >>>
    (j.toNat % 32) >>> 16 &&& 1#32) <<< 1)) |||
      ((w1 >>> (j.toNat % 32) &&& 1#32) <<< 2)) ^^^
      ((w1 >>> (j.toNat % 32) >>> 16 &&& 1#32) +
        (-1 : Int64).toBitVec.setWidth 32)) &&& 7#32).toNat < 8 := by
    rw [BitVec.toNat_and]
    have h7 : (7#32 : BitVec 32).toNat = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  exact h

noncomputable def combExtractBody : List (Nat × Instr) :=
  [ (4, ⟨.SRL .a3 .a0 .a2⟩), (4, ⟨.SRLI .a4 .a3 16⟩)
  , (2, ⟨.ANDI .a3 .a3 (.int64 1)⟩), (2, ⟨.ANDI .a4 .a4 (.int64 1)⟩)
  , (2, ⟨.SLLI .a4 .a4 1⟩), (2, ⟨.OR .a3 .a3 .a4⟩)
  , (4, ⟨.SRL .a4 .a1 .a2⟩), (4, ⟨.SRLI .a5 .a4 16⟩)
  , (2, ⟨.ANDI .a4 .a4 (.int64 1)⟩), (2, ⟨.SLLI .a4 .a4 2⟩)
  , (4, ⟨.OR .a2 .a3 .a4⟩), (2, ⟨.ANDI .a5 .a5 (.int64 1)⟩)
  , (2, ⟨.ADDI .a5 .a5 (.int64 (-1))⟩), (2, ⟨.XOR .a2 .a2 .a5⟩)
  , (2, ⟨.ANDI .a2 .a2 (.int64 7)⟩), (2, ⟨.ADD .t2 .x0 .a5⟩) ]

noncomputable def combExtractPcs (cid : CoreId) : List (BitVec 32) :=
  blockPcs 0#32 (2 * combBase cid) combExtractBody ++
  [BitVec.ofNat 32 (2 * (combBase cid + 21))]

private theorem c23_combExtract_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (combBase cid))
      combExtractBody = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (combBase cid + 21))
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by
  rcases hcid with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel⟩

theorem comb4cExtract_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {w0 w1 j ra : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * combBase cid))
    (hraEven : ra.getLsbD 0 = false)
    (ha0 : ks₀.data.regs.get .a0 = w0) (ha1 : ks₀.data.regs.get .a1 = w1)
    (ha2 : ks₀.data.regs.get .a2 = j) (hra : ks₀.data.regs.get .ra = ra) :
    let (idx, mask) := comb4cExtract w0 w1 j
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (combExtractPcs cid).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (combExtractPcs cid)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a2 = BitVec.ofNat 32 idx ∧
      ks'.data.regs.get .t2 = mask ∧
      ks'.data.regs.get .sp = ks₀.data.regs.get .sp ∧
      ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cBody, cRet⟩ := c23_combExtract_chks cid hcid
  let s0 := w0 >>> (j.toNat % 32)
  let a4_1 := s0 >>> 16
  let b0 := s0 &&& 1#32
  let a4_2 := a4_1 &&& 1#32
  let b1 := a4_2 <<< 1
  let a3_2 := b0 ||| b1
  let s1 := w1 >>> (j.toNat % 32)
  let a5_1 := s1 >>> 16
  let a4_4 := s1 &&& 1#32
  let b2 := a4_4 <<< 2
  let raw := a3_2 ||| b2
  let a5_2 := a5_1 &&& 1#32
  let mask := a5_2 + (-1 : Int64).toBitVec.setWidth 32
  let a2_2 := raw ^^^ mask
  let idxBv := a2_2 &&& 7#32
  have hIdxEq : BitVec.ofNat 32 idxBv.toNat = idxBv := by simp [BitVec.ofNat_toNat]
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha2_1, ht2_1, hsp1, hra1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cBody (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (combBase cid + 21)) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a2 = idxBv ∧ ms.data.regs.get .t2 = mask ∧
      ms.data.regs.get .sp = ks₀.data.regs.get .sp ∧ ms.data.regs.get .ra = ra) (by
      unfold combExtractBody
      refine sl_srl (v := s0) (by rw [ha0, ha2]; rfl) fun r1 hr1' => ?_
      refine sl_srli (v := a4_1) (by decide) (by rw [hr1']; rget_simp; rfl) fun r2 hr2' => ?_
      refine sl_andi (v := b0) (by rw [hr2', hr1']; rget_simp; rfl) fun r3 hr3' => ?_
      refine sl_andi (v := a4_2) (by rw [hr3', hr2']; rget_simp; rfl) fun r4 hr4' => ?_
      refine sl_slli (v := b1) (by decide) (by rw [hr4']; rget_simp; rfl) fun r5 hr5' => ?_
      refine sl_or (v := a3_2) (by rw [hr5', hr4', hr3']; rget_simp; rfl) fun r6 hr6' => ?_
      refine sl_srl (v := s1)
        (by rw [hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [ha1, ha2]; rfl)
        fun r7 hr7' => ?_
      refine sl_srli (v := a5_1) (by decide) (by rw [hr7']; rget_simp; rfl) fun r8 hr8' => ?_
      refine sl_andi (v := a4_4) (by rw [hr8', hr7']; rget_simp; rfl) fun r9 hr9' => ?_
      refine sl_slli (v := b2) (by decide) (by rw [hr9']; rget_simp; rfl) fun r10 hr10' => ?_
      refine sl_or (v := raw)
        (by rw [hr10', hr9', hr8', hr7', hr6']; rget_simp; rfl) fun r11 hr11' => ?_
      refine sl_andi (v := a5_2)
        (by rw [hr11', hr10', hr9', hr8']; rget_simp; rfl) fun r12 hr12' => ?_
      refine sl_addi (v := mask) (by rw [hr12']; rget_simp; rfl) fun r13 hr13' => ?_
      refine sl_xor (v := a2_2) (by rw [hr13', hr12', hr11']; rget_simp; rfl) fun r14 hr14' => ?_
      refine sl_andi (v := idxBv) (by rw [hr14']; rget_simp; rfl) fun r15 hr15' => ?_
      refine sl_add (v := mask) (by rw [hr15', hr14', hr13']; rget_simp) fun r16 hr16' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
        by rw [hr16', hr15']; rget_simp,
        by rw [hr16']; rget_simp,
        by rw [hr16', hr15', hr14', hr13', hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5',
            hr4', hr3', hr2', hr1']; rget_simp,
        by rw [hr16', hr15', hr14', hr13', hr12', hr11', hr10', hr9', hr8', hr7', hr6', hr5',
            hr4', hr3', hr2', hr1']; rget_simp; exact hra⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
    step_pureJr hR1 hloc1 hpc1 cRet hra1 hraEven
  exact ⟨c2, sh2, ks2, coreIoExec_chain_nilR hE1 hE2, hR2, hpc2, by rw [hd2, hdm1],
    by rw [hd2, ha2_1, hIdxEq], by rw [hd2, ht2_1], by rw [hd2, hsp1], by rw [hd2, hra1],
    fun a => by rw [hd2, hdm1],
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2⟩

/-! ## 3. Generic Straight-Line Field Step & `sl_xyzz_madd` (`combBase cid + 35`) -/

inductive SlSetupKind where
  -- addi a0, sp, off_d; addi a1, sp, off_1; addi a2, sp, off_2
  | full (dst src1 src2 : Fin 8)
  | sqr  (dst src : Fin 8)              -- addi a0, sp, off_d; addi a1, sp, off_s; mv a2, a1
  | self1 (dst src2 : Fin 8)            -- addi a0, sp, off_d; mv a1, a0; addi a2, sp, off_2
  | reuse1 (dst src2 : Fin 8)           -- mv a1, a0; addi a2, sp, off_2  (a0 already = dst!)
  | reuse2 (dst src1 : Fin 8)           -- addi a1, sp, off_1; mv a2, a0  (a0 already = dst!)
  deriving DecidableEq, Repr

noncomputable def SlSetupKind.dst : SlSetupKind → Fin 8
  | .full d _ _ | .sqr d _ | .self1 d _ | .reuse1 d _ | .reuse2 d _ => d

noncomputable def SlSetupKind.src1 : SlSetupKind → Fin 8
  | .full _ s1 _ | .sqr _ s1 | .reuse2 _ s1 => s1
  | .self1 d _ | .reuse1 d _ => d

noncomputable def SlSetupKind.src2 : SlSetupKind → Fin 8
  | .full _ _ s2 | .self1 _ s2 | .reuse1 _ s2 => s2
  | .sqr _ s => s
  | .reuse2 d _ => d

noncomputable def SlSetupKind.insns : SlSetupKind → List (Nat × Instr)
  | .full d s1 s2 =>
      [ (2, ⟨.ADDI .a0 .sp (.int64 (Int64.ofInt (8 + 32 * d.val)))⟩)
      , (2, ⟨.ADDI .a1 .sp (.int64 (Int64.ofInt (8 + 32 * s1.val)))⟩)
      , (2, ⟨.ADDI .a2 .sp (.int64 (Int64.ofInt (8 + 32 * s2.val)))⟩) ]
  | .sqr d s =>
      [ (2, ⟨.ADDI .a0 .sp (.int64 (Int64.ofInt (8 + 32 * d.val)))⟩)
      , (2, ⟨.ADDI .a1 .sp (.int64 (Int64.ofInt (8 + 32 * s.val)))⟩)
      , (2, ⟨.ADD .a2 .x0 .a1⟩) ]
  | .self1 d s2 =>
      [ (2, ⟨.ADDI .a0 .sp (.int64 (Int64.ofInt (8 + 32 * d.val)))⟩)
      , (2, ⟨.ADD .a1 .x0 .a0⟩)
      , (2, ⟨.ADDI .a2 .sp (.int64 (Int64.ofInt (8 + 32 * s2.val)))⟩) ]
  | .reuse1 _ s2 =>
      [ (2, ⟨.ADD .a1 .x0 .a0⟩)
      , (2, ⟨.ADDI .a2 .sp (.int64 (Int64.ofInt (8 + 32 * s2.val)))⟩) ]
  | .reuse2 _ s1 =>
      [ (2, ⟨.ADDI .a1 .sp (.int64 (Int64.ofInt (8 + 32 * s1.val)))⟩)
      , (2, ⟨.ADD .a2 .x0 .a0⟩) ]

noncomputable def SlSetupKind.halfLen : SlSetupKind → Nat
  | .full .. | .sqr .. | .self1 .. => 3
  | .reuse1 .. | .reuse2 .. => 2

structure SlFieldStep where
  kind : SlSetupKind
  isMul : Bool
  deriving DecidableEq, Repr

noncomputable def SlFieldStep.toBcInsn (st : SlFieldStep) : BcInsn :=
  ⟨if st.isMul then .mul else .sub, st.kind.dst, st.kind.src1, st.kind.src2⟩

noncomputable def SlFieldStep.jalOffset (hCall : Nat) (isMul : Bool) : Int64 :=
  Int64.ofInt ((if isMul then 0x01c0 else 0x00c0) - Int.ofNat (2 * hCall))

noncomputable def slStepPcs (h0 : Nat) (st : SlFieldStep) : List (BitVec 32) :=
  let hCall := h0 + st.kind.halfLen
  blockPcs 0#32 (2 * h0) st.kind.insns ++ [BitVec.ofNat 32 (2 * hCall)] ++
  (if st.isMul then feMulPcs else feSubPcs)

noncomputable def slStepsEnd (h0 : Nat) : List SlFieldStep → Nat
  | [] => h0
  | st :: rest => slStepsEnd (h0 + st.kind.halfLen + 1) rest

noncomputable def slStepsPcs (h0 : Nat) : List SlFieldStep → List (BitVec 32)
  | [] => []
  | st :: rest => slStepPcs h0 st ++ slStepsPcs (h0 + st.kind.halfLen + 1) rest

noncomputable def checkSlSteps (hws : List (BitVec 16)) (h0 : Nat) : List SlFieldStep → Bool
  | [] => true
  | st :: rest =>
      let hCall := h0 + st.kind.halfLen
      checkHalfInsnStream (hws.drop h0) st.kind.insns &&
      checkHalfInsnStream (hws.drop hCall) [(2,
        ⟨.JAL .ra (.int64 (SlFieldStep.jalOffset hCall st.isMul))⟩)] &&
      checkSlSteps hws (hCall + 1) rest

private theorem sp8_add_slot (sp : BitVec 32) (i : Fin 8) :
    (sp - 8#32) + (Int64.ofInt (8 + 32 * i.val)).toBitVec.setWidth 32 = slotAddr sp i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr (Or.inl rfl)) | 3, _ =>
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  rw [slotAddr_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

noncomputable def SlSetupKind.pre (sp : BitVec 32) (rf : RegFile 32) : SlSetupKind → Prop
  | .reuse1 d _ | .reuse2 d _ => rf.get .a0 = slotAddr sp d
  | _ => True

private theorem slSetup_eval {cid : CoreId} {sp : BitVec 32} {h0 : Nat} {k : SlSetupKind}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0) k.insns = true)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (ha0Pre : k.pre sp ks₀.data.regs) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (blockPcs 0#32 (2 * h0) k.insns).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] (blockPcs 0#32 (2 * h0) k.insns)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (h0 + k.halfLen)) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      ks'.data.regs.get .a0 = slotAddr sp k.dst ∧
      ks'.data.regs.get .a1 = slotAddr sp k.src1 ∧
      ks'.data.regs.get .a2 = slotAddr sp k.src2 ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  cases k with
  | full d s1 s2 =>
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ hchk (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * (h0 + 3)) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs.get .sp = sp - 8#32 ∧ ms.data.regs.get .a0 = slotAddr sp d ∧
        ms.data.regs.get .a1 = slotAddr sp s1 ∧ ms.data.regs.get .a2 = slotAddr sp s2) (by
        dsimp only [SlSetupKind.insns]
        refine sl_addi (v := slotAddr sp d) (by rw [hsp]; exact sp8_add_slot sp d) fun r1 hr1' => ?_
        refine sl_addi (v := slotAddr sp s1)
          (by rw [hr1']; rget_simp; rw [hsp]; exact sp8_add_slot sp s1) fun r2 hr2' => ?_
        refine sl_addi (v := slotAddr sp s2)
          (by rw [hr2', hr1']; rget_simp; rw [hsp]; exact sp8_add_slot sp s2) fun r3 hr3' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
          by rw [hr3', hr2', hr1']; rget_simp; exact hsp,
          by rw [hr3', hr2', hr1']; rget_simp, by rw [hr3', hr2']; rget_simp,
                                                   by rw [hr3']; rget_simp⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1, hoff1⟩
  | sqr d s =>
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ hchk (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * (h0 + 3)) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs.get .sp = sp - 8#32 ∧ ms.data.regs.get .a0 = slotAddr sp d ∧
        ms.data.regs.get .a1 = slotAddr sp s ∧ ms.data.regs.get .a2 = slotAddr sp s) (by
        dsimp only [SlSetupKind.insns]
        refine sl_addi (v := slotAddr sp d) (by rw [hsp]; exact sp8_add_slot sp d) fun r1 hr1' => ?_
        refine sl_addi (v := slotAddr sp s)
          (by rw [hr1']; rget_simp; rw [hsp]; exact sp8_add_slot sp s) fun r2 hr2' => ?_
        refine sl_add (v := slotAddr sp s) (by rw [hr2']; rget_simp) fun r3 hr3' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
          by rw [hr3', hr2', hr1']; rget_simp; exact hsp,
          by rw [hr3', hr2', hr1']; rget_simp, by rw [hr3', hr2']; rget_simp,
                                                   by rw [hr3']; rget_simp⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1, hoff1⟩
  | self1 d s2 =>
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ hchk (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * (h0 + 3)) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs.get .sp = sp - 8#32 ∧ ms.data.regs.get .a0 = slotAddr sp d ∧
        ms.data.regs.get .a1 = slotAddr sp d ∧ ms.data.regs.get .a2 = slotAddr sp s2) (by
        dsimp only [SlSetupKind.insns]
        refine sl_addi (v := slotAddr sp d) (by rw [hsp]; exact sp8_add_slot sp d) fun r1 hr1' => ?_
        refine sl_add (v := slotAddr sp d) (by rw [hr1']; rget_simp) fun r2 hr2' => ?_
        refine sl_addi (v := slotAddr sp s2)
          (by rw [hr2', hr1']; rget_simp; rw [hsp]; exact sp8_add_slot sp s2) fun r3 hr3' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
          by rw [hr3', hr2', hr1']; rget_simp; exact hsp,
          by rw [hr3', hr2', hr1']; rget_simp, by rw [hr3', hr2']; rget_simp,
                                                   by rw [hr3']; rget_simp⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1, hoff1⟩
  | reuse1 d s2 =>
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ hchk (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * (h0 + 2)) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs.get .sp = sp - 8#32 ∧ ms.data.regs.get .a0 = slotAddr sp d ∧
        ms.data.regs.get .a1 = slotAddr sp d ∧ ms.data.regs.get .a2 = slotAddr sp s2) (by
        dsimp only [SlSetupKind.insns]
        refine sl_add (v := slotAddr sp d)
          (by rw [RegFile.get_x0, BitVec.zero_add]; exact ha0Pre) fun r1 hr1' => ?_
        refine sl_addi (v := slotAddr sp s2)
          (by rw [hr1']; rget_simp; rw [hsp]; exact sp8_add_slot sp s2) fun r2 hr2' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
          by rw [hr2', hr1']; rget_simp; exact hsp,
          by rw [hr2', hr1']; rget_simp; exact ha0Pre, by rw [hr2', hr1']; rget_simp,
                                                           by rw [hr2']; rget_simp⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1, hoff1⟩
  | reuse2 d s1 =>
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ hchk (P := fun ms =>
        ms.pc = pcAt 0#32 (2 * (h0 + 2)) ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs.get .sp = sp - 8#32 ∧ ms.data.regs.get .a0 = slotAddr sp d ∧
        ms.data.regs.get .a1 = slotAddr sp s1 ∧ ms.data.regs.get .a2 = slotAddr sp d) (by
        dsimp only [SlSetupKind.insns]
        refine sl_addi (v := slotAddr sp s1) (by rw [hsp]; exact sp8_add_slot sp s1) fun r1 hr1' =>
          ?_
        refine sl_add (v := slotAddr sp d) (by rw [hr1']; rget_simp; exact ha0Pre) fun r2 hr2' => ?_
        refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
          by rw [hr2', hr1']; rget_simp; exact hsp,
          by rw [hr2', hr1']; rget_simp; exact ha0Pre, by rw [hr2', hr1']; rget_simp,
                                                           by rw [hr2']; rget_simp⟩, ?_⟩
        repeat rw [fetchPcsOfLeak_append]
        simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
    exact ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1, hoff1⟩

/-- Execute a single straight-line `fe_mul`/`fe_sub` step on `Slots8 sp s`. -/
private theorem slStep_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) {h0 : Nat} {st : SlFieldStep}
    {sp raSaved s4Saved m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk1 : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0) st.kind.insns =
      true)
    (hchk2 : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (h0 + st.kind.halfLen))
      [(2, ⟨.JAL .ra (.int64 (SlFieldStep.jalOffset (h0 + st.kind.halfLen) st.isMul))⟩)] = true)
    (hhBound : 2 * (h0 + st.kind.halfLen) < 4096)
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (ha0Pre : st.kind.pre sp ks₀.data.regs)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (res : List (BitVec 32)) (m0' m1' m2' : BitVec 32) (rawOps : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length = (slStepPcs h0 st).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' rawOps (slStepPcs h0 st)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * (h0 + st.kind.halfLen + 1)) ∧
      res.length = 8 ∧
      evalWords32 res % p256 =
        (evalBcInsnMod st.toBcInsn (fun j => evalWords32 (s j) % p256)) st.kind.dst ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      ks'.data.regs.get .a0 = slotAddr sp st.kind.dst ∧
      (ks'.data.dmem =⋆ Slots8 sp (slotsUpdate s st.kind.dst res) ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  let sp' := sp - 8#32
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by
      dsimp only [sp']
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)
  have hsp'12 : sp' - 12#32 = sp - 20#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]; rfl
  have hsp'8 : sp' - 8#32 = sp - 16#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]; rfl
  have hsp'4 : sp' - 4#32 = sp - 12#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]; rfl
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, hsp1, ha0_1, ha1_1, ha2_1, hoff1⟩ :=
    slSetup_eval hrel₀ hlocal₀ hpc₀ hchk1 hsp ha0Pre
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  let hCall := h0 + st.kind.halfLen
  let tgt : Nat := if st.isMul then 0x01c0 else 0x00c0
  have htgt : (0#32 + BitVec.ofNat 32 (2 * hCall)) +
      (SlFieldStep.jalOffset hCall st.isMul).toBitVec.setWidth 32 = 0#32 + BitVec.ofNat 32 tgt := by
    dsimp only [SlFieldStep.jalOffset, tgt]
    have h64 : ∀ (z : Int), (Int64.ofInt z).toBitVec.setWidth 32 = BitVec.ofInt 32 z := fun z => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hInt : (Int64.ofInt z).toBitVec.toNat = (z % (2 ^ 64 : Int)).toNat := by
        change (BitVec.ofInt 64 z).toNat = _; exact BitVec.toNat_ofInt ..
      rw [hInt]
      have hnn : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
      have h1 : (z % (2 ^ 64 : Int)).toNat % 2 ^ 32 =
        ((z % (2 ^ 64 : Int)) % (2 ^ 32 : Int)).toNat := by omega
      rw [h1, Int.emod_emod_of_dvd z ⟨2 ^ 32, by decide⟩]; rfl
    rw [BitVec.zero_add, BitVec.zero_add, h64]
    apply BitVec.eq_of_toNat_eq
    have hCallLt : 2 * hCall < 4096 := hhBound
    cases st.isMul
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
      have : ((192 - ((2 * hCall : Nat) : Int)) % ((2 ^ 32 : Nat) : Int)).toNat =
          (192 + 2 ^ 32 - 2 * hCall) % 2 ^ 32 := by omega
      rw [this]; omega
    · simp only [↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
      have : ((448 - ((2 * hCall : Nat) : Int)) % ((2 ^ 32 : Nat) : Int)).toNat =
          (448 + 2 ^ 32 - 2 * hCall) % 2 ^ 32 := by omega
      rw [this]; omega
  have heven : (0#32 + BitVec.ofNat 32 tgt).toNat % 2 = 0 := by
    dsimp only [tgt]; cases st.isMul <;> decide
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 hchk2 (tgtOff := tgt) htgt heven
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm2, hdm1])
  have hraEven : (0#32 + BitVec.ofNat 32 (2 * hCall) + 2#32).getLsbD 0 = false := by
    rw [BitVec.zero_add, BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.testBit_zero]
    have : (2 * hCall % 2 ^ 32 + 2) % 2 ^ 32 % 2 = 0 := by omega
    rw [this]; rfl
  have hretPc : Int64.ofBitVec ((0#32 + BitVec.ofNat 32 (2 * hCall) + 2#32).zeroExtend 64) =
      pcAt 0#32 (2 * (hCall + 1)) := by
    have h1 : (0#32 : BitVec 32) + BitVec.ofNat 32 (2 * hCall) + 2#32 =
        0#32 + BitVec.ofNat 32 (2 * (hCall + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.zero_add, BitVec.toNat_add,
        BitVec.toNat_ofNat]; omega
    rw [h1]; rfl
  have hdm2_mul : ks2.data.dmem =⋆ WordsAt (slotAddr sp st.kind.dst) (s st.kind.dst) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp' - 12#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp' - 8#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp' - 4#32)) ⋆
      (Slots8Except sp s st.kind.dst ⋆ (Eq ((UInt32.ofBitVec raSaved).At sp') ⋆
        Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆ R)) := by
    rw [hdm2, hdm1, hsp'12, hsp'8, hsp'4]; rw [slots8_focus sp s st.kind.dst] at hmem
    exact (congrFun (by ac_rfl) _).mp hmem
  have htr12 : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh2 :=
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hsh1fl hoff1 hoff2
  have hPcSub : pcAt 0#32 0x00c0 = pcAt 0x0008#32 0xb8 := by decide
  have hPcMul : pcAt 0#32 0x01c0 = pcAt 0#32 (2 * 224) := pcAt_eq_cb rfl
  rcases st with ⟨k, isMul⟩
  have hCallEq : hCall = h0 + k.halfLen := rfl
  cases isMul
  · -- fe_sub
    have hdm2_sub : ks2.data.dmem =⋆ WordsAt (slotAddr sp k.dst) (s k.dst) ⋆
        (Slots8Except sp s k.dst ⋆ (Eq ((UInt32.ofBitVec m0).At (sp' - 12#32)) ⋆
          Eq ((UInt32.ofBitVec m1).At (sp' - 8#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp' - 4#32)) ⋆
          Eq ((UInt32.ofBitVec raSaved).At sp') ⋆ Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
            R)) :=
      (congrFun (by ac_rfl) _).mp hdm2_mul
    have hRsub := slots8_frameRead8 sp s hsLen
      (Eq ((UInt32.ofBitVec m0).At (sp' - 12#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp' - 8#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp' - 4#32)) ⋆
        Eq ((UInt32.ofBitVec raSaved).At sp') ⋆ Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
          R) k.dst
    obtain ⟨c3, sh3, ks3, res, hE3, hR3, hpc3, hresL, hresE, hdm3, ha0_3, hsp3, _, hdom3, hoff3⟩ :=
      feSub_io (ra := 0#32 + BitVec.ofNat 32 (2 * hCall) + 2#32)
        (sharedFieldImg_subimage_text hcid) hR2 hloc2 (hpc2.trans hPcSub)
        (slotAddr_aligned hspAl k.dst) (slotAddr_aligned hspAl k.src1)
        (slotAddr_aligned hspAl k.src2) hraEven (hsLen k.dst)
        (by rw [hr2]; rget_simp; exact ha0_1) (by rw [hr2]; rget_simp; exact ha1_1)
        (by rw [hr2]; rget_simp; exact ha2_1) (by rw [hr2]; rget_simp; rw [hCallEq])
        hdm2_sub (frameRead8_to_words8In hdm2_sub (hRsub k.src1))
        (frameRead8_to_words8In hdm2_sub (hRsub k.src2))
    have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
    have hMod : evalWords32 res % p256 =
        (evalBcInsnMod ⟨.sub, k.dst, k.src1, k.src2⟩ (fun j =>
          evalWords32 (s j) % p256)) k.dst := by
      simp only [evalBcInsnMod, ↓reduceIte, hresE]
      unfold fpSub
      have hsp' :=
        (feLazySub_spec (evalWords32_8_lt (hsLen k.src1)) (evalWords32_8_lt (hsLen k.src2))).2.2.1
      have h1 : evalWords32 (s k.src1) % p256 < p256 := Nat.mod_lt _ p256_pos
      have h2 : evalWords32 (s k.src2) % p256 < p256 := Nat.mod_lt _ p256_pos
      have hmod2 : (feLazySub (evalWords32 (s k.src1)) (evalWords32 (s k.src2)) % p256 +
          evalWords32 (s k.src2) % p256) % p256 = evalWords32 (s k.src1) % p256 := by
        rw [← Nat.add_mod, hsp', Nat.add_mul_mod_self_right]
      have hlt : feLazySub (evalWords32 (s k.src1)) (evalWords32 (s k.src2)) % p256 < p256 :=
        Nat.mod_lt _ p256_pos
      rw [Nat.mod_mod, Nat.mod_mod]
      generalize feLazySub (evalWords32 (s k.src1)) (evalWords32 (s k.src2)) % p256 =
        r at hmod2 hlt ⊢
      generalize evalWords32 (s k.src1) % p256 = x at h1 hmod2 ⊢
      generalize evalWords32 (s k.src2) % p256 = y at h2 hmod2 ⊢
      generalize p256 = P at h1 h2 hlt hmod2 ⊢
      by_cases hxy : r + y < P
      · rw [Nat.mod_eq_of_lt hxy] at hmod2
        rw [show x + (P - y) = P + r by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      · have hq : (r + y) % P = r + y - P := by
          have hry : r + y = P + (r + y - P) := by omega
          rw [hry, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hq] at hmod2; rw [show x + (P - y) = r by omega, Nat.mod_eq_of_lt hlt]
    rw [hsp'12, hsp'8, hsp'4] at hdm3
    refine ⟨c3, sh3, ks3, res, m0, m1, m2, [],
      coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3, hR3, hpc3.trans hretPc,
      hresL, hMod, by rw [hsp3, hr2]; rget_simp; exact hsp1, ha0_3,
      by rw [← slots8_update_eq]; exact (congrFun (by ac_rfl) _).mp hdm3,
      by rw [hsh3f, hsh2f, hsh1f]; exact hfEmpty,
      fun f _ => by rw [hsh3f, hsh2f, hsh1f], by rw [hsh3e, hsh2e, hsh1e],
      by rw [hsh3fl, hsh2fl, hsh1fl], fun a => by rw [hdom3 a, hdm2, hdm1],
      bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1])
        (by rw [hsh2fl, hsh1fl]) htr12 hoff3⟩
  · -- fe_mul
    have hRmul := slots8_frameRead8 sp s hsLen
      (Eq ((UInt32.ofBitVec raSaved).At sp') ⋆ Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
        R) k.dst
    obtain ⟨c3, sh3, ks3, res, u7, hE3, hR3, hpc3, hresL, _, _, hresMod, hdm3, ha0_3, hsp3, _,
      hf3, hf3o, hev3, hfl3, hdom3, hoff3⟩ :=
      feMul_io (ra := 0#32 + BitVec.ofNat 32 (2 * hCall) + 2#32)
        hcid hR2 hloc2 (hpc2.trans hPcMul) hsp'Al
        (slotAddr_aligned hspAl k.dst) (slotAddr_aligned hspAl k.src1)
        (slotAddr_aligned hspAl k.src2) (hslotNe0 k.src1) hraEven
        (hsLen k.dst) (hsLen k.src1) (hsLen k.src2)
        (by rw [hr2]; rget_simp; exact hsp1) (by rw [hr2]; rget_simp; exact ha0_1)
        (by rw [hr2]; rget_simp; exact ha1_1) (by rw [hr2]; rget_simp; exact ha2_1)
        (by rw [hr2]; rget_simp; rw [hCallEq]) hdm2_mul (hRmul k.src1) (hRmul k.src2)
        (by rw [hsh2f, hsh1f]; exact hfEmpty)
    have hMod : evalWords32 res % p256 =
        (evalBcInsnMod ⟨.mul, k.dst, k.src1, k.src2⟩ (fun j =>
          evalWords32 (s j) % p256)) k.dst := by
      simp only [evalBcInsnMod, ↓reduceIte, hresMod]
      change (evalWords32 (s k.src1) * evalWords32 (s k.src2) * p256RInv) % p256 =
        ((evalWords32 (s k.src1) % p256) * (evalWords32 (s k.src2) % p256) * p256RInv) % p256
      simp only [Nat.mul_mod, Nat.mod_mod]
    rw [hsp'12, hsp'8, hsp'4] at hdm3
    refine ⟨c3, sh3, ks3, res, 0#32 + BitVec.ofNat 32 (2 * hCall) + 2#32, slotAddr sp k.dst, 0#32,
      _,
      coreIoExec_chain_nilL (coreIoExec_chain_nilR hE1 hE2) hE3, hR3, hpc3.trans hretPc,
      hresL, hMod, hsp3, ha0_3,
      by rw [← slots8_update_eq]; exact (congrFun (by ac_rfl) _).mp hdm3,
      hf3, fun f hf => by rw [hf3o f hf, hsh2f, hsh1f], by rw [hev3, hsh2e, hsh1e],
      by rw [hfl3, hsh2fl, hsh1fl], fun a => by rw [hdom3 a, hdm2, hdm1],
      bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1])
        (by rw [hsh2fl, hsh1fl]) htr12 hoff3⟩

/-- Execute a list of straight-line field steps (reusing `a0` when consecutive steps share `dst`).
-/
private theorem slSteps_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    (h0 : Nat) (steps : List SlFieldStep)
    {sp raSaved s4Saved m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * h0))
    (hchk : checkSlSteps (wordsToHalfwords (c23TextWords cid)) h0 steps = true)
    (hEndBound : 2 * slStepsEnd h0 steps < 4096)
    (hspAl : isAligned .W32 sp = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (ha0Chain : ∀ (st : SlFieldStep) (rest : List SlFieldStep), steps = st :: rest →
      st.kind.pre sp ks₀.data.regs)
    (hValidChain : ∀ i (hi : i + 1 < steps.length),
      match (steps[i + 1]'hi).kind with
      | .reuse1 d _ | .reuse2 d _ => (steps[i]'(by omega)).kind.dst = d
      | _ => True)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (m0' m1' m2' : BitVec 32) (rawOps : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length = (slStepsPcs h0 steps).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' rawOps (slStepsPcs h0 steps)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (2 * slStepsEnd h0 steps) ∧
      (∀ j : Fin 8, (s' j).length = 8) ∧
      (∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod (steps.map SlFieldStep.toBcInsn) (fun k => evalWords32 (s k) % p256) j) ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec s4Saved).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧
      shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  induction steps generalizing h0 m0 m1 m2 s core₀ shared₀ ks₀ with
  | nil =>
    exact ⟨core₀, shared₀, ks₀, s, m0, m1, m2, [],
      fun clks hlen => by
        cases clks with
        | nil => exact CoreIoExec.refl cid core₀ shared₀
        | cons _ _ => simp [slStepsPcs] at hlen,
      hrel₀, hpc₀, hsLen, fun _ => rfl, hsp, hmem, hfEmpty, fun _ _ => rfl, rfl, rfl,
      fun _ => Iff.rfl, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | cons st rest ih =>
    simp only [checkSlSteps, Bool.and_eq_true] at hchk
    have hEndMono : ∀ (h : Nat) (l : List SlFieldStep), h ≤ slStepsEnd h l := by
      intro h l; induction l generalizing h with
      | nil => exact Nat.le_refl _
      | cons x xs ihx => exact Nat.le_trans (by omega) (ihx _)
    have hhB : 2 * (h0 + st.kind.halfLen) < 4096 := by
      have := hEndMono (h0 + st.kind.halfLen + 1) rest
      simp only [slStepsEnd] at hEndBound; omega
    obtain ⟨c1, sh1, ks1, res, m0', m1', m2', ops1, hE1, hR1, hpc1, hresL, hresMod, hsp1, ha0_1,
      hdm1, hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
      slStep_io hcid hrel₀ hlocal₀ hpc₀ hchk.1.1 hchk.1.2 hhB hspAl hslotNe0 hsLen hsp
        (ha0Chain st rest rfl) hmem hfEmpty
    have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
    have hs1Len : ∀ j : Fin 8, (slotsUpdate s st.kind.dst res j).length = 8 := fun j => by
      dsimp only [slotsUpdate]; by_cases hj : j = st.kind.dst <;> simp [hj, hresL, hsLen j]
    have ha0Next : ∀ (st2 : SlFieldStep) (r2 : List SlFieldStep), rest = st2 :: r2 →
        st2.kind.pre sp ks1.data.regs := by
      intro st2 r2 hr; subst hr
      have hv := hValidChain 0 (by simp)
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hv
      cases hk : st2.kind with
      | reuse1 d _ => rw [hk] at hv; dsimp only [SlSetupKind.pre] at hv ⊢; rw [ha0_1, hv]
      | reuse2 d _ => rw [hk] at hv; dsimp only [SlSetupKind.pre] at hv ⊢; rw [ha0_1, hv]
      | full _ _ _ => trivial
      | sqr _ _ => trivial
      | self1 _ _ => trivial
    obtain ⟨c2, sh2, ks2, s', m0'', m1'', m2'', ops2, hE2, hR2, hpc2, hs'Len, hs'Mod, hsp2, hdm2,
      hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
      ih (h0 + st.kind.halfLen + 1) hR1 hloc1 hpc1 hchk.2 hEndBound hs1Len hsp1 ha0Next
        (fun i hi => hValidChain (i + 1) (by simp at hi ⊢; omega)) hdm1 hf1
    have hModAll : ∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod ((st :: rest).map SlFieldStep.toBcInsn) (fun k =>
          evalWords32 (s k) % p256) j := fun j => by
      rw [hs'Mod j]; simp only [List.map_cons, evalBcMod]
      congr 1; funext k; dsimp only [slotsUpdate, evalBcInsnMod, SlFieldStep.toBcInsn]
      by_cases hk : k = st.kind.dst
      · subst hk; simpa only [evalBcInsnMod, SlFieldStep.toBcInsn, ↓reduceIte] using hresMod
      · simp [hk]
    exact ⟨c2, sh2, ks2, s', m0'', m1'', m2'', ops1 ++ ops2,
      coreIoExec_chain hE1 hE2, hR2, hpc2, hs'Len, hModAll, hsp2, hdm2,
      hf2, fun f hf => (hf2o f hf).trans (hf1o f hf), hev2.trans hev1, hfl2.trans hfl1,
      fun a => (hdom2 a).trans (hdom1 a), bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

/-- Exact 17-step straight-line `sl_xyzz_madd` sequence (identical in Core 2 and Core 3). -/
noncomputable def slMaddSteps : List SlFieldStep :=
  [ ⟨.full 6 4 2, true⟩, ⟨.reuse1 6 0, false⟩, ⟨.full 7 5 3, true⟩, ⟨.reuse1 7 1, false⟩
  , ⟨.sqr 4 6, true⟩, ⟨.full 5 6 4, true⟩, ⟨.full 6 0 4, true⟩, ⟨.self1 2 4, true⟩
  , ⟨.self1 3 5, true⟩, ⟨.sqr 0 7, true⟩, ⟨.reuse1 0 5, false⟩, ⟨.reuse1 0 6, false⟩
  , ⟨.reuse1 0 6, false⟩, ⟨.full 4 6 0, false⟩, ⟨.reuse2 4 7, true⟩, ⟨.full 6 1 5, true⟩
  , ⟨.full 1 4 6, false⟩ ]

theorem slMaddSteps_end (cid : CoreId) : slStepsEnd (combBase cid + 35) slMaddSteps =
  combBase cid + 97 := by
  dsimp only [slMaddSteps, slStepsEnd, SlSetupKind.halfLen]

private theorem c23_slMadd_ok (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    checkSlSteps (wordsToHalfwords (c23TextWords cid)) (combBase cid + 35) slMaddSteps = true := by
  rcases hcid with rfl | rfl <;> decide +kernel

private theorem slMaddSteps_validChain : ∀ i (hi : i + 1 < slMaddSteps.length),
    match (slMaddSteps[i + 1]'hi).kind with
    | .reuse1 d _ | .reuse2 d _ => (slMaddSteps[i]'(by omega)).kind.dst = d
    | _ => True := by
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp [slMaddSteps, SlSetupKind.dst]
  | _ + 16, hi => exact absurd hi (by simp [slMaddSteps])

theorem evalBcMod_slMadd (v : Fin 8 → Nat) :
    let out := evalBcMod (slMaddSteps.map SlFieldStep.toBcInsn) v
    let P : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let Q := xyzzMaddMont P (v 4 % p256) (v 5 % p256)
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, slMaddSteps, List.map, SlFieldStep.toBcInsn, SlSetupKind.dst,
    SlSetupKind.src1, SlSetupKind.src2, evalBcInsnMod, xyzzMaddMont]
  simp only [Fin.reduceEq, Bool.false_eq_true, ↓reduceIte]
  have hm0 : ∀ a b, montMul (a % p256) (b % p256) = montMul a b := fun a b => by
    change ((a % p256) * (b % p256) * p256RInv) % p256 = (a * b * p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  have hms : ∀ a, montSqr a = montMul a a := fun _ => rfl
  have hmlt : ∀ a b, montMul a b % p256 = montMul a b := fun a b => by
    change ((a * b * p256RInv) % p256) % p256 = (a * b * p256RInv) % p256; rw [Nat.mod_mod]
  have hsubM : ∀ a b, fpSub (a % p256) (b % p256) = fpSub a b := fun a b => by
    unfold fpSub; rw [Nat.mod_mod, Nat.mod_mod]
  have hsub2 : ∀ a b, fpSub (fpSub a b) b = fpSub a (fpAdd b b) := fun a b => by
    unfold fpSub fpAdd
    have hp := p256_pos; generalize p256 = P at hp ⊢
    have ha : a % P < P := Nat.mod_lt _ hp; have hb : b % P < P := Nat.mod_lt _ hp
    rw [Nat.mod_mod]
    have hL : ((a % P + (P - b % P)) % P + (P - b % P)) % P = (a % P + 2 * (P - b % P)) % P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hL, Nat.mod_mod, Nat.add_mod b b P]
    by_cases h : b % P + b % P < P
    · rw [Nat.mod_eq_of_lt h,
        show a % P + 2 * (P - b % P) =
          (a % P + (P - (b % P + b % P))) + P by omega, Nat.add_mod_right]
    · have hq : (b % P + b % P) % P = b % P + b % P - P := by
        have hsp : b % P + b % P = P + (b % P + b % P - P) := by omega
        rw [hsp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hq]; congr 1; omega
  have hmL : ∀ a b, montMul a b = montMul (a % p256) b := fun a b => by
    change (a * b * p256RInv) % p256 = ((a % p256) * b * p256RInv) % p256
    simp only [Nat.mul_mod, Nat.mod_mod]
  have hsubL : ∀ a b, fpSub a (b % p256) = fpSub a b := fun a b => by unfold fpSub; rw [Nat.mod_mod]
  simp only [hms, hm0, hsubL]
  have h0 : montMul (v 0) (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4) (v 2))
    (v 0))) =
      montMul (v 0 % p256) (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4)
        (v 2)) (v 0))) := by
    rw [hmL (v 0)]
  have h1 : montMul (v 1) (montMul (fpSub (montMul (v 4) (v 2)) (v 0))
      (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4) (v 2)) (v 0)))) =
      montMul (v 1 % p256) (montMul (fpSub (montMul (v 4) (v 2)) (v 0))
      (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4) (v 2)) (v 0)))) := by
    rw [hmL (v 1)]
  have h2 : montMul (v 2) (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4) (v 2))
    (v 0))) =
      montMul (v 2 % p256) (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4)
        (v 2)) (v 0))) := by
    rw [hmL (v 2)]
  have h3 : montMul (v 3) (montMul (fpSub (montMul (v 4) (v 2)) (v 0))
      (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4) (v 2)) (v 0)))) =
      montMul (v 3 % p256) (montMul (fpSub (montMul (v 4) (v 2)) (v 0))
      (montMul (fpSub (montMul (v 4) (v 2)) (v 0)) (fpSub (montMul (v 4) (v 2)) (v 0)))) := by
    rw [hmL (v 3)]
  rw [h0, h1, h2, h3, hsub2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 4. `comb4c_madd_step` (`0x07bc` on C2, `0x0804` on C3) -/

noncomputable def combMaddProlBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .sp .sp (.int64 (-8))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩)
  , (2, ⟨.SW .a2 ⟨.sp, .int64 4⟩⟩) ]

noncomputable def combMaddMidBody : List (Nat × Instr) :=
  [ (2, ⟨.LUI .a1 (.int64 1)⟩), (4, ⟨.ADDI .a1 .a1 (.int64 (-1360))⟩)
  , (2, ⟨.LW .a3 ⟨.sp, .int64 4⟩⟩), (2, ⟨.ANDI .a3 .a3 (.int64 8)⟩)
  , (2, ⟨.SLLI .a3 .a3 6⟩), (2, ⟨.ADD .a1 .a1 .a3⟩)
  , (2, ⟨.ADDI .a0 .sp (.int64 136)⟩) ]

noncomputable def combMaddEpilBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 8)⟩) ]

noncomputable def combMaddStepPcs (cid : CoreId) : List (BitVec 32) :=
  let b := combBase cid
  blockPcs 0#32 (2 * (b + 22)) combMaddProlBody ++ [BitVec.ofNat 32 (2 * (b + 25))] ++
  combExtractPcs cid ++ blockPcs 0#32 (2 * (b + 26)) combMaddMidBody ++
  [BitVec.ofNat 32 (2 * (b + 34))] ++ lut8CnegPcs ++
  slStepsPcs (b + 35) slMaddSteps ++ blockPcs 0#32 (2 * (b + 97)) combMaddEpilBody ++
  [BitVec.ofNat 32 (2 * (b + 99))]

private theorem c23_combMadd_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    let b := combBase cid
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (b + 22)) combMaddProlBody =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (b + 25))
      [(2, ⟨.JAL .ra (.int64 (-50))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (b + 26)) combMaddMidBody =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (b + 34))
      [(2, ⟨.JAL .ra (.int64 (if cid = 2 then -616 else -688))⟩)] = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (b + 97)) combMaddEpilBody =
      true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop (b + 99))
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by
  rcases hcid with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-- Lookup affine point from `tbl_lo`/`tbl_hi` (`j < 8 → lo`, `8 ≤ j < 16 → hi`) and conditionally
negate Y. -/
noncomputable def combLookupMont (cid : CoreId) (w0 w1 : BitVec 32) (j : Nat) : Nat × Nat :=
  let p := comb4cExtract w0 w1 (BitVec.ofNat 32 j)
  let tbl := if j < 8 then c23TblLo cid else c23TblHi cid
  let entry := tbl ⟨p.1, comb4cExtract_idx_lt w0 w1 (BitVec.ofNat 32 j)⟩
  (evalWords32 entry.1 % p256, feCnegP (evalWords32 entry.2) (p.2.getLsbD 0) % p256)

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `comb4c_madd_step` (`0x07bc` C2, `0x0804` C3).**
-/
theorem comb4cMaddStep_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp w0 w1 ra r0Old r1Old m0 m1 m2 : BitVec 32} {j : Nat}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * (combBase cid + 22)))
    (hspAl : isAligned .W32 sp = true) (hraEven : ra.getLsbD 0 = false)
    (hjLt : j < 16) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ i : Fin 8, (s i).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = w0)
    (ha1 : ks₀.data.regs.get .a1 = w1) (ha2 : ks₀.data.regs.get .a2 = BitVec.ofNat 32 j)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆
      Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    let P : XyzzPt := ⟨evalWords32 (s 0) % p256, evalWords32 (s 1) % p256,
      evalWords32 (s 2) % p256, evalWords32 (s 3) % p256⟩
    let cl := combLookupMont cid w0 w1 j
    let Q := xyzzMaddMont P cl.1 cl.2
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (combMaddStepPcs cid).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (combMaddStepPcs cid)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (∀ i : Fin 8, (s' i).length = 8) ∧
      evalWords32 (s' 0) % p256 = Q.X ∧ evalWords32 (s' 1) % p256 = Q.Y ∧
      evalWords32 (s' 2) % p256 = Q.ZZ ∧ evalWords32 (s' 3) % p256 = Q.ZZZ ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆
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
  obtain ⟨cProl, cJalExt, cMid, cJalLut, cEpil, cRet⟩ := c23_combMadd_chks cid hcid
  let b := combBase cid
  let sp' := sp - 8#32
  have hsp'Al : isAligned .W32 sp' = true := by
    have h : sp' = sp + BitVec.ofNat 32 (2 ^ 32 - 8) := by
      dsimp only [sp']
      rw [BitVec.sub_eq_add_neg]; rfl
    rw [h]; exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)
  have hsp'Eq : sp + (-8 : Int64).toBitVec.setWidth 32 = sp' := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg]; rfl
  have hsp'4 : sp' + (4 : Int64).toBitVec.setWidth 32 = sp - 4#32 := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsp4Al : isAligned .W32 (sp - 4#32) = true := by
    rw [show sp - 4#32 = sp' + 4#32 from hsp'4.symm]; exact isAligned_w32_add hsp'Al 4 (by decide)
  have hsp'8 : sp' + (8 : Int64).toBitVec.setWidth 32 = sp := by
    dsimp only [sp']; rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have : (-(8#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32) = 0#32 := by decide
    rw [this, BitVec.add_zero]
  have h0Eq : ∀ x : BitVec 32, x + (0 : Int64).toBitVec.setWidth 32 = x := fun x => by
    change x + 0#32 = x; exact BitVec.add_zero x
  -- 1. Prologue
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (b + 25)) ∧
      (ms.data.dmem =⋆ Slots8 sp s ⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) ∧
      ms.data.regs = ks₀.data.regs.set .sp sp') (by
      unfold combMaddProlBody
      refine sl_addi (v := sp') (by rw [hsp]; exact hsp'Eq) fun r1 hr1' => ?_
      refine sl_sw (old := UInt32.ofBitVec r0Old)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hr1']; rget_simp; rw [h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hr1']; rget_simp; rw [h0Eq]; exact hsp'Al) fun d1 hd1 => ?_
      rw [show r1.get .sp + (0 : Int64).toBitVec.setWidth 32 =
        sp' by rw [hr1']; rget_simp; exact h0Eq _,
          show r1.get .ra = ra by rw [hr1']; rget_simp; exact hra] at hd1
      refine sl_sw (old := UInt32.ofBitVec r1Old)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hr1']; rget_simp; rw [hsp'4]; exact (congrFun (by ac_rfl) _).mp hd1)
        (by rw [hr1']; rget_simp; rw [hsp'4]; exact hsp4Al) fun d2 hd2 => ?_
      rw [show r1.get .sp + (4 : Int64).toBitVec.setWidth 32 =
        sp - 4#32 by rw [hr1']; rget_simp; exact hsp'4,
          show r1.get .a2 = BitVec.ofNat 32 j by rw [hr1']; rget_simp; exact ha2] at hd2
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), (congrFun
        (by ac_rfl) _).mp hd2, hr1'⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  -- 2. Call comb4c_extract
  have htgtExt : (0#32 + BitVec.ofNat 32 (2 * (b + 25))) + (-50 : Int64).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 (2 * b) := by rcases hcid with rfl | rfl <;> decide
  have hevenExt : (0#32 + BitVec.ofNat 32 (2 * b)).toNat % 2 = 0 := by
    rcases hcid with
    rfl | rfl <;> decide
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, _, hoff2⟩ :=
    step_pureJal hR1 hloc1 hpc1 cJalExt (tgtOff := 2 * b) htgtExt hevenExt
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm2])
  have hraExtEven : (0#32 + BitVec.ofNat 32 (2 * (b + 25)) + 2#32).getLsbD 0 = false := by
    rcases hcid with rfl | rfl <;> decide
  rcases hExt : comb4cExtract w0 w1 (BitVec.ofNat 32 j) with ⟨idx, mask⟩
  have hIdxLt : idx < 8 := by
    have h := comb4cExtract_idx_lt w0 w1 (BitVec.ofNat 32 j); rw [hExt] at h; exact h
  have hCallExt := comb4cExtract_io (w0 := w0) (w1 := w1) (j := BitVec.ofNat 32 j)
    (ra := 0#32 + BitVec.ofNat 32 (2 * (b + 25)) + 2#32)
    hcid hR2 hloc2 hpc2 hraExtEven
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha0)
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha1)
    (by rw [hr2]; rget_simp; rw [hr1]; rget_simp; exact ha2)
    (by rw [hr2]; rget_simp)
  rw [hExt] at hCallExt
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hdm3, ha2_3, ht2_3, hsp3, _, _, hoff3⟩ := hCallExt
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm3, hdm2])
  have hpc3' : ks3.pc = pcAt 0#32 (2 * (b + 26)) := by
    rw [hpc3]; rcases hcid with rfl | rfl <;> decide
  have hsp3' : ks3.data.regs.get .sp = sp' := by rw [hsp3, hr2]; rget_simp; rw [hr1]; rget_simp
  -- 3. Mid setup -> call lut8_cneg
  let tblAddr : BitVec 32 := if j < 8 then 0x0ab0#32 else 0x0cb0#32
  have hTblBit : 0x0ab0#32 + (((BitVec.ofNat 32 j &&& 8#32) <<< 6)) = tblAddr := by
    have : ∀ k < 16, (0x0ab0#32 : BitVec 32) + ((BitVec.ofNat 32 k &&& 8#32) <<< 6) =
        if k < 8 then 0x0ab0#32 else 0x0cb0#32 := by decide
    exact this j hjLt
  obtain ⟨c4, sh4, ks4, hE4, hR4, ⟨hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4, ht2_4⟩, _, hoff4⟩ :=
    step_pureSL hR3 hloc3 hpc3' cMid (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (b + 34)) ∧ ms.data.dmem = ks1.data.dmem ∧
      ms.data.regs.get .sp = sp' ∧ ms.data.regs.get .a0 = slotAddr sp 4 ∧
      ms.data.regs.get .a1 = tblAddr ∧ ms.data.regs.get .a2 = BitVec.ofNat 32 idx ∧
      ms.data.regs.get .t2 = mask) (by
      unfold combMaddMidBody
      have hdm3' : ks3.data.dmem = ks1.data.dmem := hdm3.trans hdm2
      refine sl_lui (v := 0x1000#32) rfl fun r1 hr1' => ?_
      refine sl_addi (v := 0x0ab0#32) (by rw [hr1']; rget_simp; decide) fun r2 hr2' => ?_
      refine sl_lw (v := BitVec.ofNat 32 j)
        (R := Slots8 sp s ⋆ Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by
          rw [hr2', hr1']; rget_simp; rw [hsp3', hsp'4, hdm3']; exact (congrFun
            (by ac_rfl) _).mp hdm1)
        (by rw [hr2', hr1']; rget_simp; rw [hsp3', hsp'4]; exact hsp4Al) fun r3 hr3' => ?_
      refine sl_andi (v := BitVec.ofNat 32 j &&& 8#32)
        (by rw [hr3']; rget_simp; rfl) fun r4 hr4' => ?_
      refine sl_slli (v := (BitVec.ofNat 32 j &&& 8#32) <<< 6) (by decide)
        (by rw [hr4']; rget_simp) fun r5 hr5' => ?_
      refine sl_add (v := tblAddr)
        (by rw [hr5', hr4', hr3', hr2']; rget_simp; exact hTblBit) fun r6 hr6' => ?_
      refine sl_addi (v := slotAddr sp 4) (by
        rw [hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; rw [hsp3']; exact sp8_add_slot sp 4)
        fun r7 hr7' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), hdm3',
        by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; exact hsp3',
        by rw [hr7']; rget_simp,
        by rw [hr7', hr6']; rget_simp,
        by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; exact ha2_3,
        by rw [hr7', hr6', hr5', hr4', hr3', hr2', hr1']; rget_simp; exact ht2_3⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hloc4 : BioLocalSramDom ks4.data.dmem := bioLocalSramDom_of_iff hloc1 (by intro a; rw [hdm4])
  have htgtLut : (0#32 + BitVec.ofNat 32 (2 * (b + 34))) +
      (if cid = 2 then (-616 : Int64) else (-688 : Int64)).toBitVec.setWidth 32 =
      0#32 + BitVec.ofNat 32 0x056c := by rcases hcid with rfl | rfl <;> decide
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
    step_pureJal hR4 hloc4 hpc4 cJalLut (tgtOff := 0x056c) htgtLut (by decide)
  have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
  have hloc5 : BioLocalSramDom ks5.data.dmem := bioLocalSramDom_of_iff hloc1
    (by intro a; rw [hdm5, hdm4])
  have hraLutEven : (0#32 + BitVec.ofNat 32 (2 * (b + 34)) + 2#32).getLsbD 0 = false := by
    rcases hcid with rfl | rfl <;> decide
  -- Focus slots 4 & 5 AND the selected entry from tblLo / tblHi
  let tblOff : Nat := if j < 8 then 684 else 812
  have htblOff : tblOff = 684 ∨ tblOff = 812 := by
    dsimp only [tblOff]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  let entry := c23CombEntry cid tblOff ⟨idx, hIdxLt⟩
  have hEntLen := c23CombEntry_len cid hcid tblOff htblOff ⟨idx, hIdxLt⟩
  have hEntYLt := c23Tbl_y_lt_p256 cid hcid tblOff htblOff ⟨idx, hIdxLt⟩
  have hTblAl : isAligned .W32 tblAddr = true := by dsimp only [tblAddr]; split <;> decide
  have hSlots45 : Slots8 sp s =
      WordsAt (slotAddr sp 4) (s 4) ⋆ WordsAt (slotAddr sp 4 + 32#32) (s 5) ⋆
      (WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆ WordsAt (sp + 64#32) (s 2) ⋆
       WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) := by
    have h160 : slotAddr sp 4 + 32#32 = sp + 160#32 := by
      dsimp only [slotAddr]; rw [BitVec.add_assoc]; rfl
    rw [h160]; dsimp only [Slots8, slotAddr]; ac_rfl
  have hTblSplit : ∃ Qtbl,
      (CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid)) =
      WordsAt (tblAddr + BitVec.ofNat 32 (64 * idx)) entry.1 ⋆
      WordsAt (tblAddr + BitVec.ofNat 32 (64 * idx) + 32#32) entry.2 ⋆ Qtbl := by
    by_cases hj8 : j < 8
    · obtain ⟨Q, hQ⟩ := combTable_extract 0x0ab0#32 (c23TblLo cid) ⟨idx, hIdxLt⟩
      refine ⟨Q ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid), ?_⟩
      simp only [tblAddr, tblOff, entry, hj8, ↓reduceIte, c23TblLo] at hQ ⊢
      rw [hQ]; ac_rfl
    · obtain ⟨Q, hQ⟩ := combTable_extract 0x0cb0#32 (c23TblHi cid) ⟨idx, hIdxLt⟩
      refine ⟨CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ Q, ?_⟩
      simp only [tblAddr, tblOff, entry, hj8, ↓reduceIte, c23TblHi] at hQ ⊢
      rw [hQ]; ac_rfl
  obtain ⟨Qtbl, hQtbl⟩ := hTblSplit
  have hdm5_lut : ks5.data.dmem =⋆ WordsAt (slotAddr sp 4) (s 4) ⋆
      WordsAt (slotAddr sp 4 + 32#32) (s 5) ⋆
      WordsAt (tblAddr + BitVec.ofNat 32 (64 * idx)) entry.1 ⋆
      WordsAt (tblAddr + BitVec.ofNat 32 (64 * idx) + 32#32) entry.2 ⋆
      ((WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆ WordsAt (sp + 64#32) (s 2) ⋆
        WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) ⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ Qtbl ⋆ R) := by
    rw [hdm5, hdm4]
    have h1 := hdm1; rw [hSlots45] at h1
    have h2 : ks1.data.dmem =⋆ (CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆
      CombTableAt 0x0cb0#32 (c23TblHi cid)) ⋆
        (WordsAt (slotAddr sp 4) (s 4) ⋆ WordsAt (slotAddr sp 4 + 32#32) (s 5) ⋆
        (WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆ WordsAt (sp + 64#32) (s 2) ⋆
         WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) ⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ R) := (congrFun (by ac_rfl) _).mp h1
    rw [hQtbl] at h2; exact (congrFun (by ac_rfl) _).mp h2
  obtain ⟨c6, sh6, ks6, resY, hE6, hR6, hpc6, hresYL, hresYE, hdm6, hsp6, _, hdom6, hoff6⟩ :=
    lut8Cneg_io (ra := 0#32 + BitVec.ofNat 32 (2 * (b + 34)) + 2#32) (negMask := mask)
      (sharedCurveImg_subimage_text hcid) hR5 hloc5 (by rw [hpc5]; decide)
      (slotAddr_aligned hspAl 4) hTblAl hraLutEven hIdxLt (hsLen 4) (hsLen 5)
      hEntLen.1 hEntLen.2 hEntYLt
      (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
      (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; exact ht2_4)
      (by rw [hr5]; rget_simp) hdm5_lut
  have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
  have hloc6 := bioLocalSramDom_of_iff hloc5 hdom6
  -- 4. Fall straight into sl_xyzz_madd (17 steps!)
  let sMid := slotsUpdate (slotsUpdate s 4 entry.1) 5 resY
  have hsMidLen : ∀ i : Fin 8, (sMid i).length = 8 := fun i => by
    dsimp only [sMid, slotsUpdate]
    by_cases h5 : i = 5
    · simp [h5, hresYL]
    · by_cases h4 : i = 4
      · simp [h4]; exact hEntLen.1
      · simp [h5, h4, hsLen i]
  have hdm6_sl : ks6.data.dmem =⋆ Slots8 sp sMid ⋆
      Eq ((UInt32.ofBitVec ra).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At (sp - 4#32)) ⋆
      Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      (CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R) := by
    have hS45 : Slots8 sp sMid =
        WordsAt (slotAddr sp 4) entry.1 ⋆ WordsAt (slotAddr sp 4 + 32#32) resY ⋆
        (WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆ WordsAt (sp + 64#32) (s 2) ⋆
         WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) :=
           by
      have h160 : slotAddr sp 4 + 32#32 = sp + 160#32 := by
        dsimp only [slotAddr]
        rw [BitVec.add_assoc]; rfl
      rw [h160]; simp only [Slots8, sMid, slotsUpdate, slotAddr, Fin.reduceEq, ↓reduceIte]; ac_rfl
    rw [hS45]
    have h2 : ks6.data.dmem =⋆ (WordsAt (tblAddr + BitVec.ofNat 32 (64 * idx)) entry.1 ⋆
        WordsAt (tblAddr + BitVec.ofNat 32 (64 * idx) + 32#32) entry.2 ⋆ Qtbl) ⋆
        (WordsAt (slotAddr sp 4) entry.1 ⋆ WordsAt (slotAddr sp 4 + 32#32) resY ⋆
        (WordsAt sp (s 0) ⋆ WordsAt (sp + 32#32) (s 1) ⋆ WordsAt (sp + 64#32) (s 2) ⋆
         WordsAt (sp + 96#32) (s 3) ⋆ WordsAt (sp + 192#32) (s 6) ⋆ WordsAt (sp + 224#32) (s 7)) ⋆
        Eq ((UInt32.ofBitVec ra).At sp') ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆ R) := (congrFun (by ac_rfl) _).mp hdm6
    rw [← hQtbl] at h2; exact (congrFun (by ac_rfl) _).mp h2
  have hpc6' : ks6.pc = pcAt 0#32 (2 * (b + 35)) := by
    rw [hpc6]
    rcases hcid with rfl | rfl <;> decide
  obtain ⟨c7, sh7, ks7, s', m0', m1', m2', rawOps, hE7, hR7, hpc7, hs'Len, hs'Mod, hsp7, hdm7,
    hf7, hf7o, hev7, hfl7, hdom7, hoff7⟩ :=
    slSteps_io hcid (b + 35) slMaddSteps hR6 hloc6 hpc6' (c23_slMadd_ok cid hcid)
      (by rw [slMaddSteps_end]; rcases hcid with rfl | rfl <;> decide)
      hspAl hslotNe0 hsMidLen (by rw [hsp6, hr5]; rget_simp; exact hsp4)
      (fun st _ h => by simp [slMaddSteps] at h; rw [← h.1]; trivial)
      slMaddSteps_validChain hdm6_sl
        (by rw [hsh6f, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f]; exact hfEmpty)
  rw [slMaddSteps_end] at hpc7
  have hloc7 := bioLocalSramDom_of_iff hloc6 hdom7
  -- 5. Epilogue + ret
  obtain ⟨c8, sh8, ks8, hE8, hR8, ⟨hpc8, hdm8, hsp8, hra8⟩, _, hoff8⟩ :=
    step_pureSL hR7 hloc7 hpc7 cEpil (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * (b + 99)) ∧ ms.data.dmem = ks7.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      unfold combMaddEpilBody
      refine sl_lw (v := ra)
        (R := Slots8 sp s' ⋆ Eq ((UInt32.ofBitVec (BitVec.ofNat 32 j)).At (sp - 4#32)) ⋆
          Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
          CombTableAt 0x0ab0#32 (c23TblLo cid) ⋆ CombTableAt 0x0cb0#32 (c23TblHi cid) ⋆ R)
        (by rw [hsp7, h0Eq]; exact (congrFun (by ac_rfl) _).mp hdm7)
        (by rw [hsp7, h0Eq]; exact hsp'Al) fun r1 hr1' => ?_
      refine sl_addi (v := sp) (by rw [hr1']; rget_simp; rw [hsp7]; exact hsp'8) fun r2 hr2' => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_cb (by omega), rfl,
        by rw [hr2']; rget_simp, by rw [hr2', hr1']; rget_simp⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨hsh8f, hsh8e, hsh8fl⟩ := coreIoExec_comm_nil hE8
  have hloc8 : BioLocalSramDom ks8.data.dmem := bioLocalSramDom_of_iff hloc7 (by intro a; rw [hdm8])
  obtain ⟨c9, sh9, ks9, hE9, hR9, hpc9, hd9, _, hoff9⟩ :=
    step_pureJr hR8 hloc8 hpc8 cRet hra8 hraEven
  have ⟨hsh9f, hsh9e, hsh9fl⟩ := coreIoExec_comm_nil hE9
  -- Connect s' 0..3 to xyzzMaddMont
  have hMadd := evalBcMod_slMadd (fun i => evalWords32 (sMid i) % p256)
  have hSM : evalWords32 (sMid 0) % p256 = evalWords32 (s 0) % p256 ∧
      evalWords32 (sMid 1) % p256 = evalWords32 (s 1) % p256 ∧
      evalWords32 (sMid 2) % p256 = evalWords32 (s 2) % p256 ∧
      evalWords32 (sMid 3) % p256 = evalWords32 (s 3) % p256 ∧
      evalWords32 (sMid 4) % p256 = (combLookupMont cid w0 w1 j).1 ∧
      evalWords32 (sMid 5) % p256 = (combLookupMont cid w0 w1 j).2 := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [sMid, slotsUpdate, Fin.reduceEq, ↓reduceIte, combLookupMont, hExt, entry, tblOff]
      split <;> rfl
    · simp only [sMid, slotsUpdate, ↓reduceIte, combLookupMont, hExt, hresYE, entry, tblOff]
      split <;> rfl
  simp only [Nat.mod_mod, hSM.1, hSM.2.1, hSM.2.2.1, hSM.2.2.2.1, hSM.2.2.2.2.1,
    hSM.2.2.2.2.2] at hMadd
  have hMod1 : (combLookupMont cid w0 w1 j).1 % p256 = (combLookupMont cid w0 w1 j).1 := by
    simp only [combLookupMont, Nat.mod_mod]
  have hMod2 : (combLookupMont cid w0 w1 j).2 % p256 = (combLookupMont cid w0 w1 j).2 := by
    simp only [combLookupMont, Nat.mod_mod]
  rw [hMod1, hMod2] at hMadd
  have hf9 : (sh9.fifos.get cid).entries = [] := by rw [hsh9f, hsh8f]; exact hf7
  have hf9o : ∀ f : FifoId, f ≠ cid → sh9.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hsh9f, hsh8f, hf7o f hf, hsh6f, hsh5f, hsh4f, hsh3f, hsh2f, hsh1f]
  have hev9 : sh9.eventBits = shared₀.eventBits := by
    rw [hsh9e, hsh8e, hev7, hsh6e, hsh5e, hsh4e, hsh3e, hsh2e, hsh1e]
  have hfl9 : sh9.filter = shared₀.filter := by
    rw [hsh9fl, hsh8fl, hfl7, hsh6fl, hsh5fl, hsh4fl, hsh3fl, hsh2fl, hsh1fl]
  have hExecRaw := coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilL
    (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3) hE4) hE5) hE6) hE7) hE8) hE9
  have hPcs : (((((((blockPcs 0#32 (2 * (combBase cid + 22)) combMaddProlBody ++
      [BitVec.ofNat 32 (2 * (b + 25))]) ++ combExtractPcs cid) ++
      blockPcs 0#32 (2 * (b + 26)) combMaddMidBody) ++ [BitVec.ofNat 32 (2 * (b + 34))]) ++
      lut8CnegPcs) ++ slStepsPcs (b + 35) slMaddSteps) ++
      blockPcs 0#32 (2 * (combBase cid + 97)) combMaddEpilBody) ++
        [BitVec.ofNat 32 (2 * (b + 99))] =
      combMaddStepPcs cid := by simp only [combMaddStepPcs, b, List.append_assoc]
  have hdomAll : ∀ a, a ∈ ks9.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by
    rw [hd9, hdm8, hdom7 a, hdom6 a, hdm5, hdm4, hdom1 a]
  have hoffAll : bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh9 := by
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
    have f7 : sh7.filter = shared₀.filter := by rw [hfl7, f6]
    have d6 : ∀ a, a ∈ ks6.data.dmem ↔ a ∈ ks₀.data.dmem := fun a =>
      by rw [hdom6 a, hdm5, hdm4, hdom1 a]
    have d7 : ∀ a, a ∈ ks7.data.dmem ↔ a ∈ ks₀.data.dmem := fun a => by rw [hdom7 a, d6 a]
    exact htr (fun a => by rw [hdm8, d7 a]) (by rw [hsh8fl, f7])
      (htr d7 f7 (htr d6 f6 (htr (fun a => by rw [hdm5, hdm4, hdom1 a]) f5
        (htr (fun a => by rw [hdm4, hdom1 a]) f4 (htr (fun a => by rw [hdm3, hdm2, hdom1 a]) f3
          (htr (fun a => by rw [hdm2, hdom1 a]) f2 (htr hdom1 hsh1fl hoff1 hoff2) hoff3)
          hoff4) hoff5) hoff6) hoff7) hoff8) hoff9
  exact ⟨c9, sh9, ks9, s', ra, BitVec.ofNat 32 j, m0', m1', m2', (sh9.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (hExecRaw clks (by rw [hPcs]; exact hlen)) hPcs)
      hfEmpty hf9 hf9o hev9 hfl9,
    hR9, hpc9, hs'Len, (hs'Mod 0).trans hMadd.1, (hs'Mod 1).trans hMadd.2.1,
    (hs'Mod 2).trans hMadd.2.2.1, (hs'Mod 3).trans hMadd.2.2.2,
    by rw [hd9]; exact hsp8, by rw [hd9]; exact hra8,
    by rw [hd9, hdm8]; exact (congrFun (by ac_rfl) _).mp hdm7,
    hf9, hf9o, hev9, hfl9, hdomAll, hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
