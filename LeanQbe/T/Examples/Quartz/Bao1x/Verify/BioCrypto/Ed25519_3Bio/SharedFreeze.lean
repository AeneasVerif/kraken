/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.EdwardsMath
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.SharedFieldMulCerts

/-!
# Core 0 Canonical Reduction `fe_freeze` (`Ed25519_3Bio.SharedFreeze`)

Zero-Kraken-TCB verified `CoreIoExec` specification of Core 0's compact 32B-stack canonical
reduction `fe_freeze` (`0x0472 -> ret`) and its shared carry-propagation helper `.Lfrz_add`
(`0x0458 -> ret`), proving exact bit-for-bit equality with `feFreeze8` and exact canonical value
`limbs32Val out = limbs32Val xs % p25519`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (readWords readWords_length readWords_getElem imemAgreeOutside imemAgreeOutside_writeWord
   readWords_eq_of_agreeOutside)
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency (limbs32Val)
open LeanQbe.T.Examples.Crypto.Ed25519 (p25519)

@[expose] public section

/-! ## 1. Exact Pure-PC IO Traces for `.Lfrz_add` & `fe_freeze` (Core 0) -/

/-- Exact IO trace of Core 0's `.Lfrz_add` (`0x0458 -> ret`). -/
noncomputable def frzAddTr : List (BitVec 32 × BioIoOp) :=
  let body := [0x45c, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46c, 0x46e]
  pureOffsTrace 0 ([0x458, 0x45a] ++ (List.replicate 8 body).flatten ++ [0x470])

/-- Exact IO trace of Core 0's `fe_freeze` (`0x0472 -> ret`). -/
noncomputable def feFreezeTr : List (BitVec 32 × BioIoOp) :=
  let selBody := [0x4a2, 0x4a4, 0x4a6, 0x4a8, 0x4ac, 0x4ae, 0x4b0, 0x4b2, 0x4b4, 0x4b6]
  pureOffsTrace 0 [0x472, 0x474, 0x476, 0x478, 0x47c, 0x47e, 0x480, 0x482, 0x484, 0x488, 0x48a] ++
  frzAddTr ++
  pureOffsTrace 0 [0x48c, 0x48e, 0x490] ++
  frzAddTr ++
  pureOffsTrace 0 ([0x492, 0x496, 0x498, 0x49a, 0x49c, 0x49e, 0x4a0] ++
    (List.replicate 8 selBody).flatten ++ [0x4b8, 0x4ba, 0x4bc])

end

/-! ## 2. Private Decode Certificates & Helpers (Core 0) -/

private abbrev c0Fin : Fin 3 := ⟨0, by decide⟩

private noncomputable def frzAddInitOps : List (Nat × MiniOp × Nat) :=
  [(0x458, .bin .add .x11 .x0 .x10, 2),
   (0x45a, .imm .addi .x15 .x0 8, 2)]

private noncomputable def frzAddBodyOps : List (Nat × MiniOp × Nat) :=
  [(0x45c, .lw .x13 .x11 0, 2),
   (0x45e, .bin .add .x14 .x13 .x5, 4),
   (0x462, .bin .sltu .x5 .x14 .x5, 4),
   (0x466, .sw .x14 .x12 0, 2),
   (0x468, .imm .addi .x11 .x11 4, 2),
   (0x46a, .imm .addi .x12 .x12 4, 2),
   (0x46c, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def frzProlOps : List (Nat × MiniOp × Nat) :=
  [(0x472, .imm .addi .x2 .x2 (-32), 2),
   (0x474, .bin .add .x26 .x0 .x1, 2),
   (0x476, .lw .x15 .x10 28, 2),
   (0x478, .imm .srli .x5 .x15 31, 4),
   (0x47c, .imm .slli .x15 .x15 1, 2),
   (0x47e, .imm .srli .x15 .x15 1, 2),
   (0x480, .sw .x15 .x10 28, 2),
   (0x482, .imm .addi .x6 .x0 19, 2),
   (0x484, .bin .mul .x5 .x5 .x6, 4),
   (0x488, .bin .add .x12 .x0 .x10, 2)]

private noncomputable def frzMid1Ops : List (Nat × MiniOp × Nat) :=
  [(0x48c, .imm .addi .x5 .x0 19, 2),
   (0x48e, .bin .add .x12 .x0 .x2, 2)]

private noncomputable def frzMid2Ops : List (Nat × MiniOp × Nat) :=
  [(0x492, .imm .srai .x5 .x14 31, 4),
   (0x496, .imm .slli .x14 .x14 1, 2),
   (0x498, .imm .srli .x14 .x14 1, 2),
   (0x49a, .sw .x14 .x2 28, 2),
   (0x49c, .bin .add .x11 .x0 .x10, 2),
   (0x49e, .bin .add .x12 .x0 .x2, 2),
   (0x4a0, .imm .addi .x15 .x0 8, 2)]

private noncomputable def frzSelBodyOps : List (Nat × MiniOp × Nat) :=
  [(0x4a2, .lw .x13 .x11 0, 2),
   (0x4a4, .lw .x14 .x12 0, 2),
   (0x4a6, .bin .xor .x14 .x14 .x13, 2),
   (0x4a8, .bin .and .x14 .x14 .x5, 4),
   (0x4ac, .bin .xor .x13 .x13 .x14, 2),
   (0x4ae, .sw .x13 .x11 0, 2),
   (0x4b0, .imm .addi .x11 .x11 4, 2),
   (0x4b2, .imm .addi .x12 .x12 4, 2),
   (0x4b4, .imm .addi .x15 .x15 (-1), 2)]

private noncomputable def frzEpiOps : List (Nat × MiniOp × Nat) :=
  [(0x4b8, .bin .add .x1 .x0 .x26, 2),
   (0x4ba, .imm .addi .x2 .x2 32, 2)]

private theorem dec_frzAddInit : decodeSLBlock c0Fin 0x458 2 = some frzAddInitOps := by
  decide +kernel
private theorem dec_frzAddBody : decodeSLBlock c0Fin 0x45c 7 = some frzAddBodyOps := by
  decide +kernel
private theorem chk_frzAddBne : checkBranchAt c0Fin 0x46e 1 .x15 .x0 (-18) 2 = true := by
  decide +kernel
private theorem chk_frzAddRet : checkRetAt c0Fin 0x470 = true := by decide +kernel
private theorem dec_frzProl : decodeSLBlock c0Fin 0x472 10 = some frzProlOps := by decide +kernel
private theorem chk_frzJal1 : checkJalAt c0Fin 0x48a .x1 (-50) 2 = true := by decide +kernel
private theorem dec_frzMid1 : decodeSLBlock c0Fin 0x48c 2 = some frzMid1Ops := by decide +kernel
private theorem chk_frzJal2 : checkJalAt c0Fin 0x490 .x1 (-56) 2 = true := by decide +kernel
private theorem dec_frzMid2 : decodeSLBlock c0Fin 0x492 7 = some frzMid2Ops := by decide +kernel
private theorem dec_frzSelBody : decodeSLBlock c0Fin 0x4a2 9 = some frzSelBodyOps := by
  decide +kernel
private theorem chk_frzSelBne : checkBranchAt c0Fin 0x4b6 1 .x15 .x0 (-20) 2 = true := by
  decide +kernel
private theorem dec_frzEpi : decodeSLBlock c0Fin 0x4b8 2 = some frzEpiOps := by decide +kernel
private theorem chk_frzRet : checkRetAt c0Fin 0x4bc = true := by decide +kernel

private theorem bv32_ofNat_succ_add_neg1 (k : Nat) (_hk : k < 2 ^ 32 - 1) :
    BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = BitVec.ofNat 32 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem freezePass1_length (xs : List (BitVec 32)) (cin : BitVec 32) :
    (freezePass1 xs cin).1.length = xs.length := by
  induction xs generalizing cin with
  | nil => rfl
  | cons _ _ ih => simp only [freezePass1, List.length_cons, ih]

private theorem freezePass1_append_one (xs : List (BitVec 32)) (x cin : BitVec 32) :
    (freezePass1 (xs ++ [x]) cin).1 =
      (freezePass1 xs cin).1 ++ [x + (freezePass1 xs cin).2] := by
  induction xs generalizing cin with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, freezePass1]
    exact congrArg ((a + cin) :: ·) (ih _)

private theorem feFreeze8_eq_twoPass (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    let hi7 := (a7 <<< 1).ushiftRight 1
    let p1 := (freezePass1 [a0, a1, a2, a3, a4, a5, a6, hi7] (a7.ushiftRight 31 * 19#32)).1
    let p2raw := (freezePass1 p1 19#32).1
    let last := p2raw.getD 7 0#32
    let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
    List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& last.sshiftRight 31)) p1 p2 =
      feFreeze8 [a0, a1, a2, a3, a4, a5, a6, a7] := by
  intro hi7 p1 p2raw last p2
  have hp1 : p1 = (freezePass1 [a0, a1, a2, a3, a4, a5, a6] (a7.ushiftRight 31 * 19#32)).1 ++
      [hi7 + (freezePass1 [a0, a1, a2, a3, a4, a5, a6] (a7.ushiftRight 31 * 19#32)).2] :=
    freezePass1_append_one [a0, a1, a2, a3, a4, a5, a6] hi7 (a7.ushiftRight 31 * 19#32)
  unfold feFreeze8
  dsimp only
  rw [← hp1]

private theorem readWords_take7_eq (im : Imem) (base : BitVec 32) :
    (readWords im base 8).take 7 = readWords im base 7 := rfl

private theorem readWords_writeWord_at7 (im : Imem) (base v : BitVec 32)
    (halign : base.toNat % 4 = 0) (hlt : base.toNat + 32 ≤ 0x1000) :
    readWords (im.writeWord ((base + 28#32).extractLsb' 2 10) v) base 8 =
      (readWords im base 8).take 7 ++ [v] := by
  have hAg : imemAgreeOutside im (im.writeWord ((base + 28#32).extractLsb' 2 10) v)
      (base.toNat / 4 + 7) (base.toNat / 4 + 8) := by
    have hto : (base + 28#32).toNat = base.toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact imemAgreeOutside_writeWord
      (by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
        omega)
      (by
        simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
        omega)
      v
  have h7 : readWords (im.writeWord ((base + 28#32).extractLsb' 2 10) v) base 7 =
      readWords im base 7 :=
    readWords_eq_of_agreeOutside hAg (by omega) halign (.inl (by omega))
  have hSplit : ∀ m : Imem,
      readWords m base 8 = readWords m base 7 ++ [m.readWord ((base + 28#32).extractLsb' 2 10)] :=
        by
    intro m
    have h28 : base + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = base + 28#32 := by
      simp only [BitVec.add_assoc]
      congr 1
    simp only [readWords, List.cons_append, List.nil_append, h28]
  rw [hSplit, h7, WordMem.readWord_writeWord_same, readWords_take7_eq]

private theorem readWord_at7_of_readWords {im : Imem} {base : BitVec 32}
    {a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32}
    (h : readWords im base 8 = [a0, a1, a2, a3, a4, a5, a6, a7]) :
    im.readWord ((base + 28#32).extractLsb' 2 10) = a7 := by
  have h28 : base + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = base + 28#32 := by
    simp only [BitVec.add_assoc]
    congr 1
  have := congrArg (fun l => l.getD 7 0#32) h
  simpa [readWords, h28] using this

private theorem frzAddLoop_exec :
    ∀ (n : Nat), 1 ≤ n → n ≤ 8 → ∀ (st : BioCoreState) (im : Imem)
      (xs : List (BitVec 32)),
      xs.length = n →
      isLocalWordRange st.regs.X11 n →
      isCoreStackRange c0Fin st.regs.X12 n →
      (st.regs.X11 = st.regs.X12 ∨ rangesDisjoint st.regs.X11 (4 * n) st.regs.X12 (4 * n)) →
      readWords im st.regs.X11 n = xs →
      coreImemLoaded c0Fin im →
      st.trapped = false → st.pendingWb = none →
      st.pc = 0x45c#32 →
      st.regs.X15 = BitVec.ofNat 32 n →
      let fp := freezePass1 xs st.regs.X5
      CoreIoExec (activeCoreId c0Fin)
        (pureOffsTrace 0 (List.replicate n
          [0x45c, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46c, 0x46e]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X12 fp.1 ∧
          coreImemLoaded c0Fin m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x470#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
          s.regs.X4 = st.regs.X4 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
          s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask ∧
          s.regs.X5 = fp.2 ∧ s.regs.X14 = fp.1.getD (n - 1) 0#32) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro hn hn8 st im xs hxsLen hSrc hDst hRel hRead hload hnt hnp hpc hcnt
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only [isLocalWordRange, isCoreStackRange, rangesDisjoint] at hSrc hDst hRel hRead
    dsimp only at hnt hnp hpc hcnt ⊢
    rcases hSrc with ⟨hSrcAl, hSrcHi⟩
    rcases hDst with ⟨hDstLo, hDstAl, hDstHi⟩
    subst tr
    subst pwb
    subst hpc
    rcases xs with _ | ⟨x, rest⟩
    · cases hxsLen
    simp only [readWords, List.cons.injEq] at hRead
    rcases hRead with ⟨hx0, hRestRead⟩
    have hSrc0 : isLocalWordAddr r11 := ⟨by omega, hSrcAl⟩
    have hDst0 : isCoreStackAddr c0Fin r12 := ⟨hDstLo, by omega, hDstAl⟩
    let st0 : BioCoreState :=
      ⟨0x45c#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, false, none⟩
    have hBlk := coreIoExec_of_slBlock c0Fin 0x45c 7 frzAddBodyOps st0 im [] dec_frzAddBody
      hload rfl rfl rfl
      (by
        dsimp only [st0, frzAddBodyOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
        simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero]
        exact ⟨hSrc0, trivial, trivial, hDst0, trivial, trivial, trivial, trivial⟩)
    dsimp only at hBlk
    rw [evalSLBlock_trace_pure frzAddBodyOps st0 im [] rfl] at hBlk
    have hTrStep :
        pureOffsTrace 0 (List.replicate (k + 1)
          [0x45c, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46c, 0x46e]).flatten =
        (frzAddBodyOps.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
        ([(0x46e#32, .pure)] ++
          pureOffsTrace 0 (List.replicate k
            [0x45c, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46c, 0x46e]).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace, frzAddBodyOps,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]
    rw [hTrStep]
    refine hBlk.bind fun s1 m1 h1 => ?_
    rcases h1 with ⟨hs1, hm1, hld1, hnt1, hnp1⟩
    dsimp only [st0, frzAddBodyOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
      BitVec.add_zero, hx0] at hs1 hm1
    have hpc1 : s1.pc = 0x46e#32 := by
      rw [hs1]
      dsimp only
      decide
    have hBr := coreIoExec_branch c0Fin 0x46e 1 .x15 .x0 (-18) 2 0x45c#32 0x470#32
      s1 m1 chk_frzAddBne (by decide) (by decide) hld1 hnt1 hnp1 hpc1
    refine hBr.bind fun s2 m2 h2 => ?_
    rcases h2 with ⟨hs2, hm2, hld2, hnt2, hnp2⟩
    have hcntSub : r15 + 0xffffffff#32 = BitVec.ofNat 32 k := by
      rw [hcnt]
      exact bv32_ofNat_succ_add_neg1 k (by omega)
    have hs2' : s2 =
        ⟨if (BitVec.ofNat 32 k != 0#32) = true then 0x45c#32 else 0x470#32,
         ⟨r1, r2, r3, r4, if (x + r5).ult r5 then 1#32 else 0#32, r6, r7, r8, r9, r10,
          r11 + 4#32, r12 + 4#32, x, x + r5, BitVec.ofNat 32 k⟩,
         r26, r27, false, none⟩ := by
      rw [hs2, hs1]
      dsimp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
      rw [hcntSub]
      rfl
    have hm2' : m2 = im.writeWord (r12.extractLsb' 2 10) (x + r5) := hm2.trans hm1
    cases k with
    | zero =>
      cases rest with
      | cons _ _ => simp at hxsLen
      | nil =>
        have hs2z : s2 =
            ⟨0x470#32,
             ⟨r1, r2, r3, r4, if (x + r5).ult r5 then 1#32 else 0#32, r6, r7, r8, r9, r10,
              r11 + 4#32, r12 + 4#32, x, x + r5, BitVec.ofNat 32 0⟩,
             r26, r27, false, none⟩ := by
          simpa only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
            ↓reduceIte] using hs2'
        refine .nil fun s m h => ?_
        rcases h with ⟨rfl, rfl⟩
        refine ⟨hm2', hld2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          rw [hs2z]
        all_goals rfl
    | succ k' =>
      have hne0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hSrc4 : (r11 + 4#32).toNat = r11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hDst4 : (r12 + 4#32).toNat = r12.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hRel' : r11 + 4#32 = r12 + 4#32 ∨
          rangesDisjoint (r11 + 4#32) (4 * (k' + 1)) (r12 + 4#32) (4 * (k' + 1)) := by
        rcases hRel with heq | hdisj
        · left
          rw [heq]
        · right
          rcases hdisj with hd | hd
          · left
            omega
          · right
            omega
      have hRead' : readWords m2 (r11 + 4#32) (k' + 1) = rest := by
        rw [hm2, hm1, ← hRestRead]
        apply readWords_eq_of_agreeOutside
          (lo := r12.toNat / 4) (hi := r12.toNat / 4 + 1)
        · exact imemAgreeOutside_writeWord
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            (by
              simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
              omega)
            _
        · omega
        · omega
        · rcases hRel with heq | hdisj
          · right
            rw [heq]
            omega
          · rcases hdisj with hd | hd
            · left
              omega
            · right
              omega
      have hs2Pc : s2.pc = 0x45c#32 := by
        rw [hs2']
        dsimp only
        rw [hne0]
        rfl
      have hs2Regs : s2.regs.X11 = r11 + 4#32 ∧ s2.regs.X12 = r12 + 4#32 ∧
          s2.regs.X15 = BitVec.ofNat 32 (k' + 1) := by
        rw [hs2']
        exact ⟨rfl, rfl, rfl⟩
      have hRec := ih (by omega) (by omega) s2 m2 rest (by simpa using hxsLen)
        (by
          rw [hs2Regs.1]
          exact ⟨by omega, by omega⟩)
        (by
          rw [hs2Regs.2.1]
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [hs2Regs.1, hs2Regs.2.1]
          exact hRel')
        (by
          rw [hs2Regs.1]
          exact hRead')
        hld2 hnt2 hnp2 hs2Pc hs2Regs.2.2
      refine hRec.conseq (fun _ _ h => h) fun s m hm => ?_
      rcases hm with ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h6, h7, h8, h9, h10,
        h26, h27, h5, h14⟩
      rw [hm2'] at hmW
      rw [hs2'] at hmW h1 h2 h3 h4 h6 h7 h8 h9 h10 h26 h27 h5 h14
      dsimp only at hmW h1 h2 h3 h4 h6 h7 h8 h9 h10 h26 h27 h5 h14
      simp only [freezePass1, writeWords]
      exact ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h6, h7, h8, h9, h10, h26, h27, h5,
        by simpa [Nat.succ_sub_one] using h14⟩

private theorem frzSelLoop_exec :
    ∀ (n : Nat), 1 ≤ n → n ≤ 8 → ∀ (st : BioCoreState) (im : Imem)
      (xs ys : List (BitVec 32)),
      xs.length = n → ys.length = n →
      isCoreStackRange c0Fin st.regs.X11 n →
      isLocalWordRange st.regs.X12 n →
      rangesDisjoint st.regs.X11 (4 * n) st.regs.X12 (4 * n) →
      readWords im st.regs.X11 n = xs →
      readWords im st.regs.X12 n = ys →
      coreImemLoaded c0Fin im →
      st.trapped = false → st.pendingWb = none →
      st.pc = 0x4a2#32 →
      st.regs.X15 = BitVec.ofNat 32 n →
      CoreIoExec (activeCoreId c0Fin)
        (pureOffsTrace 0 (List.replicate n
          [0x4a2, 0x4a4, 0x4a6, 0x4a8, 0x4ac, 0x4ae, 0x4b0, 0x4b2, 0x4b4, 0x4b6]).flatten)
        (fun s m => s = st ∧ m = im)
        (fun s m =>
          m = writeWords im st.regs.X11
            (List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& st.regs.X5)) xs ys) ∧
          coreImemLoaded c0Fin m ∧ s.trapped = false ∧ s.pendingWb = none ∧
          s.pc = 0x4b8#32 ∧
          s.regs.X1 = st.regs.X1 ∧ s.regs.X2 = st.regs.X2 ∧ s.regs.X3 = st.regs.X3 ∧
          s.regs.X4 = st.regs.X4 ∧ s.regs.X6 = st.regs.X6 ∧ s.regs.X7 = st.regs.X7 ∧
          s.regs.X8 = st.regs.X8 ∧ s.regs.X9 = st.regs.X9 ∧ s.regs.X10 = st.regs.X10 ∧
          s.gpioMask = st.gpioMask ∧ s.eventMask = st.eventMask) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ k ih =>
    intro hn hn8 st im xs ys hxsLen hysLen hDst hSrc hDisj hReadX hReadY hload hnt hnp hpc hcnt
    rcases st with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, tr, pwb⟩
    dsimp only [isCoreStackRange, isLocalWordRange, rangesDisjoint] at hDst hSrc hDisj
    dsimp only at hReadX hReadY hnt hnp hpc hcnt ⊢
    rcases hDst with ⟨hDstLo, hDstAl, hDstHi⟩
    rcases hSrc with ⟨hSrcAl, hSrcHi⟩
    subst tr
    subst pwb
    subst hpc
    rcases xs with _ | ⟨x, xr⟩
    · cases hxsLen
    rcases ys with _ | ⟨y, yr⟩
    · cases hysLen
    simp only [readWords, List.cons.injEq] at hReadX hReadY
    rcases hReadX with ⟨hx0, hXrRead⟩
    rcases hReadY with ⟨hy0, hYrRead⟩
    have hDst0 : isCoreStackAddr c0Fin r11 := ⟨hDstLo, by omega, hDstAl⟩
    have hSrc0 : isLocalWordAddr r12 := ⟨by omega, hSrcAl⟩
    let st0 : BioCoreState :=
      ⟨0x4a2#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
        r26, r27, false, none⟩
    have hBlk := coreIoExec_of_slBlock c0Fin 0x4a2 9 frzSelBodyOps st0 im [] dec_frzSelBody
      hload rfl rfl rfl
      (by
        dsimp only [st0, frzSelBodyOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
          X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
        simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide, BitVec.add_zero]
        exact ⟨⟨hDst0.2.1, hDst0.2.2⟩, hSrc0, trivial, trivial, trivial, hDst0,
          trivial, trivial, trivial, trivial⟩)
    dsimp only at hBlk
    rw [evalSLBlock_trace_pure frzSelBodyOps st0 im [] rfl] at hBlk
    have hTrStep :
        pureOffsTrace 0 (List.replicate (k + 1)
          [0x4a2, 0x4a4, 0x4a6, 0x4a8, 0x4ac, 0x4ae, 0x4b0, 0x4b2, 0x4b4, 0x4b6]).flatten =
        (frzSelBodyOps.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
        ([(0x4b6#32, .pure)] ++
          pureOffsTrace 0 (List.replicate k
            [0x4a2, 0x4a4, 0x4a6, 0x4a8, 0x4ac, 0x4ae, 0x4b0, 0x4b2, 0x4b4, 0x4b6]).flatten) := by
      simp only [List.replicate_succ, List.flatten_cons, pureOffsTrace, frzSelBodyOps,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]
    rw [hTrStep]
    refine hBlk.bind fun s1 m1 h1 => ?_
    rcases h1 with ⟨hs1, hm1, hld1, hnt1, hnp1⟩
    dsimp only [st0, frzSelBodyOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
      X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 by decide,
      show (4 : Int64).toBitVec.setWidth 32 = 4#32 by decide,
      show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 by decide,
      BitVec.add_zero, hx0, hy0] at hs1 hm1
    have hpc1 : s1.pc = 0x4b6#32 := by
      rw [hs1]
      dsimp only
      decide
    have hBr := coreIoExec_branch c0Fin 0x4b6 1 .x15 .x0 (-20) 2 0x4a2#32 0x4b8#32
      s1 m1 chk_frzSelBne (by decide) (by decide) hld1 hnt1 hnp1 hpc1
    refine hBr.bind fun s2 m2 h2 => ?_
    rcases h2 with ⟨hs2, hm2, hld2, hnt2, hnp2⟩
    have hcntSub : r15 + 0xffffffff#32 = BitVec.ofNat 32 k := by
      rw [hcnt]
      exact bv32_ofNat_succ_add_neg1 k (by omega)
    have hs2' : s2 =
        ⟨if (BitVec.ofNat 32 k != 0#32) = true then 0x4a2#32 else 0x4b8#32,
         ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
          r11 + 4#32, r12 + 4#32, x ^^^ ((y ^^^ x) &&& r5), (y ^^^ x) &&& r5, BitVec.ofNat 32 k⟩,
         r26, r27, false, none⟩ := by
      rw [hs2, hs1]
      dsimp only [branchTaken, X25519_1Bio.getSReg, BioRegs.get]
      rw [hcntSub]
      rfl
    have hm2' : m2 = im.writeWord (r11.extractLsb' 2 10) (x ^^^ ((y ^^^ x) &&& r5)) := hm2.trans hm1
    cases k with
    | zero =>
      cases xr with
      | cons _ _ => simp at hxsLen
      | nil =>
        cases yr with
        | cons _ _ => simp at hysLen
        | nil =>
          have hs2z : s2 =
              ⟨0x4b8#32,
               ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
                r11 + 4#32, r12 + 4#32, x ^^^ ((y ^^^ x) &&& r5), (y ^^^ x) &&& r5,
                BitVec.ofNat 32 0⟩,
               r26, r27, false, none⟩ := by
            simpa only [show (BitVec.ofNat 32 0 != 0#32) = false by decide, Bool.false_eq_true,
              ↓reduceIte] using hs2'
          refine .nil fun s m h => ?_
          rcases h with ⟨rfl, rfl⟩
          refine ⟨hm2', hld2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            rw [hs2z]
    | succ k' =>
      have hne0 : (BitVec.ofNat 32 (k' + 1) != 0#32) = true := by
        simp only [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hDst4 : (r11 + 4#32).toNat = r11.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hSrc4 : (r12 + 4#32).toNat = r12.toNat + 4 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hAg : imemAgreeOutside im m2 (r11.toNat / 4) (r11.toNat / 4 + 1) := by
        rw [hm2, hm1]
        exact imemAgreeOutside_writeWord
          (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
            omega)
          (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
            omega) _
      have hReadX' : readWords m2 (r11 + 4#32) (k' + 1) = xr := by
        rw [← hXrRead]
        exact readWords_eq_of_agreeOutside hAg (by omega) (by omega) (.inr (by omega))
      have hReadY' : readWords m2 (r12 + 4#32) (k' + 1) = yr := by
        rw [← hYrRead]
        exact readWords_eq_of_agreeOutside hAg (by omega) (by omega)
          (hDisj.elim (fun hd => .inr (by omega)) (fun hd => .inl (by omega)))
      have hs2Pc : s2.pc = 0x4a2#32 := by
        rw [hs2']
        dsimp only
        rw [hne0]
        rfl
      have hs2Regs : s2.regs.X11 = r11 + 4#32 ∧ s2.regs.X12 = r12 + 4#32 ∧
          s2.regs.X15 = BitVec.ofNat 32 (k' + 1) := by
        rw [hs2']
        exact ⟨rfl, rfl, rfl⟩
      have hRec := ih (by omega) (by omega) s2 m2 xr yr (by simpa using hxsLen)
        (by simpa using hysLen)
        (by
          rw [hs2Regs.1]
          exact ⟨by omega, by omega, by omega⟩)
        (by
          rw [hs2Regs.2.1]
          exact ⟨by omega, by omega⟩)
        (by
          rw [hs2Regs.1, hs2Regs.2.1]
          exact hDisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega)))
        (by
          rw [hs2Regs.1]
          exact hReadX') (by
            rw [hs2Regs.2.1]
            exact hReadY')
        hld2 hnt2 hnp2 hs2Pc hs2Regs.2.2
      refine hRec.conseq (fun _ _ h => h) fun s m hm => ?_
      rcases hm with ⟨hmW, hld', hnt', hnp', hpc', h1, h2, h3, h4, h6, h7, h8, h9, h10, h26, h27⟩
      rw [hm2'] at hmW
      rw [hs2'] at hmW h1 h2 h3 h4 h6 h7 h8 h9 h10 h26 h27
      dsimp only at hmW h1 h2 h3 h4 h6 h7 h8 h9 h10 h26 h27
      exact ⟨by simpa only [List.zipWith_cons_cons, writeWords] using hmW,
        hld', hnt', hnp', hpc', h1, h2, h3, h4, h6, h7, h8, h9, h10, h26, h27⟩

@[expose] public section

/-! ## 3. Exported `CoreIoExec` Specifications for `.Lfrz_add` & `fe_freeze` -/

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of Core 0's `.Lfrz_add` (`0x0458 -> ret`). -/
theorem frz_add_exec (st0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxsLen : xs.length = 8)
    (hSrc : isLocalWordRange st0.regs.X10 8)
    (hDst : isCoreStackRange ⟨0, by decide⟩ st0.regs.X12 8)
    (hRel : st0.regs.X10 = st0.regs.X12 ∨ rangesDisjoint st0.regs.X10 32 st0.regs.X12 32)
    (hRead : readWords im0 st0.regs.X10 8 = xs)
    (hload : coreImemLoaded ⟨0, by decide⟩ im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x458#32) :
    let fp := freezePass1 xs st0.regs.X5
    CoreIoExec (activeCoreId ⟨0, by decide⟩) frzAddTr
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        m = writeWords im0 st0.regs.X12 fp.1 ∧
        coreImemLoaded ⟨0, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X6 = st0.regs.X6 ∧ s.regs.X7 = st0.regs.X7 ∧
        s.regs.X8 = st0.regs.X8 ∧ s.regs.X9 = st0.regs.X9 ∧ s.regs.X10 = st0.regs.X10 ∧
        s.gpioMask = st0.gpioMask ∧ s.eventMask = st0.eventMask ∧
        s.regs.X5 = fp.2 ∧ s.regs.X14 = fp.1.getD 7 0#32) := by
  rcases st0 with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only at hSrc hDst hRel hRead hnt hnp hpc ⊢
  subst tr
  subst pwb
  subst hpc
  let st0 : BioCoreState :=
    ⟨0x458#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, false, none⟩
  have hInit := coreIoExec_of_slBlock c0Fin 0x458 2 frzAddInitOps st0 im0 [] dec_frzAddInit
    hload rfl rfl rfl (by
      dsimp [frzAddInitOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial⟩)
  dsimp only at hInit
  rw [evalSLBlock_trace_pure frzAddInitOps st0 im0 [] rfl] at hInit
  have hTr : frzAddTr =
      (frzAddInitOps.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
      (pureOffsTrace 0 (List.replicate 8
        [0x45c, 0x45e, 0x462, 0x466, 0x468, 0x46a, 0x46c, 0x46e]).flatten ++
       [(0x470#32, .pure)]) := by
    simp only [frzAddTr, frzAddInitOps, pureOffsTrace, List.map_append, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]
  rw [hTr]
  refine hInit.bind fun s1 m1 h1 => ?_
  rcases h1 with ⟨hs1, hm1, hld1, hnt1, hnp1⟩
  dsimp only [st0, frzAddInitOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  simp only [show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide, BitVec.zero_add] at hs1 hm1
  have hpc1 : s1.pc = 0x45c#32 := by
    rw [hs1]
    dsimp only
    decide
  have hLoop := frzAddLoop_exec 8 (by decide) (by decide) s1 m1 xs hxsLen
    (by
      rw [hs1]
      exact hSrc) (by
        rw [hs1]
        exact hDst) (by
        rw [hs1]
        exact hRel)
    (by
      rw [hs1, hm1]
      exact hRead) hld1 hnt1 hnp1 hpc1 (by rw [hs1])
  refine hLoop.bind fun s2 m2 hm2 => ?_
  rcases hm2 with ⟨hmW, hld2, hnt2, hnp2, hpc2, h1, h2, h3, h4, h6, h7, h8, h9, h10,
    h26, h27, h5, h14⟩
  rw [hm1] at hmW
  rw [hs1] at hmW h1 h2 h3 h4 h6 h7 h8 h9 h10 h26 h27 h5 h14
  dsimp only at hmW h1 h2 h3 h4 h6 h7 h8 h9 h10 h26 h27 h5 h14
  have hRet := coreIoExec_ret c0Fin 0x470 s2 m2 chk_frzAddRet hld2 hnt2 hnp2 hpc2
  refine hRet.conseq (fun _ _ h => h) fun s3 m3 ⟨hs3, hm3, hld3, hnt3, hnp3⟩ => ?_
  subst hs3
  subst hm3
  exact ⟨hmW, hld3, hnt2, hnp2, by rw [h1], h1, h2, h3, h4, h6, h7, h8, h9, h10, h26, h27, h5, h14⟩

/-- Exact zero-Kraken-TCB `CoreIoExec` specification of Core 0's `fe_freeze` (`0x0472 -> ret`).
In-place canonical reduction of `[a0, a0+32)` using 32 bytes of scratch stack `[sp-32, sp)`. -/
theorem fe_freeze_exec (st0 : BioCoreState) (im0 : Imem) (xs : List (BitVec 32))
    (hxsLen : xs.length = 8)
    (hA0 : isCoreStackRange ⟨0, by decide⟩ st0.regs.X10 8)
    (hSp : isCoreStackRange ⟨0, by decide⟩ (st0.regs.X2 - 32#32) 8)
    (hDisj : rangesDisjoint st0.regs.X10 32 (st0.regs.X2 - 32#32) 32)
    (hRead : readWords im0 st0.regs.X10 8 = xs)
    (hload : coreImemLoaded ⟨0, by decide⟩ im0)
    (hnt : st0.trapped = false) (hnp : st0.pendingWb = none)
    (hpc : st0.pc = 0x472#32) :
    CoreIoExec (activeCoreId ⟨0, by decide⟩) feFreezeTr
      (fun s m => s = st0 ∧ m = im0)
      (fun s m =>
        coreImemLoaded ⟨0, by decide⟩ m ∧ s.trapped = false ∧ s.pendingWb = none ∧
        s.pc = st0.regs.X1 &&& ~~~1#32 ∧
        s.regs.X1 = st0.regs.X1 ∧ s.regs.X2 = st0.regs.X2 ∧ s.regs.X3 = st0.regs.X3 ∧
        s.regs.X4 = st0.regs.X4 ∧ s.regs.X7 = st0.regs.X7 ∧ s.regs.X8 = st0.regs.X8 ∧
        s.regs.X9 = st0.regs.X9 ∧ s.regs.X10 = st0.regs.X10 ∧ s.eventMask = st0.eventMask ∧
        readWords m st0.regs.X10 8 = feFreeze8 xs ∧
        limbs32Val (readWords m st0.regs.X10 8) = limbs32Val xs % p25519 ∧
        imemAgreeOutside im0 m (coreStackWord ⟨0, by decide⟩) 1024 ∧
        (∀ w : BitVec 10,
          (w.toNat < st0.regs.X10.toNat / 4 ∨ st0.regs.X10.toNat / 4 + 8 ≤ w.toNat) →
          (w.toNat < (st0.regs.X2 - 32#32).toNat / 4 ∨
            (st0.regs.X2 - 32#32).toNat / 4 + 8 ≤ w.toNat) →
          m.readWord w = im0.readWord w)) := by
  rcases xs with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try cases hxsLen
  rcases st0 with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, tr, pwb⟩
  dsimp only [isCoreStackRange, rangesDisjoint] at hA0 hSp hDisj
  dsimp only at hRead hnt hnp hpc ⊢
  rcases hA0 with ⟨hA0Lo, hA0Al, hA0Hi⟩
  rcases hSp with ⟨hSpLo, hSpAl, hSpHi⟩
  change coreStackBase c0Fin ≤ r10.toNat at hA0Lo
  change coreStackBase c0Fin ≤ (r2 - 32#32).toNat at hSpLo
  subst tr
  subst pwb
  subst hpc
  let st0 : BioCoreState :=
    ⟨0x472#32, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, false, none⟩
  have hRead7 : im0.readWord ((r10 + 28#32).extractLsb' 2 10) = a7 :=
    readWord_at7_of_readWords hRead
  have hA0_28 : isCoreStackAddr c0Fin (r10 + 28#32) := by
    have hto : (r10 + 28#32).toNat = r10.toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact ⟨by omega, by omega, by omega⟩
  have hSpSub : r2 + (-32 : Int64).toBitVec.setWidth 32 = r2 - 32#32 := by
    have hneg : (-32 : Int64).toBitVec.setWidth 32 = -32#32 := by decide
    rw [hneg, BitVec.sub_eq_add_neg]
  have hSp_28 : isCoreStackAddr c0Fin ((r2 - 32#32) + 28#32) := by
    have hto : ((r2 - 32#32) + 28#32).toNat = (r2 - 32#32).toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact ⟨by omega, by omega, by omega⟩
  have hProl := coreIoExec_of_slBlock c0Fin 0x472 10 frzProlOps st0 im0 [] dec_frzProl
    hload rfl rfl rfl
    (by
      dsimp only [st0, frzProlOps, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide]
      exact ⟨trivial, trivial, ⟨hA0_28.2.1, hA0_28.2.2⟩, trivial, trivial, trivial, hA0_28,
        trivial, trivial, trivial, trivial⟩)
  dsimp only at hProl
  rw [evalSLBlock_trace_pure frzProlOps st0 im0 [] rfl] at hProl
  have hTr : feFreezeTr =
      (frzProlOps.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
      ([(0x48a#32, .pure)] ++
       (frzAddTr ++
        ((frzMid1Ops.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
         ([(0x490#32, .pure)] ++
          (frzAddTr ++
           ((frzMid2Ops.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
            (pureOffsTrace 0 (List.replicate 8
              [0x4a2, 0x4a4, 0x4a6, 0x4a8, 0x4ac, 0x4ae, 0x4b0, 0x4b2, 0x4b4, 0x4b6]).flatten ++
             ((frzEpiOps.map fun x => (BitVec.ofNat 32 x.1, BioIoOp.pure)) ++
              [(0x4bc#32, .pure)])))))))) := by
    simp only [feFreezeTr, frzProlOps, frzMid1Ops, frzMid2Ops, frzEpiOps, pureOffsTrace,
      List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc, Nat.zero_add]
  rw [hTr]
  refine hProl.bind fun s1 m1 h1 => ?_
  rcases h1 with ⟨hs1, hm1, hld1, hnt1, hnp1⟩
  dsimp only [st0, frzProlOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs1 hm1
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    BitVec.zero_add, hRead7, hSpSub] at hs1 hm1
  have hpc1 : s1.pc = 0x48a#32 := by
    rw [hs1]
    dsimp only
    decide
  have hJal1 := coreIoExec_jal c0Fin 0x48a .x1 (-50) 2 0x48c#32 0x458#32 s1 m1
    chk_frzJal1 (by decide) (by decide) hld1 hnt1 hnp1 hpc1
  refine hJal1.bind fun s2 m2 h2 => ?_
  rcases h2 with ⟨hs2, hm2, hld2, hnt2, hnp2⟩
  let hi7 := (a7 <<< 1).ushiftRight 1
  let xs1 := [a0, a1, a2, a3, a4, a5, a6, hi7]
  have hRead1 : readWords m2 r10 8 = xs1 := by
    rw [hm2, hm1, readWords_writeWord_at7 im0 r10 hi7 hA0Al hA0Hi, hRead]
    rfl
  have hPass1 := frz_add_exec s2 m2 xs1 rfl
    (by
      rw [hs2, hs1]
      exact ⟨hA0Al, hA0Hi⟩) (by
        rw [hs2, hs1]
        exact ⟨hA0Lo, hA0Al, hA0Hi⟩)
    (by
      rw [hs2, hs1]
      exact .inl rfl) (by
        rw [hs2, hs1]
        exact hRead1)
    hld2 hnt2 hnp2 (by rw [hs2])
  refine hPass1.bind fun s3 m3 hm3 => ?_
  rcases hm3 with ⟨hm3W, hld3, hnt3, hnp3, hpc3, h1_3, h2_3, h3_3, h4_3, _, h7_3, h8_3, h9_3,
    h10_3, h26_3, h27_3, _, _⟩
  rw [hm2] at hm3W
  rw [hs2, hs1] at hm3W hpc3 h1_3 h2_3 h3_3 h4_3 h7_3 h8_3 h9_3 h10_3 h26_3 h27_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hm3W hpc3 h1_3 h2_3 h3_3 h4_3
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at h7_3 h8_3 h9_3 h10_3 h26_3 h27_3
  have hpc48c : s3.pc = 0x48c#32 := by
    rw [hpc3]
    decide
  have hMid1 := coreIoExec_of_slBlock c0Fin 0x48c 2 frzMid1Ops s3 m3 [] dec_frzMid1
    hld3 hnt3 hnp3 hpc48c
    (by
      dsimp [frzMid1Ops, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial⟩)
  dsimp only at hMid1
  rw [evalSLBlock_trace_pure frzMid1Ops s3 m3 [] rfl] at hMid1
  refine hMid1.bind fun s4 m4 h4 => ?_
  rcases h4 with ⟨hs4, hm4, hld4, hnt4, hnp4⟩
  dsimp only [frzMid1Ops, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs4 hm4
  simp only [show (19 : Int64).toBitVec.setWidth 32 = 19#32 by decide, BitVec.zero_add] at hs4 hm4
  have hpc490 : s4.pc = 0x490#32 := by
    rw [hs4]
    dsimp only
    rw [hpc48c]
    decide
  have hJal2 := coreIoExec_jal c0Fin 0x490 .x1 (-56) 2 0x492#32 0x458#32 s4 m4
    chk_frzJal2 (by decide) (by decide) hld4 hnt4 hnp4 hpc490
  refine hJal2.bind fun s5 m5 h5 => ?_
  rcases h5 with ⟨hs5, hm5, hld5, hnt5, hnp5⟩
  let p1 := (freezePass1 xs1 (a7.ushiftRight 31 * 19#32)).1
  have hp1Len : p1.length = 8 := freezePass1_length xs1 _
  have hRead2 : readWords m5 r10 8 = p1 := by
    rw [hm5, hm4, hm3W]
    have h := readWords_writeWords_same m1 r10 p1 hA0Al (by
      rw [hp1Len]
      exact hA0Hi)
    rw [hp1Len] at h
    exact h
  have hPass2 := frz_add_exec s5 m5 p1 hp1Len
    (by
      rw [hs5, hs4]
      dsimp [X25519_1Bio.setSReg, BioRegs.set]
      rw [h10_3]
      exact ⟨hA0Al, hA0Hi⟩)
    (by
      rw [hs5, hs4]
      dsimp [X25519_1Bio.setSReg, BioRegs.set]
      rw [h2_3]
      exact ⟨hSpLo, hSpAl, hSpHi⟩)
    (by
      rw [hs5, hs4]
      dsimp [X25519_1Bio.setSReg, BioRegs.set]
      rw [h10_3, h2_3]
      exact .inr hDisj)
    (by
      rw [hs5, hs4]
      dsimp [X25519_1Bio.setSReg, BioRegs.set]
      rw [h10_3]
      exact hRead2)
    hld5 hnt5 hnp5 (by rw [hs5])
  refine hPass2.bind fun s6 m6 hm6 => ?_
  rcases hm6 with ⟨hm6W, hld6, hnt6, hnp6, hpc6, _, h2_6, h3_6, h4_6, _, h7_6, h8_6, h9_6,
    h10_6, h26_6, h27_6, _, h14_6⟩
  rw [hm5, hm4] at hm6W
  rw [hs5, hs4] at hm6W hpc6 h2_6 h3_6 h4_6 h7_6 h8_6 h9_6 h10_6 h26_6 h27_6 h14_6
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at hm6W hpc6 h2_6 h3_6 h4_6 h7_6 h8_6
  dsimp only [X25519_1Bio.setSReg, BioRegs.set] at h9_6 h10_6 h26_6 h27_6 h14_6
  rw [h2_3] at hm6W h2_6
  rw [h3_3] at h3_6
  rw [h4_3] at h4_6
  rw [h7_3] at h7_6
  rw [h8_3] at h8_6
  rw [h9_3] at h9_6
  rw [h10_3] at h10_6
  rw [h26_3] at h26_6
  rw [h27_3] at h27_6
  have hpc492 : s6.pc = 0x492#32 := by
    rw [hpc6]
    decide
  have hMid2 := coreIoExec_of_slBlock c0Fin 0x492 7 frzMid2Ops s6 m6 [] dec_frzMid2
    hld6 hnt6 hnp6 hpc492
    (by
      dsimp only [frzMid2Ops, SLBlockPre, MiniPre, execMini, X25519_1Bio.getSReg,
        X25519_1Bio.setSReg, BioRegs.get, BioRegs.set, evalBinOp3, evalImmOp3]
      simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide, h2_6]
      exact ⟨trivial, trivial, trivial, hSp_28, trivial, trivial, trivial, trivial⟩)
  dsimp only at hMid2
  rw [evalSLBlock_trace_pure frzMid2Ops s6 m6 [] rfl] at hMid2
  refine hMid2.bind fun s7 m7 h7 => ?_
  rcases h7 with ⟨hs7, hm7, hld7, hnt7, hnp7⟩
  dsimp only [frzMid2Ops, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs7 hm7
  simp only [show (28 : Int64).toBitVec.setWidth 32 = 28#32 by decide,
    show (8 : Int64).toBitVec.setWidth 32 = 8#32 by decide,
    show (1 : Int64).toBitVec.toNat = 1 by decide,
    show (31 : Int64).toBitVec.toNat = 31 by decide,
    BitVec.zero_add, h2_6, h10_6, h14_6] at hs7 hm7
  let p2raw := (freezePass1 p1 19#32).1
  let last := p2raw.getD 7 0#32
  have hp2rawLen : p2raw.length = 8 := by rw [freezePass1_length, hp1Len]
  let p2 := p2raw.take 7 ++ [(last <<< 1).ushiftRight 1]
  have hp2Len : p2.length = 8 := by simp [p2, hp2rawLen]
  have hAgSp : imemAgreeOutside m3 m7 ((r2 - 32#32).toNat / 4) ((r2 - 32#32).toNat / 4 + 8) := by
    rw [hm7, hm6W]
    have hto : ((r2 - 32#32) + 28#32).toNat = (r2 - 32#32).toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact imemAgreeOutside_trans
      (imemAgreeOutside_writeWords hSpAl (by omega) (by
        rw [hp2rawLen]
        omega)
        (by
          rw [hp2rawLen]
          exact hSpHi))
      (imemAgreeOutside_writeWord
        (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
          omega)
        (by
          simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto]
          omega)
        _)
  have hReadP1_7 : readWords m7 r10 8 = p1 := by
    have hr3 : readWords m3 r10 8 = p1 := by
      rw [← hm4, ← hm5]
      exact hRead2
    rw [← hr3]
    exact readWords_eq_of_agreeOutside hAgSp hA0Hi hA0Al
      (hDisj.elim (fun hd => .inl (by omega)) (fun hd => .inr (by omega)))
  have hReadP2_7 : readWords m7 (r2 - 32#32) 8 = p2 := by
    rw [hm7, readWords_writeWord_at7 m6 (r2 - 32#32) _ hSpAl hSpHi, hm6W]
    have hr := readWords_writeWords_same m3 (r2 - 32#32) p2raw hSpAl
      (by
        rw [hp2rawLen]
        exact hSpHi)
    rw [hp2rawLen] at hr
    exact congrArg (fun l => l.take 7 ++ [(last <<< 1).ushiftRight 1]) hr
  have hpc4a2 : s7.pc = 0x4a2#32 := by
    rw [hs7]
    dsimp only
    rw [hpc492]
    decide
  have hSel := frzSelLoop_exec 8 (by decide) (by decide) s7 m7 p1 p2 hp1Len hp2Len
    (by
      rw [hs7]
      exact ⟨hA0Lo, hA0Al, hA0Hi⟩)
    (by
      rw [hs7]
      exact ⟨hSpAl, hSpHi⟩)
    (by
      rw [hs7]
      exact hDisj)
    (by
      rw [hs7]
      exact hReadP1_7)
    (by
      rw [hs7]
      exact hReadP2_7)
    hld7 hnt7 hnp7 hpc4a2 (by rw [hs7])
  refine hSel.bind fun s8 m8 hm8 => ?_
  rcases hm8 with ⟨hm8W, hld8, hnt8, hnp8, hpc8, _, h2_8, h3_8, h4_8, _, h7_8, h8_8, h9_8,
    h10_8, h26_8, h27_8⟩
  rw [hs7] at hm8W h2_8 h3_8 h4_8 h7_8 h8_8 h9_8 h10_8 h26_8 h27_8
  dsimp only at hm8W h2_8 h3_8 h4_8 h7_8 h8_8 h9_8 h10_8 h26_8 h27_8
  rw [h3_6] at h3_8
  rw [h4_6] at h4_8
  rw [h7_6] at h7_8
  rw [h8_6] at h8_8
  rw [h9_6] at h9_8
  rw [h26_6] at h26_8
  rw [h27_6] at h27_8
  have hEpi := coreIoExec_of_slBlock c0Fin 0x4b8 2 frzEpiOps s8 m8 [] dec_frzEpi
    hld8 hnt8 hnp8 hpc8
    (by
      dsimp [frzEpiOps, SLBlockPre, MiniPre, execMini]
      exact ⟨trivial, trivial, trivial⟩)
  dsimp only at hEpi
  rw [evalSLBlock_trace_pure frzEpiOps s8 m8 [] rfl] at hEpi
  refine hEpi.bind fun s9 m9 h9 => ?_
  rcases h9 with ⟨hs9, hm9, hld9, hnt9, hnp9⟩
  dsimp only [frzEpiOps, evalSLBlock, execMini, evalBinOp3, evalImmOp3,
    X25519_1Bio.getSReg, X25519_1Bio.setSReg, BioRegs.get, BioRegs.set] at hs9 hm9
  simp only [show (32 : Int64).toBitVec.setWidth 32 = 32#32 by decide, BitVec.zero_add] at hs9 hm9
  have hpc4bc : s9.pc = 0x4bc#32 := by
    rw [hs9]
    dsimp only
    rw [hpc8]
    decide
  have hRet := coreIoExec_ret c0Fin 0x4bc s9 m9 chk_frzRet hld9 hnt9 hnp9 hpc4bc
  refine hRet.conseq (fun _ _ h => h) fun sF mF ⟨hsF, hmF, hldF, hntF, hnpF⟩ => ?_
  subst hsF
  subst hmF
  rw [hs9, hm9]
  dsimp only
  have hOutEq : List.zipWith (fun x y => x ^^^ ((y ^^^ x) &&& last.sshiftRight 31)) p1 p2 =
      feFreeze8 [a0, a1, a2, a3, a4, a5, a6, a7] :=
    feFreeze8_eq_twoPass a0 a1 a2 a3 a4 a5 a6 a7
  have hOutLen : (feFreeze8 [a0, a1, a2, a3, a4, a5, a6, a7]).length = 8 :=
    (feFreeze8_exact (a := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl).1
  have hReadOut : readWords m8 r10 8 = feFreeze8 [a0, a1, a2, a3, a4, a5, a6, a7] := by
    rw [hm8W, hOutEq]
    have hr := readWords_writeWords_same m7 r10 _ hA0Al (by
      rw [hOutLen]
      exact hA0Hi)
    rw [hOutLen] at hr
    exact hr
  have hFrame : ∀ w : BitVec 10,
      (w.toNat < r10.toNat / 4 ∨ r10.toNat / 4 + 8 ≤ w.toNat) →
      (w.toNat < (r2 - 32#32).toNat / 4 ∨ (r2 - 32#32).toNat / 4 + 8 ≤ w.toNat) →
      m8.readWord w = im0.readWord w := by
    intro w hOutA0 hOutSp
    have hto10 : (r10 + 28#32).toNat = r10.toNat + 28 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hAg1 : imemAgreeOutside im0 m3 (r10.toNat / 4) (r10.toNat / 4 + 8) := by
      rw [hm3W, hm1]
      exact imemAgreeOutside_trans
        (imemAgreeOutside_writeWord
          (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto10]
            omega)
          (by
            simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hto10]
            omega)
          _)
        (imemAgreeOutside_writeWords hA0Al (by omega) (by
          rw [hp1Len]
          omega)
          (by
            rw [hp1Len]
            exact hA0Hi))
    have hAg3 : imemAgreeOutside m7 m8 (r10.toNat / 4) (r10.toNat / 4 + 8) := by
      rw [hm8W, hOutEq]
      exact imemAgreeOutside_writeWords hA0Al (by omega) (by
        rw [hOutLen]
        omega)
        (by
          rw [hOutLen]
          exact hA0Hi)
    rw [hAg3 w hOutA0, hAgSp w hOutSp, hAg1 w hOutA0]
  have hStackAg : imemAgreeOutside im0 m8 (coreStackWord c0Fin) 1024 := by
    intro w hw
    rcases hw with hlt | hge
    · exact hFrame w
        (.inl (by
          unfold coreStackWord at hlt
          omega))
        (.inl (by
          unfold coreStackWord at hlt
          omega))
    · omega
  exact ⟨hld8, hnt8, hnp8, (by rw [h26_8]), h26_8, (by
      rw [h2_8]
      exact BitVec.sub_add_cancel _ _),
    h3_8, h4_8, h7_8, h8_8, h9_8, h10_8, h27_8, hReadOut,
    (by
      rw [hReadOut]
      exact (feFreeze8_exact (a := [a0, a1, a2, a3, a4, a5, a6, a7]) rfl).2),
    hStackAg, hFrame⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
