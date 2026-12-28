/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23BioOps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core3SafeGcdInit
import Kraken.RISCV.Regs

/-!
# Core 3 SafeGCD `sg_update_fg` & `c3_wait_ev` (`Ecdsa4Bio.Core3SafeGcdFg`)

Verifies:
1. `sgUpdateFg_io` (`0x0708 .. 0x0798`): shrinking-limb `(n+1)`-word signed multiply-shift
   `out = (s0 * f + s1 * g) >> 30` (both disjoint `out` and in-place `out = g` via `alias : Bool`),
   leaving `a5 = out[n]` and exact constant PC trace `sgUpdateFgPcs n`.
2. `c3WaitEv_io` (`0x08a0 .. 0x08a6`): `mv x27, a0; mv a1, x30; mv x29, a0; ret`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

local macro "rget_simp" : tactic =>
  `(tactic| simp only [RegFile.get_set_same, RegFile.get_set_of_ne, RegFile.get_x0,
    ne_eq, reduceCtorEq, not_false_eq_true, BitVec.zero_add])

private theorem pcAt_eq_fg {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem wordsAt_cons (addr w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt addr (w :: ws) = Eq ((UInt32.ofBitVec w).At addr) ⋆ WordsAt (addr + 4#32) ws := rfl

private theorem bv32_ne_zero_fg {m : Nat} (h1 : 0 < m) (h2 : m < 2 ^ 32) :
    BitVec.ofNat 32 m ≠ 0#32 := fun heq => by
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.toNat_zero] at this; omega

private theorem bv32_slt_zero_false_fg {m : Nat} (hm : m < 2 ^ 31) :
    (BitVec.ofNat 32 m).slt 0#32 = false := by
  apply Bool.eq_false_iff.mpr; intro h
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)] at h
  simp only [show 2 * m < 2 ^ 32 by omega, ↓reduceIte] at h
  omega

/-! ## 1. Pure Spec for `sg_update_fg` (`0x0708 .. 0x0798`) -/

/-- Exact 1-limb step of `sg_update_fg`: returns `(outWord, nextLo, nextHi)`. -/
noncomputable def sgFgStep (s0 s1 t2 t0 fk gk : BitVec 32) (isLast : Bool) :
    BitVec 32 × BitVec 32 × BitVec 32 :=
  let lo0 := s0 * fk
  let gp := if isLast then rvMulh s0 fk else rvMulhsu s0 fk
  let lo1 := s1 * gk
  let tp := if isLast then rvMulh s1 gk else rvMulhsu s1 gk
  let sum1 := lo0 + lo1
  let c1 : BitVec 32 := if sum1.ult lo1 then 1#32 else 0#32
  let a5 := sum1 + t0
  let c2 : BitVec 32 := if a5.ult t0 then 1#32 else 0#32
  let t0' := ((t0.sshiftRight 31) + (gp + tp)) + c1 + c2
  let outW := ((t2 >>> 16) >>> 14) ||| (a5 <<< 2)
  (outW, a5, t0')

/-- Pure loop for the `k` remaining limbs (`fRem`, `gRem`) of `sg_update_fg`. -/
noncomputable def sgFgLoop (s0 s1 t2 t0 : BitVec 32) :
    List (BitVec 32) → List (BitVec 32) → List (BitVec 32) × BitVec 32
  | [], _ | _, [] =>
    let top := ((t2 >>> 16) >>> 14) ||| (t0 <<< 2)
    ([top], top)
  | [fk], [gk] =>
    let (w, t2', t0') := sgFgStep s0 s1 t2 t0 fk gk true
    let top := ((t2' >>> 16) >>> 14) ||| (t0' <<< 2)
    ([w, top], top)
  | fk :: fs, gk :: gs =>
    let (w, t2', t0') := sgFgStep s0 s1 t2 t0 fk gk false
    let (ws, top) := sgFgLoop s0 s1 t2' t0' fs gs
    (w :: ws, top)

/-- Full `(n+1)`-word result `(outWords, topWord)` of `sg_update_fg`. -/
noncomputable def sgUpdateFgWords (s0 s1 : BitVec 32) (f g : List (BitVec 32)) :
    List (BitVec 32) × BitVec 32 :=
  match f, g with
  | f0 :: fs, g0 :: gs =>
    let lo0 := s0 * f0
    let gp := rvMulhsu s0 f0
    let lo1 := s1 * g0
    let tp := rvMulhsu s1 g0
    let t2 := lo0 + lo1
    let c0 : BitVec 32 := if t2.ult lo1 then 1#32 else 0#32
    let t0 := (gp + tp) + c0
    sgFgLoop s0 s1 t2 t0 fs gs
  | _, _ => ([], 0#32)

theorem sgFgLoop_len (s0 s1 t2 t0 : BitVec 32) (fs gs : List (BitVec 32))
    (hEq : fs.length = gs.length) :
    (sgFgLoop s0 s1 t2 t0 fs gs).1.length = fs.length + 1 := by
  induction fs generalizing gs t2 t0 with
  | nil => cases gs with | nil => rfl | cons _ _ => simp at hEq
  | cons f0 fs ih =>
    cases gs with
    | nil => simp at hEq
    | cons g0 gs =>
      cases fs with
      | nil =>
        cases gs with
        | nil => rfl
        | cons _ _ => simp at hEq
      | cons f1 fs' =>
        cases gs with
        | nil => simp at hEq
        | cons g1 gs' =>
          simp only [sgFgLoop, List.length_cons]
          have h := ih (sgFgStep s0 s1 t2 t0 f0 g0 false).2.1
            (sgFgStep s0 s1 t2 t0 f0 g0 false).2.2 (g1 :: gs') (by simpa using hEq)
          rw [h]; simp only [List.length_cons]

theorem sgUpdateFgWords_len (s0 s1 : BitVec 32) (f g : List (BitVec 32))
    (hne : f ≠ []) (hEq : f.length = g.length) :
    (sgUpdateFgWords s0 s1 f g).1.length = f.length := by
  cases f with
  | nil => exact absurd rfl hne
  | cons f0 fs =>
    cases g with
    | nil => simp at hEq
    | cons g0 gs =>
      dsimp only [sgUpdateFgWords]
      have h := sgFgLoop_len s0 s1 (s0 * f0 + s1 * g0)
        ((rvMulhsu s0 f0 + rvMulhsu s1 g0) + if (s0 * f0 +
          s1 * g0).ult (s1 * g0) then 1#32 else 0#32)
        fs gs (by simpa using hEq)
      simp only [List.length_cons]; exact h

/-! ## 2. Instruction Blocks & Constant PC Trace for `sg_update_fg` -/

noncomputable def sgFgProlBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.MUL .t2 .s0 .a3⟩), (4, ⟨.MULHSU .gp .s0 .a3⟩)
  , (4, ⟨.MUL .a3 .s1 .a4⟩), (4, ⟨.MULHSU .tp .s1 .a4⟩)
  , (2, ⟨.ADD .t2 .t2 .a3⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (4, ⟨.SLTU .a3 .t2 .a3⟩), (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩)
  , (2, ⟨.ADDI .t1 .t1 (.int64 (-1))⟩)
  , (4, ⟨.ADD .t0 .gp .tp⟩), (4, ⟨.ADD .t0 .t0 .a3⟩) ]

noncomputable def sgFgHeadBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.MUL .a5 .s0 .a3⟩) ]

noncomputable def sgFgMidBody : List (Nat × Instr) :=
  [ (4, ⟨.MULHSU .gp .s0 .a3⟩), (4, ⟨.MUL .a3 .s1 .a4⟩), (4, ⟨.MULHSU .tp .s1 .a4⟩) ]

noncomputable def sgFgLastBody : List (Nat × Instr) :=
  [ (4, ⟨.MULH .gp .s0 .a3⟩), (4, ⟨.MUL .a3 .s1 .a4⟩), (4, ⟨.MULH .tp .s1 .a4⟩) ]

noncomputable def sgFgTailA : List (Nat × Instr) :=
  [ (2, ⟨.ADD .a5 .a5 .a3⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (4, ⟨.SLTU .a3 .a5 .a3⟩), (2, ⟨.ADD .a5 .a5 .t0⟩)
  , (2, ⟨.ADDI .a2 .a2 (.int64 4)⟩), (4, ⟨.SLTU .a4 .a5 .t0⟩)
  , (4, ⟨.SRAI .t0 .t0 31⟩), (2, ⟨.ADD .gp .gp .tp⟩)
  , (2, ⟨.ADD .t0 .t0 .gp⟩), (2, ⟨.ADD .t0 .t0 .a3⟩), (2, ⟨.ADD .t0 .t0 .a4⟩) ]

noncomputable def sgFgTailB : List (Nat × Instr) :=
  [ (2, ⟨.ADD .a3 .x0 .t2⟩), (2, ⟨.SRLI .a3 .a3 16⟩), (2, ⟨.SRLI .a3 .a3 14⟩)
  , (2, ⟨.ADD .a4 .x0 .a5⟩), (2, ⟨.SLLI .a4 .a4 2⟩), (2, ⟨.OR .a3 .a3 .a4⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.ADD .t2 .x0 .a5⟩), (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩)
  , (2, ⟨.ADDI .t1 .t1 (.int64 (-1))⟩) ]

noncomputable def sgFgTailBody : List (Nat × Instr) := sgFgTailA ++ sgFgTailB

noncomputable def sgFgEpilBody : List (Nat × Instr) :=
  [ (2, ⟨.ADD .a5 .x0 .t2⟩), (2, ⟨.SRLI .a5 .a5 16⟩), (2, ⟨.SRLI .a5 .a5 14⟩)
  , (2, ⟨.SLLI .t0 .t0 2⟩), (4, ⟨.OR .a5 .a5 .t0⟩)
  , (2, ⟨.SW .a5 ⟨.a0, .int64 0⟩⟩) ]

noncomputable def sgFgIterPcs (isLast : Bool) : List (BitVec 32) :=
  blockPcs 0#32 (2 * 920) sgFgHeadBody ++ [BitVec.ofNat 32 (2 * 924)] ++
  (if isLast then blockPcs 0#32 (2 * 966) sgFgLastBody ++ [BitVec.ofNat 32 (2 * 972)]
   else blockPcs 0#32 (2 * 926) sgFgMidBody) ++
  blockPcs 0#32 (2 * 932) sgFgTailBody ++ [BitVec.ofNat 32 (2 * 956)]

noncomputable def sgUpdateFgPcs (n : Nat) : List (BitVec 32) :=
  blockPcs 0#32 (2 * 900) sgFgProlBody ++
  (List.replicate (n - 1) (sgFgIterPcs false)).flatten ++
  sgFgIterPcs true ++
  blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)]

private theorem c3_sgFgProl_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 900) sgFgProlBody = true := by
      decide +kernel
private theorem c3_sgFgHead_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 920) sgFgHeadBody = true := by
      decide +kernel
private theorem c3_sgFgBeq_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 924)
      [(4, ⟨.BEQ .t1 .x0 (.int64 84)⟩)] = true := by decide +kernel
private theorem c3_sgFgMid_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 926) sgFgMidBody = true := by
      decide +kernel
private theorem c3_sgFgLast_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 966) sgFgLastBody = true := by
      decide +kernel
private theorem c3_sgFgJmp_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 972)
      [(4, ⟨.JAL .x0 (.int64 (-80))⟩)] = true := by decide +kernel
private theorem c3_sgFgTailA_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 932) sgFgTailA = true := by
      decide +kernel
private theorem c3_sgFgTailB_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 946) sgFgTailB = true := by
      decide +kernel
private theorem c3_sgFgBge_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 956)
      [(4, ⟨.BGE .t1 .x0 (.int64 (-72))⟩)] = true := by decide +kernel
private theorem c3_sgFgEpil_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 958) sgFgEpilBody = true := by
      decide +kernel
private theorem c3_sgFgRet_ok :
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 965)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by decide +kernel

private theorem sgFg_iter_step {outPtr fPtr gPtr s0 s1 t2 t0 fk gk outOld sp ra x26 : BitVec 32}
    {rem : Nat} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 920))
    (houtAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true) (hremLt : rem < 16)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = fPtr)
    (ha2 : ks₀.data.regs.get .a2 = gPtr) (hs0 : ks₀.data.regs.get .s0 = s0)
    (hs1 : ks₀.data.regs.get .s1 = s1) (ht2 : ks₀.data.regs.get .t2 = t2)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = BitVec.ofNat 32 rem)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hx26 : ks₀.data.regs.get .x26 = x26)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec outOld).At outPtr) ⋆
      Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R) :
    let st := sgFgStep s0 s1 t2 t0 fk gk (rem == 0)
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (sgFgIterPcs (rem == 0)).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (sgFgIterPcs (rem == 0))) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = pcAt 0#32 (if rem == 0 then 2 * 958 else 2 * 920) ∧
      (ks'.data.dmem =⋆ Eq ((UInt32.ofBitVec st.1).At outPtr) ⋆
        Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R) ∧
      ks'.data.regs.get .a0 = outPtr + 4#32 ∧ ks'.data.regs.get .a1 = fPtr + 4#32 ∧
      ks'.data.regs.get .a2 = gPtr + 4#32 ∧ ks'.data.regs.get .s0 = s0 ∧
      ks'.data.regs.get .s1 = s1 ∧ ks'.data.regs.get .t2 = st.2.1 ∧
      ks'.data.regs.get .t0 = st.2.2 ∧
      ks'.data.regs.get .t1 = BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p =>
    BitVec.add_zero p
  -- 1. Head (920..924)
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, h1a0, h1a1, h1a2, h1s0, h1s1, h1t2, h1t0, h1t1,
      h1a3, h1a4, h1a5, h1sp, h1ra, h1x26⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ c3_sgFgHead_ok (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 924) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = gPtr ∧
      ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧
      ms.data.regs.get .t0 = t0 ∧ ms.data.regs.get .t1 = BitVec.ofNat 32 rem ∧
      ms.data.regs.get .a3 = fk ∧ ms.data.regs.get .a4 = gk ∧ ms.data.regs.get .a5 = s0 * fk ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
      unfold sgFgHeadBody
      refine sl_lw (v := fk) (R := Eq ((UInt32.ofBitVec outOld).At outPtr) ⋆
        Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R)
        (by
          rw [ha1, h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
            (by rw [ha1, h0Eq]; exact hfAl) fun r1 hr1 => ?_
      refine sl_lw (v := gk) (R := Eq ((UInt32.ofBitVec outOld).At outPtr) ⋆
        Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ R)
        (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact (congrFun (by ac_rfl) _).mp hmem)
        (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact hgAl) fun r2 hr2 => ?_
      refine sl_mul (v := s0 * fk) (by rw [hr2, hr1]; rget_simp; rw [hs0]) fun r3 hr3 => ?_
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, rfl,
        by rw [hr3, hr2, hr1]; rget_simp; exact ha0, by rw [hr3, hr2, hr1]; rget_simp; exact ha1,
        by rw [hr3, hr2, hr1]; rget_simp; exact ha2, by rw [hr3, hr2, hr1]; rget_simp; exact hs0,
        by rw [hr3, hr2, hr1]; rget_simp; exact hs1, by rw [hr3, hr2, hr1]; rget_simp; exact ht2,
        by rw [hr3, hr2, hr1]; rget_simp; exact ht0, by rw [hr3, hr2, hr1]; rget_simp; exact ht1,
        by rw [hr3, hr2, hr1]; rget_simp, by rw [hr3, hr2]; rget_simp,
        by rw [hr3]; rget_simp,
        by rw [hr3, hr2, hr1]; rget_simp; exact hsp, by rw [hr3, hr2, hr1]; rget_simp; exact hra,
        by rw [hr3, hr2, hr1]; rget_simp; exact hx26⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
  have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm1])
  -- 2. Branch on rem == 0 -> reach h=932 with gp, tp, a3 = s1*gk
  let gpV := if (rem == 0) then rvMulh s0 fk else rvMulhsu s0 fk
  let tpV := if (rem == 0) then rvMulh s1 gk else rvMulhsu s1 gk
  let midPcs :=
    if (rem == 0) then blockPcs 0#32 (2 * 966) sgFgLastBody ++ [BitVec.ofNat 32 (2 * 972)]
    else blockPcs 0#32 (2 * 926) sgFgMidBody
  have hMid : ∃ c3 sh3 ks3,
      (∀ clks : List (BitVec 30), clks.length = ([BitVec.ofNat 32 (2 * 924)] ++ midPcs).length →
        CoreIoExec 3 c1 sh1 clks c3 sh3 [] ([BitVec.ofNat 32 (2 * 924)] ++ midPcs)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c3 sh3 ks3 ∧
      ks3.pc = pcAt 0#32 (2 * 932) ∧ ks3.data.dmem = ks₀.data.dmem ∧
      ks3.data.regs.get .a0 = outPtr ∧ ks3.data.regs.get .a1 = fPtr ∧ ks3.data.regs.get .a2 = gPtr ∧
      ks3.data.regs.get .s0 = s0 ∧ ks3.data.regs.get .s1 = s1 ∧ ks3.data.regs.get .t2 = t2 ∧
      ks3.data.regs.get .t0 = t0 ∧ ks3.data.regs.get .t1 = BitVec.ofNat 32 rem ∧
      ks3.data.regs.get .a5 = s0 * fk ∧ ks3.data.regs.get .a3 = s1 * gk ∧
      ks3.data.regs.get .gp = gpV ∧ ks3.data.regs.get .tp = tpV ∧
      ks3.data.regs.get .sp = sp ∧ ks3.data.regs.get .ra = ra ∧ ks3.data.regs.get .x26 = x26 ∧
      sh3.filter = sh1.filter ∧ bioOffDmemPreserved 3 ks1.data.dmem sh1 sh3 := by
    cases rem with
    | zero =>
      dsimp only [gpV, tpV, midPcs]; simp only [beq_self_eq_true, ↓reduceIte]
      obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
        step_pureBeq hR1 hloc1 hpc1 c3_sgFgBeq_ok (tgtOff := 2 * 966) (by decide) (by decide)
      have hpc2' : ks2.pc = pcAt 0#32 (2 * 966) := by
        rw [hpc2, h1t1, RegFile.get_x0, show ((0#32 : BitVec 32) == 0#32) = true from rfl,
          ite_eq_left rfl]
      have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
      have hr2 : ks2.data.regs = ks1.data.regs := congrArg MachineData.regs hd2
      have hdm2 : ks2.data.dmem = ks1.data.dmem := congrArg MachineData.dmem hd2
      have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm2])
      obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1,
          h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26⟩, _, hoff3⟩ :=
        step_pureSL hR2 hloc2 hpc2' c3_sgFgLast_ok (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 972) ∧ ms.data.dmem = ks₀.data.dmem ∧
          ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .a1 = fPtr ∧
            ms.data.regs.get .a2 = gPtr ∧
          ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧
          ms.data.regs.get .t0 = t0 ∧ ms.data.regs.get .t1 = 0#32 ∧
          ms.data.regs.get .a5 = s0 * fk ∧ ms.data.regs.get .a3 = s1 * gk ∧
          ms.data.regs.get .gp = rvMulh s0 fk ∧ ms.data.regs.get .tp = rvMulh s1 gk ∧
          ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
          unfold sgFgLastBody
          refine sl_mulh (v := rvMulh s0 fk) (by rw [hr2, h1s0, h1a3]) fun r1 hr1 => ?_
          refine sl_mul (v := s1 * gk)
            (by rw [hr1]; rget_simp; rw [hr2, h1s1, h1a4]) fun r2 hr2' => ?_
          refine sl_mulh (v := rvMulh s1 gk)
            (by rw [hr2', hr1]; rget_simp; rw [hr2, h1s1, h1a4]) fun r3 hr3 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, by rw [hdm2]; exact hdm1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a0,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a2,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1s0,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1s1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1t2,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1t0,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1t1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a5,
            by rw [hr3, hr2']; rget_simp, by rw [hr3, hr2', hr1]; rget_simp, by rw [hr3]; rget_simp,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1sp,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1ra,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1x26⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
      have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
        (by intro a; rw [hdm3])
      obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hd4, _, hoff4⟩ :=
        step_pureJal hR3 hloc3 hpc3 c3_sgFgJmp_ok (tgtOff := 2 * 932) (by decide) (by decide)
      have ⟨_, _, hfl4⟩ := coreIoExec_comm_nil hE4
      rw [RegFile.set_x0] at hr4
      have hE := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE2 hE3) hE4
      have hP : (([BitVec.ofNat 32 (2 * 924)] ++ blockPcs 0#32 (2 * 966) sgFgLastBody) ++
          [BitVec.ofNat 32 (2 * 972)]) = [BitVec.ofNat 32 (2 * 924)] ++
          (blockPcs 0#32 (2 * 966) sgFgLastBody ++ [BitVec.ofNat 32 (2 * 972)]) := by
        simp only [List.append_assoc]
      exact ⟨c4, sh4, ks4, fun clks hlen =>
        coreIoExec_castPcs (hE clks (by rw [hP]; exact hlen)) hP,
        hR4, hpc4, hd4.trans hdm3,
        by rw [hr4]; exact h3a0, by rw [hr4]; exact h3a1, by rw [hr4]; exact h3a2,
        by rw [hr4]; exact h3s0, by rw [hr4]; exact h3s1, by rw [hr4]; exact h3t2,
        by rw [hr4]; exact h3t0, by rw [hr4]; exact h3t1, by rw [hr4]; exact h3a5,
        by rw [hr4]; exact h3a3, by rw [hr4]; exact h3gp, by rw [hr4]; exact h3tp,
        by rw [hr4]; exact h3sp, by rw [hr4]; exact h3ra, by rw [hr4]; exact h3x26, by rw [hfl4,
                                                                                        hfl3, hfl2],
        bioOffDmemPreserved_trans'' (by intro a; rw [hdm3, hdm1]) (by rw [hfl3, hfl2])
          (bioOffDmemPreserved_trans'' (by intro a; rw [hd2]) hfl2 hoff2 hoff3) hoff4⟩
    | succ r =>
      have hne0 : BitVec.ofNat 32 (r + 1) ≠ 0#32 :=
        bv32_ne_zero_fg (Nat.succ_pos r) (by omega)
      dsimp only [gpV, tpV, midPcs]
      rw [show ((r + 1 == 0) : Bool) = false from beq_false_of_ne (Nat.succ_ne_zero r)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
        step_pureBeq hR1 hloc1 hpc1 c3_sgFgBeq_ok (tgtOff := 2 * 966) (by decide) (by decide)
      have hpc2' : ks2.pc = pcAt 0#32 (2 * 926) := by
        rewrite [hpc2, h1t1, RegFile.get_x0, beq_false_of_ne hne0, ite_eq_right Bool.false_ne_true]
        exact pcAt_eq_fg rfl
      have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
      have hr2 : ks2.data.regs = ks1.data.regs := congrArg MachineData.regs hd2
      have hdm2 : ks2.data.dmem = ks1.data.dmem := congrArg MachineData.dmem hd2
      have hloc2 : BioLocalSramDom ks2.data.dmem := bioLocalSramDom_of_iff hloc1
        (by intro a; rw [hdm2])
      obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1,
          h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26⟩, _, hoff3⟩ :=
        step_pureSL hR2 hloc2 hpc2' c3_sgFgMid_ok (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 932) ∧ ms.data.dmem = ks₀.data.dmem ∧
          ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .a1 = fPtr ∧
            ms.data.regs.get .a2 = gPtr ∧
          ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧
          ms.data.regs.get .t0 = t0 ∧ ms.data.regs.get .t1 = BitVec.ofNat 32 (r + 1) ∧
          ms.data.regs.get .a5 = s0 * fk ∧ ms.data.regs.get .a3 = s1 * gk ∧
          ms.data.regs.get .gp = rvMulhsu s0 fk ∧ ms.data.regs.get .tp = rvMulhsu s1 gk ∧
          ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
          unfold sgFgMidBody
          refine sl_mulhsu (v := rvMulhsu s0 fk) (by rw [hr2, h1s0, h1a3]) fun r1 hr1 => ?_
          refine sl_mul (v := s1 * gk)
            (by rw [hr1]; rget_simp; rw [hr2, h1s1, h1a4]) fun r2 hr2' => ?_
          refine sl_mulhsu (v := rvMulhsu s1 gk)
            (by rw [hr2', hr1]; rget_simp; rw [hr2, h1s1, h1a4]) fun r3 hr3 => ?_
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, by rw [hdm2]; exact hdm1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a0,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a2,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1s0,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1s1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1t2,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1t0,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1t1,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1a5,
            by rw [hr3, hr2']; rget_simp, by rw [hr3, hr2', hr1]; rget_simp, by rw [hr3]; rget_simp,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1sp,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1ra,
            by rw [hr3, hr2', hr1]; rget_simp; rw [hr2]; exact h1x26⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
      exact ⟨c3, sh3, ks3, coreIoExec_chain_nilR hE2 hE3, hR3, hpc3, hdm3,
        h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1, h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26,
        by rw [hfl3, hfl2], bioOffDmemPreserved_trans'' (by intro a; rw [hd2]) hfl2 hoff2 hoff3⟩
  obtain ⟨c3, sh3, ks3, hE23, hR3, hpc3, hdm3, h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1,
    h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26, hfl23, hoff23⟩ := hMid
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3])
  -- 3. Shared tail (932..946, 946..956)
  let st := sgFgStep s0 s1 t2 t0 fk gk (rem == 0)
  let t1Next := BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32
  have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  let sum1 := s0 * fk + s1 * gk
  let c1 : BitVec 32 := if sum1.ult (s1 * gk) then 1#32 else 0#32
  let a5V := sum1 + t0
  let c2 : BitVec 32 := if a5V.ult t0 then 1#32 else 0#32
  obtain ⟨c4a, sh4a, ks4a, hE4a, hR4a, ⟨hpc4a, hdm4a, h4aa0, h4aa1, h4aa2, h4as0, h4as1,
      h4at2, h4at0, h4at1, h4aa5, h4asp, h4ara, h4ax26⟩, _, hoff4a⟩ :=
    step_pureSL hR3 hloc3 hpc3 c3_sgFgTailA_ok (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 946) ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .a1 = fPtr + 4#32 ∧
      ms.data.regs.get .a2 = gPtr + 4#32 ∧ ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧
      ms.data.regs.get .t2 = t2 ∧ ms.data.regs.get .t0 = st.2.2 ∧
      ms.data.regs.get .t1 = BitVec.ofNat 32 rem ∧ ms.data.regs.get .a5 = a5V ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
      unfold sgFgTailA
      refine sl_add (v := sum1) (by rw [h3a5, h3a3]) fun r1 hr1 => ?_
      refine sl_addi (v := fPtr + 4#32) (by rw [hr1]; rget_simp; rw [h3a1, h4Eq]) fun r2 hr2 => ?_
      refine sl_sltu (v := c1) (by rw [hr2, hr1]; rget_simp; rw [h3a3]) fun r3 hr3 => ?_
      refine sl_add (v := a5V) (by rw [hr3, hr2, hr1]; rget_simp; rw [h3t0]) fun r4 hr4 => ?_
      refine sl_addi (v := gPtr + 4#32)
        (by rw [hr4, hr3, hr2, hr1]; rget_simp; rw [h3a2, h4Eq]) fun r5 hr5 => ?_
      refine sl_sltu (v := c2)
        (by rw [hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [h3t0]) fun r6 hr6 => ?_
      refine sl_srai (v := t0.sshiftRight 31) (by decide)
        (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [h3t0]) fun r7 hr7 => ?_
      refine sl_add (v := gpV + tpV)
        (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [h3gp, h3tp]) fun r8 hr8 => ?_
      refine sl_add (v := t0.sshiftRight 31 + (gpV + tpV))
        (by rw [hr8, hr7]; rget_simp) fun r9 hr9 => ?_
      refine sl_add (v := t0.sshiftRight 31 + (gpV + tpV) + c1)
        (by rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3]; rget_simp) fun r10 hr10 => ?_
      refine sl_add (v := st.2.2)
        (by rw [hr10, hr9, hr8, hr7, hr6]; rget_simp; rfl) fun r11 hr11 => ?_
      have hK : ∀ r : Reg, r ≠ .a5 → r ≠ .a1 → r ≠ .a3 → r ≠ .a2 → r ≠ .a4 → r ≠ .t0 → r ≠ .gp →
          r11.get r = ks3.data.regs.get r := fun r n1 n2 n3 n4 n5 n6 n7 => by
        rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
        simp only [RegFile.get_set_of_ne _ n6.symm, RegFile.get_set_of_ne _ n7.symm,
          RegFile.get_set_of_ne _ n5.symm, RegFile.get_set_of_ne _ n4.symm,
          RegFile.get_set_of_ne _ n1.symm, RegFile.get_set_of_ne _ n3.symm,
          RegFile.get_set_of_ne _ n2.symm]
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, hdm3,
        by rw [hK .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3a0],
        by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2]; rget_simp,
        by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5]; rget_simp,
        by rw [hK .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3s0],
        by rw [hK .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3s1],
        by rw [hK .t2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3t2],
        by rw [hr11]; rget_simp,
        by rw [hK .t1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3t1],
        by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4]; rget_simp,
        by rw [hK .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3sp],
        by rw [hK .ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3ra],
        by rw [hK .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), h3x26]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl4a⟩ := coreIoExec_comm_nil hE4a
  have hloc4a : BioLocalSramDom ks4a.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm4a])
  obtain ⟨c4, sh4, ks4, hE4b, hR4, ⟨hpc4, hdm4, h4a0, h4a1, h4a2, h4s0, h4s1, h4t2, h4t0, h4t1,
      h4sp, h4ra, h4x26⟩, hdom4, hoff4b⟩ :=
    step_pureSL hR4a hloc4a hpc4a c3_sgFgTailB_ok (P := fun ms =>
      ms.pc = pcAt 0#32 (2 * 956) ∧
      (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec st.1).At outPtr) ⋆
        Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R) ∧
      ms.data.regs.get .a0 = outPtr + 4#32 ∧ ms.data.regs.get .a1 = fPtr + 4#32 ∧
      ms.data.regs.get .a2 = gPtr + 4#32 ∧ ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧
      ms.data.regs.get .t2 = st.2.1 ∧ ms.data.regs.get .t0 = st.2.2 ∧
      ms.data.regs.get .t1 = t1Next ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .x26 = x26) (by
      unfold sgFgTailB
      refine sl_add (v := t2) (by rget_simp; exact h4at2) fun r1 hr1 => ?_
      refine sl_srli (v := t2 >>> 16) (by decide) (by rw [hr1]; rget_simp; rfl) fun r2 hr2 => ?_
      refine sl_srli (v := (t2 >>> 16) >>> 14) (by decide)
        (by rw [hr2]; rget_simp; rfl) fun r3 hr3 => ?_
      refine sl_add (v := a5V) (by rw [hr3, hr2, hr1]; rget_simp; exact h4aa5) fun r4 hr4 => ?_
      refine sl_slli (v := a5V <<< 2) (by decide) (by rw [hr4]; rget_simp) fun r5 hr5 => ?_
      refine sl_or (v := st.1) (by rw [hr5, hr4, hr3]; rget_simp; rfl) fun r6 hr6 => ?_
      have ha0_6 : r6.get .a0 = outPtr := by
        rw [hr6, hr5, hr4, hr3, hr2,
        hr1]; rget_simp; exact h4aa0
      refine sl_sw (old := UInt32.ofBitVec outOld) (R := Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
        Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R)
        (by
          rw [ha0_6, h0Eq, hdm4a]; exact (congrFun (by ac_rfl) _).mp hmem)
            (by rw [ha0_6, h0Eq]; exact houtAl) fun d1 hd1 => ?_
      rw [show r6.get .a0 + (0 : Int64).toBitVec.setWidth 32 = outPtr by rw [ha0_6, h0Eq],
          show r6.get .a3 = st.1 by rw [hr6]; rget_simp] at hd1
      refine sl_add (v := a5V)
        (by rw [hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; exact h4aa5) fun r7 hr7 => ?_
      refine sl_addi (v := outPtr + 4#32) (by rw [hr7]; rget_simp; rw [ha0_6, h4Eq]) fun r8 hr8 =>
        ?_
      refine sl_addi (v := t1Next)
        (by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [h4at1]) fun r9 hr9 => ?_
      have hK : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .t2 → r ≠ .a0 → r ≠ .t1 →
          r9.get r = ks4a.data.regs.get r := fun r n1 n2 n3 n4 n5 => by
        rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
        simp only [RegFile.get_set_of_ne _ n5.symm, RegFile.get_set_of_ne _ n4.symm,
          RegFile.get_set_of_ne _ n3.symm, RegFile.get_set_of_ne _ n1.symm,
          RegFile.get_set_of_ne _ n2.symm]
      refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, (congrFun (by ac_rfl) _).mp hd1,
        by rw [hr9, hr8]; rget_simp,
        by rw [hK .a1 (by decide) (by decide) (by decide) (by decide) (by decide), h4aa1],
        by rw [hK .a2 (by decide) (by decide) (by decide) (by decide) (by decide), h4aa2],
        by rw [hK .s0 (by decide) (by decide) (by decide) (by decide) (by decide), h4as0],
        by rw [hK .s1 (by decide) (by decide) (by decide) (by decide) (by decide), h4as1],
        by rw [hr9, hr8, hr7]; rget_simp; rfl,
        by rw [hK .t0 (by decide) (by decide) (by decide) (by decide) (by decide), h4at0],
        by rw [hr9]; rget_simp,
        by rw [hK .sp (by decide) (by decide) (by decide) (by decide) (by decide), h4asp],
        by rw [hK .ra (by decide) (by decide) (by decide) (by decide) (by decide), h4ara],
        by rw [hK .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h4ax26]⟩, ?_⟩
      repeat rw [fetchPcsOfLeak_append]
      simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
  have ⟨_, _, hfl4b⟩ := coreIoExec_comm_nil hE4b
  have hE4_raw := coreIoExec_chain_nilR hE4a hE4b
  have hTailPcs : blockPcs 0#32 (2 * 932) sgFgTailA ++ blockPcs 0#32 (2 * 946) sgFgTailB =
      blockPcs 0#32 (2 * 932) sgFgTailBody := by decide
  have hE4 : ∀ clks : List (BitVec 30),
    clks.length = (blockPcs 0#32 (2 * 932) sgFgTailBody).length →
      CoreIoExec 3 c3 sh3 clks c4 sh4 [] (blockPcs 0#32 (2 * 932) sgFgTailBody) := fun clks hlen =>
    coreIoExec_castPcs (hE4_raw clks (by rw [hTailPcs]; exact hlen)) hTailPcs
  have hfl4 : sh4.filter = sh3.filter := hfl4b.trans hfl4a
  have hoff4 : bioOffDmemPreserved 3 ks3.data.dmem sh3 sh4 :=
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm4a, hdm3]) hfl4a hoff4a hoff4b
  have hloc4 := bioLocalSramDom_of_iff hloc4a hdom4
  -- 4. Loop branch BGE t1, x0, -72
  have hbge : (!t1Next.slt 0#32) = !(rem == 0) := by
    dsimp only [t1Next]
    cases rem with
    | zero => decide
    | succ r =>
      have hsub : BitVec.ofNat 32 (r + 1) + (-1 : Int64).toBitVec.setWidth 32 =
        BitVec.ofNat 32 r := by
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      rw [hsub, bv32_slt_zero_false_fg (by omega)]
      rfl
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, _, hoff5⟩ :=
    step_pureBge hR4 hloc4 hpc4 c3_sgFgBge_ok (tgtOff := 2 * 920) (by decide) (by decide)
  have hpc5' : ks5.pc = pcAt 0#32 (if rem == 0 then 2 * 958 else 2 * 920) := by
    rw [hpc5, h4t1, RegFile.get_x0, hbge]
    cases rem with
    | zero =>
      rewrite [show ((0 == 0) : Bool) = true from rfl, show (!true) = false from rfl,
        ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
      exact pcAt_eq_fg rfl
    | succ r =>
      have hne : ((r + 1 == 0) : Bool) = false := beq_false_of_ne (Nat.succ_ne_zero r)
      rw [hne, show (!false) = true from rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  have hEall :=
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE23) hE4) hE5
  have hPcs : (((blockPcs 0#32 (2 * 920) sgFgHeadBody ++ ([BitVec.ofNat 32 (2 * 924)] ++ midPcs)) ++
      blockPcs 0#32 (2 * 932) sgFgTailBody) ++ [BitVec.ofNat 32 (2 * 956)]) =
      sgFgIterPcs (rem == 0) := by simp only [sgFgIterPcs, midPcs, List.append_assoc]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a =>
    by rw [hdom4 a, hdm4a]) (by rw [hfl4, hfl23, hfl1])
    (bioOffDmemPreserved_trans'' (by intro a; rw [hdm3]) (by rw [hfl23, hfl1])
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hfl1 hoff1 hoff23) hoff4) hoff5
  exact ⟨c5, sh5, ks5, fun clks hlen =>
    coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR5, hpc5', by rw [hd5]; exact hdm4, by rw [hd5]; exact h4a0, by rw [hd5]; exact h4a1,
    by rw [hd5]; exact h4a2, by rw [hd5]; exact h4s0, by rw [hd5]; exact h4s1,
    by rw [hd5]; exact h4t2, by rw [hd5]; exact h4t0, by rw [hd5]; exact h4t1,
    by rw [hd5]; exact h4sp, by rw [hd5]; exact h4ra, by rw [hd5]; exact h4x26,
    fun a => by rw [hd5, hdom4 a, hdm4a], hoffAll⟩

/-- Unified loop + epilogue induction for `sg_update_fg`: handles BOTH `alias = false`
(disjoint `out`) and `alias = true` (in-place `out = g`, where `outPtr + 4 = gPtr`). -/
private theorem sgFg_loop_io (alias : Bool) {outPtr fPtr gPtr s0 s1 t2 t0 sp ra x26 : BitVec 32}
    {fs gs outOlds : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 920))
    (houtAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true) (hraEven : ra.getLsbD 0 = false)
    (hne : fs ≠ []) (hfg : fs.length = gs.length) (hLt : fs.length ≤ 16)
    (hAlias : alias = true → outPtr + 4#32 = gPtr)
    (hOutLen : alias = false → outOlds.length = fs.length + 1)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = fPtr)
    (ha2 : ks₀.data.regs.get .a2 = gPtr) (hs0 : ks₀.data.regs.get .s0 = s0)
    (hs1 : ks₀.data.regs.get .s1 = s1) (ht2 : ks₀.data.regs.get .t2 = t2)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 =
      BitVec.ofNat 32 (fs.length - 1))
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hx26 : ks₀.data.regs.get .x26 = x26)
    (hmem : ks₀.data.dmem =⋆
      (if alias then WordsAt fPtr fs ⋆ Eq ((UInt32.ofBitVec (outOlds.headD 0#32)).At outPtr) ⋆
        WordsAt gPtr gs
       else WordsAt outPtr outOlds ⋆ WordsAt fPtr fs ⋆ WordsAt gPtr gs) ⋆ R) :
    let res := sgFgLoop s0 s1 t2 t0 fs gs
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length =
          ((List.replicate (fs.length - 1) (sgFgIterPcs false)).flatten ++ sgFgIterPcs true ++
            blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)]).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' []
          ((List.replicate (fs.length - 1) (sgFgIterPcs false)).flatten ++ sgFgIterPcs true ++
            blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)])) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        (if alias then WordsAt fPtr fs ⋆ WordsAt outPtr res.1
         else WordsAt outPtr res.1 ⋆ WordsAt fPtr fs ⋆ WordsAt gPtr gs) ⋆ R) ∧
      ks'.data.regs.get .a5 = res.2 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  induction fs generalizing gs outOlds outPtr fPtr gPtr t2 t0 R core₀ shared₀ ks₀ with
  | nil => exact absurd rfl hne
  | cons fk fs' ih =>
    cases gs with
    | nil => simp at hfg
    | cons gk gs' =>
      have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p =>
        BitVec.add_zero p
      cases fs' with
      | nil =>
        cases gs' with
        | cons _ _ => simp at hfg
        | nil =>
          -- Base case: single last limb [fk], [gk], rem = 0
          have hmemStep : ∃ (out1 : BitVec 32) (R1 : Mem 32 → Prop),
              (ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec (outOlds.headD 0#32)).At outPtr) ⋆
                Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R1) ∧
              (∀ w0 w1 dm,
                (dm =⋆ Eq ((UInt32.ofBitVec w0).At outPtr) ⋆
                  Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R1) →
                ∃ R2,
                  (dm =⋆ Eq ((UInt32.ofBitVec out1).At (outPtr + 4#32)) ⋆ R2) ∧
                  (∀ dm', (dm' =⋆ Eq ((UInt32.ofBitVec w1).At (outPtr + 4#32)) ⋆ R2) →
                    (dm' =⋆ (if alias then WordsAt fPtr [fk] ⋆ WordsAt outPtr [w0, w1]
                      else WordsAt outPtr [w0, w1] ⋆ WordsAt fPtr [fk] ⋆ WordsAt gPtr [gk]) ⋆
                        R))) := by
            cases alias
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
              match outOlds, hOutLen rfl with
              | [o0, o1], _ =>
                refine ⟨o1, Eq ((UInt32.ofBitVec o1).At (outPtr + 4#32)) ⋆
                  Eq (([] : List UInt8).At (outPtr + 4#32 + 4#32)) ⋆
                  Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                  Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R, ?_, ?_⟩
                · rw [wordsAt_cons outPtr, wordsAt_cons (outPtr + 4#32), wordsAt_cons fPtr,
                    wordsAt_cons gPtr] at hmem
                  simp only [WordsAt] at hmem
                  dsimp only [List.headD]; exact (congrFun (by ac_rfl) _).mp hmem
                · intro w0 w1 dm hdm
                  refine ⟨Eq ((UInt32.ofBitVec w0).At outPtr) ⋆ Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
                    Eq ((UInt32.ofBitVec gk).At gPtr) ⋆
                      Eq (([] : List UInt8).At (outPtr + 4#32 + 4#32)) ⋆
                    Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                      Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R,
                    (congrFun (by ac_rfl) _).mp hdm, fun dm' hdm' => ?_⟩
                  simp only [WordsAt]; exact (congrFun (by ac_rfl) _).mp hdm'
            · simp only [↓reduceIte] at hmem ⊢
              have hgEq : outPtr + 4#32 = gPtr := hAlias rfl
              refine ⟨gk, Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R, ?_, ?_⟩
              · rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
                simp only [WordsAt] at hmem; exact (congrFun (by ac_rfl) _).mp hmem
              · intro w0 w1 dm hdm
                refine ⟨Eq ((UInt32.ofBitVec w0).At outPtr) ⋆ Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
                  Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                    Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R,
                  by rw [hgEq]; exact (congrFun (by ac_rfl) _).mp hdm, fun dm' hdm' => ?_⟩
                rw [wordsAt_cons fPtr, wordsAt_cons outPtr, wordsAt_cons (outPtr + 4#32), hgEq]
                simp only [WordsAt]; rw [hgEq] at hdm'; exact (congrFun (by ac_rfl) _).mp hdm'
          obtain ⟨out1, R1, hMem1, hPost⟩ := hmemStep
          obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, h1a0, _, _, _, _, h1t2, h1t0, _, h1sp, h1ra,
            h1x26, hdom1, hoff1⟩ :=
            sgFg_iter_step (rem := 0) (outOld := outOlds.headD 0#32) (R := R1) hrel₀ hlocal₀ hpc₀
              houtAl hfAl hgAl (by decide) ha0 ha1 ha2 hs0 hs1 ht2 ht0 ht1 hsp hra hx26 hMem1
          have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
          have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
          let st := sgFgStep s0 s1 t2 t0 fk gk true
          let top := ((st.2.1 >>> 16) >>> 14) ||| (st.2.2 <<< 2)
          obtain ⟨R2, hdm1', hFin⟩ := hPost st.1 top ks1.data.dmem hdm1
          obtain ⟨c2, sh2, ks2, hE2, hR2, ⟨hpc2, hdm2, h2a5, h2sp, h2ra, h2x26⟩, hdom2, hoff2⟩ :=
            step_pureSL hR1 hloc1 hpc1 c3_sgFgEpil_ok (P := fun ms =>
              ms.pc = pcAt 0#32 (2 * 965) ∧
              (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec top).At (outPtr + 4#32)) ⋆ R2) ∧
              ms.data.regs.get .a5 = top ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
              ms.data.regs.get .x26 = x26) (by
              unfold sgFgEpilBody
              refine sl_add (v := st.2.1) (by rget_simp; exact h1t2) fun q1 hq1 => ?_
              refine sl_srli (v := st.2.1 >>> 16) (by decide)
                (by rw [hq1]; rget_simp; rfl) fun q2 hq2 => ?_
              refine sl_srli (v := (st.2.1 >>> 16) >>> 14) (by decide)
                (by rw [hq2]; rget_simp; rfl) fun q3 hq3 => ?_
              refine sl_slli (v := st.2.2 <<< 2) (by decide)
                (by rw [hq3, hq2, hq1]; rget_simp; rw [h1t0]; rfl) fun q4 hq4 => ?_
              refine sl_or (v := top) (by rw [hq4, hq3]; rget_simp; rfl) fun q5 hq5 => ?_
              have ha0_5 : q5.get .a0 = outPtr + 4#32 := by
                rw [hq5, hq4, hq3, hq2,
                hq1]; rget_simp; exact h1a0
              refine sl_sw (old := UInt32.ofBitVec out1) (R := R2)
                (by rw [ha0_5, h0Eq]; exact hdm1')
                (by rw [ha0_5, h0Eq]; exact isAligned_w32_add houtAl 4 (by decide)) fun d1 hd1 => ?_
              rw [show q5.get .a0 + (0 : Int64).toBitVec.setWidth 32 =
                outPtr + 4#32 by rw [ha0_5, h0Eq],
                  show q5.get .a5 = top by rw [hq5]; rget_simp] at hd1
              refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, hd1,
                by rw [hq5]; rget_simp,
                by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; exact h1sp,
                by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; exact h1ra,
                by rw [hq5, hq4, hq3, hq2, hq1]; rget_simp; exact h1x26⟩, ?_⟩
              repeat rw [fetchPcsOfLeak_append]
              simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
          have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
          have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
          obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
            step_pureJr hR2 hloc2 hpc2 c3_sgFgRet_ok h2ra hraEven
          have hE := coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3
          have hP : (sgFgIterPcs (0 == 0) ++ blockPcs 0#32 (2 * 958) sgFgEpilBody) ++
            [BitVec.ofNat 32 (2 * 965)] =
              ((List.replicate ([fk].length - 1) (sgFgIterPcs false)).flatten ++ sgFgIterPcs true ++
                blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)]) := by
            simp only [beq_self_eq_true, List.length_singleton, Nat.sub_self, List.replicate_zero,
              List.flatten_nil, List.nil_append, List.append_assoc]
          have hdm3 : ks3.data.dmem = ks2.data.dmem := congrArg MachineData.dmem hd3
          have hr3 : ks3.data.regs = ks2.data.regs := congrArg MachineData.regs hd3
          exact ⟨c3, sh3, ks3, fun clks hlen =>
            coreIoExec_castPcs (hE clks (by rw [hP]; exact hlen)) hP,
            hR3, hpc3, by rw [hdm3]; exact hFin _ hdm2, by rw [hr3]; exact h2a5,
            by rw [hr3]; exact h2sp, by rw [hr3]; exact h2ra, by rw [hr3]; exact h2x26,
            fun a => by rw [hdm3, hdom2 a, hdom1 a],
            bioOffDmemPreserved_trans'' (fun a => by rw [hdom2 a, hdom1 a]) (by rw [hfl2, hfl1])
              (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3⟩
      | cons f1 fs'' =>
        cases gs' with
        | nil => simp at hfg
        | cons g1 gs'' =>
          -- Inductive case: rem = (f1 :: fs'').length ≥ 1
          let rem := (f1 :: fs'').length
          let out0 := outOlds.headD 0#32
          let outRest := outOlds.tail
          have hStepMem : ∃ R1,
              (ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec out0).At outPtr) ⋆
                Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R1) ∧
              (∀ w dm, (dm =⋆ Eq ((UInt32.ofBitVec w).At outPtr) ⋆
                  Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R1) →
                (dm =⋆ (if alias then WordsAt (fPtr + 4#32) (f1 :: fs'') ⋆
                    Eq ((UInt32.ofBitVec (([gk]).headD 0#32)).At (outPtr + 4#32)) ⋆
                      WordsAt (gPtr + 4#32) (g1 :: gs'')
                  else WordsAt (outPtr + 4#32) outRest ⋆ WordsAt (fPtr + 4#32) (f1 :: fs'') ⋆
                    WordsAt (gPtr + 4#32) (g1 :: gs'')) ⋆
                  (if alias then Eq ((UInt32.ofBitVec w).At outPtr) ⋆
                    Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ R
                   else Eq ((UInt32.ofBitVec w).At outPtr) ⋆ Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
                     Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R))) := by
            cases alias
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
              cases outOlds with
              | nil => have := hOutLen rfl; simp at this
              | cons o0 os =>
                refine ⟨WordsAt (outPtr + 4#32) os ⋆ WordsAt (fPtr + 4#32) (f1 :: fs'') ⋆
                  WordsAt (gPtr + 4#32) (g1 :: gs'') ⋆ R, ?_, fun w dm hdm => ?_⟩
                · rw [wordsAt_cons outPtr, wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
                  dsimp only [out0, List.headD]; exact (congrFun (by ac_rfl) _).mp hmem
                · dsimp only [outRest, List.tail]; exact (congrFun (by ac_rfl) _).mp hdm
            · simp only [↓reduceIte] at hmem ⊢
              have hgEq : outPtr + 4#32 = gPtr := hAlias rfl
              refine ⟨WordsAt (fPtr + 4#32) (f1 :: fs'') ⋆ WordsAt (gPtr + 4#32) (g1 :: gs'') ⋆ R,
                by rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem; exact (congrFun
                    (by ac_rfl) _).mp hmem,
                fun w dm hdm =>
                  by rw [hgEq]; dsimp only [List.headD]; exact (congrFun (by ac_rfl) _).mp hdm⟩
          obtain ⟨R1, hMem1, hNextMem⟩ := hStepMem
          have hRemNe0 : (rem == 0) = false := by
            dsimp only [rem]; exact beq_false_of_ne (Nat.succ_ne_zero _)
          obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, h1a0, h1a1, h1a2, h1s0, h1s1, h1t2, h1t0,
            h1t1,
              h1sp, h1ra, h1x26, hdom1, hoff1⟩ :=
            sgFg_iter_step (rem := rem) (outOld := out0) (R := R1) hrel₀ hlocal₀ hpc₀
              houtAl hfAl hgAl (by dsimp only [rem]; simp only [List.length_cons] at hLt ⊢; omega)
              ha0 ha1 ha2 hs0 hs1 ht2 ht0
              (by simpa [rem] using ht1) hsp hra hx26 hMem1
          rw [hRemNe0] at hE1 hpc1 hdm1 h1t2 h1t0
          have hpc1' : ks1.pc = pcAt 0#32 (2 * 920) := by
            rw [hpc1, ite_eq_right Bool.false_ne_true]
          have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
          have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
          have hDec : BitVec.ofNat 32 rem + (-1 : Int64).toBitVec.setWidth 32 =
              BitVec.ofNat 32 ((f1 :: fs'').length - 1) := by
            dsimp only [rem]; simp only [List.length_cons, Nat.add_sub_cancel]
            rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
              BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
          let st := sgFgStep s0 s1 t2 t0 fk gk false
          let nextOutOlds := if alias then [gk] else outRest
          let Rnext :=
            if alias then Eq ((UInt32.ofBitVec st.1).At outPtr) ⋆
            Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ R
            else Eq ((UInt32.ofBitVec st.1).At outPtr) ⋆ Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
              Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R
          obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, h2a5, h2sp, h2ra, h2x26, hdom2, hoff2⟩ :=
            ih (gs := g1 :: gs'') (outOlds := nextOutOlds) (R := Rnext) hR1 hloc1 hpc1'
              (isAligned_w32_add houtAl 4 (by decide)) (isAligned_w32_add hfAl 4 (by decide))
              (isAligned_w32_add hgAl 4 (by decide)) (by simp)
              (by simpa using hfg) (by simp only [List.length_cons] at hLt ⊢; omega)
              (fun ha => by rw [hAlias ha])
              (fun hf => by
                dsimp only [nextOutOlds, outRest]; rw [hf]; simp only [Bool.false_eq_true,
                  ↓reduceIte]
                have := hOutLen hf; cases outOlds with | nil => simp at this | cons _ os =>
                  simp at this ⊢; omega)
              h1a0 h1a1 h1a2 h1s0 h1s1 h1t2 h1t0 (h1t1.trans hDec) h1sp h1ra h1x26
              (by
                have hM := hNextMem st.1 ks1.data.dmem hdm1
                cases alias <;> simpa only [nextOutOlds, Rnext, Bool.false_eq_true,
                  ↓reduceIte] using hM)
          have hE := coreIoExec_chain_nilR hE1 hE2
          have hP : sgFgIterPcs false ++
              ((List.replicate ((f1 :: fs'').length - 1) (sgFgIterPcs false)).flatten ++
                sgFgIterPcs true ++
                blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)]) =
              ((List.replicate ((fk :: f1 :: fs'').length - 1) (sgFgIterPcs false)).flatten ++
                sgFgIterPcs true ++
                blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)]) := by
            have hSub : (fk :: f1 :: fs'').length - 1 = ((f1 :: fs'').length - 1) + 1 := by simp
            rw [hSub, List.replicate_succ, List.flatten_cons]; simp only [List.append_assoc]
          have hdmFinal : ks2.data.dmem =⋆
              (if alias then WordsAt fPtr (fk :: f1 :: fs'') ⋆
                WordsAt outPtr (sgFgLoop s0 s1 t2 t0 (fk :: f1 :: fs'') (gk :: g1 :: gs'')).1
               else WordsAt outPtr (sgFgLoop s0 s1 t2 t0 (fk :: f1 :: fs'') (gk :: g1 :: gs'')).1 ⋆
                 WordsAt fPtr (fk :: f1 :: fs'') ⋆ WordsAt gPtr (gk :: g1 :: gs'')) ⋆ R := by
            cases alias
            · simp only [Bool.false_eq_true, ↓reduceIte, Rnext, sgFgLoop] at hdm2 ⊢
              rw [wordsAt_cons outPtr, wordsAt_cons fPtr, wordsAt_cons gPtr]
              exact (congrFun (by ac_rfl) _).mp hdm2
            · simp only [↓reduceIte, Rnext, sgFgLoop] at hdm2 ⊢
              rw [wordsAt_cons outPtr, wordsAt_cons fPtr]
              exact (congrFun (by ac_rfl) _).mp hdm2
          exact ⟨c2, sh2, ks2, fun clks hlen =>
            coreIoExec_castPcs (hE clks (by rw [hP]; exact hlen)) hP,
            hR2, hpc2, hdmFinal, h2a5, h2sp, h2ra, h2x26, fun a => by rw [hdom2 a, hdom1 a],
            bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

/-- **`CoreIoExec` Contract for `sg_update_fg` (`0x0708 .. 0x0798`), both disjoint (`alias = false`)
and in-place (`alias = true`, `outPtr = gPtr`).** -/
theorem sgUpdateFg_io (alias : Bool) {outPtr fPtr gPtr s0 s1 sp ra x26 : BitVec 32}
    {f g outOlds : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 900))
    (houtAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true) (hraEven : ra.getLsbD 0 = false)
    (hfLen : 2 ≤ f.length) (hfLt : f.length ≤ 17) (hfg : f.length = g.length)
    (hAlias : alias = true → outPtr = gPtr)
    (hOutLen : alias = false → outOlds.length = f.length)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = fPtr)
    (ha2 : ks₀.data.regs.get .a2 = gPtr) (hs0 : ks₀.data.regs.get .s0 = s0)
    (hs1 : ks₀.data.regs.get .s1 = s1) (ht1 : ks₀.data.regs.get .t1 =
      BitVec.ofNat 32 (f.length - 1))
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hx26 : ks₀.data.regs.get .x26 = x26)
    (hmem : ks₀.data.dmem =⋆
      (if alias then WordsAt fPtr f ⋆ WordsAt gPtr g
       else WordsAt outPtr outOlds ⋆ WordsAt fPtr f ⋆ WordsAt gPtr g) ⋆ R) :
    let res := sgUpdateFgWords s0 s1 f g
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (sgUpdateFgPcs (f.length - 1)).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] (sgUpdateFgPcs (f.length - 1))) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆
        (if alias then WordsAt fPtr f ⋆ WordsAt outPtr res.1
         else WordsAt outPtr res.1 ⋆ WordsAt fPtr f ⋆ WordsAt gPtr g) ⋆ R) ∧
      ks'.data.regs.get .a5 = res.2 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  cases f with
  | nil => simp at hfLen
  | cons f0 fs =>
    cases g with
    | nil => simp at hfg
    | cons g0 gs =>
      have h0Eq : ∀ p : BitVec 32, p + (0 : Int64).toBitVec.setWidth 32 = p := fun p =>
        BitVec.add_zero p
      have h4Eq : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
      have hProlMem : ∃ R0, ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec f0).At fPtr) ⋆
          Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R0 := by
        cases alias
        · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
          exact ⟨WordsAt outPtr outOlds ⋆ WordsAt (fPtr + 4#32) fs ⋆ WordsAt (gPtr + 4#32) gs ⋆ R,
            (congrFun (by ac_rfl) _).mp hmem⟩
        · simp only [↓reduceIte] at hmem
          rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
          exact ⟨WordsAt (fPtr + 4#32) fs ⋆ WordsAt (gPtr + 4#32) gs ⋆ R,
            (congrFun (by ac_rfl) _).mp hmem⟩
      obtain ⟨R0, hMem0⟩ := hProlMem
      let t2_0 := s0 * f0 + s1 * g0
      let c0 : BitVec 32 := if t2_0.ult (s1 * g0) then 1#32 else 0#32
      let t0_0 := (rvMulhsu s0 f0 + rvMulhsu s1 g0) + c0
      have hDec : BitVec.ofNat 32 ((f0 :: fs).length - 1) + (-1 : Int64).toBitVec.setWidth 32 =
          BitVec.ofNat 32 (fs.length - 1) := by
        rw [show (f0 :: fs).length - 1 =
          (fs.length - 1) + 1 by simp only [List.length_cons] at hfLen ⊢; omega,
          show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, h1a0, h1a1, h1a2, h1s0, h1s1, h1t2, h1t0, h1t1,
        h1sp, h1ra, h1x26⟩,
          _, hoff1⟩ :=
        step_pureSL hrel₀ hlocal₀ hpc₀ c3_sgFgProl_ok (P := fun ms =>
          ms.pc = pcAt 0#32 (2 * 920) ∧ ms.data.dmem = ks₀.data.dmem ∧
          ms.data.regs.get .a0 = outPtr ∧ ms.data.regs.get .a1 = fPtr + 4#32 ∧
          ms.data.regs.get .a2 = gPtr + 4#32 ∧ ms.data.regs.get .s0 = s0 ∧
            ms.data.regs.get .s1 = s1 ∧
          ms.data.regs.get .t2 = t2_0 ∧ ms.data.regs.get .t0 = t0_0 ∧
          ms.data.regs.get .t1 = BitVec.ofNat 32 (fs.length - 1) ∧
          ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
          unfold sgFgProlBody
          refine sl_lw (v := f0) (R := Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R0)
            (by
              rw [ha1, h0Eq]; exact (congrFun (by ac_rfl) _).mp hMem0)
                (by rw [ha1, h0Eq]; exact hfAl) fun r1 hr1 => ?_
          refine sl_lw (v := g0) (R := Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ R0)
            (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact (congrFun (by ac_rfl) _).mp hMem0)
            (by rw [hr1]; rget_simp; rw [ha2, h0Eq]; exact hgAl) fun r2 hr2 => ?_
          refine sl_mul (v := s0 * f0) (by rw [hr2, hr1]; rget_simp; rw [hs0]) fun r3 hr3 => ?_
          refine sl_mulhsu (v := rvMulhsu s0 f0)
            (by rw [hr3, hr2, hr1]; rget_simp; rw [hs0]) fun r4 hr4 => ?_
          refine sl_mul (v := s1 * g0)
            (by rw [hr4, hr3, hr2]; rget_simp; rw [hr1]; rget_simp; rw [hs1]) fun r5 hr5 => ?_
          refine sl_mulhsu (v := rvMulhsu s1 g0)
            (by rw [hr5, hr4, hr3, hr2]; rget_simp; rw [hr1]; rget_simp; rw [hs1]) fun r6 hr6 => ?_
          refine sl_add (v := t2_0) (by rw [hr6, hr5, hr4, hr3]; rget_simp; rfl) fun r7 hr7 => ?_
          refine sl_addi (v := fPtr + 4#32)
            (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha1, h4Eq]) fun r8 hr8 => ?_
          refine sl_sltu (v := c0) (by rw [hr8, hr7, hr6, hr5]; rget_simp; rfl) fun r9 hr9 => ?_
          refine sl_addi (v := gPtr + 4#32)
            (by
              rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; rget_simp; rw [ha2,
                h4Eq]) fun r10 hr10 => ?_
          refine sl_addi (v := BitVec.ofNat 32 (fs.length - 1)) (by
            rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
              hr1]; rget_simp; rw [ht1]; exact hDec) fun r11 hr11 => ?_
          refine sl_add (v := rvMulhsu s0 f0 + rvMulhsu s1 g0)
            (by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4]; rget_simp) fun r12 hr12 => ?_
          refine sl_add (v := t0_0) (by rw [hr12, hr11, hr10, hr9]; rget_simp; rfl) fun r13 hr13 =>
            ?_
          have hK : ∀ r : Reg, r ≠ .a3 → r ≠ .a4 → r ≠ .t2 → r ≠ .gp → r ≠ .tp → r ≠ .a1 →
            r ≠ .a2 → r ≠ .t1 → r ≠ .t0 →
              r13.get r = ks₀.data.regs.get r := fun r n1 n2 n3 n4 n5 n6 n7 n8 n9 => by
            rw [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
            simp only [RegFile.get_set_of_ne _ n9.symm, RegFile.get_set_of_ne _ n8.symm,
              RegFile.get_set_of_ne _ n7.symm, RegFile.get_set_of_ne _ n1.symm,
              RegFile.get_set_of_ne _ n6.symm, RegFile.get_set_of_ne _ n3.symm,
              RegFile.get_set_of_ne _ n5.symm, RegFile.get_set_of_ne _ n4.symm,
              RegFile.get_set_of_ne _ n2.symm]
          refine execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, rfl,
            by rw [hK .a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), ha0],
            by rw [hr13, hr12, hr11, hr10, hr9, hr8]; rget_simp,
            by rw [hr13, hr12, hr11, hr10]; rget_simp,
            by rw [hK .s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs0],
            by rw [hK .s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hs1],
            by rw [hr13, hr12, hr11, hr10, hr9, hr8, hr7]; rget_simp,
            by rw [hr13]; rget_simp,
            by rw [hr13, hr12, hr11]; rget_simp,
            by rw [hK .sp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hsp],
            by rw [hK .ra (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hra],
            by rw [hK .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), hx26]⟩, ?_⟩
          repeat rw [fetchPcsOfLeak_append]
          simp only [fetchPcsOfLeak, blockPcs, List.cons_append, List.nil_append])
      have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
      have hloc1 : BioLocalSramDom ks1.data.dmem := bioLocalSramDom_of_iff hlocal₀
        (by intro a; rw [hdm1])
      let nextOutOlds := if alias then [g0] else outOlds
      let Rloop := if alias then Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ R
        else Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R
      obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, h2a5, h2sp, h2ra, h2x26, hdom2, hoff2⟩ :=
        sgFg_loop_io alias (outOlds := nextOutOlds) (R := Rloop) hR1 hloc1 hpc1
          houtAl (isAligned_w32_add hfAl 4 (by decide)) (isAligned_w32_add hgAl 4
            (by decide)) hraEven
          (by intro h; subst h; simp at hfLen)
          (by simpa using hfg) (by simp only [List.length_cons] at hfLt; omega)
          (fun ha => by rw [hAlias ha])
          (fun hf => by dsimp only [nextOutOlds]; rw [hf]; simpa using hOutLen hf)
          h1a0 h1a1 h1a2 h1s0 h1s1 h1t2 h1t0 h1t1 h1sp h1ra h1x26
          (by
            rw [hdm1]; cases alias
            · simp only [Bool.false_eq_true, ↓reduceIte, nextOutOlds, Rloop] at hmem ⊢
              rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
              exact (congrFun (by ac_rfl) _).mp hmem
            · simp only [↓reduceIte, nextOutOlds, Rloop, List.headD] at hmem ⊢
              rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
              rw [hAlias rfl]; exact (congrFun (by ac_rfl) _).mp hmem)
      have hE := coreIoExec_chain_nilR hE1 hE2
      have hP : blockPcs 0#32 (2 * 900) sgFgProlBody ++
          ((List.replicate (fs.length - 1) (sgFgIterPcs false)).flatten ++ sgFgIterPcs true ++
            blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [BitVec.ofNat 32 (2 * 965)]) =
          sgUpdateFgPcs ((f0 :: fs).length - 1) := by
        simp only [sgUpdateFgPcs, List.length_cons, Nat.add_sub_cancel, List.append_assoc]
      have hdmFinal : ks2.data.dmem =⋆
          (if alias then WordsAt fPtr (f0 :: fs) ⋆
            WordsAt outPtr (sgUpdateFgWords s0 s1 (f0 :: fs) (g0 :: gs)).1
           else WordsAt outPtr (sgUpdateFgWords s0 s1 (f0 :: fs) (g0 :: gs)).1 ⋆
             WordsAt fPtr (f0 :: fs) ⋆ WordsAt gPtr (g0 :: gs)) ⋆ R := by
        cases alias
        · simp only [Bool.false_eq_true, ↓reduceIte, Rloop, sgUpdateFgWords] at hdm2 ⊢
          dsimp only [t2_0, c0, t0_0] at hdm2
          rw [wordsAt_cons fPtr, wordsAt_cons gPtr]; exact (congrFun (by ac_rfl) _).mp hdm2
        · simp only [↓reduceIte, Rloop, sgUpdateFgWords] at hdm2 ⊢
          dsimp only [t2_0, c0, t0_0] at hdm2
          rw [wordsAt_cons fPtr]; exact (congrFun (by ac_rfl) _).mp hdm2
      exact ⟨c2, sh2, ks2, fun clks hlen =>
        coreIoExec_castPcs (hE clks (by rw [hP]; exact hlen)) hP,
        hR2, hpc2, hdmFinal, h2a5, h2sp, h2ra, h2x26, fun a => by rw [hdom2 a, hdm1],
        bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) hfl1 hoff1 hoff2⟩

/-! ## 3. `c3_wait_ev` (`0x08a0 .. 0x08a6`) -/

noncomputable def c3WaitEvPcs : List (BitVec 32) :=
  [ BitVec.ofNat 32 (2 * 1104), BitVec.ofNat 32 (2 * 1105)
  , BitVec.ofNat 32 (2 * 1106), BitVec.ofNat 32 (2 * 1107) ]

private theorem c3_waitEv_chks :
    checkBioInsnAt (c23TextWords 3) 1104 2 (.ADD .x27 .x0 .a0) = true ∧
    checkBioInsnAt (c23TextWords 3) 1105 2 (.ADD .a1 .x0 .x30) = true ∧
    checkBioInsnAt (c23TextWords 3) 1106 2 (.ADD .x29 .x0 .a0) = true ∧
    checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop 1107)
      [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] = true := by decide +kernel

/-- **`CoreIoExec` Contract for `c3_wait_ev` (`0x08a0 .. 0x08a6`):**
sets `eventMask := mask`, waits on `x30`, clears `mask.extractLsb' 0 24`, returns to `ra`. -/
theorem c3WaitEv_io {mask sp ra : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pcAt 0#32 (2 * 1104))
    (hraEven : ra.getLsbD 0 = false)
    (ha0 : ks₀.data.regs.get .a0 = mask) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (hready : mask = 0#32 ∨ (mask &&& shared₀.aggregatedEvents) ≠ 0#32) :
    let m24 := mask.extractLsb' 0 24
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = c3WaitEvPcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared'
          [.evWait mask shared₀.aggregatedEvents, .evClr m24] c3WaitEvPcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      shared'.fifos = shared₀.fifos ∧
      shared'.eventBits = shared₀.eventBits &&& ~~~m24 ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cMask, cWait, cClr, cRet⟩ := c3_waitEv_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hevm1, hsh1, hoff1⟩ :=
    step_evMask_ex hrel₀ hpc₀ (Or.inl rfl) cMask (by decide) ha0
  subst hsh1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hsh2, hoff2⟩ :=
    step_evWait_ex hR1 (hpc1.trans (pcAt_eq_fg rfl)) (Or.inl rfl) cWait (by decide) (by decide)
      (by rw [hevm1]; exact hready)
  subst hsh2
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, hf3, hev3, hfl3, hoff3⟩ :=
    step_evClr_ex (v := mask) hR2 (hpc2.trans (pcAt_eq_fg rfl)) (Or.inl rfl) cClr (by decide)
      (by rw [hr2, hr1]; rget_simp; exact ha0)
  have hr3 : ks3.data.regs = ks2.data.regs := congrArg MachineData.regs hd3
  have hdm3 : ks3.data.dmem = ks2.data.dmem := congrArg MachineData.dmem hd3
  have hloc3 : BioLocalSramDom ks3.data.dmem := bioLocalSramDom_of_iff hlocal₀
    (by intro a; rw [hdm3, hdm2, hdm1])
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureJr hR3 hloc3 (hpc3.trans (pcAt_eq_fg rfl)) cRet
      (by rw [hr3, hr2, hr1]; rget_simp; exact hra) hraEven
  have ⟨hf4, hev4, hfl4⟩ := coreIoExec_comm_nil hE4
  rw [hevm1] at hE2
  have hE12 := coreIoExec_chain_nilL hE1 hE2
  have hE123 := coreIoExec_chain hE12 hE3
  have hEall := coreIoExec_chain_nilR hE123 hE4
  have hPcs : (([BitVec.ofNat 32 (2 * 1104)] ++ [BitVec.ofNat 32 (2 * 1105)]) ++
      [BitVec.ofNat 32 (2 * 1106)]) ++ [BitVec.ofNat 32 (2 * 1107)] = c3WaitEvPcs := rfl
  exact ⟨c4, sh4, ks4, fun clks hlen =>
      coreIoExec_castPcs (hEall clks (by rw [hPcs]; exact hlen)) hPcs,
    hR4, hpc4, by rw [hd4, hdm3, hdm2, hdm1],
    by rw [hd4, hr3, hr2, hr1]; rget_simp; exact hsp,
    by rw [hd4, hr3, hr2, hr1]; rget_simp; exact hra,
    by rw [hf4, hf3], by rw [hev4, hev3], by rw [hfl4, hfl3],
    bioOffDmemPreserved_trans'' (by intro a; rw [hdm3, hdm2, hdm1]) hfl3
      (bioOffDmemPreserved_trans'' (by intro a; rw [hdm2, hdm1]) rfl
        (bioOffDmemPreserved_trans'' (by intro a; rw [hdm1]) rfl hoff1 hoff2) hoff3) hoff4⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
