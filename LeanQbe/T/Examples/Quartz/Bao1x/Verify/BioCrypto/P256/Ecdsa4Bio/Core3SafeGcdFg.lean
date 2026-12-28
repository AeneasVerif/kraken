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

private abbrev chkS (h : Nat) (b : List (Nat × Instr)) : Prop :=
  checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop h) b = true

private theorem pcAt_eq_fg {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem bioOff_eq {m0 m1 : Mem 32} {sh0 sh1 sh2 : BioSharedState}
    (hm : m1 = m0) (hf : sh1.filter = sh0.filter)
    (h1 : bioOffDmemPreserved 3 m0 sh0 sh1) (h2 : bioOffDmemPreserved 3 m1 sh1 sh2) :
    bioOffDmemPreserved 3 m0 sh0 sh2 :=
  bioOffDmemPreserved_trans'' (fun _ => by rw [hm]) hf h1 h2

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

private theorem wordsAt_cons (addr w : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt addr (w :: ws) = Eq ((UInt32.ofBitVec w).At addr) ⋆ WordsAt (addr + 4#32) ws := rfl

private theorem bv32_ne_zero_fg {m : Nat} (h1 : 0 < m) (h2 : m < 2 ^ 32) :
    bv32 m ≠ 0#32 := fun heq => by
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, BitVec.toNat_zero] at this; omega

private theorem bv32_slt_zero_false_fg {m : Nat} (hm : m < 2 ^ 31) :
    (bv32 m).slt 0#32 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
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
      | nil => cases gs with | nil => rfl | cons _ _ => simp at hEq
      | cons f1 fs' =>
        cases gs with
        | nil => simp at hEq
        | cons g1 gs' =>
          simp only [sgFgLoop, List.length_cons]
          rw [ih _ _ (g1 :: gs') (by simpa using hEq)]
          simp only [List.length_cons]

theorem sgUpdateFgWords_len (s0 s1 : BitVec 32) (f g : List (BitVec 32))
    (hne : f ≠ []) (hEq : f.length = g.length) :
    (sgUpdateFgWords s0 s1 f g).1.length = f.length := by
  cases f with
  | nil => exact absurd rfl hne
  | cons f0 fs =>
    cases g with
    | nil => simp at hEq
    | cons g0 gs =>
      exact sgFgLoop_len s0 s1 _ _ fs gs (by simpa using hEq)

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
  blockPcs 0#32 (2 * 920) sgFgHeadBody ++ [bv32 (2 * 924)] ++
  (if isLast then blockPcs 0#32 (2 * 966) sgFgLastBody ++ [bv32 (2 * 972)]
   else blockPcs 0#32 (2 * 926) sgFgMidBody) ++
  blockPcs 0#32 (2 * 932) sgFgTailBody ++ [bv32 (2 * 956)]

noncomputable def sgUpdateFgPcs (n : Nat) : List (BitVec 32) :=
  blockPcs 0#32 (2 * 900) sgFgProlBody ++
  (List.replicate (n - 1) (sgFgIterPcs false)).flatten ++
  sgFgIterPcs true ++ blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)]

private theorem c3_sgFg_chks :
    chkS 900 sgFgProlBody ∧ chkS 920 sgFgHeadBody ∧
    chkS 924 [(4, ⟨.BEQ .t1 .x0 (.int64 84)⟩)] ∧ chkS 926 sgFgMidBody ∧
    chkS 966 sgFgLastBody ∧ chkS 972 [(4, ⟨.JAL .x0 (.int64 (-80))⟩)] ∧
    chkS 932 sgFgTailA ∧ chkS 946 sgFgTailB ∧
    chkS 956 [(4, ⟨.BGE .t1 .x0 (.int64 (-72))⟩)] ∧ chkS 958 sgFgEpilBody ∧
    chkS 965 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] := by
  repeat' (first | apply And.intro | decide +kernel)

private theorem sgFg_iter_step {outPtr fPtr gPtr s0 s1 t2 t0 fk gk outOld sp ra x26 : BitVec 32}
    {rem : Nat} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 920)
    (houtAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true) (hremLt : rem < 16)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = fPtr)
    (ha2 : ks₀.data.regs.get .a2 = gPtr) (hs0 : ks₀.data.regs.get .s0 = s0)
    (hs1 : ks₀.data.regs.get .s1 = s1) (ht2 : ks₀.data.regs.get .t2 = t2)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = bv32 rem)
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
      ks'.data.regs.get .t1 = bv32 rem + (-1 : Int64).toBitVec.setWidth 32 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      ks'.data.regs.get .x26 = x26 ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, cHead, cBeq, cMid, cLast, cJmp, cTailA, cTailB, cBge, _⟩ := c3_sgFg_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, h1a0, h1a1, h1a2, h1s0, h1s1, h1t2, h1t0, h1t1,
      h1a3, h1a4, h1a5, h1sp, h1ra, h1x26⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cHead (P := fun ms =>
      ms.pc = pc2 924 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .a0 = outPtr ∧
      ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = gPtr ∧ ms.data.regs.get .s0 = s0 ∧
      ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧ ms.data.regs.get .t0 = t0 ∧
      ms.data.regs.get .t1 = bv32 rem ∧ ms.data.regs.get .a3 = fk ∧ ms.data.regs.get .a4 = gk ∧
      ms.data.regs.get .a5 = s0 * fk ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .x26 = x26) (by
      unfold sgFgHeadBody
      refine sl_lw_at (v := fk) (by rw [ha1]; simp) (by ec_m ks₀.data.dmem) hfAl ?_
      rintro _ rfl
      refine sl_lw_at (v := gk) (by rget_simp; rw [ha2]; simp) (by ec_m ks₀.data.dmem) hgAl ?_
      rintro _ rfl
      refine sl_mul (v := s0 * fk) (by rget_simp; rw [hs0]) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, rfl, by rget_simp; exact ha0,
        by rget_simp; exact ha1, by rget_simp; exact ha2, by rget_simp; exact hs0,
        by rget_simp; exact hs1, by rget_simp; exact ht2, by rget_simp; exact ht0,
        by rget_simp; exact ht1, by rget_simp, by rget_simp, by rget_simp,
        by rget_simp; exact hsp, by rget_simp; exact hra, by rget_simp; exact hx26⟩, by sl_pcs⟩)
  have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
  let gpV := if (rem == 0) then rvMulh s0 fk else rvMulhsu s0 fk
  let tpV := if (rem == 0) then rvMulh s1 gk else rvMulhsu s1 gk
  let midPcs := if (rem == 0) then blockPcs 0#32 (2 * 966) sgFgLastBody ++ [bv32 (2 * 972)]
    else blockPcs 0#32 (2 * 926) sgFgMidBody
  have hMid : ∃ c3 sh3 ks3,
      (∀ clks : List (BitVec 30), clks.length = ([bv32 (2 * 924)] ++ midPcs).length →
        CoreIoExec 3 c1 sh1 clks c3 sh3 [] ([bv32 (2 * 924)] ++ midPcs)) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c3 sh3 ks3 ∧
      ks3.pc = pc2 932 ∧ ks3.data.dmem = ks₀.data.dmem ∧
      ks3.data.regs.get .a0 = outPtr ∧ ks3.data.regs.get .a1 = fPtr ∧ ks3.data.regs.get .a2 = gPtr ∧
      ks3.data.regs.get .s0 = s0 ∧ ks3.data.regs.get .s1 = s1 ∧ ks3.data.regs.get .t2 = t2 ∧
      ks3.data.regs.get .t0 = t0 ∧ ks3.data.regs.get .t1 = bv32 rem ∧
      ks3.data.regs.get .a5 = s0 * fk ∧ ks3.data.regs.get .a3 = s1 * gk ∧
      ks3.data.regs.get .gp = gpV ∧ ks3.data.regs.get .tp = tpV ∧
      ks3.data.regs.get .sp = sp ∧ ks3.data.regs.get .ra = ra ∧ ks3.data.regs.get .x26 = x26 ∧
      sh3.filter = sh1.filter ∧ bioOffDmemPreserved 3 ks1.data.dmem sh1 sh3 := by
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureBeq hR1 (hdm1 ▸ hlocal₀) hpc1 cBeq (tgtOff := 2 * 966) (by decide) (by decide)
    have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
    have hr2 : ks2.data.regs = ks1.data.regs := congrArg MachineData.regs hd2
    have hdm2 : ks2.data.dmem = ks1.data.dmem := congrArg MachineData.dmem hd2
    cases rem with
    | zero =>
      dsimp only [gpV, tpV, midPcs]
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpc2' : ks2.pc = pc2 966 := by
        rw [hpc2, h1t1, RegFile.get_x0, show ((0#32 : BitVec 32) == 0#32) = true from rfl,
          ite_eq_left rfl]
      obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1,
          h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26⟩, _, hoff3⟩ :=
        step_pureSL hR2 ((hdm2.trans hdm1) ▸ hlocal₀) hpc2' cLast (P := fun ms =>
          ms.pc = pc2 972 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .a0 = outPtr ∧
          ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = gPtr ∧ ms.data.regs.get .s0 = s0 ∧
          ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧ ms.data.regs.get .t0 = t0 ∧
          ms.data.regs.get .t1 = 0#32 ∧ ms.data.regs.get .a5 = s0 * fk ∧
          ms.data.regs.get .a3 = s1 * gk ∧ ms.data.regs.get .gp = rvMulh s0 fk ∧
          ms.data.regs.get .tp = rvMulh s1 gk ∧ ms.data.regs.get .sp = sp ∧
          ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
          unfold sgFgLastBody
          refine sl_mulh (v := rvMulh s0 fk) (by rw [hr2, h1s0, h1a3]) ?_
          rintro _ rfl
          refine sl_mul (v := s1 * gk) (by rget_simp; rw [hr2, h1s1, h1a4]) ?_
          rintro _ rfl
          refine sl_mulh (v := rvMulh s1 gk) (by rget_simp; rw [hr2, h1s1, h1a4]) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, hdm2.trans hdm1,
            by rget_simp; rw [hr2]; exact h1a0, by rget_simp; rw [hr2]; exact h1a1,
            by rget_simp; rw [hr2]; exact h1a2, by rget_simp; rw [hr2]; exact h1s0,
            by rget_simp; rw [hr2]; exact h1s1, by rget_simp; rw [hr2]; exact h1t2,
            by rget_simp; rw [hr2]; exact h1t0, by rget_simp; rw [hr2]; exact h1t1,
            by rget_simp; rw [hr2]; exact h1a5, by rget_simp, by rget_simp, by rget_simp,
            by rget_simp; rw [hr2]; exact h1sp, by rget_simp; rw [hr2]; exact h1ra,
            by rget_simp; rw [hr2]; exact h1x26⟩, by sl_pcs⟩)
      have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
      obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hr4, hd4, _, hoff4⟩ :=
        step_pureJal hR3 (hdm3 ▸ hlocal₀) hpc3 cJmp (tgtOff := 2 * 932) (by decide) (by decide)
      have ⟨_, _, hfl4⟩ := coreIoExec_comm_nil hE4
      rw [RegFile.set_x0] at hr4
      have hP : (([bv32 (2 * 924)] ++ blockPcs 0#32 (2 * 966) sgFgLastBody) ++ [bv32 (2 * 972)]) =
          [bv32 (2 * 924)] ++ (blockPcs 0#32 (2 * 966) sgFgLastBody ++ [bv32 (2 * 972)]) := by
        simp only [List.append_assoc]
      exact ⟨c4, sh4, ks4, fun clks hlen =>
        coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE2 hE3) hE4 clks
          (by rw [hP]; exact hlen)) hP,
        hR4, hpc4, hd4.trans hdm3, by rw [hr4]; exact h3a0, by rw [hr4]; exact h3a1,
        by rw [hr4]; exact h3a2, by rw [hr4]; exact h3s0, by rw [hr4]; exact h3s1,
        by rw [hr4]; exact h3t2, by rw [hr4]; exact h3t0, by rw [hr4]; exact h3t1,
        by rw [hr4]; exact h3a5, by rw [hr4]; exact h3a3, by rw [hr4]; exact h3gp,
        by rw [hr4]; exact h3tp, by rw [hr4]; exact h3sp, by rw [hr4]; exact h3ra,
        by rw [hr4]; exact h3x26, by rw [hfl4, hfl3, hfl2],
        bioOff_eq (hdm3.trans hdm1.symm) (hfl3.trans hfl2) (bioOff_eq hdm2 hfl2 hoff2 hoff3) hoff4⟩
    | succ r =>
      have hne0 := bv32_ne_zero_fg (Nat.succ_pos r) (by omega)
      dsimp only [gpV, tpV, midPcs]
      rw [show ((r + 1 == 0) : Bool) = false from beq_false_of_ne (Nat.succ_ne_zero r)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpc2' : ks2.pc = pc2 926 := by
        rewrite [hpc2, h1t1, RegFile.get_x0, beq_false_of_ne hne0, ite_eq_right Bool.false_ne_true]
        exact pcAt_eq_fg rfl
      obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1,
          h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26⟩, _, hoff3⟩ :=
        step_pureSL hR2 ((hdm2.trans hdm1) ▸ hlocal₀) hpc2' cMid (P := fun ms =>
          ms.pc = pc2 932 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .a0 = outPtr ∧
          ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = gPtr ∧ ms.data.regs.get .s0 = s0 ∧
          ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧ ms.data.regs.get .t0 = t0 ∧
          ms.data.regs.get .t1 = bv32 (r + 1) ∧ ms.data.regs.get .a5 = s0 * fk ∧
          ms.data.regs.get .a3 = s1 * gk ∧ ms.data.regs.get .gp = rvMulhsu s0 fk ∧
          ms.data.regs.get .tp = rvMulhsu s1 gk ∧ ms.data.regs.get .sp = sp ∧
          ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
          unfold sgFgMidBody
          refine sl_mulhsu (v := rvMulhsu s0 fk) (by rw [hr2, h1s0, h1a3]) ?_
          rintro _ rfl
          refine sl_mul (v := s1 * gk) (by rget_simp; rw [hr2, h1s1, h1a4]) ?_
          rintro _ rfl
          refine sl_mulhsu (v := rvMulhsu s1 gk) (by rget_simp; rw [hr2, h1s1, h1a4]) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, hdm2.trans hdm1,
            by rget_simp; rw [hr2]; exact h1a0, by rget_simp; rw [hr2]; exact h1a1,
            by rget_simp; rw [hr2]; exact h1a2, by rget_simp; rw [hr2]; exact h1s0,
            by rget_simp; rw [hr2]; exact h1s1, by rget_simp; rw [hr2]; exact h1t2,
            by rget_simp; rw [hr2]; exact h1t0, by rget_simp; rw [hr2]; exact h1t1,
            by rget_simp; rw [hr2]; exact h1a5, by rget_simp, by rget_simp, by rget_simp,
            by rget_simp; rw [hr2]; exact h1sp, by rget_simp; rw [hr2]; exact h1ra,
            by rget_simp; rw [hr2]; exact h1x26⟩, by sl_pcs⟩)
      have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
      exact ⟨c3, sh3, ks3, coreIoExec_chain_nilR hE2 hE3, hR3, hpc3, hdm3,
        h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1, h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26,
        hfl3.trans hfl2, bioOff_eq hdm2 hfl2 hoff2 hoff3⟩
  obtain ⟨c3, sh3, ks3, hE23, hR3, hpc3, hdm3, h3a0, h3a1, h3a2, h3s0, h3s1, h3t2, h3t0, h3t1,
    h3a5, h3a3, h3gp, h3tp, h3sp, h3ra, h3x26, hfl23, hoff23⟩ := hMid
  let st := sgFgStep s0 s1 t2 t0 fk gk (rem == 0)
  let t1Next := bv32 rem + (-1 : Int64).toBitVec.setWidth 32
  let sum1 := s0 * fk + s1 * gk
  let c1 : BitVec 32 := if sum1.ult (s1 * gk) then 1#32 else 0#32
  let a5V := sum1 + t0
  let c2 : BitVec 32 := if a5V.ult t0 then 1#32 else 0#32
  obtain ⟨c4a, sh4a, ks4a, hE4a, hR4a, ⟨hpc4a, hdm4a, h4aa0, h4aa1, h4aa2, h4as0, h4as1,
      h4at2, h4at0, h4at1, h4aa5, h4asp, h4ara, h4ax26⟩, _, hoff4a⟩ :=
    step_pureSL hR3 (hdm3 ▸ hlocal₀) hpc3 cTailA (P := fun ms =>
      ms.pc = pc2 946 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .a0 = outPtr ∧
      ms.data.regs.get .a1 = fPtr + 4#32 ∧ ms.data.regs.get .a2 = gPtr + 4#32 ∧
      ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2 ∧
      ms.data.regs.get .t0 = st.2.2 ∧ ms.data.regs.get .t1 = bv32 rem ∧
      ms.data.regs.get .a5 = a5V ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .x26 = x26) (by
      unfold sgFgTailA
      refine sl_add (v := sum1) (by rw [h3a5, h3a3]) ?_
      rintro _ rfl
      refine sl_addi (v := fPtr + 4#32) (by rget_simp; rw [h3a1]; rfl) ?_
      rintro _ rfl
      refine sl_sltu (v := c1) (by rget_simp; rw [h3a3]) ?_
      rintro _ rfl
      refine sl_add (v := a5V) (by rget_simp; rw [h3t0]) ?_
      rintro _ rfl
      refine sl_addi (v := gPtr + 4#32) (by rget_simp; rw [h3a2]; rfl) ?_
      rintro _ rfl
      refine sl_sltu (v := c2) (by rget_simp; rw [h3t0]) ?_
      rintro _ rfl
      refine sl_srai (v := t0.sshiftRight 31) (by decide) (by rget_simp; rw [h3t0]) ?_
      rintro _ rfl
      refine sl_add (v := gpV + tpV) (by rget_simp; rw [h3gp, h3tp]) ?_
      rintro _ rfl
      refine sl_add (v := t0.sshiftRight 31 + (gpV + tpV)) (by rget_simp) ?_
      rintro _ rfl
      refine sl_add (v := t0.sshiftRight 31 + (gpV + tpV) + c1) (by rget_simp) ?_
      rintro _ rfl
      refine sl_add (v := st.2.2) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, hdm3, by rget_simp; exact h3a0,
        by rget_simp, by rget_simp, by rget_simp; exact h3s0, by rget_simp; exact h3s1,
        by rget_simp; exact h3t2, by rget_simp, by rget_simp; exact h3t1, by rget_simp,
        by rget_simp; exact h3sp, by rget_simp; exact h3ra, by rget_simp; exact h3x26⟩, by sl_pcs⟩)
  have ⟨_, _, hfl4a⟩ := coreIoExec_comm_nil hE4a
  obtain ⟨c4, sh4, ks4, hE4b, hR4, ⟨hpc4, hdm4, h4a0, h4a1, h4a2, h4s0, h4s1, h4t2, h4t0, h4t1,
      h4sp, h4ra, h4x26⟩, hdom4, hoff4b⟩ :=
    step_pureSL hR4a (hdm4a ▸ hlocal₀) hpc4a cTailB (P := fun ms =>
      ms.pc = pc2 956 ∧
      (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec st.1).At outPtr) ⋆
        Eq ((UInt32.ofBitVec fk).At fPtr) ⋆ Eq ((UInt32.ofBitVec gk).At gPtr) ⋆ R) ∧
      ms.data.regs.get .a0 = outPtr + 4#32 ∧ ms.data.regs.get .a1 = fPtr + 4#32 ∧
      ms.data.regs.get .a2 = gPtr + 4#32 ∧ ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧
      ms.data.regs.get .t2 = st.2.1 ∧ ms.data.regs.get .t0 = st.2.2 ∧
      ms.data.regs.get .t1 = t1Next ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
      ms.data.regs.get .x26 = x26) (by
      unfold sgFgTailB
      refine sl_add (v := t2) (by rget_simp; exact h4at2) ?_
      rintro _ rfl
      refine sl_srli (v := t2 >>> 16) (by decide) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_srli (v := (t2 >>> 16) >>> 14) (by decide) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_add (v := a5V) (by rget_simp; exact h4aa5) ?_
      rintro _ rfl
      refine sl_slli (v := a5V <<< 2) (by decide) (by rget_simp) ?_
      rintro _ rfl
      refine sl_or (v := st.1) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_sw_at (old := outOld) (v := st.1) (by rget_simp; rw [h4aa0]; simp) (by rget_simp)
        (by rw [hdm4a]; ecancel) houtAl fun d1 hd1 => ?_
      refine sl_add (v := a5V) (by rget_simp; exact h4aa5) ?_
      rintro _ rfl
      refine sl_addi (v := outPtr + 4#32) (by rget_simp; rw [h4aa0]; rfl) ?_
      rintro _ rfl
      refine sl_addi (v := t1Next) (by rget_simp; rw [h4at1]) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, by ecancel, by rget_simp,
        by rget_simp; exact h4aa1, by rget_simp; exact h4aa2, by rget_simp; exact h4as0,
        by rget_simp; exact h4as1, by rget_simp; rfl, by rget_simp; exact h4at0, by rget_simp,
        by rget_simp; exact h4asp, by rget_simp; exact h4ara, by rget_simp; exact h4ax26⟩,
        by sl_pcs⟩)
  have ⟨_, _, hfl4b⟩ := coreIoExec_comm_nil hE4b
  have hTailPcs : blockPcs 0#32 (2 * 932) sgFgTailA ++ blockPcs 0#32 (2 * 946) sgFgTailB =
      blockPcs 0#32 (2 * 932) sgFgTailBody := by decide
  have hE4 := fun clks hlen =>
    coreIoExec_castPcs (coreIoExec_chain_nilR hE4a hE4b clks
      (by rw [hTailPcs]; exact hlen)) hTailPcs
  have hoff4 := bioOff_eq (hdm4a.trans hdm3.symm) hfl4a hoff4a hoff4b
  have hbge : (!t1Next.slt 0#32) = !(rem == 0) := by
    dsimp only [t1Next]
    cases rem with
    | zero => decide
    | succ r =>
      rw [show bv32 (r + 1) + (-1 : Int64).toBitVec.setWidth 32 = bv32 r by
        rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero],
        bv32_slt_zero_false_fg (by omega)]
      rfl
  obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hd5, _, hoff5⟩ :=
    step_pureBge hR4 (bioLocalSramDom_of_iff (hdm4a ▸ hlocal₀) hdom4) hpc4 cBge
      (tgtOff := 2 * 920) (by decide) (by decide)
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
  have hPcs : (((blockPcs 0#32 (2 * 920) sgFgHeadBody ++ ([bv32 (2 * 924)] ++ midPcs)) ++
      blockPcs 0#32 (2 * 932) sgFgTailBody) ++ [bv32 (2 * 956)]) = sgFgIterPcs (rem == 0) := by
    simp only [sgFgIterPcs, midPcs, List.append_assoc]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdom4 a, hdm4a])
    (by rw [hfl4b, hfl4a, hfl23, hfl1])
    (bioOff_eq hdm3 (hfl23.trans hfl1) (bioOff_eq hdm1 hfl1 hoff1 hoff23) hoff4) hoff5
  exact ⟨c5, sh5, ks5, fun clks hlen =>
    coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE23) hE4) hE5 clks (by rw [hPcs]; exact hlen)) hPcs,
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
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 920)
    (houtAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true) (hraEven : ra.getLsbD 0 = false)
    (hne : fs ≠ []) (hfg : fs.length = gs.length) (hLt : fs.length ≤ 16)
    (hAlias : alias = true → outPtr + 4#32 = gPtr)
    (hOutLen : alias = false → outOlds.length = fs.length + 1)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = fPtr)
    (ha2 : ks₀.data.regs.get .a2 = gPtr) (hs0 : ks₀.data.regs.get .s0 = s0)
    (hs1 : ks₀.data.regs.get .s1 = s1) (ht2 : ks₀.data.regs.get .t2 = t2)
    (ht0 : ks₀.data.regs.get .t0 = t0) (ht1 : ks₀.data.regs.get .t1 = bv32 (fs.length - 1))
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
            blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)]).length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' []
          ((List.replicate (fs.length - 1) (sgFgIterPcs false)).flatten ++ sgFgIterPcs true ++
            blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)])) ∧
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
  obtain ⟨_, _, _, _, _, _, _, _, _, cEpil, cRet⟩ := c3_sgFg_chks
  induction fs generalizing gs outOlds outPtr fPtr gPtr t2 t0 R core₀ shared₀ ks₀ with
  | nil => exact absurd rfl hne
  | cons fk fs' ih =>
    cases gs with
    | nil => simp at hfg
    | cons gk gs' =>
      cases fs' with
      | nil =>
        cases gs' with
        | cons _ _ => simp at hfg
        | nil =>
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
                rw [wordsAt_cons outPtr, wordsAt_cons (outPtr + 4#32), wordsAt_cons fPtr,
                  wordsAt_cons gPtr] at hmem
                simp only [WordsAt] at hmem
                refine ⟨o1, Eq ((UInt32.ofBitVec o1).At (outPtr + 4#32)) ⋆
                  Eq (([] : List UInt8).At (outPtr + 4#32 + 4#32)) ⋆
                  Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                  Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R,
                  by dsimp only [List.headD]; ecancel, fun w0 w1 dm hdm =>
                  ⟨Eq ((UInt32.ofBitVec w0).At outPtr) ⋆ Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
                    Eq ((UInt32.ofBitVec gk).At gPtr) ⋆
                    Eq (([] : List UInt8).At (outPtr + 4#32 + 4#32)) ⋆
                    Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                    Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R,
                    by ecancel, fun dm' hdm' => by simp only [WordsAt]; ecancel⟩⟩
            · simp only [↓reduceIte] at hmem ⊢
              have hgEq : outPtr + 4#32 = gPtr := hAlias rfl
              rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
              simp only [WordsAt] at hmem
              refine ⟨gk, Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R, by ecancel, fun w0 w1 dm hdm =>
                ⟨Eq ((UInt32.ofBitVec w0).At outPtr) ⋆ Eq ((UInt32.ofBitVec fk).At fPtr) ⋆
                  Eq (([] : List UInt8).At (fPtr + 4#32)) ⋆
                  Eq (([] : List UInt8).At (gPtr + 4#32)) ⋆ R,
                  by rw [hgEq]; ecancel, fun dm' hdm' => by
                    rw [wordsAt_cons fPtr, wordsAt_cons outPtr, wordsAt_cons (outPtr + 4#32), hgEq]
                    simp only [WordsAt]; rw [hgEq] at hdm'; ecancel⟩⟩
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
            step_pureSL hR1 hloc1 hpc1 cEpil (P := fun ms =>
              ms.pc = pc2 965 ∧ (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec top).At (outPtr + 4#32)) ⋆ R2)
              ∧ ms.data.regs.get .a5 = top ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧
              ms.data.regs.get .x26 = x26) (by
              unfold sgFgEpilBody
              refine sl_add (v := st.2.1) (by rget_simp; exact h1t2) ?_
              rintro _ rfl
              refine sl_srli (v := st.2.1 >>> 16) (by decide) (by rget_simp; rfl) ?_
              rintro _ rfl
              refine sl_srli (v := (st.2.1 >>> 16) >>> 14) (by decide) (by rget_simp; rfl) ?_
              rintro _ rfl
              refine sl_slli (v := st.2.2 <<< 2) (by decide) (by rget_simp; rw [h1t0]; rfl) ?_
              rintro _ rfl
              refine sl_or (v := top) (by rget_simp; rfl) ?_
              rintro _ rfl
              refine sl_sw_at (old := out1) (v :=
                top) (by rget_simp; rw [h1a0]; simp) (by rget_simp)
                hdm1' (isAligned_w32_add houtAl 4 (by decide)) fun d1 hd1 => ?_
              exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, hd1, by rget_simp,
                by rget_simp; exact h1sp, by rget_simp; exact h1ra, by rget_simp; exact h1x26⟩,
                by sl_pcs⟩)
          have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
          obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, _, hoff3⟩ :=
            step_pureJr hR2 (bioLocalSramDom_of_iff hloc1 hdom2) hpc2 cRet h2ra hraEven
          have hP : (sgFgIterPcs (0 == 0) ++ blockPcs 0#32 (2 * 958) sgFgEpilBody) ++
              [bv32 (2 * 965)] = ((List.replicate ([fk].length - 1) (sgFgIterPcs false)).flatten ++
              sgFgIterPcs true ++ blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)]) := by
            simp only [beq_self_eq_true, List.length_singleton, Nat.sub_self, List.replicate_zero,
              List.flatten_nil, List.nil_append, List.append_assoc]
          exact ⟨c3, sh3, ks3, fun clks hlen =>
            coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3 clks
              (by rw [hP]; exact hlen)) hP,
            hR3, hpc3, by rw [congrArg MachineData.dmem hd3]; exact hFin _ hdm2,
            by rw [congrArg MachineData.regs hd3]; exact h2a5,
            by rw [congrArg MachineData.regs hd3]; exact h2sp,
            by rw [congrArg MachineData.regs hd3]; exact h2ra,
            by rw [congrArg MachineData.regs hd3]; exact h2x26,
            fun a => by rw [congrArg MachineData.dmem hd3, hdom2 a, hdom1 a],
            bioOffDmemPreserved_trans'' (fun a => by rw [hdom2 a, hdom1 a]) (hfl2.trans hfl1)
              (bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2) hoff3⟩
      | cons f1 fs'' =>
        cases gs' with
        | nil => simp at hfg
        | cons g1 gs'' =>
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
                rw [wordsAt_cons outPtr, wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
                exact ⟨WordsAt (outPtr + 4#32) os ⋆ WordsAt (fPtr + 4#32) (f1 :: fs'') ⋆
                  WordsAt (gPtr + 4#32) (g1 :: gs'') ⋆ R,
                  by dsimp only [out0, List.headD]; ecancel,
                  fun w dm hdm => by dsimp only [outRest, List.tail]; ecancel⟩
            · simp only [↓reduceIte] at hmem ⊢
              have hgEq : outPtr + 4#32 = gPtr := hAlias rfl
              rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
              exact ⟨WordsAt (fPtr + 4#32) (f1 :: fs'') ⋆ WordsAt (gPtr + 4#32) (g1 :: gs'') ⋆ R,
                by dsimp only [out0]; ecancel,
                fun w dm hdm => by rw [hgEq]; dsimp only [List.headD]; ecancel⟩
          obtain ⟨R1, hMem1, hNextMem⟩ := hStepMem
          have hRemNe0 : (rem == 0) = false := beq_false_of_ne (Nat.succ_ne_zero _)
          obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hdm1, h1a0, h1a1, h1a2, h1s0, h1s1, h1t2, h1t0,
            h1t1, h1sp, h1ra, h1x26, hdom1, hoff1⟩ :=
            sgFg_iter_step (rem := rem) (outOld := out0) (R := R1) hrel₀ hlocal₀ hpc₀
              houtAl hfAl hgAl (by dsimp only [rem]; simp only [List.length_cons] at hLt ⊢; omega)
              ha0 ha1 ha2 hs0 hs1 ht2 ht0 (by simpa [rem] using ht1) hsp hra hx26 hMem1
          rw [hRemNe0] at hE1 hpc1 hdm1 h1t2 h1t0
          have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
          have hDec : bv32 rem + (-1 : Int64).toBitVec.setWidth 32 =
              bv32 ((f1 :: fs'').length - 1) := by
            dsimp only [rem]
            simp only [List.length_cons, Nat.add_sub_cancel]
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
            ih (gs := g1 :: gs'') (outOlds := nextOutOlds) (R := Rnext) hR1
              (bioLocalSramDom_of_iff hlocal₀ hdom1) (by rw [hpc1, ite_eq_right Bool.false_ne_true])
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
          have hP : sgFgIterPcs false ++
              ((List.replicate ((f1 :: fs'').length - 1) (sgFgIterPcs false)).flatten ++
                sgFgIterPcs true ++ blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)]) =
              ((List.replicate ((fk :: f1 :: fs'').length - 1) (sgFgIterPcs false)).flatten ++
                sgFgIterPcs true ++ blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)]) := by
            have hSub : (fk :: f1 :: fs'').length - 1 = ((f1 :: fs'').length - 1) + 1 := by simp
            rw [hSub, List.replicate_succ, List.flatten_cons]
            simp only [List.append_assoc]
          have hdmFinal : ks2.data.dmem =⋆
              (if alias then WordsAt fPtr (fk :: f1 :: fs'') ⋆
                WordsAt outPtr (sgFgLoop s0 s1 t2 t0 (fk :: f1 :: fs'') (gk :: g1 :: gs'')).1
               else WordsAt outPtr (sgFgLoop s0 s1 t2 t0 (fk :: f1 :: fs'') (gk :: g1 :: gs'')).1 ⋆
                 WordsAt fPtr (fk :: f1 :: fs'') ⋆ WordsAt gPtr (gk :: g1 :: gs'')) ⋆ R := by
            cases alias
            · simp only [Bool.false_eq_true, ↓reduceIte, Rnext, sgFgLoop] at hdm2 ⊢
              rw [wordsAt_cons outPtr, wordsAt_cons fPtr, wordsAt_cons gPtr]
              ecancel
            · simp only [↓reduceIte, Rnext, sgFgLoop] at hdm2 ⊢
              rw [wordsAt_cons outPtr, wordsAt_cons fPtr]
              ecancel
          exact ⟨c2, sh2, ks2, fun clks hlen =>
            coreIoExec_castPcs (coreIoExec_chain_nilR hE1 hE2 clks (by rw [hP]; exact hlen)) hP,
            hR2, hpc2, hdmFinal, h2a5, h2sp, h2ra, h2x26, fun a => by rw [hdom2 a, hdom1 a],
            bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

/-- **`CoreIoExec` Contract for `sg_update_fg` (`0x0708 .. 0x0798`), both disjoint (`alias = false`)
and in-place (`alias = true`, `outPtr = gPtr`).** -/
theorem sgUpdateFg_io (alias : Bool) {outPtr fPtr gPtr s0 s1 sp ra x26 : BitVec 32}
    {f g outOlds : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 900)
    (houtAl : isAligned .W32 outPtr = true) (hfAl : isAligned .W32 fPtr = true)
    (hgAl : isAligned .W32 gPtr = true) (hraEven : ra.getLsbD 0 = false)
    (hfLen : 2 ≤ f.length) (hfLt : f.length ≤ 17) (hfg : f.length = g.length)
    (hAlias : alias = true → outPtr = gPtr)
    (hOutLen : alias = false → outOlds.length = f.length)
    (ha0 : ks₀.data.regs.get .a0 = outPtr) (ha1 : ks₀.data.regs.get .a1 = fPtr)
    (ha2 : ks₀.data.regs.get .a2 = gPtr) (hs0 : ks₀.data.regs.get .s0 = s0)
    (hs1 : ks₀.data.regs.get .s1 = s1) (ht1 : ks₀.data.regs.get .t1 = bv32 (f.length - 1))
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
  obtain ⟨cProl, _⟩ := c3_sgFg_chks
  cases f with
  | nil => simp at hfLen
  | cons f0 fs =>
    cases g with
    | nil => simp at hfg
    | cons g0 gs =>
      have hProlMem : ∃ R0, ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec f0).At fPtr) ⋆
          Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R0 := by
        cases alias <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hmem
           rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem
           exact ⟨_, by ecancel⟩)
      obtain ⟨R0, hMem0⟩ := hProlMem
      let t2_0 := s0 * f0 + s1 * g0
      let c0 : BitVec 32 := if t2_0.ult (s1 * g0) then 1#32 else 0#32
      let t0_0 := (rvMulhsu s0 f0 + rvMulhsu s1 g0) + c0
      have hDec : bv32 ((f0 :: fs).length - 1) + (-1 : Int64).toBitVec.setWidth 32 =
          bv32 (fs.length - 1) := by
        rw [show (f0 :: fs).length - 1 = (fs.length - 1) + 1 by
            simp only [List.length_cons] at hfLen ⊢; omega,
          show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
          BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
      obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, h1a0, h1a1, h1a2, h1s0, h1s1, h1t2, h1t0, h1t1,
          h1sp, h1ra, h1x26⟩, _, hoff1⟩ :=
        step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
          ms.pc = pc2 920 ∧ ms.data.dmem = ks₀.data.dmem ∧ ms.data.regs.get .a0 = outPtr ∧
          ms.data.regs.get .a1 = fPtr + 4#32 ∧ ms.data.regs.get .a2 = gPtr + 4#32 ∧
          ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧ ms.data.regs.get .t2 = t2_0 ∧
          ms.data.regs.get .t0 = t0_0 ∧ ms.data.regs.get .t1 = bv32 (fs.length - 1) ∧
          ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra ∧ ms.data.regs.get .x26 = x26) (by
          unfold sgFgProlBody
          refine sl_lw_at (v := f0) (by rw [ha1]; simp) (by ec_m ks₀.data.dmem) hfAl ?_
          rintro _ rfl
          refine sl_lw_at (v := g0) (by rget_simp; rw [ha2]; simp) (by ec_m ks₀.data.dmem) hgAl ?_
          rintro _ rfl
          refine sl_mul (v := s0 * f0) (by rget_simp; rw [hs0]) ?_
          rintro _ rfl
          refine sl_mulhsu (v := rvMulhsu s0 f0) (by rget_simp; rw [hs0]) ?_
          rintro _ rfl
          refine sl_mul (v := s1 * g0) (by rget_simp; rw [hs1]) ?_
          rintro _ rfl
          refine sl_mulhsu (v := rvMulhsu s1 g0) (by rget_simp; rw [hs1]) ?_
          rintro _ rfl
          refine sl_add (v := t2_0) (by rget_simp; rfl) ?_
          rintro _ rfl
          refine sl_addi (v := fPtr + 4#32) (by rget_simp; rw [ha1]; rfl) ?_
          rintro _ rfl
          refine sl_sltu (v := c0) (by rget_simp; rfl) ?_
          rintro _ rfl
          refine sl_addi (v := gPtr + 4#32) (by rget_simp; rw [ha2]; rfl) ?_
          rintro _ rfl
          refine sl_addi (v := bv32 (fs.length - 1)) (by rget_simp; rw [ht1]; exact hDec) ?_
          rintro _ rfl
          refine sl_add (v := rvMulhsu s0 f0 + rvMulhsu s1 g0) (by rget_simp) ?_
          rintro _ rfl
          refine sl_add (v := t0_0) (by rget_simp; rfl) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨pcAt_eq_fg rfl, rfl, by rget_simp; exact ha0,
            by rget_simp, by rget_simp, by rget_simp; exact hs0, by rget_simp; exact hs1,
            by rget_simp, by rget_simp, by rget_simp, by rget_simp; exact hsp,
            by rget_simp; exact hra, by rget_simp; exact hx26⟩, by sl_pcs⟩)
      have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
      let nextOutOlds := if alias then [g0] else outOlds
      let Rloop := if alias then Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ R
        else Eq ((UInt32.ofBitVec f0).At fPtr) ⋆ Eq ((UInt32.ofBitVec g0).At gPtr) ⋆ R
      obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, h2a5, h2sp, h2ra, h2x26, hdom2, hoff2⟩ :=
        sgFg_loop_io alias (outOlds := nextOutOlds) (R := Rloop) hR1 (hdm1 ▸ hlocal₀) hpc1
          houtAl (isAligned_w32_add hfAl 4 (by decide)) (isAligned_w32_add hgAl 4 (by decide))
          hraEven (by intro h; subst h; simp at hfLen) (by simpa using hfg)
          (by simp only [List.length_cons] at hfLt; omega) (fun ha => by rw [hAlias ha])
          (fun hf => by dsimp only [nextOutOlds]; rw [hf]; simpa using hOutLen hf)
          h1a0 h1a1 h1a2 h1s0 h1s1 h1t2 h1t0 h1t1 h1sp h1ra h1x26
          (by
            rw [hdm1]; cases alias
            · simp only [Bool.false_eq_true, ↓reduceIte, nextOutOlds, Rloop] at hmem ⊢
              rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem; ecancel
            · simp only [↓reduceIte, nextOutOlds, Rloop, List.headD] at hmem ⊢
              rw [wordsAt_cons fPtr, wordsAt_cons gPtr] at hmem; rw [hAlias rfl]; ecancel)
      have hP : blockPcs 0#32 (2 * 900) sgFgProlBody ++
          ((List.replicate (fs.length - 1) (sgFgIterPcs false)).flatten ++ sgFgIterPcs true ++
            blockPcs 0#32 (2 * 958) sgFgEpilBody ++ [bv32 (2 * 965)]) =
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
          rw [wordsAt_cons fPtr, wordsAt_cons gPtr]
          exact (congrFun (by ac_rfl) _).mp hdm2
        · simp only [↓reduceIte, Rloop, sgUpdateFgWords] at hdm2 ⊢
          dsimp only [t2_0, c0, t0_0] at hdm2
          rw [wordsAt_cons fPtr]
          exact (congrFun (by ac_rfl) _).mp hdm2
      exact ⟨c2, sh2, ks2, fun clks hlen =>
        coreIoExec_castPcs (coreIoExec_chain_nilR hE1 hE2 clks (by rw [hP]; exact hlen)) hP,
        hR2, hpc2, hdmFinal, h2a5, h2sp, h2ra, h2x26, fun a => by rw [hdom2 a, hdm1],
        bioOff_eq hdm1 hfl1 hoff1 hoff2⟩

/-! ## 3. `c3_wait_ev` (`0x08a0 .. 0x08a6`) -/

noncomputable def c3WaitEvPcs : List (BitVec 32) :=
  [bv32 (2 * 1104), bv32 (2 * 1105), bv32 (2 * 1106), bv32 (2 * 1107)]

private theorem c3_waitEv_chks :
    checkBioInsnAt (c23TextWords 3) 1104 2 (.ADD .x27 .x0 .a0) = true ∧
    checkBioInsnAt (c23TextWords 3) 1105 2 (.ADD .a1 .x0 .x30) = true ∧
    checkBioInsnAt (c23TextWords 3) 1106 2 (.ADD .x29 .x0 .a0) = true ∧
    chkS 1107 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] := by decide +kernel

/-- **`CoreIoExec` Contract for `c3_wait_ev` (`0x08a0 .. 0x08a6`):**
sets `eventMask := mask`, waits on `x30`, clears `mask.extractLsb' 0 24`, returns to `ra`. -/
theorem c3WaitEv_io {mask sp ra : BitVec 32}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 1104)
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
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      shared'.fifos = shared₀.fifos ∧ shared'.eventBits = shared₀.eventBits &&& ~~~m24 ∧
      shared'.filter = shared₀.filter ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cMask, cWait, cClr, cRet⟩ := c3_waitEv_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, hpc1, hr1, hdm1, hevm1, hsh1, hoff1⟩ :=
    step_evMask_ex hrel₀ hpc₀ (Or.inl rfl) cMask (by decide) ha0
  subst hsh1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hr2, hdm2, hsh2, hoff2⟩ :=
    step_evWait_ex hR1 (hpc1.trans (pcAt_eq_fg rfl)) (Or.inl rfl) cWait (by decide) (by decide)
      (hevm1 ▸ hready)
  subst hsh2
  obtain ⟨c3, sh3, ks3, hE3, hR3, hpc3, hd3, hf3, hev3, hfl3, hoff3⟩ :=
    step_evClr_ex (v := mask) hR2 (hpc2.trans (pcAt_eq_fg rfl)) (Or.inl rfl) cClr (by decide)
      (by rw [hr2, hr1]; rget_simp; exact ha0)
  have hdm30 : ks3.data.dmem = ks₀.data.dmem :=
    (congrArg MachineData.dmem hd3).trans (hdm2.trans hdm1)
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureJr hR3 (hdm30 ▸ hlocal₀) (hpc3.trans (pcAt_eq_fg rfl)) cRet
      (by rw [congrArg MachineData.regs hd3, hr2, hr1]; rget_simp; exact hra) hraEven
  have ⟨hf4, hev4, hfl4⟩ := coreIoExec_comm_nil hE4
  rw [hevm1] at hE2
  have hPcs : (([bv32 (2 * 1104)] ++ [bv32 (2 * 1105)]) ++ [bv32 (2 * 1106)]) ++
      [bv32 (2 * 1107)] = c3WaitEvPcs := rfl
  exact ⟨c4, sh4, ks4, fun clks hlen =>
      coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain (coreIoExec_chain_nilL hE1 hE2)
        hE3) hE4 clks (by rw [hPcs]; exact hlen)) hPcs,
    hR4, hpc4, (congrArg MachineData.dmem hd4).trans hdm30,
    by rw [congrArg MachineData.regs hd4, congrArg MachineData.regs hd3, hr2, hr1]; rget_simp
       exact hsp,
    by rw [congrArg MachineData.regs hd4, congrArg MachineData.regs hd3, hr2, hr1]; rget_simp
       exact hra,
    hf4.trans hf3, hev4.trans hev3, hfl4.trans hfl3,
    bioOff_eq hdm30 hfl3 (bioOff_eq (hdm2.trans hdm1) rfl (bioOff_eq hdm1 rfl hoff1 hoff2) hoff3)
      hoff4⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
