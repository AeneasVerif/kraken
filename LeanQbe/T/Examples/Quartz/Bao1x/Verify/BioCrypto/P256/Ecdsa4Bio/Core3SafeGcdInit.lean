/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23IoKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core2ModNBase
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256SafeGcdMath
import Kraken.RISCV.Regs

/-!
# Core 3 SafeGCD Subroutines (`Ecdsa4Bio.Core3SafeGcdSubrs`)

Verifies ALL 5 pure RV32IMC SafeGCD subroutines of `p256_4core_c3` (`0x05e4 .. 0x07d4`):
1. `divsteps_swar_15` (`0x05e4 .. 0x068a`): 2×-unrolled 15-step SWAR `divstep2` + unpack
`(u,v,q,r)`.
2. `divsteps_n` (`0x068c .. 0x06cc`): 2× `divsteps_swar_15` + 2×2 matrix composition (`30`
divsteps).
3. `sg_limb0` (`0x06d0 .. 0x0706`): BLEP-001-safe 2-limb `((s0*f + s1*g) >> 30)[0]`.
4. `sg_update_fg` (`0x0708 .. 0x0798`): shrinking-limb `t1`-word signed multiply-shift
(`out[0..t1]`).
5. `init_p_9` (`0x079c .. 0x07ba`) & `init_n_9` (`0x07bc .. 0x07d4`): 9-word `p256` & `n256` init.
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

private abbrev chkS (h : Nat) (b : List (Nat × Instr)) : Prop :=
  checkHalfInsnStream ((wordsToHalfwords (c23TextWords 3)).drop h) b = true

private theorem pcAt_eq_sg {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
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

/-! ## 2. `sg_limb0` (`0x06d0 .. 0x0706`), `init_p_9` (`0x079c`), `init_n_9` (`0x07bc`) -/

/-- Pure 2-limb word formula matching `sg_limb0` (`0x06d0 .. 0x0706`). -/
noncomputable def sgLimb0Word (s0 s1 f0 f1 g0 g1 : BitVec 32) : BitVec 32 :=
  let lo0 := s0 * f0
  let hi0 := rvMulhsu s0 f0
  let lo1 := s1 * g0
  let hi1 := rvMulhsu s1 g0
  let sum0 := lo0 + lo1
  let c0 : BitVec 32 := if sum0.ult lo1 then 1#32 else 0#32
  let gp1 := (hi0 + hi1) + c0
  let loSh := (sum0 >>> 16) >>> 14
  let hiSum := (s0 * f1 + gp1) + s1 * g1
  (hiSum <<< 2) ||| loSh

noncomputable def sgLimb0Body : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.LW .a4 ⟨.a2, .int64 0⟩⟩)
  , (4, ⟨.MUL .a5 .s0 .a3⟩), (4, ⟨.MULHSU .gp .s0 .a3⟩)
  , (4, ⟨.MUL .a3 .s1 .a4⟩), (4, ⟨.MULHSU .tp .s1 .a4⟩)
  , (2, ⟨.ADD .a5 .a5 .a3⟩), (2, ⟨.ADD .gp .gp .tp⟩)
  , (4, ⟨.SLTU .a3 .a5 .a3⟩), (2, ⟨.SRLI .a5 .a5 16⟩)
  , (2, ⟨.SRLI .a5 .a5 14⟩), (2, ⟨.ADD .gp .gp .a3⟩)
  , (2, ⟨.LW .a3 ⟨.a1, .int64 4⟩⟩), (4, ⟨.MUL .a3 .s0 .a3⟩)
  , (2, ⟨.LW .a4 ⟨.a2, .int64 4⟩⟩), (2, ⟨.ADD .a3 .a3 .gp⟩)
  , (4, ⟨.MUL .a4 .s1 .a4⟩), (2, ⟨.ADD .a3 .a3 .a4⟩)
  , (2, ⟨.SLLI .a3 .a3 2⟩), (2, ⟨.OR .a3 .a3 .a5⟩) ]

noncomputable def sgLimb0Pcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 872) sgLimb0Body ++ [bv32 (2 * 899)]

noncomputable def p256Words9 : List (BitVec 32) :=
  [ 0xffffffff#32, 0xffffffff#32, 0xffffffff#32, 0#32, 0#32, 0#32, 1#32, 0xffffffff#32, 0#32 ]

noncomputable def n256Words9 : List (BitVec 32) := constNWords ++ [0#32]

noncomputable def initP9Body : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a3 .x0 (.int64 (-1))⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 4⟩⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 8⟩⟩), (4, ⟨.SW .x0 ⟨.a0, .int64 12⟩⟩)
  , (4, ⟨.SW .x0 ⟨.a0, .int64 16⟩⟩), (4, ⟨.SW .x0 ⟨.a0, .int64 20⟩⟩)
  , (2, ⟨.ADDI .a4 .x0 (.int64 1)⟩), (2, ⟨.SW .a4 ⟨.a0, .int64 24⟩⟩)
  , (2, ⟨.SW .a3 ⟨.a0, .int64 28⟩⟩), (4, ⟨.SW .x0 ⟨.a0, .int64 32⟩⟩) ]

noncomputable def initP9Pcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 974) initP9Body ++ [bv32 (2 * 989)]

noncomputable def initN9PreBody : List (Nat × Instr) :=
  [ (2, ⟨.LUI .a1 (.int64 1)⟩), (4, ⟨.ADDI .a1 .a1 (.int64 (-1392))⟩)
  , (2, ⟨.ADDI .a2 .x0 (.int64 8)⟩) ]

noncomputable def initN9LoopBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a3 ⟨.a1, .int64 0⟩⟩), (2, ⟨.SW .a3 ⟨.a0, .int64 0⟩⟩)
  , (2, ⟨.ADDI .a0 .a0 (.int64 4)⟩), (2, ⟨.ADDI .a1 .a1 (.int64 4)⟩)
  , (2, ⟨.ADDI .a2 .a2 (.int64 (-1))⟩) ]

noncomputable def initN9Pcs : List (BitVec 32) :=
  blockPcs 0#32 (2 * 990) initN9PreBody ++
  (List.replicate 8 (blockPcs 0#32 (2 * 994) initN9LoopBody ++ [bv32 (2 * 999)])).flatten ++
  [bv32 (2 * 1000), bv32 (2 * 1002)]

private theorem c3_sgl0_init_chks :
    chkS 872 sgLimb0Body ∧ chkS 899 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] ∧
    chkS 974 initP9Body ∧ chkS 989 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] ∧
    chkS 990 initN9PreBody ∧ chkS 994 initN9LoopBody ∧
    chkS 999 [(2, ⟨.BNE .a2 .x0 (.int64 (-10))⟩)] ∧
    chkS 1000 [(4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩)] ∧
    chkS 1002 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] := by
  repeat' (first | apply And.intro | decide +kernel)

/-- **`CoreIoExec` Contract for `sg_limb0` (`0x06d0 .. 0x0706`).** -/
theorem sgLimb0_io {fPtr gPtr s0 s1 f0 f1 g0 g1 sp ra : BitVec 32} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 872)
    (hfAl : isAligned .W32 fPtr = true) (hgAl : isAligned .W32 gPtr = true)
    (hraEven : ra.getLsbD 0 = false)
    (ha1 : ks₀.data.regs.get .a1 = fPtr) (ha2 : ks₀.data.regs.get .a2 = gPtr)
    (hs0 : ks₀.data.regs.get .s0 = s0) (hs1 : ks₀.data.regs.get .s1 = s1)
    (hsp : ks₀.data.regs.get .sp = sp) (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ Eq ((UInt32.ofBitVec f0).At fPtr) ⋆
      Eq ((UInt32.ofBitVec f1).At (fPtr + 4#32)) ⋆
      Eq ((UInt32.ofBitVec g0).At gPtr) ⋆
      Eq ((UInt32.ofBitVec g1).At (gPtr + 4#32)) ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = sgLimb0Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] sgLimb0Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      ks'.data.dmem = ks₀.data.dmem ∧
      ks'.data.regs.get .a3 = sgLimb0Word s0 s1 f0 f1 g0 g1 ∧
      ks'.data.regs.get .a1 = fPtr ∧ ks'.data.regs.get .a2 = gPtr ∧
      ks'.data.regs.get .s0 = s0 ∧ ks'.data.regs.get .s1 = s1 ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cBody, cRet, _⟩ := c3_sgl0_init_chks
  let lo0 := s0 * f0
  let hi0 := rvMulhsu s0 f0
  let lo1 := s1 * g0
  let hi1 := rvMulhsu s1 g0
  let sum0 := lo0 + lo1
  let gp0 := hi0 + hi1
  let c0 : BitVec 32 := if sum0.ult lo1 then 1#32 else 0#32
  let loSh1 := sum0 >>> 16
  let loSh := loSh1 >>> 14
  let gp1 := gp0 + c0
  let m1 := s0 * f1
  let m1g := m1 + gp1
  let m2 := s1 * g1
  let hiSum := m1g + m2
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, r3, r1, r2, rs0, rs1, rsp, rra⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cBody (P := fun ms =>
      ms.pc = pc2 899 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a3 = sgLimb0Word s0 s1 f0 f1 g0 g1 ∧
      ms.data.regs.get .a1 = fPtr ∧ ms.data.regs.get .a2 = gPtr ∧
      ms.data.regs.get .s0 = s0 ∧ ms.data.regs.get .s1 = s1 ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      unfold sgLimb0Body
      refine sl_lw_at (v := f0) (by rw [ha1]; simp) (by ec_m ks₀.data.dmem) hfAl ?_
      rintro _ rfl
      refine sl_lw_at (v := g0) (by rget_simp; rw [ha2]; simp) (by ec_m ks₀.data.dmem) hgAl ?_
      rintro _ rfl
      refine sl_mul (v := lo0) (by rget_simp; rw [hs0]) ?_
      rintro _ rfl
      refine sl_mulhsu (v := hi0) (by rget_simp; rw [hs0]) ?_
      rintro _ rfl
      refine sl_mul (v := lo1) (by rget_simp; rw [hs1]) ?_
      rintro _ rfl
      refine sl_mulhsu (v := hi1) (by rget_simp; rw [hs1]) ?_
      rintro _ rfl
      refine sl_add (v := sum0) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_add (v := gp0) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_sltu (v := c0) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_srli (v := loSh1) (by decide) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_srli (v := loSh) (by decide) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_add (v := gp1) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_lw_at (v := f1) (by rget_simp; rw [ha1]; rfl) (by ec_m ks₀.data.dmem)
        (isAligned_w32_add hfAl 4 (by decide)) ?_
      rintro _ rfl
      refine sl_mul (v := m1) (by rget_simp; rw [hs0]) ?_
      rintro _ rfl
      refine sl_lw_at (v := g1) (by rget_simp; rw [ha2]; rfl) (by ec_m ks₀.data.dmem)
        (isAligned_w32_add hgAl 4 (by decide)) ?_
      rintro _ rfl
      refine sl_add (v := m1g) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_mul (v := m2) (by rget_simp; rw [hs1]) ?_
      rintro _ rfl
      refine sl_add (v := hiSum) (by rget_simp; rfl) ?_
      rintro _ rfl
      refine sl_slli (v := hiSum <<< 2) (by decide) (by rget_simp) ?_
      rintro _ rfl
      refine sl_or (v := (hiSum <<< 2) ||| loSh) (by rget_simp) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, rfl, by rget_simp; rfl,
        by rget_simp; exact ha1, by rget_simp; exact ha2, by rget_simp; exact hs0,
        by rget_simp; exact hs1, by rget_simp; exact hsp, by rget_simp; exact hra⟩, by sl_pcs⟩)
  have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
    step_pureJr hR1 (hdm1 ▸ hlocal₀) hpc1 cRet rra hraEven
  exact ⟨c2, sh2, ks2, coreIoExec_chain_nilR hE1 hE2, hR2, hpc2, by rw [hd2, hdm1],
    by rw [hd2]; exact r3, by rw [hd2]; exact r1, by rw [hd2]; exact r2,
    by rw [hd2]; exact rs0, by rw [hd2]; exact rs1, by rw [hd2]; exact rsp, by rw [hd2]; exact rra,
    bioOff_eq hdm1 hfl1 hoff1 hoff2⟩

/-- **`CoreIoExec` Contract for `init_p_9` (`0x079c .. 0x07ba`).** -/
theorem initP9_io {dst sp ra : BitVec 32} {oldWs : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 974)
    (hdAl : isAligned .W32 dst = true) (hraEven : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 9)
    (ha0 : ks₀.data.regs.get .a0 = dst) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt dst oldWs ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = initP9Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] initP9Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt dst p256Words9 ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  match oldWs, hoL with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ =>
    obtain ⟨_, _, cBody, cRet, _⟩ := c3_sgl0_init_chks
    have hUnf : ∀ a (x0 x1 x2 x3 x4 x5 x6 x7 x8 : BitVec 32),
        WordsAt a [x0, x1, x2, x3, x4, x5, x6, x7, x8] =
        Eq ((UInt32.ofBitVec x0).At a) ⋆ Eq ((UInt32.ofBitVec x1).At (a + 4#32)) ⋆
        Eq ((UInt32.ofBitVec x2).At (a + 8#32)) ⋆ Eq ((UInt32.ofBitVec x3).At (a + 12#32)) ⋆
        Eq ((UInt32.ofBitVec x4).At (a + 16#32)) ⋆ Eq ((UInt32.ofBitVec x5).At (a + 20#32)) ⋆
        Eq ((UInt32.ofBitVec x6).At (a + 24#32)) ⋆ Eq ((UInt32.ofBitVec x7).At (a + 28#32)) ⋆
        Eq ((UInt32.ofBitVec x8).At (a + 32#32)) ⋆ Eq (([] : List UInt8).At (a + 36#32)) := by
      intro a x0 x1 x2 x3 x4 x5 x6 x7 x8
      simp only [WordsAt, BitVec.add_assoc]
      have h36 : (4#32 : BitVec 32) + 32#32 = 36#32 := rfl
      simp only [show (4#32 : BitVec 32) + 4#32 = 8#32 from rfl,
        show (4#32 : BitVec 32) + 8#32 = 12#32 from rfl,
        show (4#32 : BitVec 32) + 12#32 = 16#32 from rfl,
        show (4#32 : BitVec 32) + 16#32 = 20#32 from rfl,
        show (4#32 : BitVec 32) + 20#32 = 24#32 from rfl,
        show (4#32 : BitVec 32) + 24#32 = 28#32 from rfl,
        show (4#32 : BitVec 32) + 28#32 = 32#32 from rfl, h36]; ac_rfl
    rw [hUnf] at hmem
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1, hra1⟩, hdom1, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ cBody (P := fun ms =>
        ms.pc = pc2 989 ∧ (ms.data.dmem =⋆ WordsAt dst p256Words9 ⋆ R) ∧
        ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
        unfold initP9Body
        refine sl_addi (v := 0xffffffff#32) (by rget_simp; decide) ?_
        rintro _ rfl
        refine sl_sw_at (old := w0) (v := 0xffffffff#32) (by rget_simp; rw [ha0]; simp)
          (by rget_simp) (by ec_m ks₀.data.dmem) hdAl fun d1 hd1 => ?_
        refine sl_sw_at (old := w1) (v := 0xffffffff#32) (by rget_simp; rw [ha0]; rfl)
          (by rget_simp) (by ec_m d1) (isAligned_w32_add hdAl 4 (by decide)) fun d2 hd2 => ?_
        refine sl_sw_at (old := w2) (v := 0xffffffff#32) (by rget_simp; rw [ha0]; rfl)
          (by rget_simp) (by ec_m d2) (isAligned_w32_add hdAl 8 (by decide)) fun d3 hd3 => ?_
        refine sl_sw_at (old := w3) (v := 0#32) (by rget_simp; rw [ha0]; rfl)
          (RegFile.get_x0 _) (by ec_m d3) (isAligned_w32_add hdAl 12 (by decide)) fun d4 hd4 => ?_
        refine sl_sw_at (old := w4) (v := 0#32) (by rget_simp; rw [ha0]; rfl)
          (RegFile.get_x0 _) (by ec_m d4) (isAligned_w32_add hdAl 16 (by decide)) fun d5 hd5 => ?_
        refine sl_sw_at (old := w5) (v := 0#32) (by rget_simp; rw [ha0]; rfl)
          (RegFile.get_x0 _) (by ec_m d5) (isAligned_w32_add hdAl 20 (by decide)) fun d6 hd6 => ?_
        refine sl_addi (v := 1#32) (by rget_simp; rfl) ?_
        rintro _ rfl
        refine sl_sw_at (old := w6) (v := 1#32) (by rget_simp; rw [ha0]; rfl)
          (by rget_simp) (by ec_m d6) (isAligned_w32_add hdAl 24 (by decide)) fun d7 hd7 => ?_
        refine sl_sw_at (old := w7) (v := 0xffffffff#32) (by rget_simp; rw [ha0]; rfl)
          (by rget_simp) (by ec_m d7) (isAligned_w32_add hdAl 28 (by decide)) fun d8 hd8 => ?_
        refine sl_sw_at (old := w8) (v := 0#32) (by rget_simp; rw [ha0]; rfl)
          (RegFile.get_x0 _) (by ec_m d8) (isAligned_w32_add hdAl 32 (by decide)) fun d9 hd9 => ?_
        exact execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, by rw [p256Words9, hUnf]; ecancel,
          by rget_simp; exact hsp, by rget_simp; exact hra⟩, by sl_pcs⟩)
    have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureJr hR1 (bioLocalSramDom_of_iff hlocal₀ hdom1) hpc1 cRet hra1 hraEven
    exact ⟨c2, sh2, ks2, coreIoExec_chain_nilR hE1 hE2, hR2, hpc2, by rw [hd2]; exact hdm1,
      by rw [hd2]; exact hsp1, by rw [hd2]; exact hra1, fun a => by rw [hd2, hdom1 a],
      bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

/-- **`CoreIoExec` Contract for `init_n_9` (`0x07bc .. 0x07d4`).** -/
theorem initN9_io {dst sp ra : BitVec 32} {oldWs : List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem)
    (hpc₀ : ks₀.pc = pc2 990)
    (hdAl : isAligned .W32 dst = true) (hraEven : ra.getLsbD 0 = false)
    (hoL : oldWs.length = 9)
    (ha0 : ks₀.data.regs.get .a0 = dst) (hsp : ks₀.data.regs.get .sp = sp)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ WordsAt dst oldWs ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = initN9Pcs.length →
        CoreIoExec 3 core₀ shared₀ clks core' shared' [] initN9Pcs) ∧
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
      (ks'.data.dmem =⋆ WordsAt dst n256Words9 ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved 3 ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, cPre, cLoop, cBne, cSw0, cRet⟩ := c3_sgl0_init_chks
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, ha0_1, ha1_1, ha2_1, hsp1, hra1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cPre (P := fun ms =>
      ms.pc = pc2 994 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs.get .a0 = dst ∧ ms.data.regs.get .a1 = 0x0a90#32 ∧
      ms.data.regs.get .a2 = 8#32 ∧ ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      unfold initN9PreBody
      refine sl_lui (v := 0x1000#32) rfl ?_
      rintro _ rfl
      refine sl_addi (v := 0x0a90#32) (by rget_simp; decide) ?_
      rintro _ rfl
      refine sl_addi (v := 8#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, rfl, by rget_simp; exact ha0,
        by rget_simp, by rget_simp, by rget_simp; exact hsp, by rget_simp; exact hra⟩, by sl_pcs⟩)
  have ⟨_, _, hfl1⟩ := coreIoExec_comm_nil hE1
  have hCopy : ∀ (n : Nat) (_ : n ≤ 8) (dP sP : BitVec 32) (oL sL : List (BitVec 32))
      (R' : Mem 32 → Prop) (c : BioCoreState) (sh : BioSharedState) (ks : MachineState 32),
      BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c sh ks → BioLocalSramDom ks.data.dmem →
      ks.pc = pc2 994 → isAligned .W32 dP = true → isAligned .W32 sP = true →
      oL.length = n → sL.length = n →
      ks.data.regs.get .a0 = dP → ks.data.regs.get .a1 = sP →
      ks.data.regs.get .a2 = bv32 n → ks.data.regs.get .sp = sp → ks.data.regs.get .ra = ra →
      (ks.data.dmem =⋆ WordsAt dP oL ⋆ WordsAt sP sL ⋆ R') → n > 0 →
      ∃ c' sh' ks',
        (∀ clks, clks.length = ((List.replicate n (blockPcs 0#32 (2 * 994) initN9LoopBody ++
          [bv32 (2 * 999)])).flatten).length →
          CoreIoExec 3 c sh clks c' sh' [] (List.replicate n (blockPcs 0#32 (2 * 994) initN9LoopBody
            ++ [bv32 (2 * 999)])).flatten) ∧
        BioKrakenRelScratch 3 (c23TextBytes 3) 0#32 c' sh' ks' ∧ ks'.pc = pc2 1000 ∧
        (ks'.data.dmem =⋆ WordsAt dP sL ⋆ WordsAt sP sL ⋆ R') ∧
        ks'.data.regs.get .a0 = dP + bv32 (4 * n) ∧
        ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
        (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
        bioOffDmemPreserved 3 ks.data.dmem sh sh' := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgt; omega
    | succ k ih =>
      intro hn dP sP oL sL R' c sh ks hR hloc hpc hdA hsA hoL' hsL' ha0' ha1' ha2' hsp' hra' hm _
      match oL, hoL', sL, hsL' with
      | ow :: oRest, _, sw :: sRest, _ =>
        simp only [WordsAt] at hm
        have hDec : bv32 (k + 1) + (-1 : Int64).toBitVec.setWidth 32 = bv32 k := by
          rw [show (-1 : Int64).toBitVec.setWidth 32 = -1#32 from rfl, BitVec.ofNat_add,
            BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from rfl, BitVec.add_zero]
        obtain ⟨ca, sha, ksa, hEa, hRa, ⟨hpca, hdma, ha0a, ha1a, ha2a, hspa, hraa⟩, hdoma, hoffa⟩ :=
          step_pureSL hR hloc hpc cLoop (P := fun ms =>
            ms.pc = pc2 999 ∧
            (ms.data.dmem =⋆ Eq ((UInt32.ofBitVec sw).At dP) ⋆ WordsAt (dP + 4#32) oRest ⋆
              Eq ((UInt32.ofBitVec sw).At sP) ⋆ WordsAt (sP + 4#32) sRest ⋆ R') ∧
            ms.data.regs.get .a0 = dP + 4#32 ∧ ms.data.regs.get .a1 = sP + 4#32 ∧
            ms.data.regs.get .a2 = bv32 k ∧
            ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
            unfold initN9LoopBody
            refine sl_lw_at (v := sw) (by rw [ha1']; simp) (by ec_m ks.data.dmem) hsA ?_
            rintro _ rfl
            refine sl_sw_at (old := ow) (v := sw) (by rget_simp; rw [ha0']; simp) (by rget_simp)
              (by ec_m ks.data.dmem) hdA fun d1 hd1 => ?_
            refine sl_addi (v := dP + 4#32) (by rget_simp; rw [ha0']; rfl) ?_
            rintro _ rfl
            refine sl_addi (v := sP + 4#32) (by rget_simp; rw [ha1']; rfl) ?_
            rintro _ rfl
            refine sl_addi (v := bv32 k) (by rget_simp; rw [ha2']; exact hDec) ?_
            rintro _ rfl
            exact execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, by ecancel, by rget_simp, by rget_simp,
              by rget_simp, by rget_simp; exact hsp', by rget_simp; exact hra'⟩, by sl_pcs⟩)
        have ⟨_, _, hfla⟩ := coreIoExec_comm_nil hEa
        have hloca := bioLocalSramDom_of_iff hloc hdoma
        obtain ⟨cb, shb, ksb, hEb, hRb, hpcb, hdb, _, hoffb⟩ :=
          step_pureBne hRa hloca hpca cBne (tgtOff := 2 * 994) (by decide) (by decide)
        have ⟨_, _, hflb⟩ := coreIoExec_comm_nil hEb
        cases k with
        | zero =>
          have hpcb' : ksb.pc = pc2 1000 := by
            rewrite [hpcb, ha2a, RegFile.get_x0, show ((0#32 : BitVec 32) != 0#32) = false from rfl,
              ite_eq_right Bool.false_ne_true]
            exact pcAt_eq_sg rfl
          match oRest, hoL', sRest, hsL' with
          | [], _, [], _ =>
            have hPcs1 : blockPcs 0#32 (2 * 994) initN9LoopBody ++ [bv32 (2 * 999)] =
                (List.replicate 1 (blockPcs 0#32 (2 * 994) initN9LoopBody ++
                  [bv32 (2 * 999)])).flatten := by
              simp only [List.replicate_one, List.flatten_singleton]
            exact ⟨cb, shb, ksb, fun clks hlen =>
                coreIoExec_castPcs (coreIoExec_chain_nilR hEa hEb clks (hPcs1 ▸ hlen)) hPcs1,
              hRb, hpcb', by rw [hdb]; simp only [WordsAt] at hdma ⊢; ecancel,
              by rw [hdb]; exact ha0a, by rw [hdb]; exact hspa, by rw [hdb]; exact hraa,
              fun a => by rw [hdb, hdoma a],
              bioOffDmemPreserved_trans'' hdoma hfla hoffa hoffb⟩
        | succ m =>
          have hNe0 : (bv32 (m + 1) != 0#32) = true := by
            have hne : bv32 (m + 1) ≠ 0#32 := fun heq => by
              have := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat] at this
              omega
            simp [bne, beq_false_of_ne hne]
          have hpcb' : ksb.pc = pc2 994 := by rw [hpcb, ha2a, RegFile.get_x0, hNe0, ite_eq_left rfl]
          obtain ⟨cf, shf, ksf, hEf, hRf, hpcf, hdmf, ha0f, hspf, hraf, hdomf, hofff⟩ :=
            ih (by omega) (dP + 4#32) (sP + 4#32) oRest sRest
              (Eq ((UInt32.ofBitVec sw).At dP) ⋆ Eq ((UInt32.ofBitVec sw).At sP) ⋆ R')
              cb shb ksb hRb (hdb ▸ hloca) hpcb' (isAligned_w32_add hdA 4 (by decide))
              (isAligned_w32_add hsA 4 (by decide)) (by simp_all) (by simp_all)
              (by rw [hdb]; exact ha0a) (by rw [hdb]; exact ha1a) (by rw [hdb]; exact ha2a)
              (by rw [hdb]; exact hspa) (by rw [hdb]; exact hraa)
              (by rw [hdb]; ecancel) (by omega)
          have hRepFlat : (blockPcs 0#32 (2 * 994) initN9LoopBody ++ [bv32 (2 * 999)]) ++
              (List.replicate (m + 1) (blockPcs 0#32 (2 * 994) initN9LoopBody ++
                [bv32 (2 * 999)])).flatten =
              (List.replicate (m + 1 + 1) (blockPcs 0#32 (2 * 994) initN9LoopBody ++
                [bv32 (2 * 999)])).flatten := by
            simp only [List.replicate_succ, List.flatten_cons]
          have hAdd : dP + 4#32 + bv32 (4 * (m + 1)) = dP + bv32 (4 * (m + 1 + 1)) := by
            rw [BitVec.add_assoc, show (4#32 : BitVec 32) = bv32 4 from rfl,
              ← BitVec.ofNat_add, show 4 + 4 * (m + 1) = 4 * (m + 1 + 1) by omega]
          exact ⟨cf, shf, ksf, fun clks hlen =>
              coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR hEa hEb) hEf clks
                (hRepFlat ▸ hlen)) hRepFlat,
            hRf, hpcf, by simp only [WordsAt]; ecancel, ha0f.trans hAdd, hspf, hraf,
            fun a => by rw [hdomf a, hdb, hdoma a],
            bioOffDmemPreserved_trans'' (fun a => by rw [hdb, hdoma a]) (hflb.trans hfla)
              (bioOffDmemPreserved_trans'' hdoma hfla hoffa hoffb) hofff⟩
  have hSplit : oldWs = oldWs.take 8 ++ [oldWs.getD 8 0#32] := by
    match oldWs, hoL with | [_, _, _, _, _, _, _, _, _], _ => rfl
  rw [hSplit, wordsAt_append dst (oldWs.take 8) [oldWs.getD 8 0#32] (by simp [hoL])] at hmem
  have hL8 : (oldWs.take 8).length = 8 := by simp [hoL]
  rw [hL8] at hmem
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hdm2, ha0_2, hsp2, hra2, hdom2, hoff2⟩ :=
    hCopy 8 (Nat.le_refl 8) dst 0x0a90#32 (oldWs.take 8) constNWords
      (WordsAt (dst + bv32 (4 * 8)) [oldWs.getD 8 0#32] ⋆ R)
      c1 sh1 ks1 hR1 (hdm1 ▸ hlocal₀) hpc1 hdAl (by decide) hL8 constNWords_length
      ha0_1 ha1_1 ha2_1 hsp1 hra1 (by rw [hdm1]; ecancel) (by decide)
  have ⟨_, _, hfl2⟩ := coreIoExec_comm_nil hE2
  have hloc2 := bioLocalSramDom_of_iff (hdm1 ▸ hlocal₀) hdom2
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, hra3⟩, hdom3, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cSw0 (P := fun ms =>
      ms.pc = pc2 1002 ∧
      (ms.data.dmem =⋆ WordsAt dst n256Words9 ⋆ WordsAt 0x0a90#32 constNWords ⋆ R) ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      have h1w : WordsAt (dst + bv32 (4 * 8)) [oldWs.getD 8 0#32] =
          Eq ((UInt32.ofBitVec (oldWs.getD 8 0#32)).At (dst + 32#32)) ⋆
          Eq (([] : List UInt8).At (dst + 32#32 + 4#32)) := rfl
      rw [h1w] at hdm2
      refine sl_sw_at (old := oldWs.getD 8 0#32) (v := 0#32) (by rw [ha0_2]; simp)
        (RegFile.get_x0 _) (by ec_m ks2.data.dmem) (isAligned_w32_add hdAl 32 (by decide))
        fun d1 hd1 => ?_
      have hN9 : WordsAt dst n256Words9 = WordsAt dst constNWords ⋆
          (Eq ((UInt32.ofBitVec 0#32).At (dst + 32#32)) ⋆
            Eq (([] : List UInt8).At (dst + 32#32 + 4#32))) := by
        rw [n256Words9, wordsAt_append dst constNWords [0#32] (by rw [constNWords_length]; decide),
          constNWords_length]; rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_sg rfl, by rw [hN9]; ecancel, hsp2, hra2⟩, by sl_pcs⟩)
  have ⟨_, _, hfl3⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureJr hR3 (bioLocalSramDom_of_iff hloc2 hdom3) hpc3 cRet hra3 hraEven
  have hPcs : (((blockPcs 0#32 (2 * 990) initN9PreBody ++
      (List.replicate 8 (blockPcs 0#32 (2 * 994) initN9LoopBody ++ [bv32 (2 * 999)])).flatten) ++
      blockPcs 0#32 (2 * 1000) [(4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩)]) ++ [bv32 (2 * 1002)]) =
      initN9Pcs := by
    simp only [initN9Pcs, blockPcs, BitVec.zero_add, List.append_assoc, List.cons_append,
      List.nil_append]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdom3 a, hdom2 a, hdm1])
    (by rw [hfl3, hfl2, hfl1])
    (bioOffDmemPreserved_trans'' (fun a => by rw [hdom2 a, hdm1]) (hfl2.trans hfl1)
      (bioOff_eq hdm1 hfl1 hoff1 hoff2) hoff3) hoff4
  exact ⟨c4, sh4, ks4, fun clks hlen =>
    coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR
      (coreIoExec_chain_nilR hE1 hE2) hE3) hE4 clks (hPcs ▸ hlen)) hPcs,
    hR4, hpc4, by rw [hd4]; exact hdm3, by rw [hd4]; exact hsp3, by rw [hd4]; exact hra3,
    fun a => by rw [hd4, hdom3 a, hdom2 a, hdm1], hoffAll⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
