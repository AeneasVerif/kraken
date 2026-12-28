/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.IoSteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.StepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB.UpdateFg
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Verified BIO-IO Montgomery Reduction `.Lmn_red_1step` & `mul_inv2_88_n`
(`P256.PhaseB.PhaseBArith`)

Alternates `Eventually byteStepCTPure` (lifted via `phaseBExec_of_kraken_ct_pure`) with
`IoSteps.lean` BIO-FIFO rules directly inside `PhaseBExec`:
1. `mn_red_1step_spec` (`0x0ae0..0x0bda`): single 32-bit sparse-N Montgomery reduction step
   over FIFO 0 + `x27`, matching `Math.montRed32N`.
2. `mul_inv2_88_n_spec` (`0x0bdc..0x0c7a`): `2×32-bit + 24-bit` Montgomery reduction
   transforming `d_fin` into `kInvR2`, matching `Math.mul_inv2_88_n_math`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. `PhaseBExec` Sequencing & Lifting Combinators -/

theorem phaseB_seq {c0 c1 c2 : BioCoreState} {sh0 sh1 sh2 : BioSharedState}
    {ops1 ops2 : List BioIoOp} {pcs1 pcs2 : List (BitVec 32)}
    (h1 : ∀ clks, clks.length = pcs1.length → PhaseBExec c0 sh0 clks c1 sh1 ops1 pcs1)
    (h2 : ∀ clks, clks.length = pcs2.length → PhaseBExec c1 sh1 clks c2 sh2 ops2 pcs2) :
    ∀ clks, clks.length = (pcs1 ++ pcs2).length →
      PhaseBExec c0 sh0 clks c2 sh2 (ops1 ++ ops2) (pcs1 ++ pcs2) := fun clks hlen => by
  have hsp : clks = clks.take pcs1.length ++ clks.drop pcs1.length :=
    (List.take_append_drop _ _).symm
  rw [hsp]
  exact (h1 _ (by
    simp [List.length_take]
    simp at hlen
    omega)).trans
    (h2 _ (by
      simp [List.length_drop]
      simp at hlen
      omega))

theorem phaseB_single_any {c0 c1 : BioCoreState} {sh0 sh1 : BioSharedState}
    {ops : List BioIoOp} {pc : BitVec 32}
    (h : ∀ clk : BitVec 30, PhaseBExec c0 sh0 [clk] c1 sh1 ops [pc]) :
    ∀ clks, clks.length = ([pc]).length → PhaseBExec c0 sh0 clks c1 sh1 ops [pc] := fun clks hlen =>
      by
  match clks, hlen with
  | [clk], _ => exact h clk

theorem phaseB_pure_lift
    {ra : Int64} {core0 : BioCoreState} {sh0 : BioSharedState}
    {ks0 : MachineState 32} {L : LeakTrace 32} {P : MachineStateCT 32 → Prop}
    (hrel0 : BioKrakenRelScratch 0 phaseBTextImg 0#32 core0 sh0 ks0)
    (hloc0 : BioLocalSramDom ks0.data.dmem)
    (hro0 : RodataInv ks0.data.dmem)
    (hev : Eventually byteStepCTPure
      (fun st => st.ms.pc = ra ∧ P st ∧ st.leak = L) ⟨ks0, []⟩) :
    ∃ (core1 : BioCoreState) (sh1 : BioSharedState) (ks1 : MachineState 32),
      (∀ clks, clks.length = (fetchPcsOfLeak L).length →
        PhaseBExec core0 sh0 clks core1 sh1 [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core1 sh1 ks1 ∧
      BioLocalSramDom ks1.data.dmem ∧
      RodataInv ks1.data.dmem ∧
      ks1.pc = ra ∧ P ⟨ks1, L⟩ ∧
      sh1.fifos = sh0.fifos ∧
      (∀ a, a ∈ ks1.data.dmem ↔ a ∈ ks0.data.dmem) ∧
      bioOffDmemPreserved 0 ks0.data.dmem sh0 sh1 := by
  have hev' : Eventually byteStepCTPure
      (fun st => st.ms.pc = ra ∧ P ⟨st.ms, L⟩ ∧ st.leak = [] ++ L) ⟨ks0, []⟩ :=
    eventually_mono hev fun st ⟨hpc, hp, hlk⟩ => ⟨hpc, by rwa [← hlk], by simpa using hlk⟩
  obtain ⟨core1, sh1, ks1, hExec, hrel1, hro1, hpc1, hP1, hdom1, hoff1⟩ :=
    phaseBExec_of_kraken_ct_pure (P := fun ms => P ⟨ms, L⟩) hrel0 hloc0 hro0 hev'
  have hfif : sh1.fifos = sh0.fifos :=
    (hExec (List.replicate (fetchPcsOfLeak L).length 0#30)
      (List.length_replicate)).io.comm_eq.1
  have hloc1 : BioLocalSramDom ks1.data.dmem := fun a ha => hloc0 a ((hdom1 a).mp ha)
  exact ⟨core1, sh1, ks1, hExec, hrel1, hloc1, hro1, hpc1, hP1, hfif, hdom1, hoff1⟩

theorem corePc_of_rel_ofNat {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {off : Nat} (hlt : off < 2 ^ 32)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hpc : ks.pc = Int64.ofNat off) : core.pc = BitVec.ofNat 32 off := by
  have h1 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) (hrel.pcEq.symm.trans hpc)
  have hze : (Int64.ofBitVec (core.pc.zeroExtend 64)).toBitVec.setWidth 32 = core.pc := by
    apply BitVec.eq_of_toNat_eq
    have hlt32 := core.pc.isLt
    change ((core.pc.zeroExtend 64).toNat) % 2 ^ 32 = core.pc.toNat
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide) : core.pc.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hlt32]
  rw [hze, int64_ofNat_setWidth32 hlt] at h1
  exact h1

theorem ms_eta {ks : MachineState 32} {p : Int64} (h : ks.pc = p) :
    ({ data := ks.data, pc := p } : MachineState 32) = ks := by
  cases ks
  cases h
  rfl

theorem rel_pc_cast {core : BioCoreState} {sh : BioSharedState} {d : MachineData 32}
    {p1 p2 : Int64} (h : p1 = p2)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh { data := d, pc := p1 }) :
    BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh { data := d, pc := p2 } :=
  h ▸ hrel

theorem fifo_writable_of_lt {f : BioFifo} (h : f.entries.length < 8) : f.writable = true := by
  unfold BioFifo.writable bioFifoDepth
  exact decide_eq_true (by omega)

/-- Existential wrapper around `phaseB_step_add_fifoPop` hiding intermediate
`BioCoreState`/`BioSharedState`
record literals so long FIFO chains stay flat and fast in the kernel. -/
theorem phaseB_pop_ex {off sz : Nat} {rd rs1 : Reg} {fid : FifoId}
    {v : BitVec 32} {rest : List (BitVec 32)}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat off) (hoff : off + sz < 2 ^ 32)
    (hchk : checkPhaseBIoAdd off sz rd rs1 (fifoReg fid) = true)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16)
    (hf : (sh.fifos.get fid).entries = v :: rest) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks, clks.length = ([BitVec.ofNat 32 off] : List (BitVec 32)).length →
        PhaseBExec core sh clks core' sh' [.fifoPop fid v] [BitVec.ofNat 32 off]) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofNat (off + sz) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs = ks.data.regs.set rd (ks.data.regs.get rs1 + v) ∧
      (sh'.fifos.get fid).entries = rest ∧
      (∀ f, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  have hpop := fun clk => phaseB_step_add_fifoPop (off := off) (sz := sz) (rd := rd) (rs1 := rs1)
    (fid := fid) (v := v) (rest := rest) clk hrel hro (corePc_of_rel_ofNat (by omega) hrel hpc)
    hchk hrd0 hrd16 hrs1 hf
  obtain ⟨_, hrel', hro', hf', hfo'⟩ := hpop 0#30
  exact ⟨_, _, _, phaseB_single_any (fun clk => (hpop clk).1),
    rel_pc_cast (int64_ofBitVec_zeroExtend_ofNat hoff) hrel', hloc, hro', rfl, rfl, rfl, hf', hfo'⟩

/-- Existential wrapper around `phaseB_step_cmv_fifoPush` hiding intermediate
`BioCoreState`/`BioSharedState`
record literals. -/
theorem phaseB_push_ex {off sz : Nat} {fid : FifoId} {rs : Reg}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat off) (hoff : off + sz < 2 ^ 32)
    (hchk : checkPhaseBIoAdd off sz (fifoReg fid) .x0 rs = true)
    (hrs : isRv32eScratchReg rs = true)
    (hw : (sh.fifos.get fid).writable = true) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks, clks.length = ([BitVec.ofNat 32 off] : List (BitVec 32)).length →
        PhaseBExec core sh clks core' sh' [.fifoPush fid (ks.data.regs.get rs)]
          [BitVec.ofNat 32 off]) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofNat (off + sz) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs = ks.data.regs ∧
      (sh'.fifos.get fid).entries = (sh.fifos.get fid).entries ++ [ks.data.regs.get rs] ∧
      (∀ f, f ≠ fid → sh'.fifos.get f = sh.fifos.get f) := by
  have hpush := fun clk => phaseB_step_cmv_fifoPush (off := off) (sz := sz) (fid := fid) (rs := rs)
    clk hrel hro (corePc_of_rel_ofNat (by omega) hrel hpc) hchk hrs hw
  obtain ⟨_, hrel', hro', hf', hfo'⟩ := hpush 0#30
  exact ⟨_, _, _, phaseB_single_any (fun clk => (hpush clk).1),
    rel_pc_cast (int64_ofBitVec_zeroExtend_ofNat hoff) hrel', hloc, hro', rfl, rfl, rfl, hf', hfo'⟩

theorem aluBlockPure_bindM {off : Nat} {block : List (Nat × Instr)}
    {d : MachineData 32} {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    {P : RegFile 32 → Prop}
    (hro : RodataInv d.dmem) (hblk : checkPhaseBAluBlock off block = true)
    (hP : P (evalAluBlock off block d.regs))
    (hcont : ∀ rf, P rf →
      Eventually byteStepCTPure Q
        ⟨⟨{ d with regs := rf }, Int64.ofNat (off + blockBytes block)⟩,
          tr ++ aluBlockLeak off block⟩) :
    Eventually byteStepCTPure Q ⟨⟨d, Int64.ofNat off⟩, tr⟩ :=
  aluBlockPure_sound hro hblk (hcont _ hP)

private theorem phaseB_alu_ex {off : Nat} {block : List (Nat × Instr)}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat off) (hblk : checkPhaseBAluBlock off block = true) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks, clks.length = (fetchPcsOfLeak (aluBlockLeak off block)).length →
        PhaseBExec core sh clks core' sh' [] (fetchPcsOfLeak (aluBlockLeak off block))) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofNat (off + blockBytes block) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs = evalAluBlock off block ks.data.regs ∧
      sh'.fifos = sh.fifos := by
  have hev : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat (off + blockBytes block) ∧
        (st.ms.data.dmem = ks.data.dmem ∧
         st.ms.data.regs = evalAluBlock off block ks.data.regs) ∧
        st.leak = aluBlockLeak off block)
      ⟨{ data := ks.data, pc := Int64.ofNat off }, []⟩ :=
    aluBlockPure_bindM hro hblk (P := fun rf => rf = evalAluBlock off block ks.data.regs) rfl
      fun rf hrf => .done _ ⟨rfl, ⟨rfl, hrf⟩, rfl⟩
  rw [ms_eta hpc] at hev
  obtain ⟨c', sh', ks', hEx, hrel', hloc', hro', hpc', ⟨hdm', hrf'⟩, hfif', _, _⟩ :=
    phaseB_pure_lift hrel hloc hro hev
  exact ⟨c', sh', ks', hEx, hrel', hloc', hro', hpc', hdm', hrf', hfif'⟩

theorem phaseBNWords_eval : evalWords32 phaseBNWords = n256 := by decide

/-! ## 2. Sparse-N Montgomery Arithmetic Helpers -/

theorem bv32_shl8_shr8 (x : BitVec 32) :
    ((x <<< 8) >>> 8).toNat = x.toNat % 2 ^ 24 := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := x.isLt
  omega

private theorem bv32_sr31_toInt (c : BitVec 32) :
    (c.sshiftRight 31).toInt = if c.toInt < 0 then -1 else 0 := by
  have := c.le_toInt
  have := c.toInt_lt
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  split <;> omega

private theorem bv32_toInt_add_small (a b : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add, Int.bmod_def]
  omega

private theorem bv32_toInt_sub_small (a b : BitVec 32)
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub, Int.bmod_def]
  omega

theorem mn_dense_step_exact (m n_i t_i c : BitVec 32) :
    let p := m * n_i
    let hi := rvMulhu m n_i
    let s1 := p + t_i
    let c1 : BitVec 32 := if s1.ult p then 1#32 else 0#32
    let u := s1 + c
    let c2 : BitVec 32 := if u.ult c then 1#32 else 0#32
    let cout := hi + c1 + c2
    u.toNat + 2 ^ 32 * cout.toNat = t_i.toNat + m.toNat * n_i.toNat + c.toNat := by
  dsimp only
  rw [rvMulhu_eq_extract]
  have hm := bv32_mul_mulhu_exact m n_i
  have ha1 := u32_add_carry_spec (m * n_i) t_i
  have ha2 := u32_add_carry_spec c (m * n_i + t_i)
  rw [BitVec.add_comm c (m * n_i + t_i)] at ha2
  have hc1B : (if (m * n_i + t_i).ult (m * n_i) then 1#32 else 0#32).toNat ≤ 1 := by
    split <;> decide
  have hc2B : (if (m * n_i + t_i + c).ult c then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hmLt := m.isLt
  have hnLt := n_i.isLt
  have htLt := t_i.isLt
  have hcLt := c.isLt
  have htotLt : t_i.toNat + m.toNat * n_i.toNat + c.toNat < 2 ^ 64 := by
    have hprod : m.toNat * n_i.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcout : ((m.zeroExtend 64 * n_i.zeroExtend 64).extractLsb' 32 32 +
      (if (m * n_i + t_i).ult (m * n_i) then 1#32 else 0#32) +
      (if (m * n_i + t_i + c).ult c then 1#32 else 0#32)).toNat =
      ((m.zeroExtend 64 * n_i.zeroExtend 64).extractLsb' 32 32).toNat +
      (if (m * n_i + t_i).ult (m * n_i) then 1#32 else 0#32).toNat +
      (if (m * n_i + t_i + c).ult c then 1#32 else 0#32).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by
      omega)]
  rw [hcout]
  omega

private theorem mn_sub_borrow_step (a b : BitVec 32) :
    ((a - b).toNat : Int) - (2 ^ 32 : Int) * ((if a.ult b then 1#32 else 0#32).toNat : Int) =
      (a.toNat : Int) - (b.toNat : Int) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub, BitVec.ult]
  by_cases h : a.toNat < b.toNat
  · simp only [decide_eq_true h, ↓reduceIte, show (1#32 : BitVec 32).toNat = 1 from rfl]
    omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte,
      show (0#32 : BitVec 32).toNat = 0 from rfl]
    omega

private theorem mn_l4_exact (c t4 m : BitVec 32) :
    let s1 := c + t4
    let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let b1 : BitVec 32 := if s1.ult m then 1#32 else 0#32
    let u3 := s1 - m
    let cout := c1 - b1
    (u3.toNat : Int) + (2 ^ 32 : Int) * cout.toInt =
      (t4.toNat : Int) + (c.toNat : Int) - (m.toNat : Int) ∧
    cout.toInt.natAbs ≤ 1 := by
  dsimp only
  have ha := u32_add_carry_spec c t4
  have hs := mn_sub_borrow_step (c + t4) m
  have hc1N : (if (c + t4).ult c then 1#32 else 0#32).toInt =
      ((if (c + t4).ult c then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hb1N : (if (c + t4).ult m then 1#32 else 0#32).toInt =
      ((if (c + t4).ult m then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hc1B : (if (c + t4).ult c then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hb1B : (if (c + t4).ult m then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hsub := bv32_toInt_sub_small
    (if (c + t4).ult c then 1#32 else 0#32) (if (c + t4).ult m then 1#32 else 0#32)
    (by
      rw [hc1N, hb1N]
      omega) (by
        rw [hc1N, hb1N]
        omega)
  rw [hsub, hc1N, hb1N]
  omega

private theorem mn_signed_add_exact (c t : BitVec 32) (_hc : c.toInt.natAbs ≤ 2) :
    let s := c + t
    let c1 : BitVec 32 := if s.ult c then 1#32 else 0#32
    let cout := c.sshiftRight 31 + c1
    (s.toNat : Int) + (2 ^ 32 : Int) * cout.toInt = (t.toNat : Int) + c.toInt ∧
    cout.toInt.natAbs ≤ 1 := by
  dsimp only
  have ha := u32_add_carry_spec c t
  have hsr := bv32_sr31_toInt c
  have hcC := BitVec.toInt_eq_toNat_cond c
  have hcLt := c.isLt
  have htLt := t.isLt
  have hsLt := (c + t).isLt
  have hc1N : (if (c + t).ult c then 1#32 else 0#32).toInt =
      ((if (c + t).ult c then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hc1B : (if (c + t).ult c then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hadd := bv32_toInt_add_small (c.sshiftRight 31) (if (c + t).ult c then 1#32 else 0#32)
    (by
      rw [hc1N]
      split at hsr <;> omega) (by
        rw [hc1N]
        split at hsr <;> omega)
  rw [hadd, hc1N]
  split at hsr <;> split at hcC <;> omega

private theorem mn_signed_add_plus_m (c t m : BitVec 32) (hc : c.toInt.natAbs ≤ 2) :
    let s1 := c + t
    let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let acc1 := c.sshiftRight 31 + c1
    let s2 := s1 + m
    let c2 : BitVec 32 := if s2.ult m then 1#32 else 0#32
    let cout := acc1 + c2
    (s2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt = (t.toNat : Int) + c.toInt + (m.toNat : Int) ∧
    cout.toInt.natAbs ≤ 2 := by
  dsimp only
  have h1 := mn_signed_add_exact c t hc
  dsimp only at h1
  have h2 := u32_add_carry_spec m (c + t)
  rw [BitVec.add_comm m (c + t)] at h2
  have hc2N : (if (c + t + m).ult m then 1#32 else 0#32).toInt =
      ((if (c + t + m).ult m then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hc2B : (if (c + t + m).ult m then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hadd := bv32_toInt_add_small (c.sshiftRight 31 + (if (c + t).ult c then 1#32 else 0#32))
    (if (c + t + m).ult m then 1#32 else 0#32)
    (by
      rw [hc2N]
      omega) (by
        rw [hc2N]
        omega)
  rw [hadd, hc2N]
  omega

private theorem mn_signed_add_minus_m (c t m : BitVec 32) (hc : c.toInt.natAbs ≤ 2) :
    let s1 := c + t
    let c1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
    let acc1 := c.sshiftRight 31 + c1
    let b2 : BitVec 32 := if s1.ult m then 1#32 else 0#32
    let s2 := s1 - m
    let cout := acc1 - b2
    (s2.toNat : Int) + (2 ^ 32 : Int) * cout.toInt = (t.toNat : Int) + c.toInt - (m.toNat : Int) ∧
    cout.toInt.natAbs ≤ 2 := by
  dsimp only
  have h1 := mn_signed_add_exact c t hc
  dsimp only at h1
  have h2 := mn_sub_borrow_step (c + t) m
  have hb2N : (if (c + t).ult m then 1#32 else 0#32).toInt =
      ((if (c + t).ult m then 1#32 else 0#32).toNat : Int) := by split <;> decide
  have hb2B : (if (c + t).ult m then 1#32 else 0#32).toNat ≤ 1 := by split <;> decide
  have hsub := bv32_toInt_sub_small (c.sshiftRight 31 + (if (c + t).ult c then 1#32 else 0#32))
    (if (c + t).ult m then 1#32 else 0#32)
    (by
      rw [hb2N]
      omega) (by
        rw [hb2N]
        omega)
  rw [hsub, hb2N]
  omega

private theorem n256_sparse_identity :
    ((phaseBNWords[0]'(by decide)).toNat : Int) +
    (2 ^ 32 : Int) * ((phaseBNWords[1]'(by decide)).toNat : Int) +
    (2 ^ 64 : Int) * ((phaseBNWords[2]'(by decide)).toNat : Int) +
    (2 ^ 96 : Int) * ((phaseBNWords[3]'(by decide)).toNat : Int) -
    (2 ^ 128 : Int) + (2 ^ 192 : Int) - (2 ^ 224 : Int) + (2 ^ 256 : Int) = (n256 : Int) := by
  decide

theorem evalWords32_8_nat (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32) :
    evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] =
      t0.toNat + 2 ^ 32 * t1.toNat + 2 ^ 64 * t2.toNat + 2 ^ 96 * t3.toNat +
      2 ^ 128 * t4.toNat + 2 ^ 160 * t5.toNat + 2 ^ 192 * t6.toNat + 2 ^ 224 * t7.toNat := by
  simp only [evalWords32_cons, evalWords32_nil]
  omega

theorem phaseBRodata_n_idx (i : Nat) (hi : i < 8) :
    phaseBRodataWords[4 + i]'(by
      simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
      omega) =
      phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega) := by
  simp only [phaseBRodataWords, List.getElem_append_right (show phaseBKnWords.length ≤ 4 + i by
    simp [phaseBKnWords])]
  simp [phaseBKnWords]

private theorem rodata_n_addr' (i : Nat) :
    0x0edc#32 + BitVec.ofNat 32 (4 * i) = 0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i)) := by
  wnf_omega

private theorem bv32_addr_step4' (base : BitVec 32) (j : Nat) :
    base + BitVec.ofNat 32 (4 * j) + (4 : Int64).toBitVec.setWidth 32 =
      base + BitVec.ofNat 32 (4 * (j + 1)) := by
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
  rw [h4, BitVec.add_assoc]
  congr 1
  wnf_omega

/-! ## 3. `.Lmn_red_1step` (`0x0ae0..0x0bda`) -/

noncomputable def mnR0A : List (Nat × Instr) := [
  (4, ⟨.MUL .x8 .x13 .x14⟩),
  (4, ⟨.LUI .x12 (.int64 1)⟩),
  (4, ⟨.ADDI .x12 .x12 (.int64 (-292))⟩)
]

noncomputable def mnR0B : List (Nat × Instr) := [
  (4, ⟨.MULHU .x5 .x8 .x15⟩),
  (4, ⟨.SLTU .x4 .x0 .x13⟩),
  (2, ⟨.ADD .x5 .x5 .x4⟩)
]

noncomputable def mnR0C : List (Nat × Instr) := [
  (4, ⟨.MUL .x15 .x8 .x13⟩),
  (4, ⟨.MULHU .x9 .x8 .x13⟩)
]

noncomputable def mnRDensePre : List (Nat × Instr) := [
  (4, ⟨.SLTU .x4 .x3 .x15⟩),
  (2, ⟨.ADD .x3 .x3 .x5⟩)
]

noncomputable def mnRDensePost : List (Nat × Instr) := [
  (4, ⟨.SLTU .x13 .x3 .x5⟩),
  (4, ⟨.ADD .x5 .x9 .x4⟩),
  (2, ⟨.ADD .x5 .x5 .x13⟩)
]

noncomputable def mnRL4Pre : List (Nat × Instr) := [
  (4, ⟨.SLTU .x13 .x3 .x5⟩),
  (4, ⟨.SLTU .x15 .x3 .x8⟩),
  (4, ⟨.SUB .x3 .x3 .x8⟩)
]

noncomputable def mnRL5Pre : List (Nat × Instr) := [
  (4, ⟨.SRAI .x13 .x5 31⟩),
  (4, ⟨.SLTU .x15 .x3 .x5⟩)
]

noncomputable def mnRL6Pre : List (Nat × Instr) := [
  (4, ⟨.SRAI .x13 .x5 31⟩),
  (4, ⟨.SLTU .x15 .x3 .x5⟩),
  (4, ⟨.ADD .x5 .x13 .x15⟩),
  (2, ⟨.ADD .x3 .x3 .x8⟩),
  (4, ⟨.SLTU .x15 .x3 .x8⟩)
]

noncomputable def mnRL7Pre : List (Nat × Instr) := [
  (4, ⟨.SRAI .x13 .x5 31⟩),
  (4, ⟨.SLTU .x15 .x3 .x5⟩),
  (4, ⟨.ADD .x5 .x13 .x15⟩),
  (4, ⟨.SLTU .x15 .x3 .x8⟩),
  (4, ⟨.SUB .x3 .x3 .x8⟩)
]

noncomputable def mnRL8Pre : List (Nat × Instr) := [
  (4, ⟨.SRAI .x13 .x5 31⟩),
  (2, ⟨.ADD .x27 .x27 .x5⟩),
  (4, ⟨.SLTU .x15 .x27 .x5⟩),
  (4, ⟨.ADD .x5 .x13 .x15⟩),
  (2, ⟨.ADD .x27 .x27 .x8⟩),
  (4, ⟨.SLTU .x15 .x27 .x8⟩)
]

noncomputable def mnRL8Post : List (Nat × Instr) := [
  (2, ⟨.ADD .x5 .x5 .x15⟩),
  (4, ⟨.ADD .x27 .x10 .x5⟩)
]

/-- Public-only PC trace of `.Lmn_red_1step` dense prefix (`0x0ae0..0x0b5a`). -/
def mnRedDensePcs : List (BitVec 32) :=
  [0x0ae0#32, 0x0ae2#32, 0x0ae6#32, 0x0aea#32, 0x0aee#32, 0x0af2#32, 0x0af6#32, 0x0afa#32,
   0x0afc#32, 0x0afe#32, 0x0b02#32,
   0x0b06#32, 0x0b0a#32, 0x0b0e#32, 0x0b10#32, 0x0b12#32, 0x0b16#32, 0x0b1a#32, 0x0b1c#32,
   0x0b1e#32, 0x0b22#32,
   0x0b26#32, 0x0b2a#32, 0x0b2e#32, 0x0b30#32, 0x0b32#32, 0x0b36#32, 0x0b3a#32, 0x0b3c#32,
   0x0b3e#32, 0x0b42#32,
   0x0b46#32, 0x0b4a#32, 0x0b4e#32, 0x0b50#32, 0x0b52#32, 0x0b56#32, 0x0b5a#32]

/-- Public-only PC trace of `.Lmn_red_1step` sparse suffix (`0x0b5c..0x0bd8`). -/
def mnRedSparsePcs : List (BitVec 32) :=
  [0x0b5c#32, 0x0b60#32, 0x0b64#32, 0x0b68#32, 0x0b6c#32, 0x0b6e#32,
   0x0b72#32, 0x0b76#32, 0x0b7a#32, 0x0b7e#32, 0x0b80#32,
   0x0b84#32, 0x0b88#32, 0x0b8c#32, 0x0b90#32, 0x0b94#32, 0x0b96#32, 0x0b9a#32, 0x0b9c#32,
   0x0b9e#32, 0x0ba2#32, 0x0ba6#32, 0x0baa#32, 0x0bae#32, 0x0bb2#32, 0x0bb6#32, 0x0bb8#32,
   0x0bbc#32, 0x0bc0#32, 0x0bc2#32, 0x0bc6#32, 0x0bca#32, 0x0bcc#32, 0x0bd0#32,
   0x0bd2#32, 0x0bd4#32, 0x0bd8#32]

/-- Public-only PC trace of `.Lmn_red_1step` (`0x0ae0..0x0bda`). -/
def mnRed1StepPcs : List (BitVec 32) :=
  mnRedDensePcs ++ mnRedSparsePcs

private theorem mn_red_dense_step {i : Nat} {m n_i t_i c_in : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {f0rest : List (BitVec 32)}
    (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (hflen : f0rest.length = 6)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat (0x0b06 + 0x20 * (i - 1)))
    (hf0 : (sh.fifos.get 0).entries = t_i :: f0rest)
    (h8 : ks.data.regs.get .x8 = m)
    (h12 : ks.data.regs.get .x12 = 0x0edc#32)
    (h15 : ks.data.regs.get .x15 = m * n_i)
    (h9 : ks.data.regs.get .x9 = rvMulhu m n_i)
    (h5 : ks.data.regs.get .x5 = c_in)
    (hchkPop : checkPhaseBIoAdd (0x0b06 + 0x20 * (i - 1)) 4 .x3 .x15 .x16 = true)
    (hblkPre : checkPhaseBAluBlock (0x0b06 + 0x20 * (i - 1) + 4) mnRDensePre = true)
    (hchkPush : checkPhaseBIoAdd (0x0b06 + 0x20 * (i - 1) + 0x0a) 2 .x16 .x0 .x3 = true)
    (hblkPost : checkPhaseBAluBlock (0x0b06 + 0x20 * (i - 1) + 0x0c) mnRDensePost = true) :
    let off := 0x0b06 + 0x20 * (i - 1)
    let pcs : List (BitVec 32) :=
      [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 4), BitVec.ofNat 32 (off + 8),
       BitVec.ofNat 32 (off + 0x0a), BitVec.ofNat 32 (off + 0x0c),
       BitVec.ofNat 32 (off + 0x10), BitVec.ofNat 32 (off + 0x14)]
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp) (u c_out : BitVec 32),
      (∀ clks, clks.length = pcs.length → PhaseBExec core sh clks core' sh' ops pcs) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofNat (off + 0x16) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
      ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
      ks'.data.regs.get .x6 = ks.data.regs.get .x6 ∧
      ks'.data.regs.get .x7 = ks.data.regs.get .x7 ∧
      ks'.data.regs.get .x8 = m ∧
      ks'.data.regs.get .x10 = ks.data.regs.get .x10 ∧
      ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
      ks'.data.regs.get .x12 = 0x0edc#32 ∧
      ks'.data.regs.get .x14 = ks.data.regs.get .x14 ∧
      ks'.data.regs.get .x26 = ks.data.regs.get .x26 ∧
      ks'.data.regs.get .x27 = ks.data.regs.get .x27 ∧
      ks'.data.regs.get .x5 = c_out ∧
      u.toNat + 2 ^ 32 * c_out.toNat = t_i.toNat + m.toNat * n_i.toNat + c_in.toNat ∧
      (sh'.fifos.get 0).entries = f0rest ++ [u] ∧
      (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  let off := 0x0b06 + 0x20 * (i - 1)
  have hcpc := corePc_of_rel_ofNat (by omega) hrel hpc
  have hpop := fun clk => phaseB_step_add_fifoPop (off := off) (sz := 4)
    (rd := .x3) (rs1 := .x15) (fid := 0) (v := t_i) (rest := f0rest)
    clk hrel hro hcpc hchkPop (by decide) (by decide) (by decide) hf0
  obtain ⟨_, hrel1, hro1, hf0_1, hfo_1⟩ := hpop 0#30
  have hExec1 := phaseB_single_any (fun clk => (hpop clk).1)
  have hev2 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat (off + 0x0a) ∧
        (st.ms.data.dmem = ks.data.dmem ∧
         st.ms.data.regs = evalAluBlock (off + 4) mnRDensePre
           (ks.data.regs.set .x3 (ks.data.regs.get .x15 + t_i))) ∧
        st.leak = aluBlockLeak (off + 4) mnRDensePre)
      ⟨{ data := { ks.data with regs := ks.data.regs.set .x3 (ks.data.regs.get .x15 + t_i) },
         pc := Int64.ofNat (off + 4) }, []⟩ := by
    refine aluBlockPure_sound (block := mnRDensePre) hro1 hblkPre ?_
    rw [show blockBytes mnRDensePre = 6 by decide, show off + 4 + 6 = off + 0x0a by omega]
    exact .done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
  have hks1pc : Int64.ofBitVec ((BitVec.ofNat 32 (off + 4)).zeroExtend 64) =
    Int64.ofNat (off + 4) :=
    int64_ofBitVec_zeroExtend_ofNat (by omega)
  obtain ⟨core2, sh2, ks2, hExec2, hrel2, hloc2, hro2, hpc2, ⟨hdm2, hrf2⟩, hfif2, _, _⟩ :=
    phaseB_pure_lift (rel_pc_cast hks1pc hrel1) hloc hro1 hev2
  dsimp only at hdm2 hrf2
  have hcpc2 := corePc_of_rel_ofNat (by omega) hrel2 hpc2
  have hf0_2 : (sh2.fifos.get 0).writable = true :=
    fifo_writable_of_lt (by
      rw [hfif2, hf0_1, hflen]
      decide)
  have hpush := fun clk => phaseB_step_cmv_fifoPush (off := off + 0x0a) (sz := 2)
    (fid := 0) (rs := .x3) clk hrel2 hro2 hcpc2 hchkPush (by decide) hf0_2
  obtain ⟨_, hrel3, hro3, hf0_3, hfo_3⟩ := hpush 0#30
  have hExec3 := phaseB_single_any (fun clk => (hpush clk).1)
  have hev4 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat (off + 0x16) ∧
        (st.ms.data.dmem = ks2.data.dmem ∧
         st.ms.data.regs = evalAluBlock (off + 0x0c) mnRDensePost ks2.data.regs) ∧
        st.leak = aluBlockLeak (off + 0x0c) mnRDensePost)
      ⟨{ data := ks2.data, pc := Int64.ofNat (off + 0x0c) }, []⟩ := by
    refine aluBlockPure_sound (block := mnRDensePost) hro3 hblkPost ?_
    rw [show blockBytes mnRDensePost = 10 by decide, show off + 0x0c + 10 = off + 0x16 by omega]
    exact .done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
  have hks3pc : Int64.ofBitVec ((BitVec.ofNat 32 (off + 0x0a + 2)).zeroExtend 64) =
      Int64.ofNat (off + 0x0c) := by
    rw [show off + 0x0a + 2 = off + 0x0c by omega]
    exact int64_ofBitVec_zeroExtend_ofNat (by omega)
  obtain ⟨core4, sh4, ks4, hExec4, hrel4, hloc4, hro4, hpc4, ⟨hdm4, hrf4⟩, hfif4, _, _⟩ :=
    phaseB_pure_lift (rel_pc_cast hks3pc hrel3) hloc2 hro3 hev4
  dsimp only at hdm4 hrf4
  have hExecAll := phaseB_seq (phaseB_seq (phaseB_seq hExec1 hExec2) hExec3) hExec4
  have hpcsEq : [BitVec.ofNat 32 off] ++ fetchPcsOfLeak (aluBlockLeak (off + 4) mnRDensePre) ++
      [BitVec.ofNat 32 (off + 0x0a)] ++ fetchPcsOfLeak (aluBlockLeak (off + 0x0c) mnRDensePost) =
      [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 4), BitVec.ofNat 32 (off + 8),
       BitVec.ofNat 32 (off + 0x0a), BitVec.ofNat 32 (off + 0x0c),
       BitVec.ofNat 32 (off + 0x10), BitVec.ofNat 32 (off + 0x14)] := by
    dsimp only [mnRDensePre, mnRDensePost, aluBlockLeak, fetchPcsOfLeak]
    simp only [List.cons_append, List.nil_append,
      show off + 4 + 4 = off + 8 by omega, show off + 0x0c + 4 = off + 0x10 by omega,
      show off + 0x0c + 4 + 4 = off + 0x14 by omega]
  rw [hpcsEq] at hExecAll
  have huEq : ks2.data.regs.get .x3 = m * n_i + t_i + c_in := by
    rw [hrf2]
    rf_norm [mnRDensePre, h15, h5]
  have hcEq : ks4.data.regs.get .x5 = rvMulhu m n_i +
      (if (m * n_i + t_i).ult (m * n_i) then 1#32 else 0#32) +
      (if (m * n_i + t_i + c_in).ult c_in then 1#32 else 0#32) := by
    rw [hrf4, hrf2]
    rf_norm [mnRDensePost, mnRDensePre, h9, h15, h5]
  refine ⟨core4, sh4, ks4, _, ks2.data.regs.get .x3, ks4.data.regs.get .x5,
    hExecAll, hrel4, hloc4, hro4, hpc4, hdm4.trans hdm2,
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre, h8],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre, h12],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    by
      rw [hrf4, hrf2]
      rf_norm [mnRDensePost, mnRDensePre],
    rfl, by
      rw [huEq, hcEq]
      exact mn_dense_step_exact m n_i t_i c_in,
    by rw [hfif4, hf0_3, hfif2, hf0_1],
    fun f hf => by rw [hfif4, hfo_3 f hf, hfif2, hfo_1 f hf]⟩

private theorem mn_red_load_mul {i : Nat} {m : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hi2 : 2 ≤ i) (hi3 : i ≤ 3)
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat (0x0b1c + 0x20 * (i - 2)))
    (h8 : ks.data.regs.get .x8 = m)
    (h12 : ks.data.regs.get .x12 = 0x0edc#32)
    (hfdL : phaseBFetchDecodeFast (0x0b1c + 0x20 * (i - 2)) =
      some (2, ⟨.LW .x13 ⟨.x12, .int64 (Int64.ofNat (4 * i))⟩⟩))
    (hpL : checkPureAndPrecondAtPc (BitVec.ofNat 32 (0x0b1c + 0x20 * (i - 2))) = true)
    (hblkC : checkPhaseBAluBlock (0x0b1c + 0x20 * (i - 2) + 2) mnR0C = true) :
    let off := 0x0b1c + 0x20 * (i - 2)
    let pcs : List (BitVec 32) :=
      [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 2), BitVec.ofNat 32 (off + 6)]
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks, clks.length = pcs.length → PhaseBExec core sh clks core' sh' [] pcs) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofNat (off + 10) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
      ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
      ks'.data.regs.get .x5 = ks.data.regs.get .x5 ∧
      ks'.data.regs.get .x6 = ks.data.regs.get .x6 ∧
      ks'.data.regs.get .x7 = ks.data.regs.get .x7 ∧
      ks'.data.regs.get .x8 = m ∧
      ks'.data.regs.get .x10 = ks.data.regs.get .x10 ∧
      ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
      ks'.data.regs.get .x12 = 0x0edc#32 ∧
      ks'.data.regs.get .x14 = ks.data.regs.get .x14 ∧
      ks'.data.regs.get .x26 = ks.data.regs.get .x26 ∧
      ks'.data.regs.get .x27 = ks.data.regs.get .x27 ∧
      ks'.data.regs.get .x15 = m * (phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega)) ∧
      ks'.data.regs.get .x9 = rvMulhu m (phaseBNWords[i]'(by
        simp [phaseBNWords]
        omega)) ∧
      sh'.fifos = sh.fifos := by
  let off := 0x0b1c + 0x20 * (i - 2)
  rcases hro with ⟨Rro, hsep⟩
  have hro' : RodataInv ks.data.dmem := ⟨Rro, hsep⟩
  have h4i : (Int64.ofNat (4 * i)).toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i) :=
    int64_ofNat_setWidth32 (by omega)
  have hnAl : isAligned .W32 (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) = true :=
    isAligned_w32_of_mod (by wnf_omega)
  let L := [.fetch (BitVec.ofNat 32 off) 2,
    .load (0x0ecc#32 + BitVec.ofNat 32 (4 * (4 + i))) .W32] ++ aluBlockLeak (off + 2) mnR0C
  have hev : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat (off + 10) ∧
        (st.ms.data.dmem = ks.data.dmem ∧
         st.ms.data.regs = evalAluBlock (off + 2) mnR0C
           (ks.data.regs.set .x13 (phaseBRodataWords[4 + i]'(by
             simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
             omega)))) ∧
        st.leak = L)
      ⟨{ data := ks.data, pc := Int64.ofNat off }, []⟩ := by
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x12) (imm := Int64.ofNat (4 * i))
      (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := Rro) (i := 4 + i)
      (by omega) hro' hfdL hpL (by
        rw [h12, h4i]
        exact rodata_n_addr' i)
      (by
        simp [phaseBRodataWords, phaseBKnWords, phaseBNWords]
        omega) (by decide) hnAl hsep ?_
    refine aluBlockPure_sound (block := mnR0C) hro' hblkC ?_
    rw [show blockBytes mnR0C = 8 by decide, show off + 2 + 8 = off + 10 by omega]
    exact .done _ ⟨rfl, ⟨rfl, rfl⟩, by simp [L]⟩
  rw [ms_eta hpc] at hev
  obtain ⟨core', sh', ks', hExec, hrel', hloc', hro1, hpc', ⟨hdm', hrf'⟩, hfif', _, _⟩ :=
    phaseB_pure_lift hrel hloc hro' hev
  dsimp only at hdm' hrf'
  have hpcsEq : fetchPcsOfLeak L =
      [BitVec.ofNat 32 off, BitVec.ofNat 32 (off + 2), BitVec.ofNat 32 (off + 6)] := by
    simp only [L, mnR0C, aluBlockLeak, List.cons_append, List.nil_append,
      fetchPcsOfLeak, show off + 2 + 4 = off + 6 by omega]
  rw [hpcsEq] at hExec
  have hnEq := phaseBRodata_n_idx i (by omega)
  refine ⟨core', sh', ks', hExec, hrel', hloc', hro1, hpc', hdm',
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C, h8],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C, h12],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C],
    by
      rw [hrf']
      rf_norm [mnR0C, h8]
      exact congrArg (m * ·) hnEq,
    by
      rw [hrf']
      rf_norm [mnR0C, h8]
      exact congrArg (rvMulhu m) hnEq,
    hfif'⟩

private theorem mn_red_1step_dense {core : BioCoreState} {sh : BioSharedState}
    {ks : MachineState 32} {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 retPc : BitVec 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat 0x0ae0)
    (hf0 : (sh.fifos.get 0).entries = [t0, t1, t2, t3, t4, t5, t6, t7])
    (h7 : ks.data.regs.get .x7 = retPc)
    (h14 : ks.data.regs.get .x14 = 0xee00bc4f#32)
    (h27 : ks.data.regs.get .x27 = t8)
    (h10 : ks.data.regs.get .x10 = t9) :
    let m := t0 * 0xee00bc4f#32
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp) (u0 u1 u2 c3 : BitVec 32),
      (∀ clks, clks.length = mnRedDensePcs.length →
        PhaseBExec core sh clks core' sh' ops mnRedDensePcs) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofNat 0x0b5c ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
      ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
      ks'.data.regs.get .x7 = retPc ∧
      ks'.data.regs.get .x8 = m ∧
      ks'.data.regs.get .x10 = t9 ∧
      ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
      ks'.data.regs.get .x14 = 0xee00bc4f#32 ∧
      ks'.data.regs.get .x26 = ks.data.regs.get .x26 ∧
      ks'.data.regs.get .x27 = t8 ∧
      ks'.data.regs.get .x5 = c3 ∧
      ((2 ^ 32 : Int) * ((u0.toNat : Int) + (2 ^ 32 : Int) * (u1.toNat : Int) +
          (2 ^ 64 : Int) * (u2.toNat : Int) + (2 ^ 96 : Int) * (c3.toNat : Int)) =
        (t0.toNat : Int) + (2 ^ 32 : Int) * (t1.toNat : Int) +
        (2 ^ 64 : Int) * (t2.toNat : Int) + (2 ^ 96 : Int) * (t3.toNat : Int) +
        (m.toNat : Int) * (((phaseBNWords[0]'(by decide)).toNat : Int) +
          (2 ^ 32 : Int) * ((phaseBNWords[1]'(by decide)).toNat : Int) +
          (2 ^ 64 : Int) * ((phaseBNWords[2]'(by decide)).toNat : Int) +
          (2 ^ 96 : Int) * ((phaseBNWords[3]'(by decide)).toNat : Int))) ∧
      (sh'.fifos.get 0).entries = [t4, t5, t6, t7, u0, u1, u2] ∧
      (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  have hcpc0 := corePc_of_rel_ofNat (by decide) hrel hpc
  have hpop0 := fun clk => phaseB_step_add_fifoPop (off := 0x0ae0) (sz := 2)
    (rd := .x13) (rs1 := .x0) (fid := 0) (v := t0) (rest := [t1, t2, t3, t4, t5, t6, t7])
    clk hrel hro hcpc0 (by decide) (by decide) (by decide) (by decide) hf0
  obtain ⟨_, hrel0, hro0, hf0_0, hfo_0⟩ := hpop0 0#30
  have hExec0 := phaseB_single_any (fun clk => (hpop0 clk).1)
  rcases hro0 with ⟨Rro, hsep⟩
  have hro0' : RodataInv ks.data.dmem := ⟨Rro, hsep⟩
  let m := t0 * 0xee00bc4f#32
  let c0 := rvMulhu m (phaseBNWords[0]'(by decide)) +
    (if (0#32 : BitVec 32).ult t0 then 1#32 else 0#32)
  let L0 := aluBlockLeak 0x0ae2 mnR0A ++ [.fetch 0x0aee#32 4, .load (0x0ecc#32 + 16#32) .W32] ++
    aluBlockLeak 0x0af2 mnR0B ++ [.fetch 0x0afc#32 2, .load (0x0ecc#32 + 20#32) .W32] ++
    aluBlockLeak 0x0afe mnR0C
  have hev0 : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0b06 ∧
        (st.ms.data.dmem = ks.data.dmem ∧
         st.ms.data.regs.get .x1 = ks.data.regs.get .x1 ∧
         st.ms.data.regs.get .x2 = ks.data.regs.get .x2 ∧
         st.ms.data.regs.get .x6 = ks.data.regs.get .x6 ∧
         st.ms.data.regs.get .x7 = retPc ∧
         st.ms.data.regs.get .x8 = m ∧
         st.ms.data.regs.get .x10 = t9 ∧
         st.ms.data.regs.get .x11 = ks.data.regs.get .x11 ∧
         st.ms.data.regs.get .x12 = 0x0edc#32 ∧
         st.ms.data.regs.get .x14 = 0xee00bc4f#32 ∧
         st.ms.data.regs.get .x26 = ks.data.regs.get .x26 ∧
         st.ms.data.regs.get .x27 = t8 ∧
         st.ms.data.regs.get .x5 = c0 ∧
         st.ms.data.regs.get .x15 = m * (phaseBNWords[1]'(by decide)) ∧
         st.ms.data.regs.get .x9 = rvMulhu m (phaseBNWords[1]'(by decide))) ∧
        st.leak = L0)
      ⟨{ data := { ks.data with regs := ks.data.regs.set .x13 (ks.data.regs.get .x0 + t0) },
         pc := Int64.ofNat 0x0ae2 }, []⟩ := by
    refine aluBlockPure_bindM (block := mnR0A) hro0' (by decide)
      (P := fun rf => rf.get .x1 = ks.data.regs.get .x1 ∧ rf.get .x2 = ks.data.regs.get .x2 ∧
        rf.get .x6 = ks.data.regs.get .x6 ∧ rf.get .x7 = retPc ∧ rf.get .x8 = m ∧
        rf.get .x10 = t9 ∧ rf.get .x11 = ks.data.regs.get .x11 ∧ rf.get .x12 = 0x0edc#32 ∧
        rf.get .x13 = t0 ∧ rf.get .x14 = 0xee00bc4f#32 ∧ rf.get .x26 = ks.data.regs.get .x26 ∧
        rf.get .x27 = t8)
      ⟨by rf_norm [mnR0A], by rf_norm [mnR0A],
       by rf_norm [mnR0A], by rf_norm [mnR0A, h7],
       by rf_norm [mnR0A, m, BitVec.zero_add, h14],
       by rf_norm [mnR0A, h10], by rf_norm [mnR0A],
       by
         rf_norm [mnR0A]
         decide,
       by rf_norm [mnR0A, BitVec.zero_add],
       by rf_norm [mnR0A, h14], by rf_norm [mnR0A],
       by rf_norm [mnR0A, h27]⟩
      fun rfA ⟨hA1, hA2, hA6, hA7, hA8, hA10, hA11, hA12, hA13, hA14, hA26, hA27⟩ => ?_
    rw [show blockBytes mnR0A = 12 by decide]
    refine pure_step_lw (sz := 4) (rd := .x15) (rs1 := .x12) (imm := 0)
      (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := Rro) (i := 4)
      (by decide) hro0' (by decide) (by decide)
      (by
        rw [hA12]
        decide) (by decide) (by decide) (by decide) hsep ?_
    refine aluBlockPure_bindM (block := mnR0B) hro0' (by decide)
      (P := fun rf => rf.get .x1 = ks.data.regs.get .x1 ∧ rf.get .x2 = ks.data.regs.get .x2 ∧
        rf.get .x6 = ks.data.regs.get .x6 ∧ rf.get .x7 = retPc ∧ rf.get .x8 = m ∧
        rf.get .x10 = t9 ∧ rf.get .x11 = ks.data.regs.get .x11 ∧ rf.get .x12 = 0x0edc#32 ∧
        rf.get .x14 = 0xee00bc4f#32 ∧ rf.get .x26 = ks.data.regs.get .x26 ∧
        rf.get .x27 = t8 ∧ rf.get .x5 = c0)
      ⟨by rf_norm [mnR0B, hA1], by rf_norm [mnR0B, hA2],
       by rf_norm [mnR0B, hA6], by rf_norm [mnR0B, hA7],
       by rf_norm [mnR0B, hA8], by rf_norm [mnR0B, hA10],
       by rf_norm [mnR0B, hA11], by rf_norm [mnR0B, hA12],
       by rf_norm [mnR0B, hA14], by rf_norm [mnR0B, hA26],
       by rf_norm [mnR0B, hA27],
       by
         rf_norm [mnR0B, c0, hA8, hA13]
         rfl⟩
      fun rfB ⟨hB1, hB2, hB6, hB7, hB8, hB10, hB11, hB12, hB14, hB26, hB27, hB5⟩ => ?_
    rw [show blockBytes mnR0B = 10 by decide]
    refine pure_step_lw (sz := 2) (rd := .x13) (rs1 := .x12) (imm := 4)
      (base := 0x0ecc#32) (ws := phaseBRodataWords) (R := Rro) (i := 5)
      (by decide) hro0' (by decide) (by decide)
      (by
        rw [hB12]
        decide) (by decide) (by decide) (by decide) hsep ?_
    refine aluBlockPure_sound (block := mnR0C) hro0' (by decide) ?_
    rw [show blockBytes mnR0C = 8 by decide]
    refine .done _ ⟨rfl, ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rf_norm [mnR0C, hB1]
    · rf_norm [mnR0C, hB2]
    · rf_norm [mnR0C, hB6]
    · rf_norm [mnR0C, hB7]
    · rf_norm [mnR0C, hB8]
    · rf_norm [mnR0C, hB10]
    · rf_norm [mnR0C, hB11]
    · rf_norm [mnR0C, hB12]
    · rf_norm [mnR0C, hB14]
    · rf_norm [mnR0C, hB26]
    · rf_norm [mnR0C, hB27]
    · rf_norm [mnR0C, hB5]
    · rf_norm [mnR0C, hB8]
      rfl
    · rf_norm [mnR0C, hB8]
      rfl
    · dsimp only [L0]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hks0pc : Int64.ofBitVec ((BitVec.ofNat 32 (0x0ae0 + 2)).zeroExtend 64) =
      Int64.ofNat 0x0ae2 := by decide
  obtain ⟨core0', sh0', ks0', hExec0', hrel0', hloc0', hro0'', hpc0',
    ⟨hdm0', hr0_1, hr0_2, hr0_6, hr0_7, hr0_8, hr0_10, hr0_11, hr0_12, hr0_14, hr0_26, hr0_27,
     hr0_5, hr0_15, hr0_9⟩, hfif0', _, _⟩ :=
    phaseB_pure_lift (rel_pc_cast hks0pc hrel0) hloc hro0' hev0
  dsimp only at hdm0' hr0_1 hr0_2 hr0_6 hr0_7 hr0_8 hr0_10 hr0_11 hr0_12 hr0_14 hr0_26 hr0_27
  dsimp only at hr0_5 hr0_15 hr0_9
  obtain ⟨core1a, sh1a, ks1a, ops1a, u0, c1, hEx1a, hrel1a, hloc1a, hro1a, hpc1a, hdm1a,
    h1a_1, h1a_2, _, h1a_7, h1a_8, h1a_10, h1a_11, h1a_12, h1a_14, h1a_26, h1a_27, h1a_5,
    hEq1, hf0_1a, hfo_1a⟩ :=
    mn_red_dense_step (i := 1) (n_i := phaseBNWords[1]'(by decide)) (t_i := t1) (c_in := c0)
      (by decide) (by decide) rfl hrel0' hloc0' hro0'' hpc0' (by rw [hfif0', hf0_0])
      hr0_8 hr0_12 hr0_15 hr0_9 hr0_5 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨core1b, sh1b, ks1b, hEx1b, hrel1b, hloc1b, hro1b, hpc1b, hdm1b,
    h1b_1, h1b_2, h1b_5, _, h1b_7, h1b_8, h1b_10, h1b_11, h1b_12, h1b_14, h1b_26, h1b_27,
    h1b_15, h1b_9, hfif1b⟩ :=
    mn_red_load_mul (i := 2) (by decide) (by decide) hrel1a hloc1a hro1a hpc1a h1a_8 h1a_12
      (by decide) (by decide) (by decide)
  obtain ⟨core2a, sh2a, ks2a, ops2a, u1, c2, hEx2a, hrel2a, hloc2a, hro2a, hpc2a, hdm2a,
    h2a_1, h2a_2, _, h2a_7, h2a_8, h2a_10, h2a_11, h2a_12, h2a_14, h2a_26, h2a_27, h2a_5,
    hEq2, hf0_2a, hfo_2a⟩ :=
    mn_red_dense_step (i := 2) (n_i := phaseBNWords[2]'(by decide)) (t_i := t2) (c_in := c1)
      (by decide) (by decide) rfl hrel1b hloc1b hro1b hpc1b (by
        rw [hfif1b, hf0_1a]
        rfl)
      h1b_8 h1b_12 h1b_15 h1b_9 (h1b_5.trans h1a_5) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨core2b, sh2b, ks2b, hEx2b, hrel2b, hloc2b, hro2b, hpc2b, hdm2b,
    h2b_1, h2b_2, h2b_5, _, h2b_7, h2b_8, h2b_10, h2b_11, h2b_12, h2b_14, h2b_26, h2b_27,
    h2b_15, h2b_9, hfif2b⟩ :=
    mn_red_load_mul (i := 3) (by decide) (by decide) hrel2a hloc2a hro2a hpc2a h2a_8 h2a_12
      (by decide) (by decide) (by decide)
  obtain ⟨core3, sh3, ks3, ops3, u2, c3, hEx3, hrel3, hloc3, hro3, hpc3, hdm3,
    h3_1, h3_2, _, h3_7, h3_8, h3_10, h3_11, _, h3_14, h3_26, h3_27, h3_5,
    hEq3, hf0_3, hfo_3⟩ :=
    mn_red_dense_step (i := 3) (n_i := phaseBNWords[3]'(by decide)) (t_i := t3) (c_in := c2)
      (by decide) (by decide) rfl hrel2b hloc2b hro2b hpc2b (by
        rw [hfif2b, hf0_2a]
        rfl)
      h2b_8 h2b_12 h2b_15 h2b_9 (h2b_5.trans h2a_5) (by decide) (by decide) (by decide) (by decide)
  have hExecD := phaseB_seq (phaseB_seq (phaseB_seq hExec0 hExec0')
    (phaseB_seq (phaseB_seq hEx1a hEx1b) hEx2a)) (phaseB_seq hEx2b hEx3)
  rw [show fetchPcsOfLeak L0 = [0x0ae2#32, 0x0ae6#32, 0x0aea#32, 0x0aee#32, 0x0af2#32,
      0x0af6#32, 0x0afa#32, 0x0afc#32, 0x0afe#32, 0x0b02#32] from rfl] at hExecD
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hExecD
  change ∀ clks, clks.length = mnRedDensePcs.length →
    PhaseBExec core sh clks core3 sh3 _ mnRedDensePcs at hExecD
  have hDenseEq : (2 ^ 32 : Int) * ((u0.toNat : Int) + (2 ^ 32 : Int) * (u1.toNat : Int) +
        (2 ^ 64 : Int) * (u2.toNat : Int) + (2 ^ 96 : Int) * (c3.toNat : Int)) =
      (t0.toNat : Int) + (2 ^ 32 : Int) * (t1.toNat : Int) +
      (2 ^ 64 : Int) * (t2.toNat : Int) + (2 ^ 96 : Int) * (t3.toNat : Int) +
      (m.toNat : Int) * (((phaseBNWords[0]'(by decide)).toNat : Int) +
        (2 ^ 32 : Int) * ((phaseBNWords[1]'(by decide)).toNat : Int) +
        (2 ^ 64 : Int) * ((phaseBNWords[2]'(by decide)).toNat : Int) +
        (2 ^ 96 : Int) * ((phaseBNWords[3]'(by decide)).toNat : Int)) := by
    have hsnez := mont_n_snez_carry t0
    dsimp only at hsnez
    have hc0Eq : c0.toNat =
        (t0.toNat + m.toNat * (phaseBNWords[0]'(by decide)).toNat) / 2 ^ 32 := by
      dsimp only [c0, m]
      rw [rvMulhu_eq_extract]
      exact hsnez.2.1
    have ht0div : 2 ^ 32 * c0.toNat =
        t0.toNat + m.toNat * (phaseBNWords[0]'(by decide)).toNat := by
      rw [hc0Eq]
      have hdm := Nat.div_add_mod
        (t0.toNat + m.toNat * (phaseBNWords[0]'(by decide)).toNat) (2 ^ 32)
      have h0 := hsnez.1
      change (t0.toNat + m.toNat * (phaseBNWords[0]'(by decide)).toNat) % 2 ^ 32 = 0 at h0
      omega
    have h0I : (2 ^ 32 : Int) * (c0.toNat : Int) =
        (t0.toNat : Int) + (m.toNat : Int) * ((phaseBNWords[0]'(by decide)).toNat : Int) := by
      exact_mod_cast ht0div
    have h1I : (u0.toNat : Int) + (2 ^ 32 : Int) * (c1.toNat : Int) =
        (t1.toNat : Int) + (m.toNat : Int) * ((phaseBNWords[1]'(by decide)).toNat : Int) +
        (c0.toNat : Int) := by exact_mod_cast hEq1
    have h2I : (u1.toNat : Int) + (2 ^ 32 : Int) * (c2.toNat : Int) =
        (t2.toNat : Int) + (m.toNat : Int) * ((phaseBNWords[2]'(by decide)).toNat : Int) +
        (c1.toNat : Int) := by exact_mod_cast hEq2
    have h3I : (u2.toNat : Int) + (2 ^ 32 : Int) * (c3.toNat : Int) =
        (t3.toNat : Int) + (m.toNat : Int) * ((phaseBNWords[3]'(by decide)).toNat : Int) +
        (c2.toNat : Int) := by exact_mod_cast hEq3
    have p32 : (2 : Int) ^ 64 = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
    have p64 : (2 : Int) ^ 96 = (2 ^ 64 : Int) * (2 ^ 32 : Int) := by decide
    have p96 : (2 : Int) ^ 128 = (2 ^ 96 : Int) * (2 ^ 32 : Int) := by decide
    have m1 := congrArg ((2 ^ 32 : Int) * ·) h1I
    have m2 := congrArg ((2 ^ 64 : Int) * ·) h2I
    have m3 := congrArg ((2 ^ 96 : Int) * ·) h3I
    simp only [Int.mul_add, ← Int.mul_assoc, ← p32, ← p64, ← p96] at m1 m2 m3 ⊢
    have s1 : (2 ^ 32 : Int) * (m.toNat : Int) * ((phaseBNWords[1]'(by decide)).toNat : Int) =
        (m.toNat : Int) * (2 ^ 32 : Int) * ((phaseBNWords[1]'(by decide)).toNat : Int) := by ac_rfl
    have s2 : (2 ^ 64 : Int) * (m.toNat : Int) * ((phaseBNWords[2]'(by decide)).toNat : Int) =
        (m.toNat : Int) * (2 ^ 64 : Int) * ((phaseBNWords[2]'(by decide)).toNat : Int) := by ac_rfl
    have s3 : (2 ^ 96 : Int) * (m.toNat : Int) * ((phaseBNWords[3]'(by decide)).toNat : Int) =
        (m.toNat : Int) * (2 ^ 96 : Int) * ((phaseBNWords[3]'(by decide)).toNat : Int) := by ac_rfl
    rw [s1] at m1
    rw [s2] at m2
    rw [s3] at m3
    omega
  exact ⟨core3, sh3, ks3, _, u0, u1, u2, c3, hExecD, hrel3, hloc3, hro3, hpc3,
    hdm3.trans (hdm2b.trans (hdm2a.trans (hdm1b.trans (hdm1a.trans hdm0')))),
    h3_1.trans (h2b_1.trans (h2a_1.trans (h1b_1.trans (h1a_1.trans hr0_1)))),
    h3_2.trans (h2b_2.trans (h2a_2.trans (h1b_2.trans (h1a_2.trans hr0_2)))),
    h3_7.trans (h2b_7.trans (h2a_7.trans (h1b_7.trans (h1a_7.trans hr0_7)))),
    h3_8,
    h3_10.trans (h2b_10.trans (h2a_10.trans (h1b_10.trans (h1a_10.trans hr0_10)))),
    h3_11.trans (h2b_11.trans (h2a_11.trans (h1b_11.trans (h1a_11.trans hr0_11)))),
    h3_14.trans (h2b_14.trans (h2a_14.trans (h1b_14.trans (h1a_14.trans hr0_14)))),
    h3_26.trans (h2b_26.trans (h2a_26.trans (h1b_26.trans (h1a_26.trans hr0_26)))),
    h3_27.trans (h2b_27.trans (h2a_27.trans (h1b_27.trans (h1a_27.trans hr0_27)))),
    h3_5, hDenseEq, by
      rw [hf0_3]
      rfl,
    fun f hf => by
      rw [hfo_3 f hf, hfif2b, hfo_2a f hf, hfif1b, hfo_1a f hf, hfif0', hfo_0 f hf]⟩

private theorem mn_red_1step_sparse {core3 : BioCoreState} {sh3 : BioSharedState}
    {ks3 : MachineState 32} {m c3 u0 u1 u2 t4 t5 t6 t7 t8 t9 retPc : BitVec 32}
    (hrel3 : BioKrakenRelScratch 0 phaseBTextImg 0#32 core3 sh3 ks3)
    (hloc3 : BioLocalSramDom ks3.data.dmem) (hro3 : RodataInv ks3.data.dmem)
    (hpc3 : ks3.pc = Int64.ofNat 0x0b5c) (hev : retPc.toNat % 2 = 0)
    (hf0_3 : (sh3.fifos.get 0).entries = [t4, t5, t6, t7, u0, u1, u2])
    (h3_7 : ks3.data.regs.get .x7 = retPc)
    (h3_8 : ks3.data.regs.get .x8 = m)
    (h3_10 : ks3.data.regs.get .x10 = t9)
    (h3_27 : ks3.data.regs.get .x27 = t8)
    (h3_5 : ks3.data.regs.get .x5 = c3) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp) (u3 u4 u5 u6 u7 u8 c8 : BitVec 32),
      (∀ clks, clks.length = mnRedSparsePcs.length →
        PhaseBExec core3 sh3 clks core' sh' ops mnRedSparsePcs) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
      ks'.data.dmem = ks3.data.dmem ∧
      ks'.data.regs.get .x1 = ks3.data.regs.get .x1 ∧
      ks'.data.regs.get .x2 = ks3.data.regs.get .x2 ∧
      ks'.data.regs.get .x11 = ks3.data.regs.get .x11 ∧
      ks'.data.regs.get .x14 = ks3.data.regs.get .x14 ∧
      ks'.data.regs.get .x26 = ks3.data.regs.get .x26 ∧
      ks'.data.regs.get .x27 = u8 ∧
      u8 = t9 + c8 ∧ c8.toInt.natAbs ≤ 2 ∧
      ((2 ^ 32 : Int) * ((u3.toNat : Int) + (2 ^ 32 : Int) * (u4.toNat : Int) +
          (2 ^ 64 : Int) * (u5.toNat : Int) + (2 ^ 96 : Int) * (u6.toNat : Int) +
          (2 ^ 128 : Int) * (u7.toNat : Int) + (2 ^ 160 : Int) * ((t9.toNat : Int) + c8.toInt)) =
        (2 ^ 32 : Int) * ((t4.toNat : Int) + (2 ^ 32 : Int) * (t5.toNat : Int) +
          (2 ^ 64 : Int) * (t6.toNat : Int) + (2 ^ 96 : Int) * (t7.toNat : Int) +
          (2 ^ 128 : Int) * (t8.toNat : Int) + (2 ^ 160 : Int) * (t9.toNat : Int) +
          (c3.toNat : Int) +
          (m.toNat : Int) * (-1 + (2 ^ 64 : Int) - (2 ^ 96 : Int) + (2 ^ 128 : Int)))) ∧
      (sh'.fifos.get 0).entries = [u0, u1, u2, u3, u4, u5, u6, u7] ∧
      (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh3.fifos.get f) := by
  obtain ⟨core4a, sh4a, ks4a, hEx4a, hrel4a, hloc4a, hro4a, hpc4a, hdm4a, hrf4a, hf0_4a, hfo_4a⟩ :=
    phaseB_pop_ex (off := 0x0b5c) (sz := 4) (rd := .x3) (rs1 := .x5) (fid := 0)
      (v := t4) (rest := [t5, t6, t7, u0, u1, u2]) hrel3 hloc3 hro3 hpc3 (by decide)
      (by decide) (by decide) (by decide) (by decide) hf0_3
  obtain ⟨core4b, sh4b, ks4b, hEx4b, hrel4b, hloc4b, hro4b, hpc4b, hdm4b, hrf4b, hfif4b⟩ :=
    phaseB_alu_ex (block := mnRL4Pre) hrel4a hloc4a hro4a hpc4a (by decide)
  obtain ⟨core4c, sh4c, ks4c, hEx4c, hrel4c, hloc4c, hro4c, hpc4c, hdm4c, hrf4c, hf0_4c, hfo_4c⟩ :=
    phaseB_push_ex (off := 0x0b6c) (sz := 2) (fid := 0) (rs := .x3) hrel4b hloc4b hro4b hpc4b
      (by decide) (by decide) (by decide) (fifo_writable_of_lt (by
        rw [hfif4b, hf0_4a]
        simp))
  obtain ⟨core4d, sh4d, ks4d, hEx4d, hrel4d, hloc4d, hro4d, hpc4d, hdm4d, hrf4d, hfif4d⟩ :=
    phaseB_alu_ex (block := [(4, ⟨.SUB .x5 .x13 .x15⟩)]) hrel4c hloc4c hro4c hpc4c (by decide)
  let u3 := ks4b.data.regs.get .x3
  let c4 := ks4d.data.regs.get .x5
  have hEq4 := mn_l4_exact c3 t4 m
  dsimp only at hEq4
  have hu3Eq : u3 = c3 + t4 - m := by
    dsimp only [u3]
    rw [hrf4b, hrf4a]
    rf_norm [mnRL4Pre, h3_5, h3_8]
  have hc4Eq : c4 = (if (c3 + t4).ult c3 then 1#32 else 0#32) -
      (if (c3 + t4).ult m then 1#32 else 0#32) := by
    dsimp only [c4]
    rw [hrf4d, hrf4c, hrf4b, hrf4a]
    rf_norm [mnRL4Pre, h3_5, h3_8]
  have h4d_8 : ks4d.data.regs.get .x8 = m := by
    rw [hrf4d, hrf4c, hrf4b, hrf4a]
    rf_norm [mnRL4Pre, h3_8]
  obtain ⟨core5a, sh5a, ks5a, hEx5a, hrel5a, hloc5a, hro5a, hpc5a, hdm5a, hrf5a, hf0_5a, hfo_5a⟩ :=
    phaseB_pop_ex (off := 0x0b72) (sz := 4) (rd := .x3) (rs1 := .x5) (fid := 0)
      (v := t5) (rest := [t6, t7, u0, u1, u2, u3]) hrel4d hloc4d hro4d hpc4d (by decide)
      (by decide) (by decide) (by decide) (by decide) (by
        rw [hfif4d, hf0_4c, hfif4b, hf0_4a]
        rfl)
  obtain ⟨core5b, sh5b, ks5b, hEx5b, hrel5b, hloc5b, hro5b, hpc5b, hdm5b, hrf5b, hfif5b⟩ :=
    phaseB_alu_ex (block := mnRL5Pre) hrel5a hloc5a hro5a hpc5a (by decide)
  obtain ⟨core5c, sh5c, ks5c, hEx5c, hrel5c, hloc5c, hro5c, hpc5c, hdm5c, hrf5c, hf0_5c, hfo_5c⟩ :=
    phaseB_push_ex (off := 0x0b7e) (sz := 2) (fid := 0) (rs := .x3) hrel5b hloc5b hro5b hpc5b
      (by decide) (by decide) (by decide) (fifo_writable_of_lt (by
        rw [hfif5b, hf0_5a]
        simp))
  obtain ⟨core5d, sh5d, ks5d, hEx5d, hrel5d, hloc5d, hro5d, hpc5d, hdm5d, hrf5d, hfif5d⟩ :=
    phaseB_alu_ex (block := [(4, ⟨.ADD .x5 .x13 .x15⟩)]) hrel5c hloc5c hro5c hpc5c (by decide)
  let u4 := ks5b.data.regs.get .x3
  let c5 := ks5d.data.regs.get .x5
  have hEq5 := mn_signed_add_exact c4 t5 (by
    rw [hc4Eq]
    exact Nat.le_succ_of_le hEq4.2)
  dsimp only at hEq5
  have hu4Eq : u4 = c4 + t5 := by
    dsimp only [u4, c4]
    rw [hrf5b, hrf5a]
    rf_norm [mnRL5Pre]
  have hc5Eq : c5 = c4.sshiftRight 31 + (if (c4 + t5).ult c4 then 1#32 else 0#32) := by
    dsimp only [c5, c4]
    rw [hrf5d, hrf5c, hrf5b, hrf5a]
    rf_norm [mnRL5Pre]
  have h5d_8 : ks5d.data.regs.get .x8 = m := by
    rw [hrf5d, hrf5c, hrf5b, hrf5a]
    rf_norm [mnRL5Pre, h4d_8]
  obtain ⟨core6a, sh6a, ks6a, hEx6a, hrel6a, hloc6a, hro6a, hpc6a, hdm6a, hrf6a, hf0_6a, hfo_6a⟩ :=
    phaseB_pop_ex (off := 0x0b84) (sz := 4) (rd := .x3) (rs1 := .x5) (fid := 0)
      (v := t6) (rest := [t7, u0, u1, u2, u3, u4]) hrel5d hloc5d hro5d hpc5d (by decide)
      (by decide) (by decide) (by decide) (by decide) (by
        rw [hfif5d, hf0_5c, hfif5b, hf0_5a]
        rfl)
  obtain ⟨core6b, sh6b, ks6b, hEx6b, hrel6b, hloc6b, hro6b, hpc6b, hdm6b, hrf6b, hfif6b⟩ :=
    phaseB_alu_ex (block := mnRL6Pre) hrel6a hloc6a hro6a hpc6a (by decide)
  obtain ⟨core6c, sh6c, ks6c, hEx6c, hrel6c, hloc6c, hro6c, hpc6c, hdm6c, hrf6c, hf0_6c, hfo_6c⟩ :=
    phaseB_push_ex (off := 0x0b9a) (sz := 2) (fid := 0) (rs := .x3) hrel6b hloc6b hro6b hpc6b
      (by decide) (by decide) (by decide) (fifo_writable_of_lt (by
        rw [hfif6b, hf0_6a]
        simp))
  obtain ⟨core6d, sh6d, ks6d, hEx6d, hrel6d, hloc6d, hro6d, hpc6d, hdm6d, hrf6d, hfif6d⟩ :=
    phaseB_alu_ex (block := [(2, ⟨.ADD .x5 .x5 .x15⟩)]) hrel6c hloc6c hro6c hpc6c (by decide)
  let u5 := ks6b.data.regs.get .x3
  let c6 := ks6d.data.regs.get .x5
  have hEq6 := mn_signed_add_plus_m c5 t6 m (by
    rw [hc5Eq]
    exact Nat.le_succ_of_le hEq5.2)
  dsimp only at hEq6
  have hu5Eq : u5 = c5 + t6 + m := by
    dsimp only [u5, c5]
    rw [hrf6b, hrf6a]
    rf_norm [mnRL6Pre, h5d_8]
  have hc6Eq : c6 = c5.sshiftRight 31 + (if (c5 + t6).ult c5 then 1#32 else 0#32) +
      (if (c5 + t6 + m).ult m then 1#32 else 0#32) := by
    dsimp only [c6, c5]
    rw [hrf6d, hrf6c, hrf6b, hrf6a]
    rf_norm [mnRL6Pre, h5d_8]
  have h6d_8 : ks6d.data.regs.get .x8 = m := by
    rw [hrf6d, hrf6c, hrf6b, hrf6a]
    rf_norm [mnRL6Pre, h5d_8]
  obtain ⟨core7a, sh7a, ks7a, hEx7a, hrel7a, hloc7a, hro7a, hpc7a, hdm7a, hrf7a, hf0_7a, hfo_7a⟩ :=
    phaseB_pop_ex (off := 0x0b9e) (sz := 4) (rd := .x3) (rs1 := .x5) (fid := 0)
      (v := t7) (rest := [u0, u1, u2, u3, u4, u5]) hrel6d hloc6d hro6d hpc6d (by decide)
      (by decide) (by decide) (by decide) (by decide) (by
        rw [hfif6d, hf0_6c, hfif6b, hf0_6a]
        rfl)
  obtain ⟨core7b, sh7b, ks7b, hEx7b, hrel7b, hloc7b, hro7b, hpc7b, hdm7b, hrf7b, hfif7b⟩ :=
    phaseB_alu_ex (block := mnRL7Pre) hrel7a hloc7a hro7a hpc7a (by decide)
  obtain ⟨core7c, sh7c, ks7c, hEx7c, hrel7c, hloc7c, hro7c, hpc7c, hdm7c, hrf7c, hf0_7c, hfo_7c⟩ :=
    phaseB_push_ex (off := 0x0bb6) (sz := 2) (fid := 0) (rs := .x3) hrel7b hloc7b hro7b hpc7b
      (by decide) (by decide) (by decide) (fifo_writable_of_lt (by
        rw [hfif7b, hf0_7a]
        simp))
  have hev7d : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofNat 0x0bd0 ∧
        (st.ms.data.dmem = ks7c.data.dmem ∧
         st.ms.data.regs = evalAluBlock 0x0bbc mnRL8Pre
           (evalAluBlock 0x0bb8 [(4, ⟨.SUB .x5 .x5 .x15⟩)] ks7c.data.regs)) ∧
        st.leak = [.fetch 0x0bb8#32 4] ++ aluBlockLeak 0x0bbc mnRL8Pre)
      ⟨{ data := ks7c.data, pc := Int64.ofNat 0x0bb8 }, []⟩ := by
    refine aluBlockPure_sound (block := [(4, ⟨.SUB .x5 .x5 .x15⟩)]) hro7c (by decide) ?_
    rw [show blockBytes [(4, ⟨.SUB .x5 .x5 .x15⟩)] = 4 by decide]
    refine aluBlockPure_sound (block := mnRL8Pre) hro7c (by decide) ?_
    rw [show blockBytes mnRL8Pre = 20 by decide]
    exact .done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
  rw [ms_eta hpc7c] at hev7d
  obtain ⟨core7d, sh7d, ks7d, hEx7d, hrel7d, hloc7d, hro7d, hpc7d, ⟨hdm7d, hrf7d⟩, hfif7d, _, _⟩ :=
    phaseB_pure_lift hrel7c hloc7c hro7c hev7d
  dsimp only at hdm7d hrf7d
  obtain ⟨core8a, sh8a, ks8a, hEx8a, hrel8a, hloc8a, hro8a, hpc8a, hdm8a, hrf8a, hf0_8a, hfo_8a⟩ :=
    phaseB_push_ex (off := 0x0bd0) (sz := 2) (fid := 0) (rs := .x27) hrel7d hloc7d hro7d hpc7d
      (by decide) (by decide) (by decide)
      (fifo_writable_of_lt (by
        rw [hfif7d, hf0_7c, hfif7b, hf0_7a]
        simp))
  have hPres : ∀ r : Reg, r = .x1 ∨ r = .x2 ∨ r = .x7 ∨ r = .x10 ∨ r = .x11 ∨ r = .x14 ∨
      r = .x26 → ks7d.data.regs.get r = ks3.data.regs.get r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      rw [hrf7d, hrf7c, hrf7b, hrf7a]
      rf_norm [mnRL8Pre, mnRL7Pre]
      rw [hrf6d, hrf6c, hrf6b, hrf6a]
      rf_norm [mnRL6Pre]
      rw [hrf5d, hrf5c, hrf5b, hrf5a]
      rf_norm [mnRL5Pre]
      rw [hrf4d, hrf4c, hrf4b, hrf4a]
      rf_norm [mnRL4Pre])
  have h7d_7 : ks7d.data.regs.get .x7 = retPc := (hPres .x7 (by simp)).trans h3_7
  have hev8b : Eventually byteStepCTPure
      (fun st => st.ms.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
        (st.ms.data.dmem = ks8a.data.dmem ∧
         st.ms.data.regs = evalAluBlock 0x0bd2 mnRL8Post ks8a.data.regs) ∧
        st.leak = aluBlockLeak 0x0bd2 mnRL8Post ++ [.fetch 0x0bd8#32 2, .jalr retPc])
      ⟨{ data := ks8a.data, pc := Int64.ofNat 0x0bd2 }, []⟩ := by
    refine aluBlockPure_sound (block := mnRL8Post) hro8a (by decide) ?_
    rw [show blockBytes mnRL8Post = 6 by decide]
    refine pure_step_jr (sz := 2) (rs1 := .x7) (by decide) hro8a (by decide) (by decide)
      (by
        rf_norm [mnRL8Post, hrf8a]
        exact h7d_7) hev (.done _ ⟨rfl, ⟨rfl, rfl⟩, rfl⟩)
  rw [ms_eta hpc8a] at hev8b
  obtain ⟨core8b, sh8b, ks8b, hEx8b, hrel8b, hloc8b, hro8b, hpc8b, ⟨hdm8b, hrf8b⟩, hfif8b, _, _⟩ :=
    phaseB_pure_lift hrel8a hloc8a hro8a hev8b
  dsimp only at hdm8b hrf8b
  have hExecS := phaseB_seq
    (phaseB_seq (phaseB_seq (phaseB_seq hEx4a hEx4b) (phaseB_seq hEx4c hEx4d))
      (phaseB_seq (phaseB_seq hEx5a hEx5b) (phaseB_seq hEx5c hEx5d)))
    (phaseB_seq (phaseB_seq (phaseB_seq hEx6a hEx6b) (phaseB_seq hEx6c hEx6d))
      (phaseB_seq (phaseB_seq (phaseB_seq hEx7a hEx7b) (phaseB_seq hEx7c hEx7d))
        (phaseB_seq hEx8a hEx8b)))
  rw [show fetchPcsOfLeak (aluBlockLeak 0x0b60 mnRL4Pre) = [0x0b60#32, 0x0b64#32,
    0x0b68#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0b6e [(4, ⟨.SUB .x5 .x13 .x15⟩)]) = [0x0b6e#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0b76 mnRL5Pre) = [0x0b76#32, 0x0b7a#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0b80 [(4, ⟨.ADD .x5 .x13 .x15⟩)]) = [0x0b80#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0b88 mnRL6Pre) =
      [0x0b88#32, 0x0b8c#32, 0x0b90#32, 0x0b94#32, 0x0b96#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0b9c [(2, ⟨.ADD .x5 .x5 .x15⟩)]) = [0x0b9c#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0ba2 mnRL7Pre) =
      [0x0ba2#32, 0x0ba6#32, 0x0baa#32, 0x0bae#32, 0x0bb2#32] from rfl,
    show fetchPcsOfLeak ([.fetch 0x0bb8#32 4] ++ aluBlockLeak 0x0bbc mnRL8Pre) =
      [0x0bb8#32, 0x0bbc#32, 0x0bc0#32, 0x0bc2#32, 0x0bc6#32, 0x0bca#32, 0x0bcc#32] from rfl,
    show fetchPcsOfLeak (aluBlockLeak 0x0bd2 mnRL8Post ++ [.fetch 0x0bd8#32 2, .jalr retPc]) =
      [0x0bd2#32, 0x0bd4#32, 0x0bd8#32] from rfl] at hExecS
  simp only [List.cons_append, List.nil_append] at hExecS
  change ∀ clks, clks.length = mnRedSparsePcs.length →
    PhaseBExec core3 sh3 clks core8b sh8b _ mnRedSparsePcs at hExecS
  let u6 := ks7b.data.regs.get .x3
  let c7 := (evalAluBlock 0x0bb8 [(4, ⟨.SUB .x5 .x5 .x15⟩)] ks7b.data.regs).get .x5
  let u7 := ks7d.data.regs.get .x27
  let u8 := ks8b.data.regs.get .x27
  let c8 := (evalAluBlock 0x0bd2 mnRL8Post ks7d.data.regs).get .x5
  have hEq7 := mn_signed_add_minus_m c6 t7 m (by
    rw [hc6Eq]
    exact hEq6.2)
  dsimp only at hEq7
  have hu6Eq : u6 = c6 + t7 - m := by
    dsimp only [u6, c6]
    rw [hrf7b, hrf7a]
    rf_norm [mnRL7Pre, h6d_8]
  have hc7Eq : c7 = c6.sshiftRight 31 + (if (c6 + t7).ult c6 then 1#32 else 0#32) -
      (if (c6 + t7).ult m then 1#32 else 0#32) := by
    dsimp only [c7, c6]
    rw [hrf7b, hrf7a]
    rf_norm [mnRL7Pre, h6d_8]
  have h7b_27 : ks7b.data.regs.get .x27 = t8 := by
    rw [hrf7b, hrf7a]
    rf_norm [mnRL7Pre]
    rw [hrf6d, hrf6c, hrf6b, hrf6a]
    rf_norm [mnRL6Pre]
    rw [hrf5d, hrf5c, hrf5b, hrf5a]
    rf_norm [mnRL5Pre]
    rw [hrf4d, hrf4c, hrf4b, hrf4a]
    rf_norm [mnRL4Pre, h3_27]
  have h7b_10 : ks7b.data.regs.get .x10 = t9 := by
    rw [hrf7b, hrf7a]
    rf_norm [mnRL7Pre]
    rw [hrf6d, hrf6c, hrf6b, hrf6a]
    rf_norm [mnRL6Pre]
    rw [hrf5d, hrf5c, hrf5b, hrf5a]
    rf_norm [mnRL5Pre]
    rw [hrf4d, hrf4c, hrf4b, hrf4a]
    rf_norm [mnRL4Pre, h3_10]
  have h7b_8 : ks7b.data.regs.get .x8 = m := by
    rw [hrf7b, hrf7a]
    rf_norm [mnRL7Pre, h6d_8]
  have hEq8 := mn_signed_add_plus_m c7 t8 m (by
    rw [hc7Eq]
    exact hEq7.2)
  dsimp only at hEq8
  have hu7Eq : u7 = c7 + t8 + m := by
    dsimp only [u7]
    rw [hrf7d, hrf7c]
    rf_norm [mnRL8Pre]
    rw [h7b_27, h7b_8, BitVec.add_comm t8]
    rfl
  have hc8Eq : c8 = c7.sshiftRight 31 + (if (c7 + t8).ult c7 then 1#32 else 0#32) +
      (if (c7 + t8 + m).ult m then 1#32 else 0#32) := by
    dsimp only [c8, mnRL8Post]
    rw [hrf7d, hrf7c]
    rf_norm [mnRL8Pre]
    rw [h7b_27, h7b_8, BitVec.add_comm t8]
    rfl
  have hu8Eq : u8 = t9 + c8 := by
    dsimp only [u8, c8]
    rw [hrf8b, hrf8a]
    rf_norm [mnRL8Post]
    rw [hrf7d, hrf7c]
    rf_norm [mnRL8Pre, h7b_10]
  have hSparseEq : (2 ^ 32 : Int) * ((u3.toNat : Int) + (2 ^ 32 : Int) * (u4.toNat : Int) +
        (2 ^ 64 : Int) * (u5.toNat : Int) + (2 ^ 96 : Int) * (u6.toNat : Int) +
        (2 ^ 128 : Int) * (u7.toNat : Int) + (2 ^ 160 : Int) * ((t9.toNat : Int) + c8.toInt)) =
      (2 ^ 32 : Int) * ((t4.toNat : Int) + (2 ^ 32 : Int) * (t5.toNat : Int) +
        (2 ^ 64 : Int) * (t6.toNat : Int) + (2 ^ 96 : Int) * (t7.toNat : Int) +
        (2 ^ 128 : Int) * (t8.toNat : Int) + (2 ^ 160 : Int) * (t9.toNat : Int) +
        (c3.toNat : Int) +
        (m.toNat : Int) * (-1 + (2 ^ 64 : Int) - (2 ^ 96 : Int) + (2 ^ 128 : Int))) := by
    apply congrArg ((2 ^ 32 : Int) * ·)
    rw [← hu3Eq, ← hc4Eq] at hEq4
    rw [← hc5Eq, ← hu4Eq] at hEq5
    rw [← hc6Eq, ← hu5Eq] at hEq6
    rw [← hu6Eq, ← hc7Eq] at hEq7
    rw [← hc8Eq, ← hu7Eq] at hEq8
    have p32 : (2 : Int) ^ 64 = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
    have p64 : (2 : Int) ^ 96 = (2 ^ 64 : Int) * (2 ^ 32 : Int) := by decide
    have p96 : (2 : Int) ^ 128 = (2 ^ 96 : Int) * (2 ^ 32 : Int) := by decide
    have p128 : (2 : Int) ^ 160 = (2 ^ 128 : Int) * (2 ^ 32 : Int) := by decide
    have m5 := congrArg ((2 ^ 32 : Int) * ·) hEq5.1
    have m6 := congrArg ((2 ^ 64 : Int) * ·) hEq6.1
    have m7 := congrArg ((2 ^ 96 : Int) * ·) hEq7.1
    have m8 := congrArg ((2 ^ 128 : Int) * ·) hEq8.1
    simp only [Int.mul_add, Int.mul_sub, ← Int.mul_assoc,
      ← p32, ← p64, ← p96, ← p128] at m5 m6 m7 m8 ⊢
    rw [Int.mul_comm (2 ^ 64 : Int) (m.toNat : Int)] at m6
    rw [Int.mul_comm (2 ^ 96 : Int) (m.toNat : Int)] at m7
    rw [Int.mul_comm (2 ^ 128 : Int) (m.toNat : Int)] at m8
    omega
  refine ⟨core8b, sh8b, ks8b, _, u3, u4, u5, u6, u7, u8, c8, hExecS, hrel8b, hloc8b, hro8b, hpc8b,
    by rw [hdm8b, hdm8a, hdm7d, hdm7c, hdm7b, hdm7a, hdm6d, hdm6c, hdm6b, hdm6a,
      hdm5d, hdm5c, hdm5b, hdm5a, hdm4d, hdm4c, hdm4b, hdm4a],
    by
      rw [hrf8b, hrf8a]
      rf_norm [mnRL8Post]
      exact hPres .x1 (by simp),
    by
      rw [hrf8b, hrf8a]
      rf_norm [mnRL8Post]
      exact hPres .x2 (by simp),
    by
      rw [hrf8b, hrf8a]
      rf_norm [mnRL8Post]
      exact hPres .x11 (by simp),
    by
      rw [hrf8b, hrf8a]
      rf_norm [mnRL8Post]
      exact hPres .x14 (by simp),
    by
      rw [hrf8b, hrf8a]
      rf_norm [mnRL8Post]
      exact hPres .x26 (by simp),
    rfl, hu8Eq, by
      rw [hc8Eq]
      exact hEq8.2, hSparseEq,
    by
      rw [hfif8b, hf0_8a, hfif7d, hf0_7c, hfif7b, hf0_7a]
      rfl,
    fun f hf => by
      rw [hfif8b, hfo_8a f hf, hfif7d, hfo_7c f hf, hfif7b, hfo_7a f hf, hfif6d, hfo_6c f hf,
        hfif6b, hfo_6a f hf, hfif5d, hfo_5c f hf, hfif5b, hfo_5a f hf, hfif4d, hfo_4c f hf,
        hfif4b, hfo_4a f hf]⟩

/-- Exact CT machine-code spec for `.Lmn_red_1step` (`0x0ae0..0x0bda`):
consumes 8 words `[t0..t7]` from FIFO 0 + high words `x27 = t8`, `x10 = t9`
(`T := evalWords32 [t0..t7] + 2^256 * t8 + 2^288 * t9 < 2^32 * 2^288 - 2^32 * n256`),
and produces 8 words `[u0..u7]` on FIFO 0 + `x27 = u8` satisfying
`evalWords32 [u0..u7] + 2^256 * u8.toNat = montRed32N T` with unchanged `dmem` and
secret-independent PC trace `mnRed1StepPcs`. -/
theorem mn_red_1step_spec {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 retPc : BitVec 32}
    (hrel : BioKrakenRelScratch 0 phaseBTextImg 0#32 core sh ks)
    (hloc : BioLocalSramDom ks.data.dmem) (hro : RodataInv ks.data.dmem)
    (hpc : ks.pc = Int64.ofNat 0x0ae0) (hev : retPc.toNat % 2 = 0)
    (hf0 : (sh.fifos.get 0).entries = [t0, t1, t2, t3, t4, t5, t6, t7])
    (h7 : ks.data.regs.get .x7 = retPc)
    (h14 : ks.data.regs.get .x14 = 0xee00bc4f#32)
    (h27 : ks.data.regs.get .x27 = t8)
    (h10 : ks.data.regs.get .x10 = t9)
    (ht9 : t9.toNat ≤ 1) :
    ∃ (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32)
      (ops : List BioIoOp) (u0 u1 u2 u3 u4 u5 u6 u7 u8 : BitVec 32),
      (∀ clks, clks.length = mnRed1StepPcs.length →
        PhaseBExec core sh clks core' sh' ops mnRed1StepPcs) ∧
      BioKrakenRelScratch 0 phaseBTextImg 0#32 core' sh' ks' ∧
      BioLocalSramDom ks'.data.dmem ∧ RodataInv ks'.data.dmem ∧
      ks'.pc = Int64.ofBitVec (retPc.zeroExtend 64) ∧
      ks'.data.dmem = ks.data.dmem ∧
      ks'.data.regs.get .x1 = ks.data.regs.get .x1 ∧
      ks'.data.regs.get .x2 = ks.data.regs.get .x2 ∧
      ks'.data.regs.get .x11 = ks.data.regs.get .x11 ∧
      ks'.data.regs.get .x14 = 0xee00bc4f#32 ∧
      ks'.data.regs.get .x26 = ks.data.regs.get .x26 ∧
      ks'.data.regs.get .x27 = u8 ∧
      evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * u8.toNat =
        montRed32N (evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] +
          2 ^ 256 * t8.toNat + 2 ^ 288 * t9.toNat) ∧
      (sh'.fifos.get 0).entries = [u0, u1, u2, u3, u4, u5, u6, u7] ∧
      (∀ f : FifoId, f ≠ 0 → sh'.fifos.get f = sh.fifos.get f) := by
  let m := t0 * 0xee00bc4f#32
  obtain ⟨core3, sh3, ks3, opsD, u0, u1, u2, c3, hExD, hrel3, hloc3, hro3, hpc3, hdm3,
    h3_1, h3_2, h3_7, h3_8, h3_10, h3_11, h3_14, h3_26, h3_27, h3_5, hDenseEq, hf0_3, hfo_3⟩ :=
    mn_red_1step_dense hrel hloc hro hpc hf0 h7 h14 h27 h10
  obtain ⟨core8b, sh8b, ks8b, opsS, u3, u4, u5, u6, u7, u8, c8, hExS, hrel8b, hloc8b, hro8b,
    hpc8b, hdm8b, h8_1, h8_2, h8_11, h8_14, h8_26, h8_27, hu8Eq, hc8B, hSparseEq, hf0_8, hfo_8⟩ :=
    mn_red_1step_sparse hrel3 hloc3 hro3 hpc3 hev hf0_3 h3_7 h3_8 h3_10 h3_27 h3_5
  have hExecAll : ∀ clks, clks.length = mnRed1StepPcs.length →
      PhaseBExec core sh clks core8b sh8b (opsD ++ opsS) mnRed1StepPcs :=
    phaseB_seq hExD hExS
  have hBig : (2 ^ 32 : Int) * ((evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] : Int) +
      (2 ^ 256 : Int) * ((t9.toNat : Int) + c8.toInt)) =
      ((evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] +
        2 ^ 256 * t8.toNat + 2 ^ 288 * t9.toNat : Nat) : Int) + (m.toNat : Int) * (n256 : Int) := by
    rw [evalWords32_8_nat u0 u1 u2 u3 u4 u5 u6 u7, evalWords32_8_nat t0 t1 t2 t3 t4 t5 t6 t7,
      ← n256_sparse_identity]
    have hS := congrArg ((2 ^ 96 : Int) * ·) hSparseEq
    have q1 : (2 : Int) ^ 96 * (2 ^ 32 : Int) = 2 ^ 128 := by rw [← Int.pow_add]
    have q2 : (2 : Int) ^ 128 * (2 ^ 32 : Int) = 2 ^ 160 := by rw [← Int.pow_add]
    have q3 : (2 : Int) ^ 128 * (2 ^ 64 : Int) = 2 ^ 192 := by rw [← Int.pow_add]
    have q4 : (2 : Int) ^ 128 * (2 ^ 96 : Int) = 2 ^ 224 := by rw [← Int.pow_add]
    have q5 : (2 : Int) ^ 128 * (2 ^ 128 : Int) = 2 ^ 256 := by rw [← Int.pow_add]
    have q6 : (2 : Int) ^ 128 * (2 ^ 160 : Int) = 2 ^ 288 := by rw [← Int.pow_add]
    have r1 : (2 : Int) ^ 32 * (2 ^ 32 : Int) = 2 ^ 64 := by rw [← Int.pow_add]
    have r2 : (2 : Int) ^ 32 * (2 ^ 64 : Int) = 2 ^ 96 := by rw [← Int.pow_add]
    have r3 : (2 : Int) ^ 32 * (2 ^ 96 : Int) = 2 ^ 128 := by rw [← Int.pow_add]
    have r4 : (2 : Int) ^ 32 * (2 ^ 128 : Int) = 2 ^ 160 := by rw [← Int.pow_add]
    have r5 : (2 : Int) ^ 32 * (2 ^ 160 : Int) = 2 ^ 192 := by rw [← Int.pow_add]
    have r6 : (2 : Int) ^ 32 * (2 ^ 192 : Int) = 2 ^ 224 := by rw [← Int.pow_add]
    have r7 : (2 : Int) ^ 32 * (2 ^ 224 : Int) = 2 ^ 256 := by rw [← Int.pow_add]
    have r8 : (2 : Int) ^ 32 * (2 ^ 256 : Int) = 2 ^ 288 := by rw [← Int.pow_add]
    rw [← Int.mul_assoc, ← Int.mul_assoc, q1] at hS
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
      show ((2 : Nat) : Int) = 2 from rfl, Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_one,
      ← Int.mul_assoc, q2, q3, q4, q5, q6, r1, r2, r3, r4, r5, r6, r7, r8] at hDenseEq hS ⊢
    have hm1 : (2 ^ 128 : Int) * (m.toNat : Int) * (2 ^ 64 : Int) =
      (m.toNat : Int) * (2 ^ 192 : Int) := by
      rw [Int.mul_right_comm, q3, Int.mul_comm]
    have hm2 : (2 ^ 128 : Int) * (m.toNat : Int) * (2 ^ 96 : Int) =
      (m.toNat : Int) * (2 ^ 224 : Int) := by
      rw [Int.mul_right_comm, q4, Int.mul_comm]
    have hm3 : (2 ^ 128 : Int) * (m.toNat : Int) * (2 ^ 128 : Int) =
      (m.toNat : Int) * (2 ^ 256 : Int) := by
      rw [Int.mul_right_comm, q5, Int.mul_comm]
    rw [hm1, hm2, hm3, Int.mul_comm (2 ^ 128 : Int) (m.toNat : Int)] at hS
    dsimp only [m] at hDenseEq hS ⊢
    omega
  have hMont : evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * u8.toNat =
      montRed32N (evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] +
        2 ^ 256 * t8.toNat + 2 ^ 288 * t9.toNat) := by
    have hNonneg : (0 : Int) ≤ (t9.toNat : Int) + c8.toInt := by
      have huLt : (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] : Int) < (2 ^ 256 : Int) := by
        exact_mod_cast evalWords32_lt_pow [u0, u1, u2, u3, u4, u5, u6, u7]
      have hRhs : (0 : Int) ≤ ((evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] +
          2 ^ 256 * t8.toNat + 2 ^ 288 * t9.toNat : Nat) : Int) + (m.toNat : Int) * (n256 : Int) :=
        Int.add_nonneg (Int.natCast_nonneg _)
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      omega
    have hu8Nat : (u8.toNat : Int) = (t9.toNat : Int) + c8.toInt := by
      have ht9i : t9.toInt = (t9.toNat : Int) := by
        have ht9C := BitVec.toInt_eq_toNat_cond t9
        have := t9.isLt
        split at ht9C <;> omega
      have hadd := bv32_toInt_add_small t9 c8 (by omega) (by omega)
      rw [hu8Eq]
      have huC := BitVec.toInt_eq_toNat_cond (t9 + c8)
      have huLt := (t9 + c8).isLt
      rw [hadd, ht9i] at huC
      split at huC <;> omega
    have hBigNat : 2 ^ 32 * (evalWords32 [u0, u1, u2, u3, u4, u5, u6, u7] + 2 ^ 256 * u8.toNat) =
        (evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] + 2 ^ 256 * t8.toNat + 2 ^ 288 * t9.toNat) +
          m.toNat * n256 := by
      rw [← hu8Nat] at hBig
      exact_mod_cast hBig
    have hmodT : (evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] + 2 ^ 256 * t8.toNat +
        2 ^ 288 * t9.toNat) % 2 ^ 32 = t0.toNat := by
      rw [evalWords32_8_nat]
      have := t0.isLt
      omega
    have hmEq : m.toNat = (((evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] + 2 ^ 256 * t8.toNat +
        2 ^ 288 * t9.toNat) % 2 ^ 32) * n256MontN0_32) % 2 ^ 32 := by
      rw [hmodT]
      dsimp only [m]
      rw [BitVec.toNat_mul]
      rfl
    have hSpec := (montRed32N_exact (evalWords32 [t0, t1, t2, t3, t4, t5, t6, t7] +
      2 ^ 256 * t8.toNat + 2 ^ 288 * t9.toNat)).1
    rw [← hmEq] at hSpec
    omega
  exact ⟨core8b, sh8b, ks8b, _, u0, u1, u2, u3, u4, u5, u6, u7, u8,
    hExecAll, hrel8b, hloc8b, hro8b, hpc8b, hdm8b.trans hdm3,
    h8_1.trans h3_1, h8_2.trans h3_2, h8_11.trans h3_11, h8_14.trans h3_14, h8_26.trans h3_26,
    h8_27, hMont, hf0_8, fun f hf => (hfo_8 f hf).trans (hfo_3 f hf)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.PhaseB
