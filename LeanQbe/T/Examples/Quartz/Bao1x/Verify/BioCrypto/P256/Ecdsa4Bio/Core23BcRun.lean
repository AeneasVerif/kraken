/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FeMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldAdd
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.Core23FieldSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
import Kraken.RISCV.Regs

/-!
# Shared Core 2 & 3 Bytecode Interpreter (`run_bc`, `0x0590`) & Curve Formulas
(`Ecdsa4Bio.Core23BcRun`)

Verifies the 8-slot XYZZ bytecode interpreter `run_bc` (`0x0590 .. 0x05e2`, byte-identical in
`p256_4core_c2` and `p256_4core_c3`) over `CoreIoExec`, `Slots8`, and `P256CurveMath`:
1. `Slots8` focus/update/frame-read lemmas + `coreIoExec_collapse_privFifo` (collapses arbitrary
   private-FIFO sequences to `≤ 2` ops preserving `SharedCommStateEq`).
2. `bcRun_io`: generic recursive `CoreIoExec` proof for any valid bytecode list `bc : List BcInsn`
   terminated by `0xffff#16`, with secret-independent `bcRunPcs bc` and exact `evalBc` mod `p256`.
3. Instantiations for ALL 5 `.rodata` curve programs (`bc_dbl`, `bc_mmadd`, `bc_xyzz_add`,
   `bc_e8_c2_r`, `bc_dbl_xzz`) with direct links to `P256CurveMath`.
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

private theorem pcAt_eq_bc {a b : Nat} (h : a = b) : pcAt 0#32 a = pcAt 0#32 b :=
  congrArg (pcAt 0#32) h

private theorem bioOff_eq {cid : CoreId} {m0 m1 : Mem 32} {sh0 sh1 sh2 : BioSharedState}
    (hm : m1 = m0) (hf : sh1.filter = sh0.filter)
    (h1 : bioOffDmemPreserved cid m0 sh0 sh1) (h2 : bioOffDmemPreserved cid m1 sh1 sh2) :
    bioOffDmemPreserved cid m0 sh0 sh2 :=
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

private theorem sl_lh_at {rf : RegFile 32} {dm : Mem 32} {csrs : CsrFile 32}
    {base off sz tr rd bReg imm v a} {R : Mem 32 → Prop} {rest Q}
    (ha : rf.get bReg + imm.toBitVec.setWidth 32 = a)
    (hmem : dm =⋆ Eq ((UInt16.ofBitVec v).At a) ⋆ R) (hal : isAligned .W16 a = true)
    (hk : ∀ rf' : RegFile 32, rf' = rf.set rd (v.signExtend 32) →
      execStraightLineCT Config.rv32imc CtProfile.bao1x
        ⟨⟨⟨rf', dm, csrs⟩, pcAt base (off + sz)⟩,
          tr ++ [.fetch (base + bv32 off) sz,
                 .load (rf.get bReg + imm.toBitVec.setWidth 32) .W16]⟩ rest Q) :
    execStraightLineCT Config.rv32imc CtProfile.bao1x ⟨⟨⟨rf, dm, csrs⟩, pcAt base off⟩, tr⟩
      ((sz, ⟨.LH rd ⟨bReg, .int64 imm⟩⟩) :: rest) Q :=
  sl_lh (v := UInt16.ofBitVec v) (by rw [ha]; exact hmem) (by rw [ha]; exact hal) hk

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

private theorem sp8_al {sp : BitVec 32} (hspAl : isAligned .W32 sp = true) :
    isAligned .W32 (sp - 8#32) = true := by
  rw [show sp - 8#32 = sp + bv32 (2 ^ 32 - 8) by rw [BitVec.sub_eq_add_neg]; rfl]
  exact isAligned_w32_add hspAl (2 ^ 32 - 8) (by decide)

private theorem sp8_4 (sp : BitVec 32) :
    (sp - 8#32) + (4 : Int64).toBitVec.setWidth 32 = sp - 4#32 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem sp8_8 (sp : BitVec 32) :
    (sp - 8#32) + (8 : Int64).toBitVec.setWidth 32 = sp := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc,
    show (-(8#32 : BitVec 32) + (8 : Int64).toBitVec.setWidth 32) = 0#32 by decide,
    BitVec.add_zero]

private theorem sp8_sub (sp : BitVec 32) :
    (sp - 8#32) - 12#32 = sp - 20#32 ∧ (sp - 8#32) - 8#32 = sp - 16#32 ∧
    (sp - 8#32) - 4#32 = sp - 12#32 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)

private theorem montMul_mod_eq (a b : Nat) : montMul (a % p256) (b % p256) = montMul a b := by
  change ((a % p256) * (b % p256) * p256RInv) % p256 = (a * b * p256RInv) % p256
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem montMul_mod_left (a b : Nat) : montMul (a % p256) b = montMul a b := by
  change ((a % p256) * b * p256RInv) % p256 = (a * b * p256RInv) % p256
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem montMul_mod_right (a b : Nat) : montMul a (b % p256) = montMul a b := by
  change (a * (b % p256) * p256RInv) % p256 = (a * b * p256RInv) % p256
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem fpAdd_mod_eq (a b : Nat) : fpAdd (a % p256) (b % p256) = fpAdd a b := by
  unfold fpAdd
  simp only [Nat.add_mod, Nat.mod_mod]

private theorem fpSub_mod_eq (a b : Nat) : fpSub (a % p256) (b % p256) = fpSub a b := by
  unfold fpSub
  rw [Nat.mod_mod, Nat.mod_mod]

private theorem montSqr_eq (a : Nat) : montSqr a = montMul a a := rfl

private theorem fpSub_fpSub_eq (a b : Nat) : fpSub (fpSub a b) b = fpSub a (fpAdd b b) := by
  unfold fpSub fpAdd
  have hp := p256_pos
  generalize p256 = P at hp ⊢
  have ha : a % P < P := Nat.mod_lt _ hp
  have hb : b % P < P := Nat.mod_lt _ hp
  rw [Nat.mod_mod, Nat.add_mod b b P]
  have hL : ((a % P + (P - b % P)) % P + (P - b % P)) % P = (a % P + 2 * (P - b % P)) % P := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  rw [hL, Nat.mod_mod]
  by_cases h : b % P + b % P < P
  · rw [Nat.mod_eq_of_lt h,
      show a % P + 2 * (P - b % P) = (a % P + (P - (b % P + b % P))) + P by omega,
      Nat.add_mod_right]
  · rw [show (b % P + b % P) % P = b % P + b % P - P by
      rw [show b % P + b % P = P + (b % P + b % P - P) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega]
    congr 1
    omega

private theorem montMul_fpAdd3 (a b : Nat) :
    montMul a (fpAdd (fpAdd b b) b) = fpAdd (fpAdd (montMul a b) (montMul a b)) (montMul a b) := by
  change (a * (((b + b) % p256 + b) % p256) * p256RInv) % p256 =
    (((a * b * p256RInv) % p256 + (a * b * p256RInv) % p256) % p256 +
      (a * b * p256RInv) % p256) % p256
  generalize p256 = P
  generalize p256RInv = R
  have hL : (a * (((b + b) % P + b) % P) * R) % P = (a * (b + b + b) * R) % P := by
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  have hR : (((a * b * R) % P + (a * b * R) % P) % P + (a * b * R) % P) % P =
      ((a * b * R) + (a * b * R) + (a * b * R)) % P := by simp only [Nat.add_mod, Nat.mod_mod]
  rw [hL, hR]
  congr 1
  grind

private theorem feLazySub_mod_p256 {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    feLazySub a b % p256 = fpSub a b := by
  unfold fpSub
  have hsp := (feLazySub_spec ha hb).2.2.1
  have h1 : a % p256 < p256 := Nat.mod_lt _ p256_pos
  have h2 : b % p256 < p256 := Nat.mod_lt _ p256_pos
  have hlt : feLazySub a b % p256 < p256 := Nat.mod_lt _ p256_pos
  have hmod2 : (feLazySub a b % p256 + b % p256) % p256 = a % p256 := by
    rw [← Nat.add_mod, hsp, Nat.add_mul_mod_self_right]
  generalize feLazySub a b % p256 = r at hmod2 hlt ⊢
  generalize a % p256 = x at h1 hmod2 ⊢
  generalize b % p256 = y at h2 hmod2 ⊢
  generalize p256 = P at h1 h2 hlt hmod2 ⊢
  by_cases hxy : r + y < P
  · rw [Nat.mod_eq_of_lt hxy] at hmod2
    rw [show x + (P - y) = P + r by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · rw [show (r + y) % P = r + y - P by
      rw [show r + y = P + (r + y - P) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega] at hmod2
    rw [show x + (P - y) = r by omega, Nat.mod_eq_of_lt hlt]

/-! ## 1. `step_pureBlt`, Private-FIFO Collapse & `HalfwordsAt` -/

theorem step_pureBlt {cid : CoreId} {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : MachineState 32} {h0 : Nat} {rs1 rs2 : Reg} {imm : Int64} {tgtOff : Nat}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 h0)
    (hchk : checkHalfInsnStream ((wordsToHalfwords (c23TextWords cid)).drop h0)
      [(4, ⟨.BLT rs1 rs2 (.int64 imm)⟩)] = true)
    (htgt : (0#32 + bv32 (2 * h0) + imm.toBitVec.setWidth 32) = 0#32 + bv32 tgtOff)
    (heven : (0#32 + bv32 tgtOff).toNat % 2 = 0) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = [bv32 (2 * h0)].length →
        CoreIoExec cid core₀ shared₀ clks core' shared' [] [bv32 (2 * h0)]) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = (if (ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2)
        then pcAt 0#32 tgtOff else pcAt 0#32 (2 * h0 + 4)) ∧
      ks'.data = ks₀.data ∧ (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  have hfit := c23TextWords_fit cid
  have hfd := fetchDecode_of_halfStream_single (h0 := h0) hfit (by decide) hchk
  have hpure : BioFetchPureAt (c23TextBytes cid) 0#32 (0#32 + bv32 (2 * h0)) :=
    bioFetchPureAt_of_halfStream (h0 := h0) (base := 0#32) hfit (by decide) hchk _
      (by simp [blockPcs])
  let P : MachineState 32 → LeakTrace 32 → Prop := fun ms L =>
    ms.pc = (if (ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2)
      then pcAt 0#32 tgtOff else pcAt 0#32 (2 * h0 + 4)) ∧
    ms.data = ks₀.data ∧ fetchPcsOfLeak L = [bv32 (2 * h0)]
  have hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (c23TextBytes cid) 0#32)
      (fun st => ∃ L, st.leak = [] ++ L ∧
        (∀ pc ∈ fetchPcsOfLeak L, BioFetchPureAt (c23TextBytes cid) 0#32 pc) ∧ P st.ms L)
      ⟨ks₀, []⟩ := by
    have hks : (⟨⟨ks₀.data, pc2 h0⟩, []⟩ : MachineStateCT 32) = ⟨ks₀, []⟩ := by
      cases ks₀
      dsimp only at hpc₀
      rw [hpc₀]
    rw [← hks]
    refine byteStepCT_blt_step hfd htgt heven ?_
    refine .done _ ⟨[.fetch (0#32 + bv32 (2 * h0)) 4,
      .branch ((ks₀.data.regs.get rs1).slt (ks₀.data.regs.get rs2))], rfl, ?_,
      ⟨rfl, rfl, by simp only [fetchPcsOfLeak, BitVec.zero_add]⟩⟩
    intro pc hm
    simp only [fetchPcsOfLeak, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl
    exact hpure
  obtain ⟨L, core', shared', ks', hExec, hrel', ⟨hpc', hd', hL⟩, hdom', hoff'⟩ :=
    coreIoExec_of_eventually_fetchPure (P := P) hrel₀ hlocal₀ hev
  rw [hL] at hExec
  exact ⟨core', shared', ks', hExec, hrel', hpc', hd', hdom', hoff'⟩

private theorem vec4_eq_bc {α : Type} {a b : Vec4 α} (h : ∀ i : Fin 4, a.get i = b.get i) :
    a = b := by cases a; cases b; congr 1; exact h 0; exact h 1; exact h 2; exact h 3

private theorem applyBioIoOps_preserves_bc (s : BioSharedState) (ops : List BioIoOp) :
    (applyBioIoOps s ops).fifoEvents = s.fifoEvents ∧
    (applyBioIoOps s ops).extMem = s.extMem ∧ (applyBioIoOps s ops).irqCfg = s.irqCfg := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons o r ih => cases o <;> exact ih _

/-- Collapse any `CoreIoExec` whose net communication effect is ONLY updating `lastRead` of empty
private FIFO `cid` to `[.fifoPush cid u, .fifoPop cid u]`. -/
theorem coreIoExec_collapse_privFifo {cid : CoreId} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {clks : List (BitVec 30)} {rawOps : List BioIoOp}
    {pcs : List (BitVec 32)}
    (h : CoreIoExec cid c₀ sh₀ clks c₁ sh₁ rawOps pcs)
    (he0 : (sh₀.fifos.get cid).entries = []) (he1 : (sh₁.fifos.get cid).entries = [])
    (hfOth : ∀ f : FifoId, f ≠ cid → sh₁.fifos.get f = sh₀.fifos.get f)
    (hev : sh₁.eventBits = sh₀.eventBits) (hflt : sh₁.filter = sh₀.filter) :
    CoreIoExec cid c₀ sh₀ clks c₁ sh₁
      [.fifoPush cid (sh₁.fifos.get cid).lastRead, .fifoPop cid (sh₁.fifos.get cid).lastRead]
      pcs := by
  let u := (sh₁.fifos.get cid).lastRead
  have hcomm := h.comm_eq
  have hpr := applyBioIoOps_preserves_bc sh₀ rawOps
  have hff : sh₁.fifos = (applyBioIoOps sh₀ [.fifoPush cid u, .fifoPop cid u]).fifos := by
    refine vec4_eq_bc fun f => ?_
    simp only [applyBioIoOps, List.foldl_cons, List.foldl_nil, applyBioIoOp]
    by_cases hf : f = cid
    · subst hf
      rw [Vec4.get_set_same, Vec4.get_set_same]
      have hp : ((sh₀.fifos.get f).push u).entries = [u] := by
        rw [bioFifo_entries_push (by rw [he0]; decide), he0]
        rfl
      cases hq : sh₁.fifos.get f with
      | mk e lr =>
        have hu : lr = u := by
          dsimp only [u]
          rw [hq]
        simp only [hq] at he1
        subst he1 hu
        simp only [BioFifo.pop, hp]
    · rw [Vec4.get_set_of_ne _ (Ne.symm hf), Vec4.get_set_of_ne _ (Ne.symm hf)]
      exact hfOth f hf
  exact { h with comm_eq := ⟨hff, hev, hcomm.2.2.1.trans hpr.1, hcomm.2.2.2.1.trans hpr.2.1,
    hflt, hcomm.2.2.2.2.2.trans hpr.2.2⟩ }

/-- Contiguous little-endian 16-bit halfwords in separation memory. -/
noncomputable def HalfwordsAt (addr : BitVec 32) : List (BitVec 16) → Mem 32 → Prop
  | [] => Eq (([] : List UInt8).At addr)
  | h :: hs => Eq ((UInt16.ofBitVec h).At addr) ⋆ HalfwordsAt (addr + 2#32) hs

theorem wordsAt_eq_halfwordsAt (addr : BitVec 32) (ws : List (BitVec 32)) :
    WordsAt addr ws = HalfwordsAt addr (wordsToHalfwords ws) := by
  induction ws generalizing addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [WordsAt, wordsToHalfwords, List.flatMap_cons, word32ToHalfwords,
      List.cons_append, List.nil_append, HalfwordsAt]
    rw [show addr + 4#32 = (addr + 2#32) + 2#32 by rw [BitVec.add_assoc]; rfl, ih]
    have hsplit := u32_At_eq_u16_sep (UInt32.ofBitVec w) addr
    rw [UInt32.toBitVec_ofBitVec] at hsplit
    rw [hsplit]
    ac_rfl

theorem halfwordsAt_append (addr : BitVec 32) (h1 h2 : List (BitVec 16)) :
    HalfwordsAt addr (h1 ++ h2) = HalfwordsAt addr h1 ⋆
      HalfwordsAt (addr + bv32 (2 * h1.length)) h2 := by
  induction h1 generalizing addr with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    cases h2 with
    | nil =>
      simpa only [List.nil_append, List.length_nil, BitVec.add_zero, HalfwordsAt] using
        Mem.At_append_sep ([] : List UInt8) ([] : List UInt8) addr (by decide)
    | cons y ys =>
      have happ := Mem.At_append_sep ([] : List UInt8) (UInt16.ofBitVec y).toBytes addr
        (by rw [UInt16.toBytes_length]; decide)
      simp only [List.nil_append, List.length_nil, BitVec.add_zero] at happ
      simp only [HalfwordsAt]
      exact (congrArg (· ⋆ HalfwordsAt (addr + 2#32) ys) happ).trans (by ac_rfl)
  | cons x xs ih =>
    simp only [List.cons_append, HalfwordsAt, List.length_cons]
    have hadd : addr + 2#32 + bv32 (2 * xs.length) = addr + bv32 (2 * (xs.length + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
      omega
    rw [ih (addr + 2#32), hadd]
    ac_rfl

/-! ## 2. 8-Slot XYZZ Stack Frame (`Slots8`) & Uniform Slot Access -/

/-- Eight contiguous 32-byte field-element slots at `base + 0 .. base + 224`. -/
noncomputable def Slots8 (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) : Mem 32 → Prop :=
  WordsAt base (s 0) ⋆ WordsAt (base + 32#32) (s 1) ⋆
  WordsAt (base + 64#32) (s 2) ⋆ WordsAt (base + 96#32) (s 3) ⋆
  WordsAt (base + 128#32) (s 4) ⋆ WordsAt (base + 160#32) (s 5) ⋆
  WordsAt (base + 192#32) (s 6) ⋆ WordsAt (base + 224#32) (s 7)

noncomputable def slotAddr (base : BitVec 32) (i : Fin 8) : BitVec 32 :=
  match i with
  | ⟨0, _⟩ => base | ⟨1, _⟩ => base + 32#32 | ⟨2, _⟩ => base + 64#32 | ⟨3, _⟩ => base + 96#32
  | ⟨4, _⟩ => base + 128#32 | ⟨5, _⟩ => base + 160#32 | ⟨6, _⟩ => base + 192#32
  | ⟨7, _⟩ => base + 224#32

theorem slotAddr_eq (base : BitVec 32) (i : Fin 8) :
    slotAddr base i = base + bv32 (32 * i.val) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => simp [slotAddr]
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

noncomputable def slotsUpdate (s : Fin 8 → List (BitVec 32)) (i : Fin 8) (v : List (BitVec 32)) :
    Fin 8 → List (BitVec 32) := fun j => if j = i then v else s j

theorem slotAddr_aligned {base : BitVec 32} (hb : isAligned .W32 base = true) (i : Fin 8) :
    isAligned .W32 (slotAddr base i) = true := by
  rw [slotAddr_eq]
  exact isAligned_w32_add hb (32 * i.val) (by omega)

private theorem sep_foldr_extract {α : Type} (f : α → Mem 32 → Prop) (l : List α) {x : α}
    (hx : x ∈ l) : ∃ Q, l.foldr (fun a acc => f a ⋆ acc) Std.ExtHashMap.emp = f x ⋆ Q := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact ⟨_, rfl⟩
    · obtain ⟨Q, hQ⟩ := ih hy
      exact ⟨f y ⋆ Q, by dsimp only [List.foldr]; rw [hQ]; ac_rfl⟩

noncomputable def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private theorem mem_fin8List (i : Fin 8) : i ∈ fin8List := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [fin8List]

/-- Remaining 7 slots of `Slots8 base s` excluding slot `i`. -/
noncomputable def Slots8Except (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8) :
    Mem 32 → Prop :=
  (fin8List.erase i).foldr
    (fun j acc => WordsAt (slotAddr base j) (s j) ⋆ acc) Std.ExtHashMap.emp

private theorem fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

theorem slots8_focus (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8) :
    Slots8 base s = WordsAt (slotAddr base i) (s i) ⋆ Slots8Except base s i := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [Slots8, Slots8Except, slotAddr, fin8List, Std.ExtHashMap.sep_emp]; ac_rfl)

theorem slots8Except_update (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8)
    (v : List (BitVec 32)) :
    Slots8Except base (slotsUpdate s i v) i = Slots8Except base s i := by
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Slots8Except, slotsUpdate, fin8List]

theorem slots8_update_eq (base : BitVec 32) (s : Fin 8 → List (BitVec 32)) (i : Fin 8)
    (v : List (BitVec 32)) :
    WordsAt (slotAddr base i) v ⋆ Slots8Except base s i = Slots8 base (slotsUpdate s i v) := by
  rw [slots8_focus base (slotsUpdate s i v) i, slots8Except_update]
  simp only [slotsUpdate, ↓reduceIte]

theorem slots8_frameRead8 (base : BitVec 32) (s : Fin 8 → List (BitVec 32))
    (hsLen : ∀ j : Fin 8, (s j).length = 8) (R : Mem 32 → Prop) (dst src : Fin 8) :
    FrameRead8 (slotAddr base dst) (s dst) (Slots8Except base s dst ⋆ R)
      (slotAddr base src) (s src) := by
  refine ⟨hsLen src, ?_⟩
  by_cases h : src = dst
  · subst h
    exact Or.inl ⟨rfl, rfl⟩
  · right
    obtain ⟨Q, hQ⟩ := sep_foldr_extract (fun j => WordsAt (slotAddr base j) (s j))
      (fin8List.erase dst) ((List.mem_erase_of_ne h).mpr (mem_fin8List src))
    exact ⟨Q ⋆ R, by change Slots8Except base s dst ⋆ R = _; unfold Slots8Except; rw [hQ]; ac_rfl⟩

/-! ## 3. Bytecode AST, Evaluator & Instruction Encoding (`run_bc`) -/

inductive BcOp where | mul | add | sub deriving DecidableEq, Repr

structure BcInsn where
  op : BcOp
  dst : Fin 8
  src1 : Fin 8
  src2 : Fin 8
  deriving DecidableEq, Repr

noncomputable def BcOp.code : BcOp → Nat | .mul => 0 | .add => 1 | .sub => 2

noncomputable def BcInsn.encode (ins : BcInsn) : BitVec 16 :=
  BitVec.ofNat 16 (ins.op.code * 4096 + ins.dst.val * 256 + ins.src1.val * 16 + ins.src2.val)

noncomputable def encodeBc (bc : List BcInsn) : List (BitVec 16) :=
  bc.map BcInsn.encode ++ [0xffff#16]

/-- Exact field semantics of a bytecode instruction mod `p256` (`montMul`, `fpAdd`, `fpSub`). -/
noncomputable def evalBcInsnMod (ins : BcInsn) (v : Fin 8 → Nat) : Fin 8 → Nat :=
  let a := v ins.src1; let b := v ins.src2
  let res := match ins.op with | .mul => montMul a b | .add => fpAdd a b | .sub => fpSub a b
  fun j => if j = ins.dst then res else v j

noncomputable def evalBcMod : List BcInsn → (Fin 8 → Nat) → (Fin 8 → Nat)
  | [], v => v
  | ins :: rest, v => evalBcMod rest (evalBcInsnMod ins v)

private theorem bcDecode_chk : ∀ (op : Fin 3) (d s1 s2 : Fin 8),
    let w := (BitVec.ofNat 16 (op.val * 4096 + d.val * 256 + s1.val * 16 + s2.val)).signExtend 32
    w.slt 0#32 = false ∧ ((w >>> 3) &&& 480#32) = bv32 (32 * d.val) ∧
    ((w <<< 1) &&& 480#32) = bv32 (32 * s1.val) ∧
    ((w &&& 15#32) <<< 5) = bv32 (32 * s2.val) ∧ (w >>> 12) = bv32 op.val := by decide +kernel

private theorem bcInsn_decode_bits (ins : BcInsn) :
    let w := ins.encode.signExtend 32
    w.slt 0#32 = false ∧ ((w >>> 3) &&& 480#32) = bv32 (32 * ins.dst.val) ∧
    ((w <<< 1) &&& 480#32) = bv32 (32 * ins.src1.val) ∧
    ((w &&& 15#32) <<< 5) = bv32 (32 * ins.src2.val) ∧ (w >>> 12) = bv32 ins.op.code := by
  rcases ins with ⟨op, d, s1, s2⟩
  cases op
  · exact bcDecode_chk 0 d s1 s2
  · exact bcDecode_chk 1 d s1 s2
  · exact bcDecode_chk 2 d s1 s2

/-! ## 4. Decoded `run_bc` (`0x0590 .. 0x05e2`) & Generic `bcRun_io` -/

noncomputable def bcProlBody : List (Nat × Instr) :=
  [ (2, ⟨.LUI .a5 (.int64 1)⟩), (2, ⟨.ADD .a0 .a0 .a5⟩)
  , (2, ⟨.ADDI .sp .sp (.int64 (-8))⟩), (2, ⟨.SW .ra ⟨.sp, .int64 0⟩⟩)
  , (2, ⟨.SW .a0 ⟨.sp, .int64 4⟩⟩), (2, ⟨.ADDI .x0 .x0 (.int64 0)⟩) ]

noncomputable def bcHeadBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .a5 ⟨.sp, .int64 4⟩⟩), (4, ⟨.LH .a3 ⟨.a5, .int64 0⟩⟩) ]

noncomputable def bcDecodeBody : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .a5 .a5 (.int64 2)⟩), (2, ⟨.SW .a5 ⟨.sp, .int64 4⟩⟩)
  , (2, ⟨.ADDI .a5 .sp (.int64 8)⟩), (4, ⟨.SRLI .a0 .a3 3⟩)
  , (4, ⟨.ANDI .a0 .a0 (.int64 480)⟩), (2, ⟨.ADD .a0 .a0 .a5⟩)
  , (4, ⟨.SLLI .a1 .a3 1⟩), (4, ⟨.ANDI .a1 .a1 (.int64 480)⟩)
  , (2, ⟨.ADD .a1 .a1 .a5⟩), (4, ⟨.ANDI .a2 .a3 (.int64 15)⟩)
  , (2, ⟨.SLLI .a2 .a2 5⟩), (2, ⟨.ADD .a2 .a2 .a5⟩)
  , (2, ⟨.SRLI .a3 .a3 12⟩) ]

noncomputable def bcEpilBody : List (Nat × Instr) :=
  [ (2, ⟨.LW .ra ⟨.sp, .int64 0⟩⟩), (2, ⟨.ADDI .sp .sp (.int64 8)⟩) ]

noncomputable def bcOpPcs : BcOp → List (BitVec 32)
  | .mul => [bv32 (2 * 741), bv32 (2 * 742)] ++ feMulPcs ++ [bv32 (2 * 743)]
  | .add => [bv32 (2 * 741), bv32 (2 * 744), bv32 (2 * 745), bv32 (2 * 748)] ++ feAddPcs ++
      [bv32 (2 * 749)]
  | .sub => [bv32 (2 * 741), bv32 (2 * 744), bv32 (2 * 745), bv32 (2 * 746)] ++ feSubPcs ++
      [bv32 (2 * 747)]

noncomputable def bcLoopPcs : List BcInsn → List (BitVec 32)
  | [] => blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)]
  | ins :: rest =>
      blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
      blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op ++ bcLoopPcs rest

noncomputable def bcRunPcs (bc : List BcInsn) : List (BitVec 32) :=
  blockPcs 0#32 (2 * 712) bcProlBody ++ bcLoopPcs bc ++
  blockPcs 0#32 (2 * 750) bcEpilBody ++ [bv32 (2 * 752)]

private theorem c23_bcRun_chks (cid : CoreId) (hcid : cid = 2 ∨ cid = 3) :
    chkS cid 712 bcProlBody ∧ chkS cid 718 bcHeadBody ∧
    chkS cid 721 [(4, ⟨.BLT .a3 .x0 (.int64 58)⟩)] ∧ chkS cid 723 bcDecodeBody ∧
    chkS cid 741 [(2, ⟨.BNE .a3 .x0 (.int64 6)⟩)] ∧
    chkS cid 742 [(2, ⟨.JAL .ra (.int64 (-1036))⟩)] ∧
    chkS cid 743 [(2, ⟨.JAL .x0 (.int64 (-50))⟩)] ∧
    chkS cid 744 [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)] ∧
    chkS cid 745 [(2, ⟨.BEQ .a3 .x0 (.int64 6)⟩)] ∧
    chkS cid 746 [(2, ⟨.JAL .ra (.int64 (-1300))⟩)] ∧
    chkS cid 747 [(2, ⟨.JAL .x0 (.int64 (-58))⟩)] ∧
    chkS cid 748 [(2, ⟨.JAL .ra (.int64 (-1380))⟩)] ∧
    chkS cid 749 [(2, ⟨.JAL .x0 (.int64 (-62))⟩)] ∧
    chkS cid 750 bcEpilBody ∧ chkS cid 752 [(2, ⟨.JALR .x0 .ra (.int64 0)⟩)] := by
  rcases hcid with rfl | rfl <;> repeat' (first | apply And.intro | decide +kernel)

/-- Steps 1–4 of `bcStep_io`: fetch, check non-sentinel, decode `(dst, src1, src2, op)`, branch. -/
private theorem bcStep_decode_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp bcPtr raSaved m0 m1 m2 : BitVec 32} {ins : BcInsn}
    {s : Fin 8 → List (BitVec 32)} {Rbc R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 718)
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) :
    let pcs := ((blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)]) ++
      blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [bv32 (2 * 741)]
    ∃ (c4 : BioCoreState) (sh4 : BioSharedState) (ks4 : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec cid core₀ shared₀ clks c4 sh4 [] pcs) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 c4 sh4 ks4 ∧
      ks4.pc = (if (bv32 ins.op.code != 0#32) then pc2 744 else pcAt 0#32 (2 * 741 + 2)) ∧
      (ks4.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ∧
      ks4.data.regs.get .sp = sp - 8#32 ∧ ks4.data.regs.get .a0 = slotAddr sp ins.dst ∧
      ks4.data.regs.get .a1 = slotAddr sp ins.src1 ∧ ks4.data.regs.get .a2 = slotAddr sp ins.src2 ∧
      ks4.data.regs.get .a3 = bv32 ins.op.code ∧
      sh4.fifos = shared₀.fifos ∧ sh4.eventBits = shared₀.eventBits ∧
      sh4.filter = shared₀.filter ∧ (∀ a, a ∈ ks4.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ sh4 := by
  intro pcs
  obtain ⟨_, cHead, cBlt, cDec, cBne, _⟩ := c23_bcRun_chks cid hcid
  have hsp4Al : isAligned .W32 (sp - 4#32) = true := by
    rw [← sp8_4 sp]
    exact isAligned_w32_add (sp8_al hspAl) 4 (by decide)
  let hw32 := ins.encode.signExtend 32
  have ⟨hNotLt, hDstB, hS1B, hS2B, hOpB⟩ := bcInsn_decode_bits ins
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cHead (P := fun ms =>
      ms.pc = pc2 721 ∧ ms.data.dmem = ks₀.data.dmem ∧
      ms.data.regs = (ks₀.data.regs.set .a5 bcPtr).set .a3 hw32) (by
      unfold bcHeadBody
      refine sl_lw_at (v := bcPtr) (by rw [hsp, sp8_4]) (by ec_m ks₀.data.dmem) hsp4Al ?_
      rintro _ rfl
      refine sl_lh_at (v := ins.encode) (by rget_simp; simp) (by ec_m ks₀.data.dmem) hbcAl ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, rfl⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
    step_pureBlt hR1 (hdm1 ▸ hlocal₀) hpc1 cBlt (tgtOff := 2 * 750) (by decide) (by decide)
  have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
  have hpc2' : ks2.pc = pc2 723 := by
    rw [hpc2, hr1]
    rget_simp
    rw [hNotLt]
    exact pcAt_eq_bc rfl
  have hdm20 : ks2.data.dmem = ks₀.data.dmem := (congrArg MachineData.dmem hd2).trans hdm1
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, ha0_3, ha1_3, ha2_3, ha3_3⟩, hdom3, hoff3⟩ :=
    step_pureSL hR2 (hdm20 ▸ hlocal₀) hpc2' cDec (P := fun ms =>
      ms.pc = pc2 741 ∧
      (ms.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ∧
      ms.data.regs.get .sp = sp - 8#32 ∧ ms.data.regs.get .a0 = slotAddr sp ins.dst ∧
      ms.data.regs.get .a1 = slotAddr sp ins.src1 ∧ ms.data.regs.get .a2 = slotAddr sp ins.src2 ∧
      ms.data.regs.get .a3 = bv32 ins.op.code) (by
      unfold bcDecodeBody
      have hsp_2 : ks2.data.regs.get .sp = sp - 8#32 := by rw [hd2, hr1]; rget_simp; exact hsp
      have ha5_2 : ks2.data.regs.get .a5 = bcPtr := by rw [hd2, hr1]; rget_simp
      have ha3_2 : ks2.data.regs.get .a3 = hw32 := by rw [hd2, hr1]; rget_simp
      refine sl_addi (v := bcPtr + 2#32) (by rw [ha5_2]; rfl) ?_
      rintro _ rfl
      refine sl_sw_at (old := bcPtr) (v := bcPtr + 2#32) (by rget_simp; rw [hsp_2, sp8_4])
        (by rget_simp) (by rw [hdm20]; ecancel) hsp4Al fun d1 hd1 => ?_
      refine sl_addi (v := sp) (by rget_simp; rw [hsp_2, sp8_8]) ?_
      rintro _ rfl
      refine sl_srli (v := hw32 >>> 3) (by decide) (by rget_simp; rw [ha3_2]; rfl) ?_
      rintro _ rfl
      refine sl_andi (v := bv32 (32 * ins.dst.val)) (by rget_simp; exact hDstB) ?_
      rintro _ rfl
      refine sl_add (v := slotAddr sp ins.dst) (by rget_simp; rw [slotAddr_eq, BitVec.add_comm]) ?_
      rintro _ rfl
      refine sl_slli (v := hw32 <<< 1) (by decide) (by rget_simp; rw [ha3_2]) ?_
      rintro _ rfl
      refine sl_andi (v := bv32 (32 * ins.src1.val)) (by rget_simp; exact hS1B) ?_
      rintro _ rfl
      refine sl_add (v := slotAddr sp ins.src1) (by rget_simp; rw [slotAddr_eq, BitVec.add_comm]) ?_
      rintro _ rfl
      refine sl_andi (v := hw32 &&& 15#32) (by rget_simp; rw [ha3_2]; rfl) ?_
      rintro _ rfl
      refine sl_slli (v := bv32 (32 * ins.src2.val)) (by decide) (by rget_simp; exact hS2B) ?_
      rintro _ rfl
      refine sl_add (v := slotAddr sp ins.src2) (by rget_simp; rw [slotAddr_eq, BitVec.add_comm]) ?_
      rintro _ rfl
      refine sl_srli (v := bv32 ins.op.code) (by decide) (by rget_simp; rw [ha3_2]; exact hOpB) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, by ecancel, by rget_simp; exact hsp_2,
        by rget_simp, by rget_simp, by rget_simp, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureBne hR3 (bioLocalSramDom_of_iff (hdm20 ▸ hlocal₀) hdom3) hpc3 cBne
      (tgtOff := 2 * 744) (by decide) (by decide)
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have htr04 := bioOffDmemPreserved_trans'' (fun a => by rw [hdom3 a, hdm20])
    (by rw [hsh3fl, hsh2fl, hsh1fl])
    (bioOff_eq hdm20 (hsh2fl.trans hsh1fl) (bioOff_eq hdm1 hsh1fl hoff1 hoff2) hoff3) hoff4
  exact ⟨c4, sh4, ks4,
    coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE1 hE2) hE3) hE4,
    hR4, by rw [hpc4, ha3_3, RegFile.get_x0], by rw [hd4]; exact hdm3,
    by rw [hd4]; exact hsp3, by rw [hd4]; exact ha0_3, by rw [hd4]; exact ha1_3,
    by rw [hd4]; exact ha2_3, by rw [hd4]; exact ha3_3,
    by rw [hsh4f, hsh3f, hsh2f, hsh1f], by rw [hsh4e, hsh3e, hsh2e, hsh1e],
    by rw [hsh4fl, hsh3fl, hsh2fl, hsh1fl], fun a => by rw [hd4, hdom3 a, hdm20], htr04⟩

/-- Single non-sentinel iteration of `run_bc` (`0x059c .. 0x059c`). -/
private theorem bcStep_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3)
    {sp bcPtr raSaved m0 m1 m2 : BitVec 32} {ins : BcInsn}
    {s : Fin 8 → List (BitVec 32)} {Rbc R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 718)
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32) (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (res : List (BitVec 32)) (m0' m1' m2' : BitVec 32) (rawOps : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length =
          (blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
           blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' rawOps
          (blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
           blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 718 ∧ res.length = 8 ∧
      evalWords32 res % p256 = (evalBcInsnMod ins (fun j => evalWords32 (s j) % p256)) ins.dst ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      (ks'.data.dmem =⋆ Slots8 sp (slotsUpdate s ins.dst res) ⋆
        Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆ Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆
        Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨_, _, _, _, _, cJalMul, cJMul, cSub1, cBeq, cJalSub, cJSub, cJalAdd, cJAdd, _⟩ :=
    c23_bcRun_chks cid hcid
  have ⟨hsp'12, hsp'8', hsp'4'⟩ := sp8_sub sp
  obtain ⟨c4, sh4, ks4, hE14, hR4, hpc4, hdm4, hsp4, ha0_4, ha1_4, ha2_4, ha3_4,
      hsh4f, hsh4e, hfl4, hdom4, htr04⟩ :=
    bcStep_decode_io hcid hrel₀ hlocal₀ hpc₀ hspAl hbcAl hsp hmem
  have hloc4 := bioLocalSramDom_of_iff hlocal₀ hdom4
  have hdm3' : ks4.data.dmem =⋆ WordsAt (slotAddr sp ins.dst) (s ins.dst) ⋆
      Eq ((UInt32.ofBitVec m0).At ((sp - 8#32) - 12#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At ((sp - 8#32) - 8#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At ((sp - 8#32) - 4#32)) ⋆
      (Slots8Except sp s ins.dst ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) := by
    rw [slots8_focus sp s ins.dst] at hdm4
    rw [hsp'12, hsp'8', hsp'4']
    ecancel
  have hR_tail := slots8_frameRead8 sp s hsLen
    (Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ins.dst
  have hR_add := slots8_frameRead8 sp s hsLen
    (Eq ((UInt32.ofBitVec m0).At ((sp - 8#32) - 12#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At ((sp - 8#32) - 8#32)) ⋆
      Eq ((UInt32.ofBitVec m2).At ((sp - 8#32) - 4#32)) ⋆
      Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
      Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R) ins.dst
  cases hop : ins.op
  · obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4 hloc4 (by rw [hpc4, hop]; exact pcAt_eq_bc rfl) cJalMul (tgtOff := 2 * 224)
        (by decide) (by decide)
    have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
    obtain ⟨c6, sh6, ks6, res, _, hE6, hR6, hpc6, hresL, _, _, hresMod, hdm6, _, hsp6, _,
      hf6, hf6o, hev6, hfl6, hdom6, hoff6⟩ :=
      feMul_io (ra := 0#32 + bv32 (2 * 742 + 2)) hcid hR5 (hdm5 ▸ hloc4) hpc5 (sp8_al hspAl)
        (slotAddr_aligned hspAl ins.dst) (slotAddr_aligned hspAl ins.src1)
        (slotAddr_aligned hspAl ins.src2) (hslotNe0 ins.src1) (by decide) (hsLen ins.dst)
        (hsLen ins.src1) (hsLen ins.src2) (by rw [hr5]; rget_simp; exact hsp4)
        (by rw [hr5]; rget_simp; exact ha0_4) (by rw [hr5]; rget_simp; exact ha1_4)
        (by rw [hr5]; rget_simp; exact ha2_4) (by rw [hr5]; rget_simp; decide)
        (by rw [hdm5]; ecancel) (hR_tail ins.src1) (hR_tail ins.src2)
        (by rw [hsh5f, hsh4f]; exact hfEmpty)
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
      step_pureJal hR6 (bioLocalSramDom_of_iff (hdm5 ▸ hloc4) hdom6)
        (by rw [hpc6]; exact pcAt_eq_bc rfl) cJMul (tgtOff := 2 * 718) (by decide) (by decide)
    have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
    rw [RegFile.set_x0] at hr7
    have hPcs : ((((blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)]) ++
        blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [bv32 (2 * 741)]) ++
        [bv32 (2 * 742)] ++ feMulPcs) ++ [bv32 (2 * 743)] =
        blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs .mul := by
      simp only [bcOpPcs, List.append_assoc, List.cons_append, List.nil_append]
    rw [hsp'12, hsp'8', hsp'4'] at hdm6
    have hoff57 := bioOffDmemPreserved_trans'' (fun a => by rw [hdom6 a, hdm5, hdom4 a])
      (by rw [hfl6, hsh5fl, hfl4])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm5, hdom4 a]) (hsh5fl.trans hfl4)
        (bioOffDmemPreserved_trans'' hdom4 hfl4 htr04 hoff5) hoff6) hoff7
    refine ⟨c7, sh7, ks7, res, _, _, _, _, fun clks hlen =>
      coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilL
        (coreIoExec_chain_nilR hE14 hE5) hE6) hE7 clks (by rw [hPcs]; exact hlen)) hPcs,
      hR7, hpc7, hresL,
      by simp only [evalBcInsnMod, hop, ↓reduceIte, hresMod]; exact (montMul_mod_eq _ _).symm,
      by rw [hr7]; exact hsp6, by rw [hdm7, ← slots8_update_eq]; ecancel, hsh7f ▸ hf6,
      fun f hf => by rw [hsh7f, hf6o f hf, hsh5f, hsh4f],
      by rw [hsh7e, hev6, hsh5e, hsh4e], by rw [hsh7fl, hfl6, hsh5fl, hfl4],
      fun a => by rw [hdm7, hdom6 a, hdm5, hdom4 a], hoff57⟩
  · obtain ⟨c4b, sh4b, ks4b, hE4b, hR4b, ⟨hpc4b, hdm4b, hr4b⟩, _, hoff4b⟩ :=
      step_pureSL hR4 hloc4 (by rw [hpc4, hop]; rfl) cSub1 (P := fun ms =>
        ms.pc = pc2 745 ∧ ms.data.dmem = ks4.data.dmem ∧ ms.data.regs = ks4.data.regs.set .a3 0#32)
        (by
          refine sl_addi (v := 0#32) (by rw [ha3_4, hop]; rfl) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, rfl⟩, by sl_pcs⟩)
    have ⟨hsh4bf, hsh4be, hsh4bfl⟩ := coreIoExec_comm_nil hE4b
    obtain ⟨c4c, sh4c, ks4c, hE4c, hR4c, hpc4c, hd4c, _, hoff4c⟩ :=
      step_pureBeq hR4b (hdm4b ▸ hloc4) hpc4b cBeq (tgtOff := 2 * 748) (by decide) (by decide)
    have ⟨hsh4cf, hsh4ce, hsh4cfl⟩ := coreIoExec_comm_nil hE4c
    have hdm4c4 : ks4c.data.dmem = ks4.data.dmem := (congrArg MachineData.dmem hd4c).trans hdm4b
    obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4c (hdm4c4 ▸ hloc4) (by rw [hpc4c, hr4b]; rget_simp; rfl) cJalAdd
        (tgtOff := 0x0074) (by decide) (by decide)
    have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
    have hdm54 : ks5.data.dmem = ks4.data.dmem := hdm5.trans hdm4c4
    obtain ⟨c6, sh6, ks6, res, hE6, hR6, hpc6, hresL, hresE, hdm6, _, hsp6, _, hdom6, hoff6⟩ :=
      feAdd_io (ra := 0#32 + bv32 (2 * 748 + 2)) (sharedFieldImg_subimage_text hcid) hR5
        (hdm54 ▸ hloc4) (by rw [hpc5]; rfl) (slotAddr_aligned hspAl ins.dst)
        (slotAddr_aligned hspAl ins.src1) (slotAddr_aligned hspAl ins.src2) (by decide)
        (hsLen ins.dst)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha0_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha1_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha2_4)
        (by rw [hr5]; rget_simp; decide) (by rw [hdm54]; ecancel)
        (hR_add ins.src1) (hR_add ins.src2)
    have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
      step_pureJal hR6 (bioLocalSramDom_of_iff (hdm54 ▸ hloc4) hdom6)
        (by rw [hpc6]; exact pcAt_eq_bc rfl) cJAdd (tgtOff := 2 * 718) (by decide) (by decide)
    have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
    rw [RegFile.set_x0] at hr7
    have hPcs : ((((((blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)]) ++
        blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [bv32 (2 * 741)]) ++
        blockPcs 0#32 (2 * 744) [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)]) ++ [bv32 (2 * 745)]) ++
        [bv32 (2 * 748)] ++ feAddPcs) ++ [bv32 (2 * 749)] =
        blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs .add := by
      simp only [bcOpPcs, blockPcs, BitVec.zero_add, List.append_assoc,
        List.cons_append, List.nil_append]
    have hoff57 := bioOffDmemPreserved_trans'' (fun a => by rw [hdom6 a, hdm54, hdom4 a])
      (by rw [hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm54, hdom4 a])
        (by rw [hsh5fl, hsh4cfl, hsh4bfl, hfl4])
        (bioOffDmemPreserved_trans'' hdom4 hfl4 htr04
          (bioOff_eq hdm4c4 (hsh4cfl.trans hsh4bfl) (bioOff_eq hdm4b hsh4bfl hoff4b hoff4c) hoff5))
        hoff6) hoff7
    refine ⟨c7, sh7, ks7, res, m0, m1, m2, [], fun clks hlen =>
      coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
        (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE14 hE4b) hE4c) hE5) hE6) hE7 clks
        (by rw [hPcs]; exact hlen)) hPcs,
      hR7, hpc7, hresL, by
        simp only [evalBcInsnMod, hop, ↓reduceIte, hresE, fpAdd_mod_eq]
        exact (feLazyAdd_spec (evalWords32_8_lt (hsLen ins.src1))
          (evalWords32_8_lt (hsLen ins.src2))).2.2.2,
      by rw [hr7, hsp6, hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact hsp4,
      by rw [hdm7, ← slots8_update_eq, ← hsp'12, ← hsp'8', ← hsp'4']; ecancel,
      by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f]; exact hfEmpty,
      fun f _ => by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f],
      by rw [hsh7e, hsh6e, hsh5e, hsh4ce, hsh4be, hsh4e],
      by rw [hsh7fl, hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4],
      fun a => by rw [hdm7, hdom6 a, hdm54, hdom4 a], hoff57⟩
  · obtain ⟨c4b, sh4b, ks4b, hE4b, hR4b, ⟨hpc4b, hdm4b, hr4b⟩, _, hoff4b⟩ :=
      step_pureSL hR4 hloc4 (by rw [hpc4, hop]; rfl) cSub1 (P := fun ms =>
        ms.pc = pc2 745 ∧ ms.data.dmem = ks4.data.dmem ∧ ms.data.regs = ks4.data.regs.set .a3 1#32)
        (by
          refine sl_addi (v := 1#32) (by rw [ha3_4, hop]; rfl) ?_
          rintro _ rfl
          exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, rfl⟩, by sl_pcs⟩)
    have ⟨hsh4bf, hsh4be, hsh4bfl⟩ := coreIoExec_comm_nil hE4b
    obtain ⟨c4c, sh4c, ks4c, hE4c, hR4c, hpc4c, hd4c, _, hoff4c⟩ :=
      step_pureBeq hR4b (hdm4b ▸ hloc4) hpc4b cBeq (tgtOff := 2 * 748) (by decide) (by decide)
    have ⟨hsh4cf, hsh4ce, hsh4cfl⟩ := coreIoExec_comm_nil hE4c
    have hdm4c4 : ks4c.data.dmem = ks4.data.dmem := (congrArg MachineData.dmem hd4c).trans hdm4b
    obtain ⟨c5, sh5, ks5, hE5, hR5, hpc5, hr5, hdm5, _, hoff5⟩ :=
      step_pureJal hR4c (hdm4c4 ▸ hloc4) (by rw [hpc4c, hr4b]; rget_simp; exact pcAt_eq_bc rfl)
        cJalSub (tgtOff := 0x00c0) (by decide) (by decide)
    have ⟨hsh5f, hsh5e, hsh5fl⟩ := coreIoExec_comm_nil hE5
    have hdm54 : ks5.data.dmem = ks4.data.dmem := hdm5.trans hdm4c4
    have hdm5' : ks5.data.dmem =⋆ WordsAt (slotAddr sp ins.dst) (s ins.dst) ⋆
        (Slots8Except sp s ins.dst ⋆ (Eq ((UInt32.ofBitVec m0).At ((sp - 8#32) - 12#32)) ⋆
          Eq ((UInt32.ofBitVec m1).At ((sp - 8#32) - 8#32)) ⋆
          Eq ((UInt32.ofBitVec m2).At ((sp - 8#32) - 4#32)) ⋆
          Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
          Eq ((UInt32.ofBitVec (bcPtr + 2#32)).At (sp - 4#32)) ⋆
          Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ Rbc ⋆ R)) := by rw [hdm54]; ecancel
    obtain ⟨c6, sh6, ks6, res, hE6, hR6, hpc6, hresL, hresE, hdm6, _, hsp6, _, hdom6, hoff6⟩ :=
      feSub_io (ra := 0#32 + bv32 (2 * 746 + 2)) (sharedFieldImg_subimage_text hcid) hR5
        (hdm54 ▸ hloc4) (by rw [hpc5]; rfl) (slotAddr_aligned hspAl ins.dst)
        (slotAddr_aligned hspAl ins.src1) (slotAddr_aligned hspAl ins.src2) (by decide)
        (hsLen ins.dst)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha0_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha1_4)
        (by rw [hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact ha2_4)
        (by rw [hr5]; rget_simp; decide) hdm5' (frameRead8_to_words8In hdm5' (hR_add ins.src1))
        (frameRead8_to_words8In hdm5' (hR_add ins.src2))
    have ⟨hsh6f, hsh6e, hsh6fl⟩ := coreIoExec_comm_nil hE6
    obtain ⟨c7, sh7, ks7, hE7, hR7, hpc7, hr7, hdm7, _, hoff7⟩ :=
      step_pureJal hR6 (bioLocalSramDom_of_iff (hdm54 ▸ hloc4) hdom6)
        (by rw [hpc6]; exact pcAt_eq_bc rfl) cJSub (tgtOff := 2 * 718) (by decide) (by decide)
    have ⟨hsh7f, hsh7e, hsh7fl⟩ := coreIoExec_comm_nil hE7
    rw [RegFile.set_x0] at hr7
    have hPcs : ((((((blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)]) ++
        blockPcs 0#32 (2 * 723) bcDecodeBody) ++ [bv32 (2 * 741)]) ++
        blockPcs 0#32 (2 * 744) [(2, ⟨.ADDI .a3 .a3 (.int64 (-1))⟩)]) ++ [bv32 (2 * 745)]) ++
        [bv32 (2 * 746)] ++ feSubPcs) ++ [bv32 (2 * 747)] =
        blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs .sub := by
      simp only [bcOpPcs, blockPcs, BitVec.zero_add, List.append_assoc,
        List.cons_append, List.nil_append]
    have hoff57 := bioOffDmemPreserved_trans'' (fun a => by rw [hdom6 a, hdm54, hdom4 a])
      (by rw [hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4])
      (bioOffDmemPreserved_trans'' (fun a => by rw [hdm54, hdom4 a])
        (by rw [hsh5fl, hsh4cfl, hsh4bfl, hfl4])
        (bioOffDmemPreserved_trans'' hdom4 hfl4 htr04
          (bioOff_eq hdm4c4 (hsh4cfl.trans hsh4bfl) (bioOff_eq hdm4b hsh4bfl hoff4b hoff4c) hoff5))
        hoff6) hoff7
    refine ⟨c7, sh7, ks7, res, m0, m1, m2, [], fun clks hlen =>
      coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR (coreIoExec_chain_nilR
        (coreIoExec_chain_nilR (coreIoExec_chain_nilR hE14 hE4b) hE4c) hE5) hE6) hE7 clks
        (by rw [hPcs]; exact hlen)) hPcs,
      hR7, hpc7, hresL, by
        simp only [evalBcInsnMod, hop, ↓reduceIte, hresE, fpSub_mod_eq]
        exact feLazySub_mod_p256 (evalWords32_8_lt (hsLen ins.src1))
          (evalWords32_8_lt (hsLen ins.src2)),
      by rw [hr7, hsp6, hr5]; rget_simp; rw [hd4c, hr4b]; rget_simp; exact hsp4,
      by rw [hdm7, ← slots8_update_eq, ← hsp'12, ← hsp'8', ← hsp'4']; ecancel,
      by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f]; exact hfEmpty,
      fun f _ => by rw [hsh7f, hsh6f, hsh5f, hsh4cf, hsh4bf, hsh4f],
      by rw [hsh7e, hsh6e, hsh5e, hsh4ce, hsh4be, hsh4e],
      by rw [hsh7fl, hsh6fl, hsh5fl, hsh4cfl, hsh4bfl, hfl4],
      fun a => by rw [hdm7, hdom6 a, hdm54, hdom4 a], hoff57⟩

/-- Recursive loop lemma for `run_bc` (`0x059c .. 0x05dc`). -/
private theorem bcLoop_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) (bc : List BcInsn)
    {sp bcPtr raSaved m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 718)
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 bcPtr = true)
    (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32) (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp - 8#32)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt bcPtr (encodeBc bc) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (m0' m1' m2' bcEnd : BitVec 32) (rawOps : List BioIoOp),
      (∀ clks : List (BitVec 30), clks.length = (bcLoopPcs bc).length →
        CoreIoExec cid core₀ shared₀ clks core' shared' rawOps (bcLoopPcs bc)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = pc2 750 ∧ (∀ j : Fin 8, (s' j).length = 8) ∧
      (∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod bc (fun k => evalWords32 (s k) % p256) j) ∧
      ks'.data.regs.get .sp = sp - 8#32 ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆ Eq ((UInt32.ofBitVec raSaved).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec bcEnd).At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt bcPtr (encodeBc bc) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  induction bc generalizing bcPtr m0 m1 m2 s R core₀ shared₀ ks₀ with
  | nil =>
    obtain ⟨_, cHead, cBlt, _⟩ := c23_bcRun_chks cid hcid
    have hsp4Al : isAligned .W32 (sp - 4#32) = true := by
      rw [← sp8_4 sp]
      exact isAligned_w32_add (sp8_al hspAl) 4 (by decide)
    have hEnc : HalfwordsAt bcPtr (encodeBc []) =
        Eq ((UInt16.ofBitVec 0xffff#16).At bcPtr) ⋆ HalfwordsAt (bcPtr + 2#32) [] := rfl
    rw [hEnc] at hmem
    obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hr1⟩, _, hoff1⟩ :=
      step_pureSL hrel₀ hlocal₀ hpc₀ cHead (P := fun ms =>
        ms.pc = pc2 721 ∧ ms.data.dmem = ks₀.data.dmem ∧
        ms.data.regs = (ks₀.data.regs.set .a5 bcPtr).set .a3 0xffffffff#32) (by
        unfold bcHeadBody
        refine sl_lw_at (v := bcPtr) (by rw [hsp, sp8_4]) (by ec_m ks₀.data.dmem) hsp4Al ?_
        rintro _ rfl
        refine sl_lh_at (v := 0xffff#16) (by rget_simp; simp) (by ec_m ks₀.data.dmem) hbcAl ?_
        rintro _ rfl
        exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, rfl⟩, by sl_pcs⟩)
    have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
    obtain ⟨c2, sh2, ks2, hE2, hR2, hpc2, hd2, _, hoff2⟩ :=
      step_pureBlt hR1 (hdm1 ▸ hlocal₀) hpc1 cBlt (tgtOff := 2 * 750) (by decide) (by decide)
    have ⟨hsh2f, hsh2e, hsh2fl⟩ := coreIoExec_comm_nil hE2
    exact ⟨c2, sh2, ks2, s, m0, m1, m2, bcPtr, [], coreIoExec_chain_nilR hE1 hE2, hR2,
      by rw [hpc2, hr1]; rget_simp; rfl, hsLen, fun _ => rfl,
      by rw [hd2, hr1]; rget_simp; exact hsp, by rw [hd2, hdm1, hEnc]; exact hmem,
      by rw [hsh2f, hsh1f]; exact hfEmpty, fun f _ => by rw [hsh2f, hsh1f],
      hsh2e.trans hsh1e, hsh2fl.trans hsh1fl, fun a => by rw [hd2, hdm1],
      bioOff_eq hdm1 hsh1fl hoff1 hoff2⟩
  | cons ins rest ih =>
    have hEnc : HalfwordsAt bcPtr (encodeBc (ins :: rest)) =
        Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ HalfwordsAt (bcPtr + 2#32) (encodeBc rest) :=
          rfl
    rw [hEnc] at hmem
    obtain ⟨c1, sh1, ks1, res, m0', m1', m2', ops1, hE1, hR1, hpc1, hresL, hresMod, hsp1, hdm1,
      hf1, hf1o, hev1, hfl1, hdom1, hoff1⟩ :=
      bcStep_io (raSaved := raSaved) (m0 := m0) (m1 := m1) (m2 := m2) (ins := ins)
        (Rbc := HalfwordsAt (bcPtr + 2#32) (encodeBc rest)) (R := R) hcid hrel₀ hlocal₀ hpc₀
        hspAl hbcAl hslotNe0 hsLen hsp (by ecancel) hfEmpty
    have hs1Len : ∀ j : Fin 8, (slotsUpdate s ins.dst res j).length = 8 := fun j => by
      dsimp only [slotsUpdate]
      split
      exact hresL
      exact hsLen j
    obtain ⟨c2, sh2, ks2, s', m0'', m1'', m2'', bcEnd, ops2, hE2, hR2, hpc2, hs'Len, hs'Mod,
      hsp2, hdm2, hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
      ih (R := Eq ((UInt16.ofBitVec ins.encode).At bcPtr) ⋆ R) hR1
        (bioLocalSramDom_of_iff hlocal₀ hdom1) hpc1 (isAligned_w16_add hbcAl 2 (by decide))
        hs1Len hsp1 (by ecancel) hf1
    have hModAll : ∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod (ins :: rest) (fun k => evalWords32 (s k) % p256) j := fun j => by
      rw [hs'Mod j]
      simp only [evalBcMod]
      congr 1
      funext k
      dsimp only [slotsUpdate, evalBcInsnMod]
      split
      · rename_i hk
        subst hk
        simpa only [evalBcInsnMod, ↓reduceIte] using hresMod
      · rfl
    have hPcs : (blockPcs 0#32 (2 * 718) bcHeadBody ++ [bv32 (2 * 721)] ++
        blockPcs 0#32 (2 * 723) bcDecodeBody ++ bcOpPcs ins.op) ++ bcLoopPcs rest =
        bcLoopPcs (ins :: rest) := by simp only [bcLoopPcs, List.append_assoc]
    exact ⟨c2, sh2, ks2, s', m0'', m1'', m2'', bcEnd, ops1 ++ ops2,
      fun clks hlen => coreIoExec_castPcs (coreIoExec_chain hE1 hE2 clks (by rw [hPcs]; exact hlen))
        hPcs,
      hR2, hpc2, hs'Len, hModAll, hsp2, by rw [hEnc]; ecancel, hf2,
      fun f hf => (hf2o f hf).trans (hf1o f hf), hev2.trans hev1, hfl2.trans hfl1,
      fun a => (hdom2 a).trans (hdom1 a), bioOffDmemPreserved_trans'' hdom1 hfl1 hoff1 hoff2⟩

/-- **Shared Core 2 & 3 `CoreIoExec` Contract for `run_bc` (`0x0590`).** -/
theorem bcRun_io {cid : CoreId} (hcid : cid = 2 ∨ cid = 3) (bc : List BcInsn)
    {sp bcOff ra r0Old r1Old m0 m1 m2 : BitVec 32}
    {s : Fin 8 → List (BitVec 32)} {R : Mem 32 → Prop}
    {core₀ : BioCoreState} {shared₀ : BioSharedState} {ks₀ : MachineState 32}
    (hrel₀ : BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core₀ shared₀ ks₀)
    (hlocal₀ : BioLocalSramDom ks₀.data.dmem) (hpc₀ : ks₀.pc = pc2 712)
    (hspAl : isAligned .W32 sp = true) (hbcAl : isAligned .W16 (bcOff + 0x1000#32) = true)
    (hraEven : ra.getLsbD 0 = false) (hslotNe0 : ∀ i : Fin 8, slotAddr sp i ≠ 0#32)
    (hsLen : ∀ j : Fin 8, (s j).length = 8)
    (hsp : ks₀.data.regs.get .sp = sp) (ha0 : ks₀.data.regs.get .a0 = bcOff)
    (hra : ks₀.data.regs.get .ra = ra)
    (hmem : ks₀.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec r0Old).At (sp - 8#32)) ⋆
      Eq ((UInt32.ofBitVec r1Old).At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
      Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
      HalfwordsAt (bcOff + 0x1000#32) (encodeBc bc) ⋆ R)
    (hfEmpty : (shared₀.fifos.get cid).entries = []) :
    ∃ (core' : BioCoreState) (shared' : BioSharedState) (ks' : MachineState 32)
      (s' : Fin 8 → List (BitVec 32)) (r0' r1' m0' m1' m2' u : BitVec 32),
      (∀ clks : List (BitVec 30), clks.length = (bcRunPcs bc).length →
        CoreIoExec cid core₀ shared₀ clks core' shared'
          [.fifoPush cid u, .fifoPop cid u] (bcRunPcs bc)) ∧
      BioKrakenRelScratch cid (c23TextBytes cid) 0#32 core' shared' ks' ∧
      ks'.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧ (∀ j : Fin 8, (s' j).length = 8) ∧
      (∀ j : Fin 8, evalWords32 (s' j) % p256 =
        evalBcMod bc (fun k => evalWords32 (s k) % p256) j) ∧
      ks'.data.regs.get .sp = sp ∧ ks'.data.regs.get .ra = ra ∧
      (ks'.data.dmem =⋆ Slots8 sp s' ⋆ Eq ((UInt32.ofBitVec r0').At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec r1').At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0').At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1').At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2').At (sp - 12#32)) ⋆
        HalfwordsAt (bcOff + 0x1000#32) (encodeBc bc) ⋆ R) ∧
      (shared'.fifos.get cid).entries = [] ∧
      (∀ f : FifoId, f ≠ cid → shared'.fifos.get f = shared₀.fifos.get f) ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.filter = shared₀.filter ∧
      (∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' := by
  obtain ⟨cProl, _, _, _, _, _, _, _, _, _, _, _, _, cEpil, cRet⟩ := c23_bcRun_chks cid hcid
  let bcPtr := bcOff + 0x1000#32
  have hsp4Al : isAligned .W32 (sp - 4#32) = true := by
    rw [← sp8_4 sp]
    exact isAligned_w32_add (sp8_al hspAl) 4 (by decide)
  obtain ⟨c1, sh1, ks1, hE1, hR1, ⟨hpc1, hdm1, hsp1⟩, hdom1, hoff1⟩ :=
    step_pureSL hrel₀ hlocal₀ hpc₀ cProl (P := fun ms =>
      ms.pc = pc2 718 ∧
      (ms.data.dmem =⋆ Slots8 sp s ⋆ Eq ((UInt32.ofBitVec ra).At (sp - 8#32)) ⋆
        Eq ((UInt32.ofBitVec bcPtr).At (sp - 4#32)) ⋆ Eq ((UInt32.ofBitVec m0).At (sp - 20#32)) ⋆
        Eq ((UInt32.ofBitVec m1).At (sp - 16#32)) ⋆ Eq ((UInt32.ofBitVec m2).At (sp - 12#32)) ⋆
        HalfwordsAt bcPtr (encodeBc bc) ⋆ R) ∧ ms.data.regs.get .sp = sp - 8#32) (by
      unfold bcProlBody
      refine sl_lui (v := 0x1000#32) rfl ?_
      rintro _ rfl
      refine sl_add (v := bcPtr) (by rget_simp; rw [ha0]) ?_
      rintro _ rfl
      refine sl_addi (v := sp - 8#32) (by rget_simp; rw [hsp, BitVec.sub_eq_add_neg]; rfl) ?_
      rintro _ rfl
      refine sl_sw_at (old := r0Old) (v := ra) (by rget_simp; simp) (by rget_simp; exact hra)
        (by ec_m ks₀.data.dmem) (sp8_al hspAl) fun d1 hd1 => ?_
      refine sl_sw_at (old := r1Old) (v := bcPtr) (by rget_simp; exact sp8_4 sp) (by rget_simp)
        (by ec_m d1) hsp4Al fun d2 hd2 => ?_
      refine sl_addi (v := 0#32) (by rget_simp; rfl) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, by dsimp only [bcPtr] at hd2 ⊢; ec_m d2,
        by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh1f, hsh1e, hsh1fl⟩ := coreIoExec_comm_nil hE1
  have hloc1 := bioLocalSramDom_of_iff hlocal₀ hdom1
  obtain ⟨c2, sh2, ks2, s', m0', m1', m2', bcEnd, _, hE2, hR2, hpc2, hs'Len, hs'Mod,
    hsp2, hdm2, hf2, hf2o, hev2, hfl2, hdom2, hoff2⟩ :=
    bcLoop_io hcid bc hR1 hloc1 hpc1 hspAl hbcAl hslotNe0 hsLen hsp1 hdm1 (hsh1f ▸ hfEmpty)
  have hloc2 := bioLocalSramDom_of_iff hloc1 hdom2
  obtain ⟨c3, sh3, ks3, hE3, hR3, ⟨hpc3, hdm3, hsp3, hra3⟩, _, hoff3⟩ :=
    step_pureSL hR2 hloc2 hpc2 cEpil (P := fun ms =>
      ms.pc = pc2 752 ∧ ms.data.dmem = ks2.data.dmem ∧
      ms.data.regs.get .sp = sp ∧ ms.data.regs.get .ra = ra) (by
      unfold bcEpilBody
      refine sl_lw_at (v := ra) (by rw [hsp2]; simp) (by ec_m ks2.data.dmem) (sp8_al hspAl) ?_
      rintro _ rfl
      refine sl_addi (v := sp) (by rget_simp; rw [hsp2, sp8_8]) ?_
      rintro _ rfl
      exact execStraightLineCT_nil ⟨⟨pcAt_eq_bc rfl, rfl, by rget_simp, by rget_simp⟩, by sl_pcs⟩)
  have ⟨hsh3f, hsh3e, hsh3fl⟩ := coreIoExec_comm_nil hE3
  obtain ⟨c4, sh4, ks4, hE4, hR4, hpc4, hd4, _, hoff4⟩ :=
    step_pureJr hR3 (hdm3 ▸ hloc2) hpc3 cRet hra3 hraEven
  have ⟨hsh4f, hsh4e, hsh4fl⟩ := coreIoExec_comm_nil hE4
  have hPcs : ((blockPcs 0#32 (2 * 712) bcProlBody ++ bcLoopPcs bc) ++
      blockPcs 0#32 (2 * 750) bcEpilBody) ++ [bv32 (2 * 752)] = bcRunPcs bc := by
    simp only [bcRunPcs, List.append_assoc]
  have hf4 : (sh4.fifos.get cid).entries = [] := by
    rw [hsh4f, hsh3f]
    exact hf2
  have hf4o : ∀ f : FifoId, f ≠ cid → sh4.fifos.get f = shared₀.fifos.get f := fun f hf => by
    rw [hsh4f, hsh3f, hf2o f hf, hsh1f]
  have hev4 : sh4.eventBits = shared₀.eventBits := by rw [hsh4e, hsh3e, hev2, hsh1e]
  have hfl4 : sh4.filter = shared₀.filter := by rw [hsh4fl, hsh3fl, hfl2, hsh1fl]
  have hoffAll := bioOffDmemPreserved_trans'' (fun a => by rw [hdm3, hdom2 a, hdom1 a])
    (by rw [hsh3fl, hfl2, hsh1fl])
    (bioOffDmemPreserved_trans'' (fun a => (hdom2 a).trans (hdom1 a)) (hfl2.trans hsh1fl)
      (bioOffDmemPreserved_trans'' hdom1 hsh1fl hoff1 hoff2) hoff3) hoff4
  exact ⟨c4, sh4, ks4, s', ra, bcEnd, m0', m1', m2', (sh4.fifos.get cid).lastRead,
    fun clks hlen => coreIoExec_collapse_privFifo
      (coreIoExec_castPcs (coreIoExec_chain_nilR (coreIoExec_chain_nilR
        (coreIoExec_chain_nilL hE1 hE2) hE3) hE4 clks (by rw [hPcs]; exact hlen)) hPcs)
      hfEmpty hf4 hf4o hev4 hfl4,
    hR4, hpc4, hs'Len, hs'Mod, by rw [hd4]; exact hsp3, by rw [hd4]; exact hra3,
    by rw [hd4, hdm3]; exact hdm2, hf4, hf4o, hev4, hfl4,
    fun a => by rw [hd4, hdm3, hdom2 a, hdom1 a], hoffAll⟩

/-! ## 5. Exact `.rodata` Curve Bytecode Programs & `P256CurveMath` Links -/

noncomputable def bcDblProg : List BcInsn :=
  [ ⟨.add, 4, 1, 1⟩, ⟨.mul, 5, 4, 4⟩, ⟨.mul, 4, 4, 5⟩, ⟨.mul, 1, 4, 1⟩
  , ⟨.mul, 3, 4, 3⟩, ⟨.mul, 6, 0, 5⟩, ⟨.add, 7, 0, 2⟩, ⟨.sub, 0, 0, 2⟩
  , ⟨.mul, 2, 5, 2⟩, ⟨.add, 4, 0, 0⟩, ⟨.add, 4, 4, 0⟩, ⟨.mul, 7, 7, 4⟩
  , ⟨.mul, 0, 7, 7⟩, ⟨.sub, 0, 0, 6⟩, ⟨.sub, 0, 0, 6⟩, ⟨.sub, 4, 6, 0⟩
  , ⟨.mul, 4, 7, 4⟩, ⟨.sub, 1, 4, 1⟩ ]

noncomputable def bcMmaddProg : List BcInsn :=
  [ ⟨.sub, 6, 4, 0⟩, ⟨.sub, 7, 5, 1⟩, ⟨.mul, 2, 6, 6⟩, ⟨.mul, 3, 6, 2⟩
  , ⟨.mul, 6, 0, 2⟩, ⟨.mul, 0, 7, 7⟩, ⟨.sub, 0, 0, 3⟩, ⟨.sub, 0, 0, 6⟩
  , ⟨.sub, 0, 0, 6⟩, ⟨.sub, 4, 6, 0⟩, ⟨.mul, 4, 7, 4⟩, ⟨.mul, 6, 1, 3⟩
  , ⟨.sub, 1, 4, 6⟩ ]

noncomputable def bcE8C2RProg : List BcInsn :=
  [ ⟨.mul, 4, 4, 2⟩, ⟨.sub, 6, 6, 7⟩, ⟨.mul, 6, 6, 6⟩ ]

noncomputable def bcDblXzzProg : List BcInsn :=
  [ ⟨.add, 4, 1, 1⟩, ⟨.mul, 5, 4, 4⟩, ⟨.mul, 6, 0, 5⟩, ⟨.sub, 4, 0, 2⟩
  , ⟨.add, 1, 0, 2⟩, ⟨.mul, 4, 4, 1⟩, ⟨.add, 1, 4, 4⟩, ⟨.add, 4, 4, 1⟩
  , ⟨.mul, 0, 4, 4⟩, ⟨.sub, 0, 0, 6⟩, ⟨.sub, 0, 0, 6⟩, ⟨.mul, 1, 5, 2⟩ ]

noncomputable def bcXyzzAddProg : List BcInsn :=
  [ ⟨.mul, 0, 0, 6⟩, ⟨.mul, 4, 4, 2⟩, ⟨.mul, 1, 1, 7⟩, ⟨.mul, 5, 5, 3⟩
  , ⟨.mul, 2, 2, 6⟩, ⟨.mul, 3, 3, 7⟩, ⟨.sub, 4, 4, 0⟩, ⟨.sub, 5, 5, 1⟩
  , ⟨.mul, 6, 4, 4⟩, ⟨.mul, 7, 4, 6⟩, ⟨.mul, 2, 2, 6⟩, ⟨.mul, 3, 3, 7⟩
  , ⟨.mul, 6, 0, 6⟩, ⟨.mul, 0, 5, 5⟩, ⟨.sub, 0, 0, 7⟩, ⟨.sub, 0, 0, 6⟩
  , ⟨.sub, 0, 0, 6⟩, ⟨.sub, 4, 6, 0⟩, ⟨.mul, 4, 5, 4⟩, ⟨.mul, 1, 1, 7⟩
  , ⟨.sub, 1, 4, 1⟩ ]

theorem c2_bcDbl_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1280).take 19 = encodeBc bcDblProg := by
  decide +kernel
theorem c2_bcMmadd_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1299).take 14 = encodeBc bcMmaddProg := by
  decide +kernel
theorem c2_bcE8C2R_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1313).take 4 = encodeBc bcE8C2RProg := by
  decide +kernel
theorem c2_bcDblXzz_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1317).take 13 = encodeBc bcDblXzzProg := by
  decide +kernel
theorem c2_bcXyzzAdd_matches :
    ((wordsToHalfwords (c23ImemWords 2)).drop 1330).take 22 = encodeBc bcXyzzAddProg := by
  decide +kernel
theorem c3_bcDbl_matches :
    ((wordsToHalfwords (c23ImemWords 3)).drop 1318).take 19 = encodeBc bcDblProg := by
  decide +kernel
theorem c3_bcMmadd_matches :
    ((wordsToHalfwords (c23ImemWords 3)).drop 1337).take 14 = encodeBc bcMmaddProg := by
  decide +kernel

theorem evalBcMod_bcDbl (v : Fin 8 → Nat) :
    let out := evalBcMod bcDblProg v
    let P : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let Q := xyzzDblMont P
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, bcDblProg, evalBcInsnMod, xyzzDblMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpAdd_mod_eq, fpSub_mod_eq, fpSub_fpSub_eq,
    montMul_fpAdd3, montMul_mod_left, montMul_mod_right, and_self]

theorem evalBcMod_bcXyzzAdd (v : Fin 8 → Nat) :
    let out := evalBcMod bcXyzzAddProg v
    let P1 : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let P2 : XyzzPt := ⟨v 4 % p256, v 5 % p256, v 6 % p256, v 7 % p256⟩
    let Q := xyzzAddMont P1 P2
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, bcXyzzAddProg, evalBcInsnMod, xyzzAddMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpSub_fpSub_eq, montMul_mod_eq, and_self]

theorem evalBcMod_bcDblXzz (v : Fin 8 → Nat) :
    let out := evalBcMod bcDblXzzProg v
    let P : XyzzPt := ⟨v 0 % p256, v 1 % p256, v 2 % p256, v 3 % p256⟩
    let Q := xyzzDblMont P
    out 0 = Q.X ∧ out 1 = Q.ZZ := by
  dsimp only [evalBcMod, bcDblXzzProg, evalBcInsnMod, xyzzDblMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpAdd_mod_eq, fpSub_mod_eq, fpSub_fpSub_eq,
    montMul_mod_left, montMul_mod_right]
  have hcomm : montMul (fpSub (v 0) (v 2)) (fpAdd (v 0) (v 2)) =
      montMul (fpAdd (v 0) (v 2)) (fpSub (v 0) (v 2)) := by
    change (fpSub (v 0) (v 2) * fpAdd (v 0) (v 2) * p256RInv) % p256 =
      (fpAdd (v 0) (v 2) * fpSub (v 0) (v 2) * p256RInv) % p256
    rw [Nat.mul_comm (fpSub (v 0) (v 2))]
  have haddC : ∀ x, fpAdd x (fpAdd x x) = fpAdd (fpAdd x x) x := fun x => by
    unfold fpAdd
    rw [Nat.add_comm]
  rw [hcomm, haddC]
  exact ⟨rfl, trivial⟩

theorem evalBcMod_bcE8C2R (v : Fin 8 → Nat) :
    let out := evalBcMod bcE8C2RProg v
    out 4 = montMul (v 4 % p256) (v 2 % p256) ∧
    out 6 = montSqr (fpSub (v 6 % p256) (v 7 % p256)) := by
  dsimp only [evalBcMod, bcE8C2RProg, evalBcInsnMod]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, montMul_mod_eq, fpSub_mod_eq, and_self]

/-- Montgomery-domain `xyzzMmadd` (Step-0 affine + affine -> XYZZ). -/
noncomputable def xyzzMmaddMont (x1 y1 x2 y2 : Nat) : XyzzPt :=
  let h := fpSub x2 x1; let r := fpSub y2 y1
  let hh := montSqr h; let hhh := montMul h hh; let q := montMul x1 hh
  let x3 := fpSub (fpSub (montSqr r) hhh) (fpAdd q q)
  let y3 := fpSub (montMul r (fpSub q x3)) (montMul y1 hhh)
  ⟨x3, y3, hh, hhh⟩

theorem evalBcMod_bcMmadd (v : Fin 8 → Nat) :
    let out := evalBcMod bcMmaddProg v
    let Q := xyzzMmaddMont (v 0 % p256) (v 1 % p256) (v 4 % p256) (v 5 % p256)
    out 0 = Q.X ∧ out 1 = Q.Y ∧ out 2 = Q.ZZ ∧ out 3 = Q.ZZZ := by
  dsimp only [evalBcMod, bcMmaddProg, evalBcInsnMod, xyzzMmaddMont]
  simp only [Fin.reduceEq, ↓reduceIte, montSqr_eq, fpSub_mod_eq, fpSub_fpSub_eq,
    montMul_mod_left, and_self]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa4Bio.C23
