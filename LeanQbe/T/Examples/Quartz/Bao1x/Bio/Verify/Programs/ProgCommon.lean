/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.BioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Shared Low-Level Stepping Helpers for Layer L5 BIO Firmware Proofs (`Programs.ProgCommon`)

Internal helper module shared (via private `import`) across `GpioPulseProg`,
`FifoPipelineProg`, `EventSyncProg`, and `BdmaFilterProg` to avoid duplicating local IMEM
word-fetch, `Vec4` update, `BioSystemSteps` trace, and `JAL x0` stepping lemmas.

All lemmas are `<= std3` with zero `sorry`/`native_decide`/`bv_decide` and zero `@[simp]`
attributes on interpreter/step functions.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

/-- Splitting a 32-bit word into high and low 16-bit halfwords and concatenating recovers it. -/
theorem bv32_append_halves (w : BitVec 32) :
    w.extractLsb' 16 16 ++ w.extractLsb' 0 16 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h16 : i < 16
  · simp only [h16, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb',
      Nat.zero_add, ↓reduceIte]
  · have hsub : 16 + (i - 16) = i := by omega
    simp only [h16, ↓reduceIte, BitVec.getLsbD_extractLsb',
      show i - 16 < 16 by omega, decide_true, Bool.true_and, hsub]

/-- Setting slot `i` of a `Vec4` to its current value is a no-op. -/
theorem vec4_set_get_self {α : Type} (v : Vec4 α) (i : Fin 4) :
    v.set i (v.get i) = v := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Overwriting slot `i` of a `Vec4` twice keeps only the second value. -/
theorem vec4_set_set_same {α : Type} (v : Vec4 α) (i : Fin 4) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  rcases i with ⟨n, hn⟩; cases v
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Any executable `runTrace` realizes a valid `BioSystemSteps` derivation. -/
theorem bioSystemSteps_of_runTrace (s : BioSystem) (evs : List BioEvent) :
    BioSystemSteps evs s (runTrace s evs) := by
  induction evs generalizing s with
  | nil => exact .nil s
  | cons ev rest ih => exact .cons rfl (ih (stepSystem s ev).1)

/-- Sequential composition of two `BioSystemSteps` derivations. -/
theorem bioSystemSteps_append {evs₁ evs₂ : List BioEvent} {s0 s1 s2 : BioSystem}
    (h1 : BioSystemSteps evs₁ s0 s1) (h2 : BioSystemSteps evs₂ s1 s2) :
    BioSystemSteps (evs₁ ++ evs₂) s0 s2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hstep _ ih => exact .cons hstep (ih h2)

/-- Fetching the 16-bit low halfword and full 32-bit word at word-aligned local IMEM byte
address `4 * idx` (`idx < 1024`) returns `w.extractLsb' 0 16` and `w`. -/
theorem fetch_local_word (cid : CoreId) (sh : BioSharedState)
    (idx : Nat) (w : BitVec 32) (hlt : idx < 1024)
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w) :
    bioFetchHalf cid sh (BitVec.ofNat 32 (4 * idx) &&& ~~~1#32) = w.extractLsb' 0 16 ∧
    bioFetchWord32 cid sh (BitVec.ofNat 32 (4 * idx) &&& ~~~1#32) = w := by
  have hpc_even : BitVec.ofNat 32 (4 * idx) &&& ~~~1#32 = BitVec.ofNat 32 (4 * idx) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases h0 : i = 0
    · subst h0
      have hm : (4 * idx) % 2 = 0 := by omega
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_zero, hm]; decide
    · have h1 : (1#32).getLsbD i = false := by
        have hpow : 2 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i); omega
        have hdiv : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show 1 % 2 ^ 32 = 1 from rfl, hdiv]; rfl
      simp only [hi, decide_true, h1, Bool.not_false, Bool.and_true]
  have hlt0 : (BitVec.ofNat 32 (4 * idx)).toNat < 0x1000 := by
    simp only [BitVec.toNat_ofNat]; omega
  have hlt2 : (BitVec.ofNat 32 (4 * idx) + 2#32).toNat < 0x1000 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hidx0 : (BitVec.ofNat 32 (4 * idx)).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  have hidx2 : (BitVec.ofNat 32 (4 * idx) + 2#32).extractLsb' 2 10 = BitVec.ofNat 10 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]; omega
  have hb0 : (BitVec.ofNat 32 (4 * idx)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.pow_one, Nat.one_and_eq_mod_two]
    have hm : (4 * idx % 2 ^ 32 / 2) % 2 = 0 := by omega
    simp [hm]
  have hb2 : (BitVec.ofNat 32 (4 * idx) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.one_and_eq_mod_two]
    have h2 : (4 * idx + 2) % 4294967296 / 2 % 2 = 1 := by omega
    simpa [show (2 : Nat) ^ 32 = 4294967296 from rfl,
      show 4 * idx % 4294967296 = 4 * idx by omega] using h2
  have hr0 : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx)) = w := by
    unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt0, hidx0]; exact hw
  have hr2 : bioReadWord32 cid sh (BitVec.ofNat 32 (4 * idx) + 2#32) = w := by
    unfold bioReadWord32; rw [routeAddr_localRam_of_lt_0x1000 _ _ hlt2, hidx2]; exact hw
  rw [hpc_even]; unfold bioFetchHalf bioFetchWord32 bioReadHalf
  rw [hb0, hb2, hr0, hr2]; dsimp only
  exact ⟨rfl, bv32_append_halves w⟩

/-- One-step reduction from `stepCore` to `stepCoreCleanOp` at word-aligned local IMEM address
`4 * idx` for any statically well-formed instruction word `w`. -/
theorem stepCore_eq_clean_of_word (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (idx : Nat) (w : BitVec 32) (d : DecodedBioInstr)
    (hlt : idx < 1024) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 (4 * idx))
    (hw : (sh.imems.get cid).readWord (BitVec.ofNat 10 idx) = w)
    (hdec : bioDecode (w.extractLsb' 0 16) w = some d) (hwf : bioWellFormedInstr d = true) :
    stepCore cid c sh env = stepCoreCleanOp cid c sh env d.instr.op d.size := by
  have ⟨hfh, hfw⟩ := fetch_local_word cid sh idx w hlt hw
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc, hfh, hfw]; exact hdec
  exact stepCore_eq_clean_of_wellFormed cid c sh env hnt hnp hdec' hwf

/-- Clean stepping lemma for unconditional PC-relative jump `JAL x0, ofs` (`j label`). -/
theorem stepCoreCleanOp_jal_x0 (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env : BioCoreEnv) (ofs : Int64) (sz : Nat) :
    let pc32 := core.pc &&& ~~~1#32
    let tgt32 := (pc32 + ofs.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid core shared env (.JAL .x0 (.int64 ofs)) sz =
      ({ core with pc := tgt32 }, shared, .stepped) := by
  unfold stepCoreCleanOp
  have hrb : checkArchReadBlock core shared (.JAL .x0 (.int64 ofs)) = none := by
    unfold checkArchReadBlock archFifoRdMask archEventRd; dsimp only [opSrcRegs]; rfl
  rw [hrb, show archFifoRdMask (.JAL .x0 (.int64 ofs)) = 0#4 from rfl,
      show popMaskedFifos shared 0#4 = shared from rfl,
      show opArchRd (.JAL .x0 (.int64 ofs)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget,
    MachineData.setReg, evalBioEffects]
  have hadd :
      (Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) + ofs).toBitVec.setWidth 32 =
        (core.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hlo : ∀ (u v : BitVec 64), (u + v).setWidth 32 = u.setWidth 32 + v.setWidth 32 := by
      intro u v; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
      have hdiv : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, rfl⟩
      rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod]
    have hsw := congrArg (fun z => z.getLsbD i)
      (hlo ((core.pc &&& ~~~1#32).setWidth 64) ofs.toBitVec)
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at hsw
    rw [hsw]
    have hsw2 : ((core.pc &&& ~~~1#32).setWidth 64).setWidth 32 = core.pc &&& ~~~1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    rw [hsw2]
  have hpc :
      (Int64.ofBitVec ((((Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) +
        ofs).toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&& ~~~1#32 =
      ((core.pc &&& ~~~1#32) + ofs.toBitVec.setWidth 32) &&& ~~~1#32 := by
    rw [hadd]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]
  rw [hpc]

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Programs
