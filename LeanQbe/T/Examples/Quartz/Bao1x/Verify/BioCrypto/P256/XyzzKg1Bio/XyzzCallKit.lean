/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.SubrGetCol
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.P256CurveMath
import Kraken.RISCV.Regs

/-!
# Composable Field-Call & Stack-Slot Combinators (`XyzzKg1Bio.XyzzCallKit`)

Shared combinators used across `SubrXyzzDbl`, `SubrXyzzMadd`, and `MainPhase1`:
1. `xyzz_seq_exec`, `xyzz_one_exec`, `xyzz_setup_and_jal`, `xyzz_exec_ret`.
2. `slotMod`, `stackXyzzPt`, `feLazyAdd/Sub/Mul/CnegP` mod-`p256` bridges, and `toFpD` ring bridge.
3. Six single-call combinators (`xyzz_call_feAdd`, `xyzz_call_feSub`, `xyzz_call_feSqr`,
   `xyzz_call_feMulIp`, `xyzz_call_feMul`,
     `xyzz_call_feCnegP`) bundling setup + `jal` + field call +
   `slotMod` update + frame + FIFO invariants into one concise theorem application.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Composable `XyzzExec` Sequencing & `slotMod` Algebra -/

/-- Sequence two fixed-length `XyzzExec` theorems without manual list slicing. -/
theorem xyzz_seq_exec {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
    {n₁ n₂ : Nat} {ops₁ ops₂ : List BioIoOp} {pcs₁ pcs₂ : List (BitVec 32)}
    (h₁ : ∀ clks : List (BitVec 30), clks.length = n₁ → XyzzExec c₀ sh₀ clks c₁ sh₁ ops₁ pcs₁)
    (h₂ : ∀ clks : List (BitVec 30), clks.length = n₂ → XyzzExec c₁ sh₁ clks c₂ sh₂ ops₂ pcs₂) :
    ∀ clks : List (BitVec 30), clks.length = n₁ + n₂ →
      XyzzExec c₀ sh₀ clks c₂ sh₂ (ops₁ ++ ops₂) (pcs₁ ++ pcs₂) := by
  intro clks hcl
  have hsp : clks = clks.take n₁ ++ clks.drop n₁ := (List.take_append_drop n₁ clks).symm
  rw [hsp]
  exact (h₁ (clks.take n₁) (by simp [hcl])).trans (h₂ (clks.drop n₁) (by simp [hcl]))

/-- Lift a single-clock `XyzzExec` step to the `clks.length = 1` form. -/
theorem xyzz_one_exec {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : ∀ clk : BitVec 30, XyzzExec c₀ sh₀ [clk] c₁ sh₁ ops pcs) :
    ∀ clks : List (BitVec 30), clks.length = 1 → XyzzExec c₀ sh₀ clks c₁ sh₁ ops pcs := by
  intro clks hcl
  match clks, hcl with
  | [k], _ => exact h k

/-- Mod-`p256` value of an 8-word stack slot `slot` (`4 * slot` bytes from `sp = 0xEFC`). -/
noncomputable def slotMod (st : Fin 65 → BitVec 32) (slot : Nat) (h : slot + 8 ≤ 65) : Nat :=
  evalStack8 st slot h % p256

/-- Extract the canonical mod-`p256` `XyzzPt` from stack slots `(0, 8, 16, 24)`. -/
noncomputable def stackXyzzPt (st : Fin 65 → BitVec 32) : XyzzPt :=
  ⟨slotMod st 0 (by omega), slotMod st 8 (by omega),
   slotMod st 16 (by omega), slotMod st 24 (by omega)⟩

theorem p256_pos' : 0 < p256 := by decide

theorem slotMod_lt (st : Fin 65 → BitVec 32) (slot : Nat) (h : slot + 8 ≤ 65) :
    slotMod st slot h < p256 :=
  Nat.mod_lt _ p256_pos'

theorem slotMod_write_same (st : Fin 65 → BitVec 32) (dst : Nat) (hdst : dst + 8 ≤ 65)
    (ws : List (BitVec 32)) (hws : ws.length = 8) :
    slotMod (stackWriteSlice st dst ws) dst hdst = evalWords32 ws % p256 := by
  unfold slotMod evalStack8
  rw [stackSlice_writeSlice_same st dst 8 ws hdst hws]

theorem slotMod_write_disj (st : Fin 65 → BitVec 32) (dst s : Nat)
    (_hdst : dst + 8 ≤ 65) (hs : s + 8 ≤ 65) (hdisj : dst + 8 ≤ s ∨ s + 8 ≤ dst)
    (ws : List (BitVec 32)) (hws : ws.length = 8) :
    slotMod (stackWriteSlice st dst ws) s hs = slotMod st s hs := by
  unfold slotMod evalStack8
  rw [stackSlice_writeSlice_disj st dst s 8 ws hs (by rw [hws]; omega)]

theorem stackWriteSlice_hi_eq (st : Fin 65 → BitVec 32) (dst : Nat) (ws : List (BitVec 32))
    (hws : ws.length = 8) (hdst : dst + 8 ≤ 56) (i : Fin 65) (hi : 56 ≤ i.val) :
    stackWriteSlice st dst ws i = st i := by
  unfold stackWriteSlice
  have hno : ¬ (dst ≤ i.val ∧ i.val < dst + ws.length) := by omega
  simp [hno]

theorem feLazyAdd_mod_eq_fpAdd {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    feLazyAdd a b % p256 = fpAdd (a % p256) (b % p256) := by
  rw [(feLazyAdd_spec ha hb).2.2.2]
  unfold fpAdd
  simp only [Nat.add_mod, Nat.mod_mod]

theorem feLazySub_mod_eq_fpSub {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    feLazySub a b % p256 = fpSub (a % p256) (b % p256) := by
  have heq := (feLazySub_spec ha hb).2.2.1
  have h1 : (feLazySub a b + b) % p256 = a % p256 := by
    rw [heq, Nat.add_mul_mod_self_right]
  have hbLt : b % p256 < p256 := Nat.mod_lt _ p256_pos'
  unfold fpSub; simp only [Nat.mod_mod]
  rw [← h1, Nat.add_mod (feLazySub a b), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hbLt), Nat.add_mod_right, Nat.mod_mod]

theorem feLazyMul_mod_eq_montMul {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    feLazyMul a b % p256 = montMul (a % p256) (b % p256) := by
  rw [(feLazyMul_spec ha hb).2]
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
  simp only [Nat.mul_mod, Nat.mod_mod]

theorem feLazyMul_mod_eq_montSqr {a : Nat} (ha : a < 2 ^ 256) :
    feLazyMul a a % p256 = montSqr (a % p256) :=
  feLazyMul_mod_eq_montMul ha ha

theorem feCnegP_mod_eq {a : Nat} (ha : a < p256) (neg : Bool) :
    feCnegP a neg % p256 = if neg then fpOpp a else a := by
  cases neg
  · simp [feCnegP, Nat.mod_eq_of_lt ha]
  · simp only [feCnegP, ↓reduceIte, fpOpp]
    rw [Nat.mod_eq_of_lt ha]

/-! ## 2. Ring Bridge `toFpD : Nat → Fin p256` for XYZZ Algebraic Identities -/

instance : NeZero p256 := ⟨by decide⟩
abbrev FpD := Fin p256
noncomputable def toFpD (x : Nat) : FpD := ⟨x % p256, Nat.mod_lt x p256_pos'⟩

theorem toFpD_eq_iff {a b : Nat} : toFpD a = toFpD b ↔ a % p256 = b % p256 := by
  simp [toFpD, Fin.ext_iff]

theorem eq_of_toFpD_eq {a b : Nat} (ha : a < p256) (hb : b < p256) (h : toFpD a = toFpD b) :
    a = b := by
  have hm := toFpD_eq_iff.mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm

theorem toFpD_add (a b : Nat) : toFpD (fpAdd a b) = toFpD a + toFpD b := by
  apply Fin.ext; simp [toFpD, fpAdd, Fin.val_add, Nat.add_mod]

theorem toFpD_sub (a b : Nat) : toFpD (fpSub a b) = toFpD a - toFpD b := by
  apply Fin.ext
  have hb : b % p256 < p256 := Nat.mod_lt _ p256_pos'
  simp only [toFpD, fpSub, Fin.val_sub]
  rw [Nat.add_comm (a % p256)]
  rcases (by omega : b % p256 = 0 ∨ 0 < b % p256) with h0 | hpos
  · simp [h0]
  · simp

theorem toFpD_montMul (a b : Nat) :
    toFpD (montMul a b) = toFpD a * toFpD b * toFpD p256RInv := by
  apply Fin.ext
  simp only [toFpD, montMul, FiatCrypto.P256.P256AddSubMath.p256MontMul, Fin.val_mul,
    Nat.mul_mod, Nat.mod_mod]

theorem toFpD_montSqr (a : Nat) :
    toFpD (montSqr a) = toFpD a * toFpD a * toFpD p256RInv := toFpD_montMul a a

/-! ## 3. Generic Setup + `jal` + Return & Field-Call Combinators -/

/-- Step a pure setup block + `jal ra, tgt`. -/
theorem xyzz_setup_and_jal {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs r1 : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 pcJal tgt : Nat} {setup : List (Nat × Instr)} {imm : Int64}
    (hpcEv : pc0 % 2 = 0) (hpcLt : pc0 + instrsBytes setup ≤ 2780)
    (hjalEq : pc0 + instrsBytes setup = pcJal)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (htgtLt : tgt < 2780) (htgtEv : tgt % 2 = 0)
    (hchkS : checkHalfSpecs pc0 setup = true)
    (hpS : checkPcsValidPureFast (blockPcs pc0 setup) = true)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 tgt)
    (hrel : XyzzRel c₀ sh₀ regs st pc0)
    (L : LeakTrace 32)
    (hex : execPureBlock regs st pc0 setup = some (r1, st, L)) :
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = setup.length + 1 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ []
          ((blockPcs pc0 setup).map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 pcJal])) ∧
      XyzzRel c₁ sh₁ (r1.set .x1 (BitVec.ofNat 32 (pcJal + 2))) st tgt ∧
      sh₁.fifos = sh₀.fifos := by
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ :=
    xyzz_exec_pureBlock (pcEnd := pcJal) hrel hpcEv hjalEq (by omega) hjalEv hchkS hpS hex
  obtain ⟨cB, shB, hExB, hrelB, hfifB⟩ :=
    xyzz_step_jal (tgt := tgt) (Or.inl rfl) hjalEv (by omega) htgtLt htgtEv hchkJ hpJ htgt hrelA
  exact ⟨cB, shB, xyzz_seq_exec hExA (xyzz_one_exec hExB), hrelB, by rw [hfifB, hfifA]⟩

/-- Step a 2-byte `ret` (`JALR x0, x1, 0`) at `pc` jumping to `raPc`. -/
theorem xyzz_exec_ret {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {pc raPc : Nat}
    (hpcEv : pc % 2 = 0) (hpcLt : pc + 2 ≤ 2780)
    (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hchk : checkHalfSpecs pc [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true)
    (hp : checkPcsValidPureFast [pc] = true)
    (hrel : XyzzRel c₀ sh₀ regs st pc)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ c₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = 1 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] [BitVec.ofNat 32 pc]) ∧
      XyzzRel c₁ sh₁ regs st raPc ∧
      sh₁.fifos = sh₀.fifos := by
  have hfd := (fetchDecode_of_halfSpecs_head hpcEv hpcLt hchk).1
  have hct := ctReach_cast
    (ct_step_jr (d := ⟨regs, mkXyzzKgMem st, {}⟩) (by omega)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      hfd hra)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  have hP : checkLeakValidPure [.fetch (BitVec.ofNat 32 pc) 2, .jalr (BitVec.ofNat 32 raPc)] =
      true :=
    checkLeakValidPure_of_fetch_mem hp (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32),
        List.mem_singleton]
      · trivial)
  obtain ⟨c₁, sh₁, hEx, hrel₁, hfif₁⟩ := xyzzExec_of_ctReach hrel hct hP hraLt hraEv
  refine ⟨c₁, sh₁, fun clks hcl => ?_, hrel₁, hfif₁⟩
  simpa only [fetchPcsOfLeak] using hEx clks (by simpa [fetchPcsOfLeak] using hcl)

/-- Single-call combinator: setup + `jal fe_add` + `feAdd_exec` + `slotMod` update. -/
theorem xyzz_call_feAdd {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 pcJal dst src1 src2 : Nat} {setup : List (Nat × Instr)} {imm : Int64}
    (hdst : dst + 8 ≤ 56) (h1 : src1 + 8 ≤ 65) (h2 : src2 + 8 ≤ 65)
    (hpcEv : pc0 % 2 = 0) (hpcLt : pc0 + instrsBytes setup ≤ 2780)
    (hjalEq : pc0 + instrsBytes setup = pcJal)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (hchkS : checkHalfSpecs pc0 setup = true)
    (hpS : checkPcsValidPureFast (blockPcs pc0 setup) = true)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x57c)
    (hrel : XyzzRel c₀ sh₀ regs st pc0)
    (hrun : ∃ rA L, execPureBlock regs st pc0 setup = some (rA, st, L) ∧
      rA.get .x2 = 0x0efc#32 ∧
      rA.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      rA.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src1) ∧
      rA.get .x12 = 0x0efc#32 + BitVec.ofNat 32 (4 * src2))
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = setup.length + 1 + 137 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops
          (((blockPcs pc0 setup).map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 pcJal]) ++ feAddPcs)) ∧
      XyzzRel c₁ sh₁ r₁ st₁ (pcJal + 2) ∧
      r₁.get .x2 = 0x0efc#32 ∧ r₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      slotMod st₁ dst (by omega) = fpAdd (slotMod st src1 h1) (slotMod st src2 h2) ∧
      (∀ s (hs : s + 8 ≤ 65), dst + 8 ≤ s ∨ s + 8 ≤ dst → slotMod st₁ s hs = slotMod st s hs) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨rA, L, hex, hsp, ha0, ha1, ha2⟩ := hrun
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x57c) hpcEv hpcLt hjalEq hjalEv
    (by omega) (by decide) (by decide) hchkS hpS hchkJ hpJ htgt hrel L hex
  obtain ⟨c₁, sh₁, r₁, w, ops, hw, hev, eB, rel₁, pr₁, hf0', ho'⟩ :=
    feAdd_exec (dst := dst) (src1 := src1) (src2 := src2) (raPc := pcJal + 2) (by omega) h1 h2
      (by omega) (by omega) relA (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_of_ne, ha1]) (by simp [RegFile.get_set_of_ne, ha2])
      (by simp [RegFile.get_set_same]) (by rw [fifA, hf0])
  refine ⟨c₁, sh₁, r₁, stackWriteSlice st dst w, ops, fun clks hcl => ?_, rel₁,
    by rw [pr₁ .x2 (Or.inl rfl)]; simp [RegFile.get_set_of_ne, hsp],
    by rw [pr₁ .x10 (Or.inr (Or.inr rfl))]; simp [RegFile.get_set_of_ne, ha0],
    by rw [slotMod_write_same _ _ _ _ hw, hev,
        feLazyAdd_mod_eq_fpAdd (evalStack8_lt st src1 h1) (evalStack8_lt st src2 h2)]; rfl,
    fun s hs hd => slotMod_write_disj st dst s (by omega) hs hd w hw,
    fun i hi => stackWriteSlice_hi_eq st dst w hw hdst i hi,
    hf0', by rw [ho' 2 (by decide), fifA, hf2],
    fun fid h0 _ => by rw [ho' fid h0, fifA]⟩
  simpa only [List.nil_append] using xyzz_seq_exec eA eB clks hcl

/-- Single-call combinator: setup + `jal fe_sub` + `feSub_exec` + `slotMod` update. -/
theorem xyzz_call_feSub {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 pcJal dst : Nat} {s1 s2 : MemSrc} {setup : List (Nat × Instr)} {imm : Int64}
    (hdst : dst + 8 ≤ 56)
    (hpcEv : pc0 % 2 = 0) (hpcLt : pc0 + instrsBytes setup ≤ 2780)
    (hjalEq : pc0 + instrsBytes setup = pcJal)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (hchkS : checkHalfSpecs pc0 setup = true)
    (hpS : checkPcsValidPureFast (blockPcs pc0 setup) = true)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x5bc)
    (hrel : XyzzRel c₀ sh₀ regs st pc0)
    (hrun : ∃ rA L, execPureBlock regs st pc0 setup = some (rA, st, L) ∧
      rA.get .x2 = 0x0efc#32 ∧
      rA.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      rA.get .x11 = s1.baseAddr ∧ rA.get .x12 = s2.baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ r₁ st₁,
      (∀ clks : List (BitVec 30), clks.length = setup.length + 1 + 85 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ []
          (((blockPcs pc0 setup).map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 pcJal]) ++ feSubPcs)) ∧
      XyzzRel c₁ sh₁ r₁ st₁ (pcJal + 2) ∧
      r₁.get .x2 = 0x0efc#32 ∧ r₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      slotMod st₁ dst (by omega) = fpSub (s1.eval st % p256) (s2.eval st % p256) ∧
      (∀ s (hs : s + 8 ≤ 65), dst + 8 ≤ s ∨ s + 8 ≤ dst → slotMod st₁ s hs = slotMod st s hs) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨rA, L, hex, hsp, ha0, ha1, ha2⟩ := hrun
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x5bc) hpcEv hpcLt hjalEq hjalEv
    (by omega) (by decide) (by decide) hchkS hpS hchkJ hpJ htgt hrel L hex
  obtain ⟨c₁, sh₁, r₁, w, hw, hev, eB, rel₁, pr₁, fif₁⟩ :=
    feSub_exec (dst := dst) (s1 := s1) (s2 := s2) (raPc := pcJal + 2) (by omega)
      (by omega) (by omega) relA (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_of_ne, ha1]) (by simp [RegFile.get_set_of_ne, ha2])
      (by simp [RegFile.get_set_same])
  refine ⟨c₁, sh₁, r₁, stackWriteSlice st dst w, fun clks hcl => ?_, rel₁,
    by rw [pr₁ .x2 (Or.inl rfl)]; simp [RegFile.get_set_of_ne, hsp],
    by rw [pr₁ .x10 (Or.inr (Or.inr rfl))]; simp [RegFile.get_set_of_ne, ha0],
    by rw [slotMod_write_same _ _ _ _ hw, hev,
        feLazySub_mod_eq_fpSub (MemSrc.eval_lt st s1) (MemSrc.eval_lt st s2)],
    fun s hs hd => slotMod_write_disj st dst s (by omega) hs hd w hw,
    fun i hi => stackWriteSlice_hi_eq st dst w hw hdst i hi,
    by rw [fif₁, fifA, hf0], by rw [fif₁, fifA, hf2],
    fun fid _ _ => by rw [fif₁, fifA]⟩
  simpa only [List.nil_append] using xyzz_seq_exec eA eB clks hcl

/-- Single-call combinator: setup + `jal fe_sqr` + `feSqr_exec` + `slotMod` update. -/
theorem xyzz_call_feSqr {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 pcJal dst src : Nat} {setup : List (Nat × Instr)} {imm : Int64}
    (hdst : dst + 8 ≤ 56) (hsrc : src + 8 ≤ 65)
    (hpcEv : pc0 % 2 = 0) (hpcLt : pc0 + instrsBytes setup ≤ 2780)
    (hjalEq : pc0 + instrsBytes setup = pcJal)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (hchkS : checkHalfSpecs pc0 setup = true)
    (hpS : checkPcsValidPureFast (blockPcs pc0 setup) = true)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x234)
    (hrel : XyzzRel c₀ sh₀ regs st pc0)
    (hrun : ∃ rA L, execPureBlock regs st pc0 setup = some (rA, st, L) ∧
      rA.get .x2 = 0x0efc#32 ∧
      rA.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      rA.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = setup.length + 1 + 771 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops
          (((blockPcs pc0 setup).map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 pcJal]) ++ feSqrPcs)) ∧
      XyzzRel c₁ sh₁ r₁ st₁ (pcJal + 2) ∧
      r₁.get .x2 = 0x0efc#32 ∧ r₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      slotMod st₁ dst (by omega) = montSqr (slotMod st src hsrc) ∧
      (∀ s (hs : s + 8 ≤ 65), dst + 8 ≤ s ∨ s + 8 ≤ dst → slotMod st₁ s hs = slotMod st s hs) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨rA, L, hex, hsp, ha0, ha1⟩ := hrun
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x234) hpcEv hpcLt hjalEq hjalEv
    (by omega) (by decide) (by decide) hchkS hpS hchkJ hpJ htgt hrel L hex
  obtain ⟨c₁, sh₁, r₁, w, ops, hw, hev, eB, rel₁, pr₁, hf0', hf2', ho'⟩ :=
    feSqr_exec (dst := dst) (src := src) (raPc := pcJal + 2) (by omega) hsrc
      (by omega) (by omega) relA (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_of_ne, ha1]) (by simp [RegFile.get_set_same])
      (by rw [fifA, hf0]) (by rw [fifA, hf2])
  refine ⟨c₁, sh₁, r₁, stackWriteSlice st dst w, ops, fun clks hcl => ?_, rel₁,
    by rw [pr₁ .x2 (Or.inl rfl)]; simp [RegFile.get_set_of_ne, hsp],
    by rw [pr₁ .x10 (Or.inr (Or.inr rfl))]; simp [RegFile.get_set_of_ne, ha0],
    by rw [slotMod_write_same _ _ _ _ hw, hev,
        feLazyMul_mod_eq_montSqr (evalStack8_lt st src hsrc)]; rfl,
    fun s hs hd => slotMod_write_disj st dst s (by omega) hs hd w hw,
    fun i hi => stackWriteSlice_hi_eq st dst w hw hdst i hi,
    hf0', hf2', fun fid h0 h2 => by rw [ho' fid h0 h2, fifA]⟩
  simpa only [List.nil_append] using xyzz_seq_exec eA eB clks hcl

/-- Single-call combinator: setup + `jal fe_mul_ip` + `feMulIp_exec` + `slotMod` update. -/
theorem xyzz_call_feMulIp {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 pcJal dst : Nat} {s2 : MemSrc} {setup : List (Nat × Instr)} {imm : Int64}
    (hdst : dst + 8 ≤ 56)
    (hpcEv : pc0 % 2 = 0) (hpcLt : pc0 + instrsBytes setup ≤ 2780)
    (hjalEq : pc0 + instrsBytes setup = pcJal)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (hchkS : checkHalfSpecs pc0 setup = true)
    (hpS : checkPcsValidPureFast (blockPcs pc0 setup) = true)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x23a)
    (hrel : XyzzRel c₀ sh₀ regs st pc0)
    (hrun : ∃ rA L, execPureBlock regs st pc0 setup = some (rA, st, L) ∧
      rA.get .x2 = 0x0efc#32 ∧
      rA.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      rA.get .x12 = s2.baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = setup.length + 1 + 770 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops
          (((blockPcs pc0 setup).map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 pcJal]) ++
            feMulIpPcs)) ∧
      XyzzRel c₁ sh₁ r₁ st₁ (pcJal + 2) ∧
      r₁.get .x2 = 0x0efc#32 ∧ r₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      slotMod st₁ dst (by omega) = montMul (slotMod st dst (by omega)) (s2.eval st % p256) ∧
      (∀ s (hs : s + 8 ≤ 65), dst + 8 ≤ s ∨ s + 8 ≤ dst → slotMod st₁ s hs = slotMod st s hs) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨rA, L, hex, hsp, ha0, ha2⟩ := hrun
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x23a) hpcEv hpcLt hjalEq hjalEv
    (by omega) (by decide) (by decide) hchkS hpS hchkJ hpJ htgt hrel L hex
  obtain ⟨c₁, sh₁, r₁, w, ops, hw, hev, eB, rel₁, pr₁, hf0', hf2', ho'⟩ :=
    feMulIp_exec (dst := dst) (s2 := s2) (raPc := pcJal + 2) (by omega)
      (by omega) (by omega) relA (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_of_ne, ha2]) (by simp [RegFile.get_set_same])
      (by rw [fifA, hf0]) (by rw [fifA, hf2])
  refine ⟨c₁, sh₁, r₁, stackWriteSlice st dst w, ops, fun clks hcl => ?_, rel₁,
    by rw [pr₁ .x2 (Or.inl rfl)]; simp [RegFile.get_set_of_ne, hsp],
    by rw [pr₁ .x10 (Or.inr (Or.inr rfl))]; simp [RegFile.get_set_of_ne, ha0],
    by
      rw [slotMod_write_same _ _ _ _ hw, hev,
        feLazyMul_mod_eq_montMul (evalStack8_lt st dst (by omega)) (MemSrc.eval_lt st s2)]
      rfl,
    fun s hs hd => slotMod_write_disj st dst s (by omega) hs hd w hw,
    fun i hi => stackWriteSlice_hi_eq st dst w hw hdst i hi,
    hf0', hf2', fun fid h0 h2 => by rw [ho' fid h0 h2, fifA]⟩
  simpa only [List.nil_append] using xyzz_seq_exec eA eB clks hcl

/-- Single-call combinator: setup + `jal fe_mul` + `feMul_exec` + `slotMod` update. -/
theorem xyzz_call_feMul {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pc0 pcJal dst src1 : Nat} {s2 : MemSrc} {setup : List (Nat × Instr)} {imm : Int64}
    (hdst : dst + 8 ≤ 56) (h1 : src1 + 8 ≤ 65)
    (hpcEv : pc0 % 2 = 0) (hpcLt : pc0 + instrsBytes setup ≤ 2780)
    (hjalEq : pc0 + instrsBytes setup = pcJal)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (hchkS : checkHalfSpecs pc0 setup = true)
    (hpS : checkPcsValidPureFast (blockPcs pc0 setup) = true)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x23c)
    (hrel : XyzzRel c₀ sh₀ regs st pc0)
    (hrun : ∃ rA L, execPureBlock regs st pc0 setup = some (rA, st, L) ∧
      rA.get .x2 = 0x0efc#32 ∧
      rA.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      rA.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src1) ∧
      rA.get .x12 = s2.baseAddr)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf2 : (sh₀.fifos.get 2).entries = []) :
    ∃ c₁ sh₁ r₁ st₁ ops,
      (∀ clks : List (BitVec 30), clks.length = setup.length + 1 + 769 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ ops
          (((blockPcs pc0 setup).map (BitVec.ofNat 32) ++ [BitVec.ofNat 32 pcJal]) ++ feMulPcs)) ∧
      XyzzRel c₁ sh₁ r₁ st₁ (pcJal + 2) ∧
      r₁.get .x2 = 0x0efc#32 ∧ r₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      slotMod st₁ dst (by omega) = montMul (slotMod st src1 h1) (s2.eval st % p256) ∧
      (∀ s (hs : s + 8 ≤ 65), dst + 8 ≤ s ∨ s + 8 ≤ dst → slotMod st₁ s hs = slotMod st s hs) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  obtain ⟨rA, L, hex, hsp, ha0, ha1, ha2⟩ := hrun
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_setup_and_jal (tgt := 0x23c) hpcEv hpcLt hjalEq hjalEv
    (by omega) (by decide) (by decide) hchkS hpS hchkJ hpJ htgt hrel L hex
  obtain ⟨c₁, sh₁, r₁, w, ops, hw, hev, eB, rel₁, pr₁, hf0', hf2', ho'⟩ :=
    feMul_exec (dst := dst) (src1 := src1) (s2 := s2) (raPc := pcJal + 2) (by omega) h1
      (by omega) (by omega) relA (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_of_ne, ha1]) (by simp [RegFile.get_set_of_ne, ha2])
      (by simp [RegFile.get_set_same]) (by rw [fifA, hf0]) (by rw [fifA, hf2])
  refine ⟨c₁, sh₁, r₁, stackWriteSlice st dst w, ops, fun clks hcl => ?_, rel₁,
    by rw [pr₁ .x2 (Or.inl rfl)]; simp [RegFile.get_set_of_ne, hsp],
    by rw [pr₁ .x10 (Or.inr (Or.inr rfl))]; simp [RegFile.get_set_of_ne, ha0],
    by rw [slotMod_write_same _ _ _ _ hw, hev,
        feLazyMul_mod_eq_montMul (evalStack8_lt st src1 h1) (MemSrc.eval_lt st s2)]; rfl,
    fun s hs hd => slotMod_write_disj st dst s (by omega) hs hd w hw,
    fun i hi => stackWriteSlice_hi_eq st dst w hw hdst i hi,
    hf0', hf2', fun fid h0 h2 => by rw [ho' fid h0 h2, fifA]⟩
  simpa only [List.nil_append] using xyzz_seq_exec eA eB clks hcl

/-- Single-call combinator: `jal fe_cneg_p` + `feCnegP_exec` + `slotMod` update (when `a0, a1, a2`
are already loaded, e.g. via FIFO pops). -/
theorem xyzz_call_feCnegP_jal {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32}
    {pcJal dst : Nat} {s : MemSrc} {neg : Bool} {imm : Int64}
    (hdst : dst + 8 ≤ 56) (halias : s.noAlias dst) (hlt : s.eval st < p256)
    (hjalEv : pcJal % 2 = 0) (hjalLt : pcJal + 2 < 2780)
    (hchkJ : checkHalfSpecs pcJal [(2, ⟨.JAL .x1 (.int64 imm)⟩)] = true)
    (hpJ : checkPcsValidPureFast [pcJal] = true)
    (htgt : (Int64.ofNat pcJal + imm).toBitVec.setWidth 32 = BitVec.ofNat 32 0x67c)
    (hrel : XyzzRel c₀ sh₀ regs st pcJal)
    (hsp : regs.get .x2 = 0x0efc#32)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = s.baseAddr)
    (ha2 : regs.get .x12 = if neg then 1#32 else 0#32) :
    ∃ c₁ sh₁ r₁ st₁,
      (∀ clks : List (BitVec 30), clks.length = 1 + 37 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ [] ([BitVec.ofNat 32 pcJal] ++ feCnegPPcs)) ∧
      XyzzRel c₁ sh₁ r₁ st₁ (pcJal + 2) ∧
      r₁.get .x2 = 0x0efc#32 ∧ r₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst) ∧
      slotMod st₁ dst (by omega) = (if neg then fpOpp (s.eval st) else s.eval st) ∧
      (∀ k (hk : k + 8 ≤ 65), dst + 8 ≤ k ∨ k + 8 ≤ dst → slotMod st₁ k hk = slotMod st k hk) ∧
      (∀ i : Fin 65, 56 ≤ i.val → st₁ i = st i) ∧
      sh₁.fifos = sh₀.fifos := by
  obtain ⟨cA, shA, eA, relA, fifA⟩ := xyzz_step_jal (tgt := 0x67c) (Or.inl rfl) hjalEv (by omega)
    (by decide) (by decide) hchkJ hpJ htgt hrel
  obtain ⟨c₁, sh₁, r₁, w, hw, hev, eB, rel₁, pr₁, fif₁⟩ :=
    feCnegP_exec (dst := dst) (s := s) (neg := neg) (raPc := pcJal + 2) (by omega) halias hlt
      (by omega) (by omega) relA (by simp [RegFile.get_set_of_ne, ha0])
      (by simp [RegFile.get_set_of_ne, ha1]) (by simp [RegFile.get_set_of_ne, ha2])
      (by simp [RegFile.get_set_same])
  refine ⟨c₁, sh₁, r₁, stackWriteSlice st dst w, fun clks hcl => ?_, rel₁,
    by rw [pr₁ .x2 (Or.inl rfl)]; simp [RegFile.get_set_of_ne, hsp],
    by rw [pr₁ .x10 (Or.inr (Or.inr rfl))]; simp [RegFile.get_set_of_ne, ha0],
    by rw [slotMod_write_same _ _ _ _ hw, hev, feCnegP_mod_eq hlt neg],
    fun k hk hd => slotMod_write_disj st dst k (by omega) hk hd w hw,
    fun i hi => stackWriteSlice_hi_eq st dst w hw hdst i hi,
    by rw [fif₁, fifA]⟩
  simpa only [List.nil_append] using xyzz_seq_exec (xyzz_one_exec eA) eB clks hcl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
