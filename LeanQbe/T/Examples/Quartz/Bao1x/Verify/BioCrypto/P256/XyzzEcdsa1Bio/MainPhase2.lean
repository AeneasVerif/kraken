/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.MainPhases

/-!
# Verified SafeGCD Inversion Phases 2A & 2B (`P256.XyzzEcdsa1Bio.MainPhase2`)

Exact constant-time `XyzzRun` contracts for:
1. **Phase 2A (`0x06bc..0x0728`, `1,856 + sgRunSteps false` steps)**:
   inverts `ZZ_mont` mod `p256` via 600-step SafeGCD (`constE0SgPZz`), multiplies by saved
   `X_mont` (`fe_mul_ip`), freezes mod `p256`, and reduces mod `n256` (`csub_n`) -> canonical
   `r = xyzzExpectedRNat k < n256` at `1007..1014` (`208(sp)`).
2. **Phase 2B (`0x072a..0x0764`, `481 + sgRunSteps true` steps)**:
   pops `k` from `FIFO3`, inverts `k` mod `n256` via 600-step SafeGCD (`constE0NR2`), and reduces
   via `csub_n` + `cneg_n` -> canonical `k_inv_R2 < n256` at `998..1005` (`172(sp)`), while
   preserving `r` (`1007..1014`), `start_cycle` (`1015`), `FIFO1` (`d`), `FIFO2` (`z`), and
   `.rodata` (`FsRodataLoaded`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private theorem memReadWords_congr_p2 {m₁ m₂ : BitVec 10 → BitVec 32} {b n : Nat}
    (h : ∀ j, j < n → m₁ (BitVec.ofNat 10 (b + j)) = m₂ (BitVec.ofNat 10 (b + j))) :
    memReadWords m₁ b n = memReadWords m₂ b n := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [memReadWords]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact ih fun j hj => by
        rw [Nat.add_right_comm]
        exact h (j + 1) (Nat.succ_lt_succ hj)

private theorem fastOpObs_jal_p2 (pc imm : BitVec 32) (rd : SReg) (fs : XyzzFastState) :
    fastOpObs pc (.jal rd imm) fs = mNs pc := rfl

private theorem fastOpObs_addi_p2 (pc imm : BitVec 32) (rd rs1 : SReg) (fs : XyzzFastState) :
    fastOpObs pc (.addi rd rs1 imm) fs = mNs pc := rfl

private theorem e0SgPZz_words_val_p2 :
    xyzzWordsVal
      [ 0x000001ff#32, 0x00000500#32, 0xfffffb00#32, 0x00000400#32
      , 0x00000100#32, 0xfffffc00#32, 0x00000500#32, 0xfffffdff#32 ] = constE0SgPZz := by
  decide +kernel

private theorem p256_lt_two_n256 : p256 < 2 * n256 := by decide

private theorem pow256_lt_two_n256_nat : 2 ^ 256 < 2 * n256 := by decide

private theorem mod_toNat_sign {M : Nat} (hM : 0 < M) {d : Nat} {fk : Int} {v e : Int}
    (hdLt : d < M) (hfk : fk = 1 ∨ fk = -1)
    (hmod : (d : Int) % (M : Int) = (v * e) % (M : Int)) :
    (if fk = 1 then d else if d = 0 then 0 else M - d) =
      ((fk * v * e).emod (M : Int)).toNat := by
  have hModS : ((if fk = 1 then d else if d = 0 then 0 else M - d : Nat) : Int) % (M : Int) =
      (fk * v * e) % (M : Int) := by
    rcases hfk with rfl | rfl
    · simpa using hmod
    · simp only [show (-1 : Int) ≠ 1 by decide, ↓reduceIte]
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte, Int.natCast_zero, Int.zero_emod] at hmod ⊢
        rw [Int.mul_assoc, Int.mul_emod, ← hmod, Int.mul_zero, Int.zero_emod]
      · simp only [hd0, ↓reduceIte]
        rw [Int.natCast_sub (Nat.le_of_lt hdLt),
          show (M : Int) - (d : Int) = -(d : Int) + 1 * (M : Int) by omega,
          Int.add_mul_emod_self_right, Int.mul_assoc, Int.neg_mul, Int.one_mul,
          show -(d : Int) = (-1 : Int) * (d : Int) by omega,
          show -(v * e) = (-1 : Int) * (v * e) by omega,
          Int.mul_emod (-1), hmod, ← Int.mul_emod]
  have hLtS : (if fk = 1 then d else if d = 0 then 0 else M - d) < M := by
    split
    · exact hdLt
    · split <;> omega
  have h1 : ((if fk = 1 then d else if d = 0 then 0 else M - d : Nat) : Int) % (M : Int) =
      ((if fk = 1 then d else if d = 0 then 0 else M - d : Nat) : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hLtS)
  rw [h1] at hModS
  exact Int.ofNat.inj (hModS.trans (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm)

/-! ## 1. Phase 2A (`0x06bc..0x0728`): SafeGCD `ZZ⁻¹` Mod `p256` & Canonical `r` -/

private theorem main_p2a_prep {fs : XyzzFastState} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x06bc#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hro : FsRodataLoaded fs.mem)
    (hzzNz : fromMont (slotVal fs 971) % p256 ≠ 0)
    (hclks : clks.length = 320 + sgRunSteps false) :
    let g0 := slotVal fs 971 % p256
    ∀ d600 f600 g600 mat600,
      divstep2Iter 600 1 (p256 : Int) (g0 : Int) = (d600, f600, g600, mat600) →
      ∃ fs' : XyzzFastState,
        XyzzRun (blockPcs 0x06bc mainP2A1Steps ++ [0x06c0#32] ++ copyW8Pcs ++
            blockPcs 0x06c2 mainP2A2Steps ++ [0x06c6#32] ++ feFreezePcs ++
            blockPcs 0x06c8 mainP2A3Steps ++ [0x06d2#32] ++ copyW8Pcs ++
            blockPcs 0x06d4 mainP2AE0aSteps ++ blockPcs 0x06ee mainP2AE0bSteps ++ [0x0708#32] ++
            sgRunPcs false)
          ([mNs 0x06bc#32, mNs 0x06be#32, mNs 0x06c0#32] ++
            copyW8Obs (0x0eec#32 + 0xd0#32) 0x0eec#32 ++
            [mNs 0x06c2#32, mNs 0x06c4#32, mNs 0x06c6#32] ++
            feFreezeObs 0x0eec#32 (0x0eec#32 + 0x40#32) ++
            [mNs 0x06c8#32, mNs 0x06ca#32, mNs 0x06ce#32, mNs 0x06d2#32] ++
            copyW8Obs (0x0eec#32 + 0x24#32) 0x0a6c#32 ++
            [ mNs 0x06d4#32, mNs 0x06d6#32, mNs 0x06da#32
            , mSt 0x06de#32 (0x0eec#32 + 0x8c#32 + 0xc#32)
            , mSt 0x06e0#32 (0x0eec#32 + 0x8c#32 + 0x10#32)
            , mNs 0x06e2#32, mSt 0x06e6#32 (0x0eec#32 + 0x8c#32 + 0x14#32)
            , mNs 0x06e8#32, mSt 0x06ec#32 (0x0eec#32 + 0x8c#32 + 4#32)
            , mSt 0x06ee#32 (0x0eec#32 + 0x8c#32 + 0x18#32), mNs 0x06f0#32
            , mSt 0x06f4#32 (0x0eec#32 + 0x8c#32 + 8#32), mNs 0x06f6#32, mNs 0x06f8#32
            , mSt 0x06fc#32 (0x0eec#32 + 0x8c#32), mNs 0x06fe#32, mNs 0x0702#32
            , mSt 0x0704#32 (0x0eec#32 + 0x8c#32 + 0x1c#32)
            , mNs 0x0706#32, mNs 0x0708#32 ] ++ sgRunObs false) fs clks fs' ∧
        fs'.pc = 0x070a#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
        ((f600 = 1 ∧ fs'.getR .x15 = 0#32) ∨ (f600 = -1 ∧ fs'.getR .x15 = 0xffffffff#32)) ∧
        (xyzzWordsVal (memReadWords fs'.mem 998 8) : Int) % (p256 : Int) =
          (mat600.v * (constE0SgPZz : Int)) % (p256 : Int) ∧
        slotVal fs' 1007 = slotVal fs 955 ∧
        fs'.mem 1015#10 = fs.mem 1015#10 ∧
        FsRodataLoaded fs'.mem ∧ F123Eq fs' fs := by
  intro g0 d600 f600 g600 mat600 h600
  have hg0Pos : 0 < g0 := by
    have hne : g0 ≠ 0 := by
      intro h0
      dsimp only [g0] at h0
      apply hzzNz
      unfold fromMont
      rw [Nat.mul_mod, h0]; simp
    omega
  have hg0Lt : g0 < p256 := Nat.mod_lt _ p256_pos
  let c1 := clks.take 2; let cJ1 := clks[2]'(by omega); let cCp1 := (clks.drop 3).take 50
  let c2 := (clks.drop 53).take 2; let cJ2 := clks[55]'(by omega); let cFr :=
    (clks.drop 56).take 190
  let c3 := (clks.drop 246).take 3; let cJ3 := clks[249]'(by omega); let cCpP :=
    (clks.drop 250).take 50
  let cE1 := (clks.drop 300).take 9; let cE2 := (clks.drop 309).take 10
  let cJSg := clks[319]'(by omega); let cSg := clks.drop 320
  have hSp : clks = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ c3 ++ [cJ3] ++ cCpP ++
      cE1 ++ cE2 ++ [cJSg] ++ cSg := by
    calc clks = c1 ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = c1 ++ [cJ1] ++ clks.drop 3 := by rw [xyzz_drop_split1 clks 2 (by omega)]; simp [cJ1]
      _ = c1 ++ [cJ1] ++ cCp1 ++ clks.drop 53 := by rw [xyzz_drop_cut clks 3 50]; simp [cCp1]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ clks.drop 55 := by rw [xyzz_drop_cut clks 53 2]; simp [c2]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ clks.drop 56 := by
          rw [xyzz_drop_split1 clks 55 (by omega)]; simp [cJ2]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ clks.drop 246 := by
          rw [xyzz_drop_cut clks 56 190]; simp [cFr]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ c3 ++ clks.drop 249 := by
          rw [xyzz_drop_cut clks 246 3]; simp [c3]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ c3 ++ [cJ3] ++ clks.drop 250 := by
          rw [xyzz_drop_split1 clks 249 (by omega)]; simp [cJ3]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ c3 ++ [cJ3] ++ cCpP ++ clks.drop 300 := by
          rw [xyzz_drop_cut clks 250 50]; simp [cCpP]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ c3 ++ [cJ3] ++ cCpP ++ cE1 ++
          clks.drop 309 := by
          rw [xyzz_drop_cut clks 300 9]; simp [cE1]
      _ = c1 ++ [cJ1] ++ cCp1 ++ c2 ++ [cJ2] ++ cFr ++ c3 ++ [cJ3] ++ cCpP ++ cE1 ++ cE2 ++
          clks.drop 319 := by
          rw [xyzz_drop_cut clks 309 10]; simp [cE2]
      _ = _ := by rw [xyzz_drop_split1 clks 319 (by omega)]; simp [cJSg, cSg]
  have hC := mainP2A_certs
  -- 1. Save X_mont: 955..962 -> 1007..1014
  have r1 := xyzzRun_block_anyClks 0x06bc mainP2A1Steps c1 fs hpc
    (by dsimp only [c1]; rw [List.length_take, hclks]; simp [mainP2A1Steps]; omega) rfl hC.1
    (by simp [blockReady0, blockReady, mainP2A1Steps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 mainP2A1Steps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at r1
  have pc1 : f1.pc = 0x06c0#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc mainP2A1Steps 0x06bc fs hpc (by decide) (by decide)
  have hObs1 : blockObs0 0x06bc mainP2A1Steps fs = [mNs 0x06bc#32, mNs 0x06be#32] := by
    simp only [blockObs0, blockObs, mainP2A1Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ1 := xyzzRun_step1 0x06c0 2 (.jal .x1 0xfffffa96#32) cJ1 f1 pc1 hC.2.1
    (fun _ _ _ h => by cases h) trivial
  obtain ⟨f1j, hf1jEq⟩ : ∃ s, execXyzzOp cJ1 (.jal .x1 0xfffffa96#32) 2 f1 = s := ⟨_, rfl⟩
  rw [hf1jEq] at rJ1
  have hf1j : f1j.pc = 0x0156#32 ∧ f1j.getR .x1 = 0x06c2#32 ∧ f1j.getR .x2 = 0x0eec#32 ∧
      f1j.getR .x10 = 0x0eec#32 + 0xd0#32 ∧ f1j.getR .x11 = 0x0eec#32 ∧
      FifosEq f1j fs ∧ f1j.mem = fs.mem := by
    rw [← hf1jEq, ← hf1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    dsimp only at hpc; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq hf1jEq
  rcases hf1j with ⟨pc1j, x1_1j, x2_1j, x10_1j, x11_1j, ff1j, m1j⟩
  obtain ⟨fCp1, rCp1, pcCp1, _, x2_Cp1, _, _, _, _, _, _, ffCp1, mCp1⟩ :=
    xyzz_copy_w8_spec (fs := f1j) (clks := cCp1) pc1j x10_1j x11_1j x1_1j
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCp1]; rw [List.length_take, List.length_drop, hclks]; omega)
  -- 2. Freeze ZZ_mont: 971..978 -> 955..962
  have r2 := xyzzRun_block_anyClks 0x06c2 mainP2A2Steps c2 fCp1 pcCp1
    (by
      dsimp only [c2]; rw [List.length_take, List.length_drop, hclks]; simp [mainP2A2Steps]; omega)
    rfl hC.2.2.1 (by simp [blockReady0, blockReady, mainP2A2Steps, fastOpReady])
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzBlock0 mainP2A2Steps fCp1 = s := ⟨_, rfl⟩
  rw [hf2Eq] at r2
  have pc2 : f2.pc = 0x06c6#32 := by
    rw [← hf2Eq]; exact execXyzzBlock0_pc mainP2A2Steps 0x06c2 fCp1 pcCp1 (by decide) (by decide)
  have hObs2 : blockObs0 0x06c2 mainP2A2Steps fCp1 = [mNs 0x06c2#32, mNs 0x06c4#32] := by
    simp only [blockObs0, blockObs, mainP2A2Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ2 := xyzzRun_step1 0x06c6 2 (.jal .x1 0xfffffe72#32) cJ2 f2 pc2 hC.2.2.2.1
    (fun _ _ _ h => by cases h) trivial
  obtain ⟨f2j, hf2jEq⟩ : ∃ s, execXyzzOp cJ2 (.jal .x1 0xfffffe72#32) 2 f2 = s := ⟨_, rfl⟩
  rw [hf2jEq] at rJ2
  have hf2j : f2j.pc = 0x0538#32 ∧ f2j.getR .x1 = 0x06c8#32 ∧ f2j.getR .x2 = 0x0eec#32 ∧
      f2j.getR .x10 = 0x0eec#32 ∧ f2j.getR .x11 = 0x0eec#32 + 0x40#32 ∧
      FifosEq f2j fCp1 ∧ f2j.mem = fCp1.mem := by
    rw [← hf2jEq, ← hf2Eq]
    have hsp1 := x2_Cp1.trans x2_1j
    rcases fCp1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp1
    dsimp only at pcCp1; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp1, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2Eq hf2jEq
  rcases hf2j with ⟨pc2j, x1_2j, x2_2j, x10_2j, x11_2j, ff2j, m2j⟩
  have hRo2j : FsRodataLoaded f2j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m2j, mCp1, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m1j]
    exact hro i hi
  obtain ⟨fFr, gWs, rFr, hgWsL, hgWsV, _, pcFr, _, x2_Fr, _, _, _, hf0Fr, f123Fr, mFr⟩ :=
    xyzz_fe_freeze_spec (fs := f2j) (clks := cFr) pc2j x10_2j x11_2j x1_2j
      (by rw [ff2j.1, ffCp1.1, ff1j.1]; exact hf0)
      (fsReadWords_rodata_slice hRo2j 0 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inl (by decide)))
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cFr]; rw [List.length_take, List.length_drop, hclks]; omega)
  have hgValEq : xyzzWordsVal gWs = g0 := by
    rw [hgWsV]; dsimp only [g0, slotVal]
    rw [show (0x0eec#32 + 0x40#32 : BitVec 32).toNat / 4 = 971 by decide,
      ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    exact congrArg (· % p256) (congrArg xyzzWordsVal (memReadWords_congr_p2 fun j hj => by
      rw [m2j, mCp1, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
        memWriteWords_out (by rw [fsReadWords_length]; omega)
          (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m1j]))
  -- 3. Copy const_P (667) -> 964..971
  have r3 := xyzzRun_block_anyClks 0x06c8 mainP2A3Steps c3 fFr pcFr
    (by
      dsimp only [c3]; rw [List.length_take, List.length_drop, hclks]; simp [mainP2A3Steps]; omega)
    rfl hC.2.2.2.2.1 (by simp [blockReady0, blockReady, mainP2A3Steps, fastOpReady])
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 mainP2A3Steps fFr = s := ⟨_, rfl⟩
  rw [hf3Eq] at r3
  have pc3 : f3.pc = 0x06d2#32 := by
    rw [← hf3Eq]; exact execXyzzBlock0_pc mainP2A3Steps 0x06c8 fFr pcFr (by decide) (by decide)
  have hObs3 : blockObs0 0x06c8 mainP2A3Steps fFr =
      [mNs 0x06c8#32, mNs 0x06ca#32, mNs 0x06ce#32] := by
    simp only [blockObs0, blockObs, mainP2A3Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ3 := xyzzRun_step1 0x06d2 2 (.jal .x1 0xfffffa84#32) cJ3 f3 pc3 hC.2.2.2.2.2.1
    (fun _ _ _ h => by cases h) trivial
  obtain ⟨f3j, hf3jEq⟩ : ∃ s, execXyzzOp cJ3 (.jal .x1 0xfffffa84#32) 2 f3 = s := ⟨_, rfl⟩
  rw [hf3jEq] at rJ3
  have hf3j : f3j.pc = 0x0156#32 ∧ f3j.getR .x1 = 0x06d4#32 ∧ f3j.getR .x2 = 0x0eec#32 ∧
      f3j.getR .x10 = 0x0eec#32 + 0x24#32 ∧ f3j.getR .x11 = 0x0a6c#32 ∧
      FifosEq f3j fFr ∧ f3j.mem = fFr.mem := by
    rw [← hf3jEq, ← hf3Eq]
    have hsp2 := x2_Fr.trans x2_2j
    rcases fFr with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp2
    dsimp only at pcFr; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A3Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp2, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, by decide +kernel,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq hf3jEq
  rcases hf3j with ⟨pc3j, x1_3j, x2_3j, x10_3j, x11_3j, ff3j, m3j⟩
  obtain ⟨fCpP, rCpP, pcCpP, _, x2_CpP, _, _, _, _, _, _, ffCpP, mCpP⟩ :=
    xyzz_copy_w8_spec (fs := f3j) (clks := cCpP) pc3j x10_3j x11_3j x1_3j
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCpP]; rw [List.length_take, List.length_drop, hclks]; omega)
  -- 4. Inline sparse e0 = constE0SgPZz into 990..997 + jal run_safegcd(0)
  have rE1 := xyzzRun_block_anyClks 0x06d4 mainP2AE0aSteps cE1 fCpP pcCpP
    (by
      dsimp only [cE1]; rw [List.length_take, List.length_drop, hclks]; simp [mainP2AE0aSteps]
      omega)
    rfl hC.2.2.2.2.2.2.1 (by
      have hspP := x2_CpP.trans x2_3j
      rcases fCpP with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspP
      simp only [blockReady0, blockReady, mainP2AE0aSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hspP]
      exact ⟨trivial, trivial, trivial, by decide, by decide, trivial, by decide, trivial,
        by decide, trivial⟩)
  obtain ⟨fE1, hfE1Eq⟩ : ∃ s, execXyzzBlock0 mainP2AE0aSteps fCpP = s := ⟨_, rfl⟩
  rw [hfE1Eq] at rE1
  have pcE1 : fE1.pc = 0x06ee#32 := by
    rw [← hfE1Eq]; exact execXyzzBlock0_pc mainP2AE0aSteps 0x06d4 fCpP pcCpP (by decide) (by decide)
  have hObsE1 : blockObs0 0x06d4 mainP2AE0aSteps fCpP =
      [ mNs 0x06d4#32, mNs 0x06d6#32, mNs 0x06da#32
      , mSt 0x06de#32 (0x0eec#32 + 0x8c#32 + 0xc#32)
      , mSt 0x06e0#32 (0x0eec#32 + 0x8c#32 + 0x10#32)
      , mNs 0x06e2#32, mSt 0x06e6#32 (0x0eec#32 + 0x8c#32 + 0x14#32)
      , mNs 0x06e8#32, mSt 0x06ec#32 (0x0eec#32 + 0x8c#32 + 4#32) ] := by
    have hspP := x2_CpP.trans x2_3j
    rcases fCpP with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspP
    simp only [blockObs0, blockObs, mainP2AE0aSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hspP, mNs, mSt]
  have hfE1 : fE1.getR .x2 = 0x0eec#32 ∧ fE1.getR .x11 = 0x0eec#32 + 0x8c#32 ∧
      fE1.getR .x13 = 0x100#32 ∧ fE1.getR .x15 = 0x500#32 ∧ FifosEq fE1 fCpP ∧
      fE1.mem = fun a => if a == 991#10 then 0x500#32 else if a == 995#10 then 0xfffffc00#32 else
        if a == 994#10 then 0x100#32 else if a == 993#10 then 0x400#32 else fCpP.mem a := by
    rw [← hfE1Eq]
    have hspP := x2_CpP.trans x2_3j
    rcases fCpP with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspP
    simp only [execXyzzBlock0, execXyzzBlock, mainP2AE0aSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, hspP, FifosEq]
    refine ⟨trivial, trivial, by decide, by decide, ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
    funext a; simp
  clear hfE1Eq
  rcases hfE1 with ⟨x2_E1, x11_E1, x13_E1, x15_E1, ffE1, mE1⟩
  have rE2 := xyzzRun_block_anyClks 0x06ee mainP2AE0bSteps cE2 fE1 pcE1
    (by
      dsimp only [cE2]; rw [List.length_take, List.length_drop, hclks]; simp [mainP2AE0bSteps]
      omega)
    rfl hC.2.2.2.2.2.2.2.1 (by
      rcases fE1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x11_E1
      simp only [blockReady0, blockReady, mainP2AE0bSteps, List.length_cons, List.length_nil,
        List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
        XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, x11_E1, BitVec.add_zero]
      exact ⟨by decide, trivial, by decide, trivial, trivial, by decide, trivial, trivial,
        by decide, trivial, trivial⟩)
  obtain ⟨fE2, hfE2Eq⟩ : ∃ s, execXyzzBlock0 mainP2AE0bSteps fE1 = s := ⟨_, rfl⟩
  rw [hfE2Eq] at rE2
  have pcE2 : fE2.pc = 0x0708#32 := by
    rw [← hfE2Eq]; exact execXyzzBlock0_pc mainP2AE0bSteps 0x06ee fE1 pcE1 (by decide) (by decide)
  have hObsE2 : blockObs0 0x06ee mainP2AE0bSteps fE1 =
      [ mSt 0x06ee#32 (0x0eec#32 + 0x8c#32 + 0x18#32), mNs 0x06f0#32
      , mSt 0x06f4#32 (0x0eec#32 + 0x8c#32 + 8#32), mNs 0x06f6#32, mNs 0x06f8#32
      , mSt 0x06fc#32 (0x0eec#32 + 0x8c#32), mNs 0x06fe#32, mNs 0x0702#32
      , mSt 0x0704#32 (0x0eec#32 + 0x8c#32 + 0x1c#32), mNs 0x0706#32 ] := by
    rcases fE1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x11_E1
    simp only [blockObs0, blockObs, mainP2AE0bSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
      XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, x11_E1, BitVec.add_zero, mNs,
        mSt]
  let e0Ws : List (BitVec 32) :=
    [ 0x000001ff#32, 0x00000500#32, 0xfffffb00#32, 0x00000400#32
    , 0x00000100#32, 0xfffffc00#32, 0x00000500#32, 0xfffffdff#32 ]
  have rJSg := xyzzRun_step1 0x0708 2 (.jal .x1 0xfffffe94#32) cJSg fE2 pcE2
    hC.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJSg, hfJSgEq⟩ : ∃ s, execXyzzOp cJSg (.jal .x1 0xfffffe94#32) 2 fE2 = s := ⟨_, rfl⟩
  rw [hfJSgEq] at rJSg
  have hfJSg : fJSg.pc = 0x059c#32 ∧ fJSg.getR .x1 = 0x070a#32 ∧ fJSg.getR .x2 = 0x0eec#32 ∧
      fJSg.getR .x10 = 0#32 ∧ FifosEq fJSg fE1 ∧ fJSg.mem = memWriteWords fCpP.mem 990 e0Ws := by
    rw [← hfJSgEq, ← hfE2Eq]
    rcases fE1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at mE1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2_E1 x11_E1 x13_E1 x15_E1
    dsimp only at pcE1; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2AE0bSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x2_E1, x11_E1, x13_E1, x15_E1, BitVec.add_zero,
      mE1, FifosEq]
    refine ⟨by decide +kernel, by decide +kernel, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, ?_⟩
    funext a
    simp only [e0Ws, memWriteWords]
    by_cases h0 : a = 990#10
    · subst h0; simp
    by_cases h1 : a = 991#10
    · subst h1; simp
    by_cases h2 : a = 992#10
    · subst h2; simp
    by_cases h3 : a = 993#10
    · subst h3; simp
    by_cases h4 : a = 994#10
    · subst h4; simp
    by_cases h5 : a = 995#10
    · subst h5; simp
    by_cases h6 : a = 996#10
    · subst h6; simp
    by_cases h7 : a = 997#10
    · subst h7; simp
    simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7]
  clear hfE2Eq hfJSgEq
  rcases hfJSg with ⟨pcJSg, x1_JSg, x2_JSg, x10_JSg, ffJSg, mJSg⟩
  have hRoJSg : FsRodataLoaded fJSg.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [mJSg, memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
      mCpP, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
      m3j, mFr, show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
      memWriteWords_out (by rw [hgWsL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo2j i hi
  have hfInit : xyzzWordsVal (memReadWords fJSg.mem 964 8) = p256 := by
    have h1 : memReadWords fJSg.mem 964 8 = roConstPWords := by
      have hEqCp : memReadWords fJSg.mem 964 8 = memReadWords fCpP.mem 964 8 :=
        memReadWords_congr_p2 fun j hj => by
          rw [mJSg, memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
      rw [hEqCp]
      have hRd : memReadWords fCpP.mem 964 8 = fsReadWords f3j 667 8 := by
        rw [mCpP, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
          show (0x0a6c#32 : BitVec 32).toNat / 4 = 667 by decide]
        exact (memReadWords_eq_fsReadWords
          { f3j with mem := memWriteWords f3j.mem 964 (fsReadWords f3j 667 8) } 964 8).trans
          (fsReadWords_memWriteWords_same f3j 964 _ (by rw [fsReadWords_length]; decide))
      have hRo3j : FsRodataLoaded f3j.mem := fun i hi => by
        have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
        rw [m3j, mFr, show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
          memWriteWords_out (by rw [hgWsL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
        exact hRo2j i hi
      rw [hRd]; exact fsReadWords_rodata_slice hRo3j 0 8 (by rw [xyzzRodataWords_length]; decide)
    rw [h1]; exact roConst_values_cert.1
  have hgInit : xyzzWordsVal (memReadWords fJSg.mem 955 8) = g0 := by
    have h1 : memReadWords fJSg.mem 955 8 = gWs := by
      have hEq : memReadWords fJSg.mem 955 8 = memReadWords fFr.mem 955 8 :=
        memReadWords_congr_p2 fun j hj => by
          rw [mJSg, memWriteWords_out (by decide) (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
            mCpP, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
            memWriteWords_out (by rw [fsReadWords_length]; omega)
              (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m3j]
      rw [hEq, mFr, show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide, ← hgWsL]
      exact (memReadWords_eq_fsReadWords
        { f2j with mem := memWriteWords f2j.mem 955 gWs } 955 gWs.length).trans
        (fsReadWords_memWriteWords_same f2j 955 gWs (by rw [hgWsL]; decide))
    rw [h1]; exact hgValEq
  have heInit : xyzzWordsVal (memReadWords fJSg.mem 990 8) = constE0SgPZz := by
    have h1 : memReadWords fJSg.mem 990 8 = e0Ws := by
      rw [mJSg]
      exact (memReadWords_eq_fsReadWords
        { fCpP with mem := memWriteWords fCpP.mem 990 e0Ws } 990 8).trans
        (fsReadWords_memWriteWords_same fCpP 990 e0Ws (by decide))
    rw [h1]; exact e0SgPZz_words_val_p2
  obtain ⟨fSg, rSg, pcSg, _, x2_Sg, hf0Sg, hSign, hD600, f123Sg, hprSg⟩ :=
    xyzz_run_safegcd_spec (fs := fJSg) (modN := false) (g0 := g0) (e0 := constE0SgPZz) (clks := cSg)
      pcJSg x2_JSg x1_JSg x10_JSg (by rw [ffJSg.1, ffE1.1, ffCpP.1, ff3j.1]; exact hf0Fr)
      (fsReadWords_rodata_slice hRoJSg 16 4 (by rw [xyzzRodataWords_length]; decide))
      hg0Pos hg0Lt hfInit hgInit heInit (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cSg]; rw [List.length_drop, hclks]; omega) d600 f600 g600 mat600 h600
  have hfull : XyzzRun (blockPcs 0x06bc mainP2A1Steps ++ [0x06c0#32] ++ copyW8Pcs ++
          blockPcs 0x06c2 mainP2A2Steps ++ [0x06c6#32] ++ feFreezePcs ++
          blockPcs 0x06c8 mainP2A3Steps ++ [0x06d2#32] ++ copyW8Pcs ++
          blockPcs 0x06d4 mainP2AE0aSteps ++ blockPcs 0x06ee mainP2AE0bSteps ++ [0x0708#32] ++
          sgRunPcs false)
        ([mNs 0x06bc#32, mNs 0x06be#32, mNs 0x06c0#32] ++
          copyW8Obs (0x0eec#32 + 0xd0#32) 0x0eec#32 ++
          [mNs 0x06c2#32, mNs 0x06c4#32, mNs 0x06c6#32] ++
            feFreezeObs 0x0eec#32 (0x0eec#32 + 0x40#32) ++
          [mNs 0x06c8#32, mNs 0x06ca#32, mNs 0x06ce#32, mNs 0x06d2#32] ++
          copyW8Obs (0x0eec#32 + 0x24#32) 0x0a6c#32 ++
          [ mNs 0x06d4#32, mNs 0x06d6#32, mNs 0x06da#32
          , mSt 0x06de#32 (0x0eec#32 + 0x8c#32 + 0xc#32), mSt 0x06e0#32 (0x0eec#32 + 0x8c#32 +
            0x10#32)
          , mNs 0x06e2#32, mSt 0x06e6#32 (0x0eec#32 + 0x8c#32 + 0x14#32), mNs 0x06e8#32
          , mSt 0x06ec#32 (0x0eec#32 + 0x8c#32 + 4#32)
          , mSt 0x06ee#32 (0x0eec#32 + 0x8c#32 + 0x18#32), mNs 0x06f0#32
          , mSt 0x06f4#32 (0x0eec#32 + 0x8c#32 + 8#32), mNs 0x06f6#32, mNs 0x06f8#32
          , mSt 0x06fc#32 (0x0eec#32 + 0x8c#32), mNs 0x06fe#32, mNs 0x0702#32
          , mSt 0x0704#32 (0x0eec#32 + 0x8c#32 + 0x1c#32)
          , mNs 0x0706#32, mNs 0x0708#32 ] ++ sgRunObs false) fs clks fSg :=
    xyzzRun_cast
      ((((((((((((r1.trans rJ1).trans rCp1).trans r2).trans rJ2).trans rFr).trans r3).trans
        rJ3).trans rCpP).trans rE1).trans rE2).trans rJSg).trans rSg)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObs1, hObs2, hObs3, hObsE1, hObsE2]
          simp only [fastOpObs_jal_p2, List.append_assoc, List.cons_append, List.nil_append])
      hSp.symm
  have hXPres : slotVal fSg 1007 = slotVal fs 955 := by
    unfold slotVal
    rw [← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
    have h1 : memReadWords fSg.mem 1007 8 = memReadWords fCp1.mem 1007 8 :=
      memReadWords_congr_p2 fun j hj => by
        rw [hprSg _ ⟨Or.inr (by rw [BitVec.toNat_ofNat]; omega), by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega⟩,
          mJSg, memWriteWords_out (by decide) (Or.inr (by simp [e0Ws, BitVec.toNat_ofNat]; omega)),
          mCpP, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inr (by rw [fsReadWords_length, BitVec.toNat_ofNat]; omega)),
          m3j, mFr, show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
          memWriteWords_out (by rw [hgWsL]; omega)
            (Or.inr (by rw [hgWsL, BitVec.toNat_ofNat]; omega)), m2j]
    have h2 : memReadWords fCp1.mem 1007 8 = memReadWords fs.mem 955 8 := by
      rw [mCp1, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
        show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide]
      have h3 := (memReadWords_eq_fsReadWords
        { f1j with mem := memWriteWords f1j.mem 1007 (fsReadWords f1j 955 8) } 1007 8).trans
        (fsReadWords_memWriteWords_same f1j 1007 _ (by rw [fsReadWords_length]; decide))
      rw [h3, ← memReadWords_eq_fsReadWords, m1j]
    rw [h1, h2]
  have h1015 : fSg.mem 1015#10 = fs.mem 1015#10 := by
    rw [hprSg 1015#10 (by decide), mJSg, memWriteWords_out (by decide) (Or.inr (by decide)),
      mCpP, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (Or.inr (by rw [fsReadWords_length]; decide)),
      m3j, mFr, show (0x0eec#32 : BitVec 32).toNat / 4 = 955 by decide,
      memWriteWords_out (by rw [hgWsL]; omega) (Or.inr (by rw [hgWsL]; decide)),
      m2j, mCp1, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (Or.inr (by rw [fsReadWords_length]; decide)),
      m1j]
  have hRoSg : FsRodataLoaded fSg.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hprSg _ ⟨Or.inl (by rw [BitVec.toNat_ofNat]; omega), by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
          omega⟩]
    exact hRoJSg i hi
  exact ⟨fSg, hfull, pcSg, x2_Sg, hf0Sg, hSign, hD600, hXPres, h1015, hRoSg,
    ⟨f123Sg.1.trans (ffJSg.2.1.trans (ffE1.2.1.trans (ffCpP.2.1.trans (ff3j.2.1.trans
       (f123Fr.1.trans (ff2j.2.1.trans (ffCp1.2.1.trans ff1j.2.1))))))),
     f123Sg.2.1.trans (ffJSg.2.2.1.trans (ffE1.2.2.1.trans (ffCpP.2.2.1.trans (ff3j.2.2.1.trans
       (f123Fr.2.1.trans (ff2j.2.2.1.trans (ffCp1.2.2.1.trans ff1j.2.2.1))))))),
     f123Sg.2.2.trans (ffJSg.2.2.2.trans (ffE1.2.2.2.trans (ffCpP.2.2.2.trans (ff3j.2.2.2.trans
       (f123Fr.2.2.trans (ff2j.2.2.2.trans (ffCp1.2.2.2.trans ff1j.2.2.2)))))))⟩⟩

private theorem main_p2a_post_mul {fMl : XyzzFastState} {k xAff : Nat}
    {mlWs : List (BitVec 32)} {clks : List (BitVec 30)}
    (pcMl : fMl.pc = 0x0720#32) (x2Ml : fMl.getR .x2 = 0x0eec#32)
    (x10Ml : fMl.getR .x10 = 0x0eec#32 + 0xd0#32)
    (hf0Ml : fMl.f0.entries = []) (hRoMl : FsRodataLoaded fMl.mem)
    (hMlRd : fsReadWords fMl ((0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4) 8 = mlWs)
    (hmlEqXAff : xyzzWordsVal mlWs % p256 = xAff)
    (hxAffLt : xAff < p256)
    (hxAffDef : xAff = (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1)
    (hclks : clks.length = 383) :
    ∃ fEnd : XyzzFastState,
      XyzzRun (blockPcs 0x0720 mainP2A7Steps ++ [0x0722#32] ++ feFreezePcs ++
          blockPcs 0x0724 mainP2A8Steps ++ [0x0728#32] ++ csubNPcs)
        ([mNs 0x0720#32, mNs 0x0722#32] ++
          feFreezeObs (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xd0#32) ++
          [mNs 0x0724#32, mNs 0x0726#32, mNs 0x0728#32] ++
          csubNObs (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xd0#32)) fMl clks fEnd ∧
      fEnd.pc = 0x072a#32 ∧ fEnd.getR .x2 = 0x0eec#32 ∧ fEnd.f0.entries = [] ∧
      xyzzWordsVal (memReadWords fEnd.mem 1007 8) = xyzzExpectedRNat k ∧
      fEnd.mem 1015#10 = fMl.mem 1015#10 ∧ FsRodataLoaded fEnd.mem ∧ F123Eq fEnd fMl := by
  let c7 := clks.take 1; let cJ7 := clks[1]'(by omega)
  let cFr2 := (clks.drop 2).take 190
  let c8 := (clks.drop 192).take 2; let cJ8 := clks[194]'(by omega)
  let cCs := clks.drop 195
  have hSp : clks = c7 ++ [cJ7] ++ cFr2 ++ c8 ++ [cJ8] ++ cCs := by
    calc clks = c7 ++ clks.drop 1 := (List.take_append_drop 1 clks).symm
      _ = c7 ++ [cJ7] ++ clks.drop 2 := by rw [xyzz_drop_split1 clks 1 (by omega)]; simp [cJ7]
      _ = c7 ++ [cJ7] ++ cFr2 ++ clks.drop 192 := by rw [xyzz_drop_cut clks 2 190]; simp [cFr2]
      _ = c7 ++ [cJ7] ++ cFr2 ++ c8 ++ clks.drop 194 := by rw [xyzz_drop_cut clks 192 2]; simp [c8]
      _ = _ := by rw [xyzz_drop_split1 clks 194 (by omega)]; simp [cJ8, cCs]
  have hC := mainP2A_certs
  have r7 := xyzzRun_block_anyClks 0x0720 mainP2A7Steps c7 fMl pcMl
    (by dsimp only [c7]; rw [List.length_take, hclks]; simp [mainP2A7Steps])
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, mainP2A7Steps, fastOpReady])
  obtain ⟨f7, hf7Eq⟩ : ∃ s, execXyzzBlock0 mainP2A7Steps fMl = s := ⟨_, rfl⟩
  rw [hf7Eq] at r7
  have pc7 : f7.pc = 0x0722#32 := by
    rw [← hf7Eq]; exact execXyzzBlock0_pc mainP2A7Steps 0x0720 fMl pcMl (by decide) (by decide)
  have hObs7 : blockObs0 0x0720 mainP2A7Steps fMl = [mNs 0x0720#32] := by
    simp only [blockObs0, blockObs, mainP2A7Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ7 := xyzzRun_step1 0x0722 2 (.jal .x1 0xfffffe16#32) cJ7 f7 pc7
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f7j, hf7jEq⟩ : ∃ s, execXyzzOp cJ7 (.jal .x1 0xfffffe16#32) 2 f7 = s := ⟨_, rfl⟩
  rw [hf7jEq] at rJ7
  have hf7j : f7j.pc = 0x0538#32 ∧ f7j.getR .x1 = 0x0724#32 ∧ f7j.getR .x2 = 0x0eec#32 ∧
      f7j.getR .x10 = 0x0eec#32 + 0xd0#32 ∧ f7j.getR .x11 = 0x0eec#32 + 0xd0#32 ∧
      FifosEq f7j fMl ∧ f7j.mem = fMl.mem := by
    rw [← hf7jEq, ← hf7Eq]
    have hspM := x2Ml
    rcases fMl with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspM x10Ml
    dsimp only at pcMl; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A7Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspM, x10Ml, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf7Eq hf7jEq
  rcases hf7j with ⟨pc7j, x1_7j, x2_7j, x10_7j, x11_7j, ff7j, m7j⟩
  have hRo7j : FsRodataLoaded f7j.mem := m7j ▸ hRoMl
  obtain ⟨fFr2, fr2Ws, rFr2, hfr2L, hfr2V, _, pcFr2, _, x2Fr2, x10Fr2, _, _, hf0Fr2, f123Fr2,
    mFr2⟩ :=
    xyzz_fe_freeze_spec (fs := f7j) (clks := cFr2) pc7j x10_7j x11_7j x1_7j
      (by rw [ff7j.1]; exact hf0Ml)
      (fsReadWords_rodata_slice hRo7j 0 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cFr2]; rw [List.length_take, List.length_drop, hclks]; decide)
  have hfr2Eq : xyzzWordsVal fr2Ws = xAff := by
    rw [hfr2V, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      ← memReadWords_eq_fsReadWords, m7j, memReadWords_eq_fsReadWords,
      show 1007 = (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 by decide, hMlRd]
    exact hmlEqXAff
  have r8 := xyzzRun_block_anyClks 0x0724 mainP2A8Steps c8 fFr2 pcFr2
    (by dsimp only [c8]; rw [List.length_take, List.length_drop, hclks]; simp [mainP2A8Steps])
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by simp [blockReady0, blockReady, mainP2A8Steps, fastOpReady])
  obtain ⟨f8, hf8Eq⟩ : ∃ s, execXyzzBlock0 mainP2A8Steps fFr2 = s := ⟨_, rfl⟩
  rw [hf8Eq] at r8
  have pc8 : f8.pc = 0x0728#32 := by
    rw [← hf8Eq]; exact execXyzzBlock0_pc mainP2A8Steps 0x0724 fFr2 pcFr2 (by decide) (by decide)
  have hObs8 : blockObs0 0x0724 mainP2A8Steps fFr2 = [mNs 0x0724#32, mNs 0x0726#32] := by
    simp only [blockObs0, blockObs, mainP2A8Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ8 := xyzzRun_step1 0x0728 2 (.jal .x1 0xfffffe1c#32) cJ8 f8 pc8
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f8j, hf8jEq⟩ : ∃ s, execXyzzOp cJ8 (.jal .x1 0xfffffe1c#32) 2 f8 = s := ⟨_, rfl⟩
  rw [hf8jEq] at rJ8
  have hf8j : f8j.pc = 0x0544#32 ∧ f8j.getR .x1 = 0x072a#32 ∧ f8j.getR .x2 = 0x0eec#32 ∧
      f8j.getR .x10 = 0x0eec#32 + 0xd0#32 ∧ f8j.getR .x11 = 0x0eec#32 + 0xd0#32 ∧
      f8j.getR .x14 = 0#32 ∧ FifosEq f8j fFr2 ∧ f8j.mem = fFr2.mem := by
    rw [← hf8jEq, ← hf8Eq]
    have hspF2 := x2Fr2.trans x2_7j
    rcases fFr2 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspF2 x10Fr2
    dsimp only at pcFr2; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A8Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspF2, x10Fr2, BitVec.zero_add, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf8Eq hf8jEq
  rcases hf8j with ⟨pc8j, x1_8j, x2_8j, x10_8j, x11_8j, x14_8j, ff8j, m8j⟩
  have hRo8j : FsRodataLoaded f8j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m8j, mFr2, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [hfr2L]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo7j i hi
  have hf8jRd : fsReadWords f8j ((0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4) 8 = fr2Ws := by
    rw [show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      ← memReadWords_eq_fsReadWords, m8j, mFr2,
      show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide, ← hfr2L]
    exact (memReadWords_eq_fsReadWords
      { f7j with mem := memWriteWords f7j.mem 1007 fr2Ws } 1007 fr2Ws.length).trans
      (fsReadWords_memWriteWords_same f7j 1007 fr2Ws (by rw [hfr2L]; decide))
  obtain ⟨fEnd, rWs, rCs, hrL, hrV, _, pcEnd, _, x2End, _, _, _, hf0End, f123End, mEnd⟩ :=
    xyzz_csub_n_spec (fs := f8j) (clks := cCs) pc8j x10_8j x11_8j x14_8j (Or.inl rfl) x1_8j
      (by rw [ff8j.1]; exact hf0Fr2)
      (fsReadWords_rodata_slice hRo8j 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hf8jRd, hfr2Eq]; simp; exact Nat.lt_trans hxAffLt p256_lt_two_n256)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCs]; rw [List.length_drop, hclks])
  have hRun : XyzzRun (blockPcs 0x0720 mainP2A7Steps ++ [0x0722#32] ++ feFreezePcs ++
        blockPcs 0x0724 mainP2A8Steps ++ [0x0728#32] ++ csubNPcs)
      ([mNs 0x0720#32, mNs 0x0722#32] ++
        feFreezeObs (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xd0#32) ++
        [mNs 0x0724#32, mNs 0x0726#32, mNs 0x0728#32] ++
        csubNObs (0x0eec#32 + 0xd0#32) (0x0eec#32 + 0xd0#32)) fMl clks fEnd :=
    xyzzRun_cast (((((r7.trans rJ7).trans rFr2).trans r8).trans rJ8).trans rCs)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObs7, hObs8]
          simp only [fastOpObs_jal_p2, List.append_assoc, List.cons_append, List.nil_append])
      hSp.symm
  have hrOut : xyzzWordsVal (memReadWords fEnd.mem 1007 8) = xyzzExpectedRNat k := by
    have hRd : memReadWords fEnd.mem 1007 8 = rWs := by
      rw [mEnd, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide, ← hrL]
      exact (memReadWords_eq_fsReadWords
        { f8j with mem := memWriteWords f8j.mem 1007 rWs } 1007 rWs.length).trans
        (fsReadWords_memWriteWords_same f8j 1007 rWs (by rw [hrL]; decide))
    rw [hRd, hrV, hf8jRd, hfr2Eq, hxAffDef]; simp [xyzzExpectedRNat]
  have h1015 : fEnd.mem 1015#10 = fMl.mem 1015#10 := by
    rw [mEnd, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [hrL]; decide) (Or.inr (by rw [hrL]; decide)),
      m8j, mFr2, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [hfr2L]; decide) (Or.inr (by rw [hfr2L]; decide)), m7j]
  have hRoEnd : FsRodataLoaded fEnd.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [mEnd, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [hrL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo8j i hi
  exact ⟨fEnd, hRun, pcEnd, x2End.trans x2_8j, hf0End, hrOut, h1015, hRoEnd,
    ⟨f123End.1.trans (ff8j.2.1.trans (f123Fr2.1.trans ff7j.2.1)),
     f123End.2.1.trans (ff8j.2.2.1.trans (f123Fr2.2.1.trans ff7j.2.2.1)),
     f123End.2.2.trans (ff8j.2.2.2.trans (f123Fr2.2.2.trans ff7j.2.2.2))⟩⟩

/-- **Exact Phase-2A (`0x06bc..0x0728`, `1,856 + sgRunSteps false` steps) Contract:**
Computes canonical `r = xyzzExpectedRNat k < n256` at `1007..1014` (`208(sp)`) from
Montgomery XYZZ `(X_mont, ZZ_mont)` at `955..962` and `971..978`, preserving `sp = 0x0eec#32`,
`f0.entries = []`, `F123Eq`, `FsRodataLoaded`, and `start_cycle` (`1015`). -/
theorem main_p2a_spec {fs : XyzzFastState} {k : Nat} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x06bc#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hro : FsRodataLoaded fs.mem) (hk1 : 1 ≤ k) (hkLt : k < n256)
    (hzzNz : fromMont (slotVal fs 971) % p256 ≠ 0)
    (hxRel : fromMont (slotVal fs 955) % p256 =
      ((jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1 *
        fromMont (slotVal fs 971)) % p256)
    (hclks : clks.length = mainP2ASteps) :
    ∃ fs' : XyzzFastState,
      XyzzRun mainP2APcs mainP2AObs fs clks fs' ∧
      fs'.pc = 0x072a#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      xyzzWordsVal (memReadWords fs'.mem 1007 8) = xyzzExpectedRNat k ∧
      fs'.mem 1015#10 = fs.mem 1015#10 ∧ FsRodataLoaded fs'.mem ∧ F123Eq fs' fs := by
  let xAff := (jacToAffPair (ecdsaJacScalarMul k (ecdsaJacOfAff Gx Gy))).1
  have hxAffLt : xAff < p256 := by
    obtain ⟨xo, _, hxoLt, _, _, hxoEq⟩ := affZMul_oddAdjust_x hk1 hkLt
    dsimp only [xAff]; rw [← hxoEq]; exact hxoLt
  let nPrep := 320 + sgRunSteps false
  have hLenAll : clks.length = nPrep + 1536 := by
    dsimp only [nPrep]; rw [hclks]; unfold mainP2ASteps; omega
  let cPr := clks.take nPrep
  let c4 := (clks.drop nPrep).take 3; let cJ4 := clks[nPrep + 3]'(by omega)
  let cFr1 := (clks.drop (nPrep + 4)).take 190
  let c5 := (clks.drop (nPrep + 194)).take 3; let cJ5 := clks[nPrep + 197]'(by omega)
  let cCn := (clks.drop (nPrep + 198)).take 136
  let c6 := (clks.drop (nPrep + 334)).take 2; let cJ6 := clks[nPrep + 336]'(by omega)
  let cMl := (clks.drop (nPrep + 337)).take 816
  let cPost := clks.drop (nPrep + 1153)
  have hSp : clks = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ c5 ++ [cJ5] ++ cCn ++ c6 ++ [cJ6] ++ cMl ++
      cPost := by
    calc clks = cPr ++ clks.drop nPrep := (List.take_append_drop nPrep clks).symm
      _ = cPr ++ c4 ++ clks.drop (nPrep + 3) := by rw [xyzz_drop_cut clks nPrep 3]; simp [c4]
      _ = cPr ++ c4 ++ [cJ4] ++ clks.drop (nPrep + 4) := by
          rw [xyzz_drop_split1 clks (nPrep + 3) (by omega), show nPrep + 3 + 1 = nPrep + 4 by omega]
          simp [cJ4]
      _ = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ clks.drop (nPrep + 194) := by
          rw [xyzz_drop_cut clks (nPrep + 4) 190, show nPrep + 4 + 190 = nPrep + 194 by omega]
          simp [cFr1]
      _ = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ c5 ++ clks.drop (nPrep + 197) := by
          rw [xyzz_drop_cut clks (nPrep + 194) 3, show nPrep + 194 + 3 = nPrep + 197 by omega]
          simp [c5]
      _ = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ c5 ++ [cJ5] ++ clks.drop (nPrep + 198) := by
          rw [xyzz_drop_split1 clks (nPrep + 197) (by omega),
            show nPrep + 197 + 1 = nPrep + 198 by omega]; simp [cJ5]
      _ = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ c5 ++ [cJ5] ++ cCn ++ clks.drop (nPrep + 334) := by
          rw [xyzz_drop_cut clks (nPrep + 198) 136, show nPrep + 198 + 136 = nPrep + 334 by omega]
          simp [cCn]
      _ = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ c5 ++ [cJ5] ++ cCn ++ c6 ++ clks.drop (nPrep + 336) := by
          rw [xyzz_drop_cut clks (nPrep + 334) 2, show nPrep + 334 + 2 = nPrep + 336 by omega]
          simp [c6]
      _ = cPr ++ c4 ++ [cJ4] ++ cFr1 ++ c5 ++ [cJ5] ++ cCn ++ c6 ++ [cJ6] ++
            clks.drop (nPrep + 337) := by
          rw [xyzz_drop_split1 clks (nPrep + 336) (by omega),
            show nPrep + 336 + 1 = nPrep + 337 by omega]; simp [cJ6]
      _ = _ := by
          rw [xyzz_drop_cut clks (nPrep + 337) 816, show nPrep + 337 + 816 = nPrep + 1153 by omega]
          simp [cMl, cPost]
  let g0 := slotVal fs 971 % p256
  rcases h600 : divstep2Iter 600 1 (p256 : Int) (g0 : Int) with ⟨d600, f600, g600, mat600⟩
  obtain ⟨fPr, rPr, pcPr, x2Pr, hf0Pr, hSign, hD600, hXPres, h1015Pr, hRoPr, f123Pr⟩ :=
    main_p2a_prep (clks := cPr) hpc hsp hf0 hro hzzNz
      (by dsimp only [cPr, nPrep]; rw [List.length_take, hLenAll]; omega) d600 f600 g600 mat600 h600
  have hC := mainP2A_certs
  let fSign : BitVec 32 := if f600 = 1 then 0#32 else 0xffffffff#32
  have hSignEq : fPr.getR .x15 = fSign ∧ (f600 = 1 ∨ f600 = -1) := by
    rcases hSign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simpa [fSign, h1] using h2, Or.inl h1⟩
    · exact ⟨by simp [fSign, h1, h2], Or.inr h1⟩
  -- 5. Store f_sign at 1016, freeze d_new (998)
  have r4 := xyzzRun_block_anyClks 0x070a mainP2A4Steps c4 fPr pcPr
    (by dsimp only [c4]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2A4Steps])
    rfl hC.2.2.2.2.2.2.2.2.2.1 (by
      rcases fPr with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2Pr
      simp only [blockReady0, blockReady, mainP2A4Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2Pr]
      exact ⟨by decide, trivial, trivial, trivial⟩)
  obtain ⟨f4, hf4Eq⟩ : ∃ s, execXyzzBlock0 mainP2A4Steps fPr = s := ⟨_, rfl⟩
  rw [hf4Eq] at r4
  have pc4 : f4.pc = 0x0710#32 := by
    rw [← hf4Eq]; exact execXyzzBlock0_pc mainP2A4Steps 0x070a fPr pcPr (by decide) (by decide)
  have hObs4 : blockObs0 0x070a mainP2A4Steps fPr =
      [mSt 0x070a#32 (0x0eec#32 + 0xf4#32), mNs 0x070c#32, mNs 0x070e#32] := by
    rcases fPr with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2Pr
    simp only [blockObs0, blockObs, mainP2A4Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2Pr, mSt, mNs]
  have rJ4 := xyzzRun_step1 0x0710 2 (.jal .x1 0xfffffe28#32) cJ4 f4 pc4
    hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f4j, hf4jEq⟩ : ∃ s, execXyzzOp cJ4 (.jal .x1 0xfffffe28#32) 2 f4 = s := ⟨_, rfl⟩
  rw [hf4jEq] at rJ4
  have hf4j : f4j.pc = 0x0538#32 ∧ f4j.getR .x1 = 0x0712#32 ∧ f4j.getR .x2 = 0x0eec#32 ∧
      f4j.getR .x10 = 0x0eec#32 + 0xac#32 ∧ f4j.getR .x11 = 0x0eec#32 + 0xac#32 ∧
      FifosEq f4j fPr ∧ f4j.mem = fun a => if a == 1016#10 then fSign else fPr.mem a := by
    rw [← hf4jEq, ← hf4Eq]
    have hx15 := hSignEq.1
    rcases fPr with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2Pr hx15
    dsimp only at pcPr; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A4Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x2Pr, hx15, BitVec.zero_add,
      show (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10 by decide, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf4Eq hf4jEq
  rcases hf4j with ⟨pc4j, x1_4j, x2_4j, x10_4j, x11_4j, ff4j, m4j⟩
  have hRo4j : FsRodataLoaded f4j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m4j]
    have hne : BitVec.ofNat 10 (667 + i) ≠ 1016#10 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hRoPr i hi
  obtain ⟨fFr1, dFrWs, rFr1, hdFrL, hdFrV, hdFrLt, pcFr1, _, x2Fr1, x10Fr1, _, _, hf0Fr1, f123Fr1,
    mFr1⟩ :=
    xyzz_fe_freeze_spec (fs := f4j) (clks := cFr1) pc4j x10_4j x11_4j x1_4j
      (by rw [ff4j.1]; exact hf0Pr)
      (fsReadWords_rodata_slice hRo4j 0 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cFr1]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have hdFrMod : (xyzzWordsVal dFrWs : Int) % (p256 : Int) =
      (mat600.v * (constE0SgPZz : Int)) % (p256 : Int) := by
    have hRd : fsReadWords f4j ((0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4) 8 =
        memReadWords fPr.mem 998 8 := by
      rw [show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
        ← memReadWords_eq_fsReadWords]
      exact memReadWords_congr_p2 fun j hj => by
        rw [m4j]
        have hne : BitVec.ofNat 10 (998 + j) ≠ 1016#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp [beq_false_of_ne hne]
    rw [hdFrV, hRd,
      show ((xyzzWordsVal (memReadWords fPr.mem 998 8) % p256 : Nat) : Int) % (p256 : Int) =
      (xyzzWordsVal (memReadWords fPr.mem 998 8) : Int) % (p256 : Int) by
        exact_mod_cast Nat.mod_mod _ p256]
    exact hD600
  -- 6. Load f_sign, srli 31, fe_cneg_p(998, 998, neg)
  have r5 := xyzzRun_block_anyClks 0x0712 mainP2A5Steps c5 fFr1 pcFr1
    (by dsimp only [c5]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2A5Steps])
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.1 (by
      have hspF := x2Fr1.trans x2_4j
      rcases fFr1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspF
      simp only [blockReady0, blockReady, mainP2A5Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hspF]
      exact ⟨by decide, trivial, trivial, trivial⟩)
  obtain ⟨f5, hf5Eq⟩ : ∃ s, execXyzzBlock0 mainP2A5Steps fFr1 = s := ⟨_, rfl⟩
  rw [hf5Eq] at r5
  have pc5 : f5.pc = 0x0718#32 := by
    rw [← hf5Eq]; exact execXyzzBlock0_pc mainP2A5Steps 0x0712 fFr1 pcFr1 (by decide) (by decide)
  have hObs5 : blockObs0 0x0712 mainP2A5Steps fFr1 =
      [mLd 0x0712#32 (0x0eec#32 + 0xf4#32), mNs 0x0714#32, mNs 0x0716#32] := by
    have hspF := x2Fr1.trans x2_4j
    rcases fFr1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspF
    simp only [blockObs0, blockObs, mainP2A5Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hspF, mLd, mNs]
  have rJ5 := xyzzRun_step1 0x0718 2 (.jal .x1 0xfffffddc#32) cJ5 f5 pc5
    hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f5j, hf5jEq⟩ : ∃ s, execXyzzOp cJ5 (.jal .x1 0xfffffddc#32) 2 f5 = s := ⟨_, rfl⟩
  rw [hf5jEq] at rJ5
  let negBit : BitVec 32 := if f600 = 1 then 0#32 else 1#32
  have hNegShr : fSign >>> 31 = negBit := by
    dsimp only [fSign, negBit]; split <;> decide
  have hm1016Fr1 : fFr1.mem 1016#10 = fSign := by
    rw [mFr1, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdFrL]; decide) (Or.inr (by rw [hdFrL]; decide)), m4j]; simp
  have hf5j : f5j.pc = 0x04f4#32 ∧ f5j.getR .x1 = 0x071a#32 ∧ f5j.getR .x2 = 0x0eec#32 ∧
      f5j.getR .x10 = 0x0eec#32 + 0xac#32 ∧ f5j.getR .x11 = 0x0eec#32 + 0xac#32 ∧
      f5j.getR .x12 = negBit ∧ FifosEq f5j fFr1 ∧ f5j.mem = fFr1.mem := by
    rw [← hf5jEq, ← hf5Eq]
    have hspF := x2Fr1.trans x2_4j
    rcases fFr1 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm1016Fr1
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspF x10Fr1
    dsimp only at pcFr1; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A5Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspF, x10Fr1, BitVec.zero_add,
      show (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10 by decide,
      hm1016Fr1, hNegShr, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf5Eq hf5jEq
  rcases hf5j with ⟨pc5j, x1_5j, x2_5j, x10_5j, x11_5j, x12_5j, ff5j, m5j⟩
  have hRo5j : FsRodataLoaded f5j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m5j, mFr1, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdFrL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo4j i hi
  have hd5jRd : fsReadWords f5j ((0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4) 8 = dFrWs := by
    rw [show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      ← memReadWords_eq_fsReadWords, m5j, mFr1,
      show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide, ← hdFrL]
    exact (memReadWords_eq_fsReadWords
      { f4j with mem := memWriteWords f4j.mem 998 dFrWs } 998 dFrWs.length).trans
      (fsReadWords_memWriteWords_same f4j 998 dFrWs (by rw [hdFrL]; decide))
  obtain ⟨fCn, dCnWs, rCn, hdCnL, hdCnV, pcCn, _, x2Cn, _, _, _, ffCn, mCn⟩ :=
    xyzz_fe_cneg_p_spec (fs := f5j) (clks := cCn) pc5j x10_5j x11_5j x12_5j x1_5j
      (by dsimp only [negBit]; split <;> simp)
      (fsReadWords_rodata_slice hRo5j 0 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hd5jRd]; exact Nat.le_of_lt hdFrLt)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCn]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  -- Connect dCnWs to safegcd_600_direct_zz_inv!
  have hToMZZ : toMont (fromMont (slotVal fs 971)) = g0 := by rw [toMont_fromMont]
  have hDir := safegcd_600_direct_zz_inv (fromMont (slotVal fs 955)) (fromMont (slotVal fs 971))
    hzzNz d600 f600 g600 mat600 (hToMZZ.symm ▸ h600)
  dsimp only at hDir
  let dOut : Nat := ((f600 * mat600.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat
  have hdCnModP : xyzzWordsVal dCnWs % p256 = dOut := by
    rw [hdCnV, hd5jRd]
    have hEq := mod_toNat_sign p256_pos hdFrLt hSignEq.2 hdFrMod
    dsimp only [dOut]; rw [← hEq]
    dsimp only [negBit]
    by_cases h1 : f600 = 1
    · simp only [h1, ↓reduceIte]; exact Nat.mod_eq_of_lt hdFrLt
    · simp only [h1, ↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
      by_cases hz : xyzzWordsVal dFrWs = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
  -- 7. fe_mul_ip(1007, 998) + fe_freeze(1007, 1007) + csub_n(1007, 1007, 0)
  have r6 := xyzzRun_block_anyClks 0x071a mainP2A6Steps c6 fCn pcCn
    (by dsimp only [c6]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2A6Steps])
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by
      simp [blockReady0, blockReady, mainP2A6Steps, fastOpReady])
  obtain ⟨f6, hf6Eq⟩ : ∃ s, execXyzzBlock0 mainP2A6Steps fCn = s := ⟨_, rfl⟩
  rw [hf6Eq] at r6
  have pc6 : f6.pc = 0x071e#32 := by
    rw [← hf6Eq]; exact execXyzzBlock0_pc mainP2A6Steps 0x071a fCn pcCn (by decide) (by decide)
  have hObs6 : blockObs0 0x071a mainP2A6Steps fCn = [mNs 0x071a#32, mNs 0x071c#32] := by
    simp only [blockObs0, blockObs, mainP2A6Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ6 := xyzzRun_step1 0x071e 2 (.jal .x1 0xfffffab8#32) cJ6 f6 pc6
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f6j, hf6jEq⟩ : ∃ s, execXyzzOp cJ6 (.jal .x1 0xfffffab8#32) 2 f6 = s := ⟨_, rfl⟩
  rw [hf6jEq] at rJ6
  have hf6j : f6j.pc = 0x01d6#32 ∧ f6j.getR .x1 = 0x0720#32 ∧ f6j.getR .x2 = 0x0eec#32 ∧
      f6j.getR .x10 = 0x0eec#32 + 0xd0#32 ∧ f6j.getR .x12 = 0x0eec#32 + 0xac#32 ∧
      FifosEq f6j fCn ∧ f6j.mem = fCn.mem := by
    rw [← hf6jEq, ← hf6Eq]
    have hspC := x2Cn.trans x2_5j
    rcases fCn with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspC
    dsimp only at pcCn; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2A6Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspC, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf6Eq hf6jEq
  rcases hf6j with ⟨pc6j, x1_6j, x2_6j, x10_6j, x12_6j, ff6j, m6j⟩
  obtain ⟨fMl, mlWs, rMl, hmlL, _, hmlMod, pcMl, _, x2Ml, x10Ml, hf0Ml, f123Ml, mMl⟩ :=
    xyzz_fe_mul_ip_spec (fs := f6j) (clks := cMl) pc6j x2_6j x10_6j x12_6j x1_6j
      (by rw [ff6j.1, ffCn.1, ff5j.1]; exact hf0Fr1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (Or.inr (by decide)) (Or.inr (by decide))
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cMl]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have hMlRd : fsReadWords fMl ((0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4) 8 = mlWs := by
    rw [show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      ← memReadWords_eq_fsReadWords, mMl,
      show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide, ← hmlL]
    let m0 := memWriteWords f6j.mem ((0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4)
      [0x0720#32, 0x0eec#32 + 0xd0#32, 0#32]
    exact (memReadWords_eq_fsReadWords
      { f6j with mem := memWriteWords m0 1007 mlWs } 1007 mlWs.length).trans
      (fsReadWords_memWriteWords_same { f6j with mem := m0 } 1007 mlWs (by rw [hmlL]; decide))
  have hprMl : ∀ a : BitVec 10, (a.toNat < 952 ∨ 955 ≤ a.toNat) →
      (a.toNat < 1007 ∨ 1015 ≤ a.toNat) → fMl.mem a = f6j.mem a := fun a h1 h2 => by
    rw [mMl, show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
      memWriteWords_out (by rw [hmlL]; omega) (by rw [hmlL]; omega),
      show (0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4 = 952 by decide,
      memWriteWords_out (by decide) (by simp; omega)]
  have hmlEqXAff : xyzzWordsVal mlWs % p256 = xAff := by
    have hA : xyzzWordsVal (fsReadWords f6j ((0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4) 8) =
        slotVal fs 955 := by
      rw [← hXPres]; unfold slotVal
      rw [show (0x0eec#32 + 0xd0#32 : BitVec 32).toNat / 4 = 1007 by decide,
        ← memReadWords_eq_fsReadWords, ← memReadWords_eq_fsReadWords]
      exact congrArg xyzzWordsVal (memReadWords_congr_p2 fun j hj => by
        rw [m6j, mCn, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
          memWriteWords_out (by rw [hdCnL]; omega)
            (Or.inr (by rw [hdCnL, BitVec.toNat_ofNat]; omega)),
          m5j, mFr1, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
          memWriteWords_out (by rw [hdFrL]; omega)
            (Or.inr (by rw [hdFrL, BitVec.toNat_ofNat]; omega)),
          m4j]
        have hne : BitVec.ofNat 10 (1007 + j) ≠ 1016#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp [beq_false_of_ne hne])
    have hB : xyzzWordsVal (fsReadWords f6j ((0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4) 8) =
        xyzzWordsVal dCnWs := by
      rw [show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
        ← memReadWords_eq_fsReadWords, m6j, mCn,
        show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide, ← hdCnL]
      have hRd := (memReadWords_eq_fsReadWords
        { f5j with mem := memWriteWords f5j.mem 998 dCnWs } 998 dCnWs.length).trans
        (fsReadWords_memWriteWords_same f5j 998 dCnWs (by rw [hdCnL]; decide))
      rw [hRd]
    rw [hmlMod, hA, hB]
    have hToMX : toMont (fromMont (slotVal fs 955)) % p256 = slotVal fs 955 % p256 := by
      rw [toMont_fromMont, Nat.mod_mod]
    have hdOutLt : dOut < p256 := by
      dsimp only [dOut]
      have hPos : (0 : Int) < (p256 : Int) := by exact_mod_cast p256_pos
      have hNe : (p256 : Int) ≠ 0 := by omega
      exact Int.ofNat_lt.mp (by
        rw [show Int.emod _ _ = _ % _ from rfl, Int.toNat_of_nonneg (Int.emod_nonneg _ hNe)]
        exact Int.emod_lt_of_pos _ hPos)
    have hCng : montMul (slotVal fs 955) (xyzzWordsVal dCnWs) =
        montMul (toMont (fromMont (slotVal fs 955)))
          ((f600 * mat600.v * (constE0SgPZz : Int)).emod (p256 : Int)).toNat :=
      toFp_montMul_congr hToMX.symm
        (by change xyzzWordsVal dCnWs % p256 = dOut % p256; rw [hdCnModP, Nat.mod_eq_of_lt hdOutLt])
    rw [hCng, hDir.2.2.2.2, Nat.mul_mod, hxRel, ← Nat.mul_mod, Nat.mul_assoc,
      Nat.mul_mod xAff, hDir.2.2.2.1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hxAffLt]
  -- 8. fe_freeze(1007, 1007) + csub_n(1007, 1007, 0)
  have hRoMl : FsRodataLoaded fMl.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hprMl _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))
          (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
      m6j, mCn, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdCnL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo5j i hi
  obtain ⟨fEnd, rPost, pcEnd, x2End, hf0End, hrOut, h1015P, hRoEnd, f123Post⟩ :=
    main_p2a_post_mul (k := k) (xAff := xAff) (clks := cPost) pcMl x2Ml x10Ml hf0Ml hRoMl
      hMlRd hmlEqXAff hxAffLt rfl (by dsimp only [cPost]; rw [List.length_drop, hLenAll]; omega)
  have hfull : XyzzRun mainP2APcs mainP2AObs fs clks fEnd :=
    xyzzRun_cast ((((((((((rPr.trans r4).trans rJ4).trans rFr1).trans r5).trans rJ5).trans
      rCn).trans r6).trans rJ6).trans rMl).trans rPost)
      (by simp only [mainP2APcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObs4, hObs5, hObs6]
          simp only [mainP2AObs, fastOpObs_jal_p2, List.append_assoc, List.cons_append,
            List.nil_append])
      hSp.symm
  have h1015 : fEnd.mem 1015#10 = fs.mem 1015#10 := by
    rw [h1015P, hprMl 1015#10 (by decide) (by decide), m6j, mCn,
      show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdCnL]; decide) (Or.inr (by rw [hdCnL]; decide)),
      m5j, mFr1, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdFrL]; decide) (Or.inr (by rw [hdFrL]; decide)), m4j]
    simp [h1015Pr]
  exact ⟨fEnd, hfull, pcEnd, x2End, hf0End, hrOut, h1015, hRoEnd,
    ⟨f123Post.1.trans (f123Ml.1.trans (ff6j.2.1.trans (ffCn.2.1.trans (ff5j.2.1.trans
       (f123Fr1.1.trans (ff4j.2.1.trans f123Pr.1)))))),
     f123Post.2.1.trans (f123Ml.2.1.trans (ff6j.2.2.1.trans (ffCn.2.2.1.trans (ff5j.2.2.1.trans
       (f123Fr1.2.1.trans (ff4j.2.2.1.trans f123Pr.2.1)))))),
     f123Post.2.2.trans (f123Ml.2.2.trans (ff6j.2.2.2.trans (ffCn.2.2.2.trans (ff5j.2.2.2.trans
       (f123Fr1.2.2.trans (ff4j.2.2.2.trans f123Pr.2.2))))))⟩⟩

/-! ## 2. Phase 2B (`0x072a..0x0764`): SafeGCD `k⁻¹ · R²` Mod `n256` -/

/-- **Exact Phase-2B (`0x072a..0x0764`, `481 + sgRunSteps true` steps) Contract:**
Pops 8-word `k` from `FIFO3`, runs 600-step SafeGCD mod `n256` with `const_e0_n_r2`, and
reduces via `csub_n` + `cneg_n` -> canonical `kInvR2 < n256` at `998..1005` (`172(sp)`),
matching `safegcd_600_ecdsa_s_1core`, while preserving `r` (`1007..1014`), `start_cycle` (`1015`),
`FIFO1`, `FIFO2`, and `FsRodataLoaded`. -/
private theorem main_p2b_prep {fs : XyzzFastState} {kWs dWs zWs : List (BitVec 32)}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x072a#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = zWs) (hf3 : fs.f3.entries = kWs)
    (hro : FsRodataLoaded fs.mem) (hkL : kWs.length = 8)
    (hclks : clks.length = 152) :
    ∃ fJSg : XyzzFastState,
      XyzzRun (blockPcs 0x072a mainP2BKPreSteps ++
          (List.range 8).flatMap (fun _ => blockPcs 0x072e mainP2BKBodySteps ++ [0x0736#32]) ++
          blockPcs 0x0738 mainP2B1Steps ++ [0x0742#32] ++ copyW8Pcs ++
          blockPcs 0x0744 mainP2B2Steps ++ [0x074e#32] ++ copyW8Pcs ++
          [0x0750#32, 0x0752#32])
        ([mNs 0x072a#32, mNs 0x072c#32] ++
          (List.range 8).flatMap (fun i =>
            [ mNs 0x072e#32, mSt 0x0730#32 (BitVec.ofNat 32 (4 * (955 + i)))
            , mNs 0x0732#32, mNs 0x0734#32, mNs 0x0736#32 ]) ++
          [mNs 0x0738#32, mNs 0x073a#32, mNs 0x073e#32, mNs 0x0742#32] ++
          copyW8Obs (0x0eec#32 + 0x24#32) 0x0a8c#32 ++
          [mNs 0x0744#32, mNs 0x0746#32, mNs 0x074a#32, mNs 0x074e#32] ++
          copyW8Obs (0x0eec#32 + 0x8c#32) 0x0abc#32 ++
          [mNs 0x0750#32, mNs 0x0752#32]) fs clks fJSg ∧
      fJSg.pc = 0x059c#32 ∧ fJSg.getR .x1 = 0x0754#32 ∧ fJSg.getR .x2 = 0x0eec#32 ∧
      fJSg.getR .x10 = 1#32 ∧
      fJSg.f0.entries = [] ∧ fJSg.f1.entries = dWs ∧ fJSg.f2.entries = zWs ∧
      fJSg.f3.entries = [] ∧
      xyzzWordsVal (memReadWords fJSg.mem 964 8) = n256 ∧
      xyzzWordsVal (memReadWords fJSg.mem 955 8) = xyzzWordsVal kWs ∧
      xyzzWordsVal (memReadWords fJSg.mem 990 8) = constE0NR2 ∧
      FsRodataLoaded fJSg.mem ∧
      (∀ a : BitVec 10, 1007 ≤ a.toNat ∧ a.toNat ≤ 1015 → fJSg.mem a = fs.mem a) := by
  let k := xyzzWordsVal kWs
  have hLenAll : clks.length = 152 := hclks
  let cKP := clks.take 2; let cKB := (clks.drop 2).take 40
  let c1 := (clks.drop 42).take 3; let cJ1 := clks[45]'(by omega)
  let cCpN := (clks.drop 46).take 50
  let c2 := (clks.drop 96).take 3; let cJ2 := clks[99]'(by omega)
  let cCpE := (clks.drop 100).take 50
  let cL1 := clks[150]'(by omega); let cJSg := clks[151]'(by omega)
  have hSp : clks = cKP ++ cKB ++ c1 ++ [cJ1] ++ cCpN ++ c2 ++ [cJ2] ++ cCpE ++ [cL1] ++
      [cJSg] := by
    calc clks = cKP ++ clks.drop 2 := (List.take_append_drop 2 clks).symm
      _ = cKP ++ cKB ++ clks.drop 42 := by rw [xyzz_drop_cut clks 2 40]; simp [cKB]
      _ = cKP ++ cKB ++ c1 ++ clks.drop 45 := by rw [xyzz_drop_cut clks 42 3]; simp [c1]
      _ = cKP ++ cKB ++ c1 ++ [cJ1] ++ clks.drop 46 := by
          rw [xyzz_drop_split1 clks 45 (by omega)]; simp [cJ1]
      _ = cKP ++ cKB ++ c1 ++ [cJ1] ++ cCpN ++ clks.drop 96 := by
          rw [xyzz_drop_cut clks 46 50]; simp [cCpN]
      _ = cKP ++ cKB ++ c1 ++ [cJ1] ++ cCpN ++ c2 ++ clks.drop 99 := by
          rw [xyzz_drop_cut clks 96 3]; simp [c2]
      _ = cKP ++ cKB ++ c1 ++ [cJ1] ++ cCpN ++ c2 ++ [cJ2] ++ clks.drop 100 := by
          rw [xyzz_drop_split1 clks 99 (by omega)]; simp [cJ2]
      _ = cKP ++ cKB ++ c1 ++ [cJ1] ++ cCpN ++ c2 ++ [cJ2] ++ cCpE ++ clks.drop 150 := by
          rw [xyzz_drop_cut clks 100 50]; simp [cCpE]
      _ = cKP ++ cKB ++ c1 ++ [cJ1] ++ cCpN ++ c2 ++ [cJ2] ++ cCpE ++ [cL1] ++ clks.drop 151 := by
          rw [xyzz_drop_split1 clks 150 (by omega)]; simp [cL1]
      _ = _ := by
          rw [xyzz_drop_split1 clks 151 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have hC := mainP2B_certs
  -- 1. Pop k from FIFO3 -> 955..962
  have rKP := xyzzRun_block_anyClks 0x072a mainP2BKPreSteps cKP fs hpc
    (by dsimp only [cKP]; rw [List.length_take, hLenAll]; simp [mainP2BKPreSteps]) rfl hC.1
    (by simp [blockReady0, blockReady, mainP2BKPreSteps, fastOpReady])
  obtain ⟨fKP, hfKPEq⟩ : ∃ s, execXyzzBlock0 mainP2BKPreSteps fs = s := ⟨_, rfl⟩
  rw [hfKPEq] at rKP
  have pcKP : fKP.pc = 0x072e#32 := by
    rw [← hfKPEq]; exact execXyzzBlock0_pc mainP2BKPreSteps 0x072a fs hpc (by decide) (by decide)
  have hObsKP : blockObs0 0x072a mainP2BKPreSteps fs = [mNs 0x072a#32, mNs 0x072c#32] := by
    simp only [blockObs0, blockObs, mainP2BKPreSteps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have hfKP : fKP.getR .x2 = 0x0eec#32 ∧ fKP.getR .x10 = BitVec.ofNat 32 (4 * 955) ∧
      fKP.getR .x11 = 8#32 ∧ FifosEq fKP fs ∧ fKP.mem = fs.mem := by
    rw [← hfKPEq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [execXyzzBlock0, execXyzzBlock, mainP2BKPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hsp, BitVec.zero_add, FifosEq]
    exact ⟨trivial, by decide, by decide, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfKPEq
  rcases hfKP with ⟨x2_KP, x10_KP, x11_KP, ffKP, mKP⟩
  have hKPopLp : ∀ n : Nat, n ≤ 8 →
      ∀ {cs : List (BitVec 30)}, cs.length = 5 * n →
      ∃ fn : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => blockPcs 0x072e mainP2BKBodySteps ++ [0x0736#32])
          ((List.range n).flatMap fun i =>
            [ mNs 0x072e#32, mSt 0x0730#32 (BitVec.ofNat 32 (4 * (955 + i)))
            , mNs 0x0732#32, mNs 0x0734#32, mNs 0x0736#32 ]) fKP cs fn ∧
        fn.pc = (if n = 8 then 0x0738#32 else 0x072e#32) ∧
        fn.getR .x2 = 0x0eec#32 ∧ fn.getR .x10 = BitVec.ofNat 32 (4 * (955 + n)) ∧
        fn.getR .x11 = BitVec.ofNat 32 (8 - n) ∧
        fn.f0.entries = [] ∧ fn.f1.entries = dWs ∧ fn.f2.entries = zWs ∧
        fn.f3.entries = kWs.drop n ∧
        memReadWords fn.mem 955 n = kWs.take n ∧
        MemPresOutside 955 (955 + n) fn.mem fs.mem := by
    intro n hn
    induction n with
    | zero =>
      intro cs hL
      cases cs with
      | cons _ _ => simp at hL
      | nil =>
        exact ⟨fKP, XyzzRun.refl fKP, by simpa using pcKP, x2_KP, x10_KP, x11_KP,
          by rw [ffKP.1, hf0], by rw [ffKP.2.1, hf1], by rw [ffKP.2.2.1, hf2],
          by rw [ffKP.2.2.2, hf3]; simp, rfl, fun a _ => congrFun mKP a⟩
    | succ i ih =>
      intro cs hL
      let ca := cs.take (5 * i); let cb := (cs.drop (5 * i)).take 4
      let cbr := cs[5 * i + 4]'(by omega)
      have hSc : cs = ca ++ cb ++ [cbr] := by
        calc cs = ca ++ cs.drop (5 * i) := (List.take_append_drop (5 * i) cs).symm
          _ = ca ++ cb ++ cs.drop (5 * i + 4) := by rw [xyzz_drop_cut cs (5 * i) 4]; simp [cb]
          _ = _ := by rw [xyzz_drop_split1 cs (5 * i + 4) (by omega),
                List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨fi, ri, pci, x2i, x10i, x11i, f0i, f1i, f2i, f3i, hMi, hpri⟩ :=
        ih (by omega) (cs := ca) (by dsimp only [ca]; rw [List.length_take, hL]; omega)
      have hi8 : i ≠ 8 := by omega
      simp only [hi8, ↓reduceIte] at pci
      have haN : (BitVec.ofNat 32 (4 * (955 + i))).toNat = 4 * (955 + i) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hEx := bv32_aligned_extract
        (show (BitVec.ofNat 32 (4 * (955 + i))).toNat % 4 = 0 by rw [haN]; omega)
        (off := 0) (by decide) (by rw [haN]; omega)
      simp only [BitVec.add_zero] at hEx
      have hLoEx : 0x0edc ≤ (BitVec.ofNat 32 (4 * (955 + i))).toNat := by rw [haN]; omega
      have hDropK : kWs.drop i = kWs[i]'(by omega) :: kWs.drop (i + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have rB := xyzzRun_block_anyClks 0x072e mainP2BKBodySteps cb fi pci
        (by
          dsimp only [cb]; rw [List.length_take, List.length_drop, hL]; simp [mainP2BKBodySteps]
          omega)
        rfl hC.2.1 (by
          rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
            _, _, _, ⟨f3_, _⟩⟩
          dsimp only at f3i; subst f3_
          simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
          simp only [blockReady0, blockReady, mainP2BKBodySteps, List.length_cons, List.length_nil,
            List.replicate, execXyzzOp, fastOpReady, XyzzFastState.getR, XyzzFastState.setR,
            XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.readable,
            BioFifo.pop, SReg.toReg, BioRegs.get, BioRegs.set, x10i, hDropK, BitVec.add_zero]
          exact ⟨by simp [hkL]; omega, ⟨hLoEx, hEx.1, hEx.2.1⟩, trivial, trivial, trivial⟩)
      obtain ⟨fb, hfbEq⟩ : ∃ s, execXyzzBlock0 mainP2BKBodySteps fi = s := ⟨_, rfl⟩
      rw [hfbEq] at rB
      have pcb : fb.pc = 0x0736#32 := by
        rw [← hfbEq]; exact execXyzzBlock0_pc mainP2BKBodySteps 0x072e fi pci (by decide)
          (by decide)
      have hObsB : blockObs0 0x072e mainP2BKBodySteps fi =
          [ mNs 0x072e#32, mSt 0x0730#32 (BitVec.ofNat 32 (4 * (955 + i)))
          , mNs 0x0732#32, mNs 0x0734#32 ] := by
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x10i
        simp only [blockObs0, blockObs, mainP2BKBodySteps, List.length_cons, List.length_nil,
          List.replicate, execXyzzOp, fastOpObs, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.getFifo, XyzzFastState.setFifo, SReg.toReg, BioRegs.get, BioRegs.set,
          x10i, BitVec.add_zero, mNs, mSt]
      have hinc10 : BitVec.ofNat 32 (4 * (955 + i)) + 4#32 =
          BitVec.ofNat 32 (4 * (955 + (i + 1))) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, haN, BitVec.toNat_ofNat]; omega
      have hdec11 : BitVec.ofNat 32 (8 - i) + 0xffffffff#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
        apply BitVec.eq_of_toNat_eq
        have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
        rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hidx : (BitVec.ofNat 32 (4 * (955 + i))).toNat / 4 = 955 + i := by rw [haN]; omega
      have hfb : fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = BitVec.ofNat 32 (4 * (955 + (i + 1))) ∧
          fb.getR .x11 = BitVec.ofNat 32 (8 - (i + 1)) ∧
          fb.f0.entries = [] ∧ fb.f1.entries = dWs ∧ fb.f2.entries = zWs ∧
          fb.f3.entries = kWs.drop (i + 1) ∧
          fb.mem = fun a => if a == BitVec.ofNat 10 (955 +
            i) then kWs[i]'(by omega) else fi.mem a := by
        rw [← hfbEq]
        rcases fi with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
          ⟨f0_, _⟩, ⟨f1_, _⟩, ⟨f2_, _⟩, ⟨f3_, _⟩⟩
        dsimp only at f0i f1i f2i f3i; subst f0_ f1_ f2_ f3_
        simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2i x10i x11i
        simp only [execXyzzBlock0, execXyzzBlock, mainP2BKBodySteps, List.length_cons,
          List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR,
          XyzzFastState.writeMem, XyzzFastState.getFifo, XyzzFastState.setFifo, BioFifo.pop,
          SReg.toReg, BioRegs.get, BioRegs.set, x2i, x10i, x11i, hDropK,
          BitVec.add_zero, hEx.2.2, hidx, Nat.zero_div, Nat.add_zero, hinc10, hdec11]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
      clear hfbEq
      rcases hfb with ⟨x2b, x10b, x11b, f0b, f1b, f2b, f3b, mb⟩
      have rBr := xyzzRun_step1 0x0736 2 (.bne .x11 .x0 0xfffffff8#32) cbr fb pcb
        hC.2.2.1 (fun _ _ _ h => by cases h) trivial
      have hBrEq : execXyzzOp cbr (.bne .x11 .x0 0xfffffff8#32) 2 fb =
          { fb with pc := if i + 1 = 8 then 0x0738#32 else 0x072e#32 } := by
        have hx11' : fb.regs.X11 = BitVec.ofNat 32 (8 - (i + 1)) := x11b
        simp only [execXyzzOp, pcb, hx11', XyzzFastState.getR, SReg.toReg, BioRegs.get]
        by_cases h8 : i + 1 = 8
        · simp [h8]
        · have hne : BitVec.ofNat 32 (7 - i) ≠ 0#32 := by
            intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
          simp [h8, hne]
      rw [hBrEq] at rBr
      have hrun : XyzzRun ((List.range (i + 1)).flatMap fun _ =>
            blockPcs 0x072e mainP2BKBodySteps ++ [0x0736#32])
          ((List.range (i + 1)).flatMap fun j =>
            [ mNs 0x072e#32, mSt 0x0730#32 (BitVec.ofNat 32 (4 * (955 + j)))
            , mNs 0x0732#32, mNs 0x0734#32, mNs 0x0736#32 ]) fKP cs
          { fb with pc := if i + 1 = 8 then 0x0738#32 else 0x072e#32 } :=
        xyzzRun_cast ((ri.trans rB).trans rBr)
          (by rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.append_assoc])
          (by rw [hObsB, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]; simp [fastOpObs, mNs, mSt, List.append_assoc])
          hSc.symm
      have hMemS : memReadWords fb.mem 955 (i + 1) = kWs.take (i + 1) := by
        have hApp : ∀ (m : BitVec 10 → BitVec 32) (b l : Nat),
            memReadWords m b (l + 1) = memReadWords m b l ++ [m (BitVec.ofNat 10 (b + l))] := by
          intro m b l; induction l generalizing b with
          | zero => simp [memReadWords]
          | succ k ih =>
            show m (BitVec.ofNat 10 b) :: memReadWords m (b + 1) (k + 1) =
              m (BitVec.ofNat 10 b) :: (memReadWords m (b + 1) k ++
                [m (BitVec.ofNat 10 (b + (k + 1)))])
            rw [ih (b + 1), show b + 1 + k = b + (k + 1) by omega]
        rw [hApp, List.take_succ_eq_append_getElem (by omega), mb]
        refine congr (congrArg List.append ?_) (congrArg (fun x => [x]) ?_)
        · rw [← hMi]
          exact memReadWords_congr_p2 fun j hj => by
            have hne : BitVec.ofNat 10 (955 + j) ≠ BitVec.ofNat 10 (955 + i) := by
              intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
              omega
            simp [beq_false_of_ne hne]
        · simp
      refine ⟨{ fb with pc := if i + 1 = 8 then 0x0738#32 else 0x072e#32 }, hrun, rfl, x2b, x10b,
        x11b, f0b, f1b, f2b, f3b, hMemS, fun a ha => ?_⟩
      change fb.mem a = fs.mem a
      have hne : a ≠ BitVec.ofNat 10 (955 + i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat] at ha; omega
      rw [mb]; simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact hpri a (by omega)
  obtain ⟨fKB, rKB, pcKB, x2KB, _, _, f0KB, f1KB, f2KB, f3KB, hKMem, hprKB⟩ :=
    hKPopLp 8 (Nat.le_refl _) (cs := cKB)
      (by dsimp only [cKB]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  simp only [↓reduceIte, List.drop_of_length_le (by omega : kWs.length ≤ 8),
    List.take_of_length_le (by omega : kWs.length ≤ 8)] at pcKB f3KB hKMem
  -- 2. copy_w8(964, const_N) + copy_w8(990, const_e0_n_r2) + run_safegcd(1)
  have r1 := xyzzRun_block_anyClks 0x0738 mainP2B1Steps c1 fKB pcKB
    (by dsimp only [c1]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2B1Steps])
    rfl hC.2.2.2.1 (by simp [blockReady0, blockReady, mainP2B1Steps, fastOpReady])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 mainP2B1Steps fKB = s := ⟨_, rfl⟩
  rw [hf1Eq] at r1
  have pc1 : f1.pc = 0x0742#32 := by
    rw [← hf1Eq]; exact execXyzzBlock0_pc mainP2B1Steps 0x0738 fKB pcKB (by decide) (by decide)
  have hObs1 : blockObs0 0x0738 mainP2B1Steps fKB =
      [mNs 0x0738#32, mNs 0x073a#32, mNs 0x073e#32] := by
    simp only [blockObs0, blockObs, mainP2B1Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ1 := xyzzRun_step1 0x0742 2 (.jal .x1 0xfffffa14#32) cJ1 f1 pc1
    hC.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f1j, hf1jEq⟩ : ∃ s, execXyzzOp cJ1 (.jal .x1 0xfffffa14#32) 2 f1 = s := ⟨_, rfl⟩
  rw [hf1jEq] at rJ1
  have hf1j : f1j.pc = 0x0156#32 ∧ f1j.getR .x1 = 0x0744#32 ∧ f1j.getR .x2 = 0x0eec#32 ∧
      f1j.getR .x10 = 0x0eec#32 + 0x24#32 ∧ f1j.getR .x11 = 0x0a8c#32 ∧
      FifosEq f1j fKB ∧ f1j.mem = fKB.mem := by
    rw [← hf1jEq, ← hf1Eq]
    rcases fKB with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2KB
    dsimp only at pcKB; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2B1Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, x2KB, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, by decide +kernel,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq hf1jEq
  rcases hf1j with ⟨pc1j, x1_1j, x2_1j, x10_1j, x11_1j, ff1j, m1j⟩
  obtain ⟨fCpN, rCpN, pcCpN, _, x2CpN, _, _, _, _, _, _, ffCpN, mCpN⟩ :=
    xyzz_copy_w8_spec (fs := f1j) (clks := cCpN) pc1j x10_1j x11_1j x1_1j
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCpN]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have r2 := xyzzRun_block_anyClks 0x0744 mainP2B2Steps c2 fCpN pcCpN
    (by dsimp only [c2]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2B2Steps])
    rfl hC.2.2.2.2.2.1 (by simp [blockReady0, blockReady, mainP2B2Steps, fastOpReady])
  obtain ⟨f2, hf2Eq⟩ : ∃ s, execXyzzBlock0 mainP2B2Steps fCpN = s := ⟨_, rfl⟩
  rw [hf2Eq] at r2
  have pc2 : f2.pc = 0x074e#32 := by
    rw [← hf2Eq]; exact execXyzzBlock0_pc mainP2B2Steps 0x0744 fCpN pcCpN (by decide) (by decide)
  have hObs2 : blockObs0 0x0744 mainP2B2Steps fCpN =
      [mNs 0x0744#32, mNs 0x0746#32, mNs 0x074a#32] := by
    simp only [blockObs0, blockObs, mainP2B2Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, mNs]
  have rJ2 := xyzzRun_step1 0x074e 2 (.jal .x1 0xfffffa08#32) cJ2 f2 pc2
    hC.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f2j, hf2jEq⟩ : ∃ s, execXyzzOp cJ2 (.jal .x1 0xfffffa08#32) 2 f2 = s := ⟨_, rfl⟩
  rw [hf2jEq] at rJ2
  have hf2j : f2j.pc = 0x0156#32 ∧ f2j.getR .x1 = 0x0750#32 ∧ f2j.getR .x2 = 0x0eec#32 ∧
      f2j.getR .x10 = 0x0eec#32 + 0x8c#32 ∧ f2j.getR .x11 = 0x0abc#32 ∧
      FifosEq f2j fCpN ∧ f2j.mem = fCpN.mem := by
    rw [← hf2jEq, ← hf2Eq]
    have hspN := x2CpN.trans x2_1j
    rcases fCpN with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspN
    dsimp only at pcCpN; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2B2Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspN, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, by decide +kernel,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2Eq hf2jEq
  rcases hf2j with ⟨pc2j, x1_2j, x2_2j, x10_2j, x11_2j, ff2j, m2j⟩
  obtain ⟨fCpE, rCpE, pcCpE, _, x2CpE, _, _, _, _, _, _, ffCpE, mCpE⟩ :=
    xyzz_copy_w8_spec (fs := f2j) (clks := cCpE) pc2j x10_2j x11_2j x1_2j
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCpE]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have rL1 := xyzzRun_step1 0x0750 2 (.addi .x10 .x0 1#32) cL1 fCpE pcCpE
    hC.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fL1, hfL1Eq⟩ : ∃ s, execXyzzOp cL1 (.addi .x10 .x0 1#32) 2 fCpE = s := ⟨_, rfl⟩
  rw [hfL1Eq] at rL1
  have rJSg := xyzzRun_step1 0x0752 2 (.jal .x1 0xfffffe4a#32) cJSg fL1
    (by rw [← hfL1Eq]; simp [execXyzzOp, pcCpE])
    hC.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJSg, hfJSgEq⟩ : ∃ s, execXyzzOp cJSg (.jal .x1 0xfffffe4a#32) 2 fL1 = s := ⟨_, rfl⟩
  rw [hfJSgEq] at rJSg
  have hfJSg : fJSg.pc = 0x059c#32 ∧ fJSg.getR .x1 = 0x0754#32 ∧ fJSg.getR .x2 = 0x0eec#32 ∧
      fJSg.getR .x10 = 1#32 ∧ FifosEq fJSg fCpE ∧ fJSg.mem = fCpE.mem := by
    rw [← hfJSgEq, ← hfL1Eq]
    have hspE := x2CpE.trans x2_2j
    rcases fCpE with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspE
    dsimp only at pcCpE; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspE, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfL1Eq hfJSgEq
  rcases hfJSg with ⟨pcJSg, x1_JSg, x2_JSg, x10_JSg, ffJSg, mJSg⟩
  have hRo1j : FsRodataLoaded f1j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m1j, hprKB _ (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]; exact hro i hi
  have hRo2j : FsRodataLoaded f2j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m2j, mCpN, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo1j i hi
  have hRoJSg : FsRodataLoaded fJSg.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [mJSg, mCpE, show (0x0eec#32 + 0x8c#32 : BitVec 32).toNat / 4 = 990 by decide,
      memWriteWords_out (by rw [fsReadWords_length]; omega)
        (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo2j i hi
  have hfInit : xyzzWordsVal (memReadWords fJSg.mem 964 8) = n256 := by
    have h1 : memReadWords fJSg.mem 964 8 = roConstNWords := by
      have hEq : memReadWords fJSg.mem 964 8 = memReadWords fCpN.mem 964 8 :=
        memReadWords_congr_p2 fun j hj => by
          rw [mJSg, mCpE, show (0x0eec#32 + 0x8c#32 : BitVec 32).toNat / 4 = 990 by decide,
            memWriteWords_out (by rw [fsReadWords_length]; omega)
              (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m2j]
      rw [hEq, mCpN, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
        show (0x0a8c#32 : BitVec 32).toNat / 4 = 675 by decide]
      have hRd := (memReadWords_eq_fsReadWords
        { f1j with mem := memWriteWords f1j.mem 964 (fsReadWords f1j 675 8) } 964 8).trans
        (fsReadWords_memWriteWords_same f1j 964 _ (by rw [fsReadWords_length]; decide))
      rw [hRd]; exact fsReadWords_rodata_slice hRo1j 8 8 (by rw [xyzzRodataWords_length]; decide)
    rw [h1]; exact roConst_values_cert.2.1
  have hgInit : xyzzWordsVal (memReadWords fJSg.mem 955 8) = k := by
    have hEq : memReadWords fJSg.mem 955 8 = kWs := by
      rw [← hKMem]
      exact memReadWords_congr_p2 fun j hj => by
        rw [mJSg, mCpE, show (0x0eec#32 + 0x8c#32 : BitVec 32).toNat / 4 = 990 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inl (by rw [BitVec.toNat_ofNat]; omega)),
          m2j, mCpN, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
          memWriteWords_out (by rw [fsReadWords_length]; omega)
            (Or.inl (by rw [BitVec.toNat_ofNat]; omega)), m1j]
    rw [hEq]
  have heInit : xyzzWordsVal (memReadWords fJSg.mem 990 8) = constE0NR2 := by
    have h1 : memReadWords fJSg.mem 990 8 = roConstE0NR2Words := by
      rw [mJSg, mCpE, show (0x0eec#32 + 0x8c#32 : BitVec 32).toNat / 4 = 990 by decide,
        show (0x0abc#32 : BitVec 32).toNat / 4 = 687 by decide]
      have hRd := (memReadWords_eq_fsReadWords
        { f2j with mem := memWriteWords f2j.mem 990 (fsReadWords f2j 687 8) } 990 8).trans
        (fsReadWords_memWriteWords_same f2j 990 _ (by rw [fsReadWords_length]; decide))
      rw [hRd]; exact fsReadWords_rodata_slice hRo2j 20 8 (by rw [xyzzRodataWords_length]; decide)
    rw [h1]; exact roConst_values_cert.2.2.2
  have hRunPre : XyzzRun (blockPcs 0x072a mainP2BKPreSteps ++
        (List.range 8).flatMap (fun _ => blockPcs 0x072e mainP2BKBodySteps ++ [0x0736#32]) ++
        blockPcs 0x0738 mainP2B1Steps ++ [0x0742#32] ++ copyW8Pcs ++
        blockPcs 0x0744 mainP2B2Steps ++ [0x074e#32] ++ copyW8Pcs ++
        [0x0750#32, 0x0752#32])
      ([mNs 0x072a#32, mNs 0x072c#32] ++
        (List.range 8).flatMap (fun i =>
          [ mNs 0x072e#32, mSt 0x0730#32 (BitVec.ofNat 32 (4 * (955 + i)))
          , mNs 0x0732#32, mNs 0x0734#32, mNs 0x0736#32 ]) ++
        [mNs 0x0738#32, mNs 0x073a#32, mNs 0x073e#32, mNs 0x0742#32] ++
        copyW8Obs (0x0eec#32 + 0x24#32) 0x0a8c#32 ++
        [mNs 0x0744#32, mNs 0x0746#32, mNs 0x074a#32, mNs 0x074e#32] ++
        copyW8Obs (0x0eec#32 + 0x8c#32) 0x0abc#32 ++
        [mNs 0x0750#32, mNs 0x0752#32]) fs clks fJSg :=
    xyzzRun_cast (((((((((rKP.trans rKB).trans r1).trans rJ1).trans rCpN).trans r2).trans
      rJ2).trans rCpE).trans rL1).trans rJSg)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObsKP, hObs1, hObs2]
          simp only [fastOpObs_jal_p2, fastOpObs_addi_p2, List.append_assoc, List.cons_append,
            List.nil_append])
      hSp.symm
  refine ⟨fJSg, hRunPre, pcJSg, x1_JSg, x2_JSg, x10_JSg,
    by rw [ffJSg.1, ffCpE.1, ff2j.1, ffCpN.1, ff1j.1]; exact f0KB,
    by rw [ffJSg.2.1, ffCpE.2.1, ff2j.2.1, ffCpN.2.1, ff1j.2.1]; exact f1KB,
    by rw [ffJSg.2.2.1, ffCpE.2.2.1, ff2j.2.2.1, ffCpN.2.2.1, ff1j.2.2.1]; exact f2KB,
    by rw [ffJSg.2.2.2, ffCpE.2.2.2, ff2j.2.2.2, ffCpN.2.2.2, ff1j.2.2.2]; exact f3KB,
    hfInit, hgInit, heInit, hRoJSg, fun a ha => ?_⟩
  rw [mJSg, mCpE, show (0x0eec#32 + 0x8c#32 : BitVec 32).toNat / 4 = 990 by decide,
    memWriteWords_out (by rw [fsReadWords_length]; omega)
      (Or.inr (by rw [fsReadWords_length]; omega)),
    m2j, mCpN, show (0x0eec#32 + 0x24#32 : BitVec 32).toNat / 4 = 964 by decide,
    memWriteWords_out (by rw [fsReadWords_length]; omega)
      (Or.inr (by rw [fsReadWords_length]; omega)),
    m1j, hprKB a (Or.inr (by omega))]

theorem main_p2b_spec {fs : XyzzFastState} {kWs dWs zWs : List (BitVec 32)}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x072a#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hf0 : fs.f0.entries = []) (hf1 : fs.f1.entries = dWs)
    (hf2 : fs.f2.entries = zWs) (hf3 : fs.f3.entries = kWs)
    (hro : FsRodataLoaded fs.mem) (hkL : kWs.length = 8)
    (hk1 : 1 ≤ xyzzWordsVal kWs) (hkLt : xyzzWordsVal kWs < n256)
    (hclks : clks.length = mainP2BSteps) :
    ∀ d600 f600 g600 mat600,
      divstep2Iter 600 1 (n256 : Int) (xyzzWordsVal kWs : Int) = (d600, f600, g600, mat600) →
      let kInvR2 : Nat := ((f600 * mat600.v * (constE0NR2 : Int)).emod (n256 : Int)).toNat
      ∃ fs' : XyzzFastState,
        XyzzRun mainP2BPcs mainP2BObs fs clks fs' ∧
        fs'.pc = 0x0766#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧
        fs'.f0.entries = [] ∧ fs'.f1.entries = dWs ∧ fs'.f2.entries = zWs ∧ fs'.f3.entries = [] ∧
        xyzzWordsVal (memReadWords fs'.mem 998 8) = kInvR2 ∧
        kInvR2 < n256 ∧
        memReadWords fs'.mem 1007 8 = memReadWords fs.mem 1007 8 ∧
        fs'.mem 1015#10 = fs.mem 1015#10 ∧
        FsRodataLoaded fs'.mem := by
  intro d600 f600 g600 mat600 h600 kInvR2
  let k := xyzzWordsVal kWs
  let nSg := sgRunSteps true
  have hLenAll : clks.length = 152 + nSg + 331 := by
    dsimp only [nSg]; rw [hclks]; unfold mainP2BSteps; omega
  let cPre := clks.take 152
  let cSg := (clks.drop 152).take nSg
  let c3 := (clks.drop (152 + nSg)).take 4; let cJ3 := clks[156 + nSg]'(by omega)
  let cCs := (clks.drop (157 + nSg)).take 188
  let c4 := (clks.drop (345 + nSg)).take 3; let cJ4 := clks[348 + nSg]'(by omega)
  let cCn := clks.drop (349 + nSg)
  have hSp : clks = cPre ++ cSg ++ c3 ++ [cJ3] ++ cCs ++ c4 ++ [cJ4] ++ cCn := by
    calc clks = cPre ++ clks.drop 152 := (List.take_append_drop 152 clks).symm
      _ = cPre ++ cSg ++ clks.drop (152 + nSg) := by rw [xyzz_drop_cut clks 152 nSg]; simp [cSg]
      _ = cPre ++ cSg ++ c3 ++ clks.drop (156 + nSg) := by
          rw [xyzz_drop_cut clks (152 + nSg) 4, show 152 + nSg + 4 = 156 + nSg by omega]; simp [c3]
      _ = cPre ++ cSg ++ c3 ++ [cJ3] ++ clks.drop (157 + nSg) := by
          rw [xyzz_drop_split1 clks (156 + nSg) (by omega),
            show 156 + nSg + 1 = 157 + nSg by omega]; simp [cJ3]
      _ = cPre ++ cSg ++ c3 ++ [cJ3] ++ cCs ++ clks.drop (345 + nSg) := by
          rw [xyzz_drop_cut clks (157 + nSg) 188, show 157 + nSg + 188 = 345 + nSg by omega]
          simp [cCs]
      _ = cPre ++ cSg ++ c3 ++ [cJ3] ++ cCs ++ c4 ++ clks.drop (348 + nSg) := by
          rw [xyzz_drop_cut clks (345 + nSg) 3, show 345 + nSg + 3 = 348 + nSg by omega]
          simp [c4]
      _ = _ := by
          rw [xyzz_drop_split1 clks (348 + nSg) (by omega),
            show 348 + nSg + 1 = 349 + nSg by omega]; simp [cJ4, cCn]
  have hC := mainP2B_certs
  obtain ⟨fJSg, rPre, pcJSg, x1_JSg, x2_JSg, x10_JSg, hf0JSg, hf1JSg, hf2JSg, hf3JSg,
      hfInit, hgInit, heInit, hRoJSg, hprJSg⟩ :=
    main_p2b_prep (clks := cPre) hpc hsp hf0 hf1 hf2 hf3 hro hkL
      (by dsimp only [cPre]; rw [List.length_take, hLenAll]; omega)
  obtain ⟨fSg, rSg, pcSg, _, x2Sg, hf0Sg, hSign, hD600, f123Sg, hprSg⟩ :=
    xyzz_run_safegcd_spec (fs := fJSg) (modN := true) (g0 := k) (e0 := constE0NR2) (clks := cSg)
      pcJSg x2_JSg x1_JSg x10_JSg hf0JSg
      (fsReadWords_rodata_slice hRoJSg 16 4 (by rw [xyzzRodataWords_length]; decide))
      (by omega) hkLt hfInit hgInit heInit (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cSg, nSg]; rw [List.length_take, List.length_drop, hLenAll]; omega)
      d600 f600 g600 mat600 h600
  let fSign : BitVec 32 := if f600 = 1 then 0#32 else 0xffffffff#32
  have hSignEq : fSg.getR .x15 = fSign ∧ (f600 = 1 ∨ f600 = -1) := by
    rcases hSign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simpa [fSign, h1] using h2, Or.inl h1⟩
    · exact ⟨by simp [fSign, h1, h2], Or.inr h1⟩
  -- 3. Store f_sign, csub_n(998, 998, 0), srai 31, cneg_n(998, 998, mask)
  have r3 := xyzzRun_block_anyClks 0x0754 mainP2B3Steps c3 fSg pcSg
    (by dsimp only [c3]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2B3Steps])
    rfl hC.2.2.2.2.2.2.2.2.2.1 (by
      rcases fSg with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2Sg
      simp only [blockReady0, blockReady, mainP2B3Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2Sg]
      exact ⟨by decide, trivial, trivial, trivial, trivial⟩)
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 mainP2B3Steps fSg = s := ⟨_, rfl⟩
  rw [hf3Eq] at r3
  have pc3 : f3.pc = 0x075c#32 := by
    rw [← hf3Eq]; exact execXyzzBlock0_pc mainP2B3Steps 0x0754 fSg pcSg (by decide) (by decide)
  have hObs3 : blockObs0 0x0754 mainP2B3Steps fSg =
      [mSt 0x0754#32 (0x0eec#32 + 0xf4#32), mNs 0x0756#32, mNs 0x0758#32, mNs 0x075a#32] := by
    rcases fSg with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2Sg
    simp only [blockObs0, blockObs, mainP2B3Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, x2Sg, mSt, mNs]
  have rJ3 := xyzzRun_step1 0x075c 2 (.jal .x1 0xfffffde8#32) cJ3 f3 pc3
    hC.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f3j, hf3jEq⟩ : ∃ s, execXyzzOp cJ3 (.jal .x1 0xfffffde8#32) 2 f3 = s := ⟨_, rfl⟩
  rw [hf3jEq] at rJ3
  have hf3j : f3j.pc = 0x0544#32 ∧ f3j.getR .x1 = 0x075e#32 ∧ f3j.getR .x2 = 0x0eec#32 ∧
      f3j.getR .x10 = 0x0eec#32 + 0xac#32 ∧ f3j.getR .x11 = 0x0eec#32 + 0xac#32 ∧
      f3j.getR .x14 = 0#32 ∧ FifosEq f3j fSg ∧
      f3j.mem = fun a => if a == 1016#10 then fSign else fSg.mem a := by
    rw [← hf3jEq, ← hf3Eq]
    have hx15 := hSignEq.1
    rcases fSg with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at x2Sg hx15
    dsimp only at pcSg; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2B3Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, XyzzFastState.writeMem,
      SReg.toReg, BioRegs.get, BioRegs.set, x2Sg, hx15, BitVec.zero_add,
      show (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10 by decide, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, by decide,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq hf3jEq
  rcases hf3j with ⟨pc3j, x1_3j, x2_3j, x10_3j, x11_3j, x14_3j, ff3j, m3j⟩
  have hRoSg : FsRodataLoaded fSg.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [hprSg _ ⟨Or.inl (by rw [BitVec.toNat_ofNat]; omega), by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
          omega⟩]
    exact hRoJSg i hi
  have hRo3j : FsRodataLoaded f3j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m3j]
    have hne : BitVec.ofNat 10 (667 + i) ≠ 1016#10 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hRoSg i hi
  obtain ⟨fCs, dCsWs, rCs, hdCsL, hdCsV, hdCsLt, pcCs, _, x2Cs, x10Cs, _, _, hf0Cs, f123Cs, mCs⟩ :=
    xyzz_csub_n_spec (fs := f3j) (clks := cCs) pc3j x10_3j x11_3j x14_3j (Or.inl rfl) x1_3j
      (by rw [ff3j.1]; exact hf0Sg)
      (fsReadWords_rodata_slice hRo3j 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by have hlt :=
        xyzzWordsVal_lt (fsReadWords f3j ((0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4) 8)
          rw [fsReadWords_length] at hlt; simp; exact Nat.lt_trans hlt pow256_lt_two_n256_nat)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCs]; rw [List.length_take, List.length_drop, hLenAll]; omega)
  have hdCsMod : (xyzzWordsVal dCsWs : Int) % (n256 : Int) =
      (mat600.v * (constE0NR2 : Int)) % (n256 : Int) := by
    have hRd : fsReadWords f3j ((0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4) 8 =
        memReadWords fSg.mem 998 8 := by
      rw [show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
        ← memReadWords_eq_fsReadWords]
      exact memReadWords_congr_p2 fun j hj => by
        rw [m3j]
        have hne : BitVec.ofNat 10 (998 + j) ≠ 1016#10 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
        simp [beq_false_of_ne hne]
    rw [hdCsV, hRd]; simp only [BitVec.toNat_zero, Nat.zero_mul, Nat.add_zero]
    rw [show ((xyzzWordsVal (memReadWords fSg.mem 998 8) % n256 : Nat) : Int) % (n256 : Int) =
      (xyzzWordsVal (memReadWords fSg.mem 998 8) : Int) % (n256 : Int) by
        exact_mod_cast Nat.mod_mod _ n256]
    exact hD600
  have r4 := xyzzRun_block_anyClks 0x075e mainP2B4Steps c4 fCs pcCs
    (by
      dsimp only [c4]; rw [List.length_take, List.length_drop, hLenAll]; simp [mainP2B4Steps]
      omega)
    rfl hC.2.2.2.2.2.2.2.2.2.2.2.1 (by
      have hspC := x2Cs.trans x2_3j
      rcases fCs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspC
      simp only [blockReady0, blockReady, mainP2B4Steps, List.length_cons, List.length_nil,
        List.replicate, fastOpReady, XyzzFastState.getR, SReg.toReg, BioRegs.get, hspC]
      exact ⟨by decide, trivial, trivial, trivial⟩)
  obtain ⟨f4, hf4Eq⟩ : ∃ s, execXyzzBlock0 mainP2B4Steps fCs = s := ⟨_, rfl⟩
  rw [hf4Eq] at r4
  have pc4 : f4.pc = 0x0764#32 := by
    rw [← hf4Eq]; exact execXyzzBlock0_pc mainP2B4Steps 0x075e fCs pcCs (by decide) (by decide)
  have hObs4 : blockObs0 0x075e mainP2B4Steps fCs =
      [mLd 0x075e#32 (0x0eec#32 + 0xf4#32), mNs 0x0760#32, mNs 0x0762#32] := by
    have hspC := x2Cs.trans x2_3j
    rcases fCs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspC
    simp only [blockObs0, blockObs, mainP2B4Steps, List.length_cons, List.length_nil,
      List.replicate, fastOpObs, XyzzFastState.getR, SReg.toReg, BioRegs.get, hspC, mLd, mNs]
  have rJ4 := xyzzRun_step1 0x0764 2 (.jal .x1 0xfffffd9e#32) cJ4 f4 pc4
    hC.2.2.2.2.2.2.2.2.2.2.2.2 (fun _ _ _ h => by cases h) trivial
  obtain ⟨f4j, hf4jEq⟩ : ∃ s, execXyzzOp cJ4 (.jal .x1 0xfffffd9e#32) 2 f4 = s := ⟨_, rfl⟩
  rw [hf4jEq] at rJ4
  have hSraiEq : fSign.sshiftRight 31 = fSign := by dsimp only [fSign]; split <;> decide
  have hm1016Cs : fCs.mem 1016#10 = fSign := by
    rw [mCs, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdCsL]; decide) (Or.inr (by rw [hdCsL]; decide)), m3j]; simp
  have hf4j : f4j.pc = 0x0502#32 ∧ f4j.getR .x1 = 0x0766#32 ∧ f4j.getR .x2 = 0x0eec#32 ∧
      f4j.getR .x10 = 0x0eec#32 + 0xac#32 ∧ f4j.getR .x11 = 0x0eec#32 + 0xac#32 ∧
      f4j.getR .x9 = fSign ∧ FifosEq f4j fCs ∧ f4j.mem = fCs.mem := by
    rw [← hf4jEq, ← hf4Eq]
    have hspC := x2Cs.trans x2_3j
    rcases fCs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    dsimp only at hm1016Cs
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hspC x10Cs
    dsimp only at pcCs; subst pc_
    simp only [execXyzzBlock0, execXyzzBlock, mainP2B4Steps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hspC, x10Cs, BitVec.zero_add,
      show (0x0eec#32 + 0xf4#32 : BitVec 32).extractLsb' 2 10 = 1016#10 by decide,
      hm1016Cs, hSraiEq, FifosEq]
    exact ⟨by decide +kernel, by decide +kernel, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf4Eq hf4jEq
  rcases hf4j with ⟨pc4j, x1_4j, x2_4j, x10_4j, x11_4j, x9_4j, ff4j, m4j⟩
  have hRo4j : FsRodataLoaded f4j.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [m4j, mCs, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hdCsL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo3j i hi
  have hf4jRd : fsReadWords f4j ((0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4) 8 = dCsWs := by
    rw [show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      ← memReadWords_eq_fsReadWords, m4j, mCs,
      show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide, ← hdCsL]
    exact (memReadWords_eq_fsReadWords
      { f3j with mem := memWriteWords f3j.mem 998 dCsWs } 998 dCsWs.length).trans
      (fsReadWords_memWriteWords_same f3j 998 dCsWs (by rw [hdCsL]; decide))
  obtain ⟨fEnd, kInvWs, rCn, hkInvL, hkInvV, pcEnd, _, x2End, _, _, _, ffEnd, mEnd⟩ :=
    xyzz_cneg_n_spec (fs := f4j) (clks := cCn) pc4j x10_4j x11_4j x9_4j x1_4j
      (by dsimp only [fSign]; split <;> simp)
      (fsReadWords_rodata_slice hRo4j 8 8 (by rw [xyzzRodataWords_length]; decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hf4jRd]; exact Nat.le_of_lt hdCsLt)
      (validRetPc_of_check mainRetPcs_ok (by simp))
      (by dsimp only [cCn]; rw [List.length_drop, hLenAll]; omega)
  have hfull : XyzzRun mainP2BPcs mainP2BObs fs clks fEnd :=
    xyzzRun_cast (((((((rPre.trans rSg).trans r3).trans rJ3).trans rCs).trans r4).trans
      rJ4).trans rCn)
      (by simp only [mainP2BPcs, List.append_assoc, List.cons_append, List.nil_append])
      (by rw [hObs3, hObs4]
          simp only [mainP2BObs, fastOpObs_jal_p2, List.append_assoc, List.cons_append,
            List.nil_append])
      hSp.symm
  have hdCsNz : xyzzWordsVal dCsWs ≠ 0 := by
    intro h0
    have hDir := safegcd_600_ecdsa_s_1core k 0 0 0 hk1 hkLt d600 f600 g600 mat600 h600
    have hk0 : kInvR2 = 0 := by
      dsimp only [kInvR2]
      have hEq := mod_toNat_sign n256_pos hdCsLt hSignEq.2 hdCsMod
      rw [← hEq, h0]; split <;> simp
    have hkinv0 : ordFromMont (ordFromMont kInvR2) = 0 := by rw [hk0]; unfold ordFromMont; simp
    have hmul := hDir.2.2.1
    change (k * ordFromMont (ordFromMont kInvR2)) % n256 = 1 at hmul
    rw [hkinv0] at hmul; simp at hmul
  have hkInvOut : xyzzWordsVal (memReadWords fEnd.mem 998 8) = kInvR2 := by
    have hRd : memReadWords fEnd.mem 998 8 = kInvWs := by
      rw [mEnd, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide, ← hkInvL]
      exact (memReadWords_eq_fsReadWords
        { f4j with mem := memWriteWords f4j.mem 998 kInvWs } 998 kInvWs.length).trans
        (fsReadWords_memWriteWords_same f4j 998 kInvWs (by rw [hkInvL]; decide))
    rw [hRd, hkInvV, hf4jRd]
    have hEq := mod_toNat_sign n256_pos hdCsLt hSignEq.2 hdCsMod
    dsimp only [kInvR2]
    by_cases h1 : f600 = 1
    · simp [fSign, h1] at hEq ⊢; exact hEq
    · simp [fSign, h1, hdCsNz] at hEq ⊢; exact hEq
  have hkInvLt : kInvR2 < n256 := by
    dsimp only [kInvR2]
    have hPosI : (0 : Int) < (n256 : Int) := by exact_mod_cast n256_pos
    have hNeI : (n256 : Int) ≠ 0 := by omega
    have hlt := Int.emod_lt_of_pos (f600 * mat600.v * (constE0NR2 : Int)) hPosI
    have hnn := Int.emod_nonneg (f600 * mat600.v * (constE0NR2 : Int)) hNeI
    exact Int.ofNat_lt.mp (by
      rw [show Int.emod _ _ = _ % _ from rfl, Int.toNat_of_nonneg hnn]; exact hlt)
  have hPresHi : ∀ a : BitVec 10, 1007 ≤ a.toNat ∧ a.toNat ≤ 1015 → fEnd.mem a = fs.mem a :=
    fun a ha => by
      have hne16 : a ≠ 1016#10 := by intro h; subst h; simp at ha
      rw [mEnd, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
        memWriteWords_out (by rw [hkInvL]; omega) (Or.inr (by rw [hkInvL]; omega)),
        m4j, mCs, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
        memWriteWords_out (by rw [hdCsL]; omega) (Or.inr (by rw [hdCsL]; omega)),
        m3j]
      dsimp only; rw [beq_false_of_ne hne16]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hprSg a ⟨Or.inr (by omega), hne16⟩, hprJSg a ha]
  have hRoEnd : FsRodataLoaded fEnd.mem := fun i hi => by
    have hrl : i < 284 := by simpa [xyzzRodataWords_length] using hi
    rw [mEnd, show (0x0eec#32 + 0xac#32 : BitVec 32).toNat / 4 = 998 by decide,
      memWriteWords_out (by rw [hkInvL]; omega) (Or.inl (by rw [BitVec.toNat_ofNat]; omega))]
    exact hRo4j i hi
  exact ⟨fEnd, hfull, pcEnd, x2End.trans x2_4j,
    by rw [ffEnd.1, ff4j.1]; exact hf0Cs,
    by rw [ffEnd.2.1, ff4j.2.1, f123Cs.1, ff3j.2.1, f123Sg.1]; exact hf1JSg,
    by rw [ffEnd.2.2.1, ff4j.2.2.1, f123Cs.2.1, ff3j.2.2.1, f123Sg.2.1]; exact hf2JSg,
    by rw [ffEnd.2.2.2, ff4j.2.2.2, f123Cs.2.2, ff3j.2.2.2, f123Sg.2.2]; exact hf3JSg,
    hkInvOut, hkInvLt,
    memReadWords_congr_p2 fun j hj => hPresHi _ ⟨by rw [BitVec.toNat_ofNat]; omega,
      by rw [BitVec.toNat_ofNat]; omega⟩,
    hPresHi 1015#10 (by decide), hRoEnd⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
