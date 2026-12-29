/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SeqCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMulMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath

/-!
# Verified SWAR 30-Step Divsteps (`divsteps_swar_half` & `divsteps_n`, `0x07b4..0x0860`)

Exact `781`-step 100% pure (zero memory, zero FIFO) `XyzzRun` specification for
`divsteps_n(a0 = m, a1 = f0, a2 = g0)`, matching `SwarDivstepMath.mDivstep2N 30`:
- `x10 = BitVec.ofInt 32 s30.m`,
- `(x8, x9, x5, x6) = (u, v, q, r)` of `s30.mat` (exact signed `BitVec 32`),
preserving `x1` (`ra`), `x2` (`sp`), `mem`, and all four FIFOs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. 15+15 `SwarDivstepMath` Soundness Bridge -/

private theorem divstep2SwarN_preserves_fg (k : Nat) (n : Nat) (hkn : k ≤ n) (hn32 : n ≤ 32)
    (s : DivstepState) (hm_lo : -(2 ^ 30 : Int) + (k : Int) ≤ s.m)
    (hm_hi : s.m ≤ (2 ^ 30 : Int) - (k : Int)) (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ n : Int) = s.f % (2 ^ n : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ n : Int) = s.g % (2 ^ n : Int)) :
    let s' := mDivstep2N k s
    let st' := divstep2SwarN k
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    st'.m = BitVec.ofInt 32 s'.m ∧
    (st'.f0.toNat : Int) % (2 ^ (n - k) : Int) = s'.f % (2 ^ (n - k) : Int) ∧
    (st'.g0.toNat : Int) % (2 ^ (n - k) : Int) = s'.g % (2 ^ (n - k) : Int) ∧
    st'.uv = packUV s'.mat.u s'.mat.v ∧
    st'.qr = packQR s'.mat.q s'.mat.r := by
  induction k generalizing n s f0 g0 with
  | zero => simp [mDivstep2N, divstep2SwarN, hf0, hg0]
  | succ k ih =>
    have hstep := divstep2SwarStep_preserves_pack s n (by omega) hn32
      (by omega) (by omega) f0 g0 hf0 hg0
    let st0 : SwarRegState :=
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    rcases hst : divstep2SwarStep st0 with ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at hstep
    rcases hstep with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1 ⊢
    have hm1 : -(2 ^ 30 : Int) + (k : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - (k : Int) := by
      unfold mDivstep2Step; split
      · dsimp only; omega
      · split <;> (dsimp only; omega)
    have hsub : n - 1 - k = n - (k + 1) := by omega
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1, ← hsub]
    exact ih (n - 1) (by omega) (by omega) (mDivstep2Step s) hm1.1 hm1.2 f1 g1 hf1 hg1

/-- Two consecutive 15-step `divstepsSwarHalf` calls + 32-bit matrix product compute the exact
30-step `mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩` state and transition matrix. -/
theorem divsteps_n_30_sound (m f g : Int)
    (hm_lo : -(2 ^ 30 : Int) + 30 ≤ m) (hm_hi : m ≤ (2 ^ 30 : Int) - 30)
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int))
    {h1 h2 : SwarUnpackState} {s30 : DivstepState}
    (hh1 : divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0 = h1)
    (hh2 : divstepsSwarHalf 15 h1.m h1.f0 h1.g0 = h2)
    (hs30 : mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = s30) :
    h2.m = BitVec.ofInt 32 s30.m ∧
    h2.u * h1.u + h2.v * h1.q = BitVec.ofInt 32 s30.mat.u ∧
    h2.u * h1.v + h2.v * h1.r = BitVec.ofInt 32 s30.mat.v ∧
    h2.q * h1.u + h2.r * h1.q = BitVec.ofInt 32 s30.mat.q ∧
    h2.q * h1.v + h2.r * h1.r = BitVec.ofInt 32 s30.mat.r := by
  have h15_fg := divstep2SwarN_preserves_fg 15 30 (by omega) (by omega) ⟨m, f, g, SwarMat.id⟩
    (by dsimp only; omega) (by dsimp only; omega) f0 g0 hf0 hg0
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := rfl
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  rw [hid1, hid2] at h15_fg
  have hpow15 : (30 : Nat) - 15 = 15 := rfl
  rw [hpow15] at h15_fg
  obtain ⟨st15, hst15⟩ : ∃ s,
      divstep2SwarN 15 ⟨BitVec.ofInt 32 m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = s := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s, mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  dsimp only at h15_fg
  rw [hst15, hs1] at h15_fg
  have h15_f0 : h1.f0 = st15.f0 := by rw [← hh1]; unfold divstepsSwarHalf; rw [hst15]
  have h15_g0 : h1.g0 = st15.g0 := by rw [← hh1]; unfold divstepsSwarHalf; rw [hst15]
  have h15_mod : (f0.toNat : Int) % (2 ^ 15 : Int) = f % (2 ^ 15 : Int) ∧
      (g0.toNat : Int) % (2 ^ 15 : Int) = g % (2 ^ 15 : Int) := by
    have hd : (2 ^ 30 : Int) = (2 ^ 15 : Int) * (2 ^ 15 : Int) := by decide
    constructor
    · have h1' := congrArg (· % (2 ^ 15 : Int)) hf0
      rw [hd, Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..),
        Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..)] at h1'
      exact h1'
    · have h1' := congrArg (· % (2 ^ 15 : Int)) hg0
      rw [hd, Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..),
        Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..)] at h1'
      exact h1'
  have h1s := divstepsSwarHalf_15_sound m f g (by omega) (by omega) f0 g0 h15_mod.1 h15_mod.2
  dsimp only at h1s; rw [hh1, hs1] at h1s
  have hm1_b : ∀ (k : Nat) (s' : DivstepState), -(2 ^ 30 : Int) + (15 + (k : Int)) ≤ s'.m →
      s'.m ≤ (2 ^ 30 : Int) - (15 + (k : Int)) →
      -(2 ^ 30 : Int) + 15 ≤ (mDivstep2N k s').m ∧ (mDivstep2N k s').m ≤ (2 ^ 30 : Int) - 15 := by
    intro k; induction k with
    | zero => intro s' h1' h2'; simp [mDivstep2N]; omega
    | succ t ih =>
      intro s' h1' h2'; rw [mDivstep2N]
      have hm1 : -(2 ^ 30 : Int) + (15 + (t : Int)) ≤ (mDivstep2Step s').m ∧
          (mDivstep2Step s').m ≤ (2 ^ 30 : Int) - (15 + (t : Int)) := by
        unfold mDivstep2Step; split
        · dsimp only; omega
        · split <;> (dsimp only; omega)
      exact ih (mDivstep2Step s') hm1.1 hm1.2
  have ⟨hm1_lo, hm1_hi⟩ := hm1_b 15 ⟨m, f, g, SwarMat.id⟩
    (by dsimp only; omega) (by dsimp only; omega)
  rw [hs1] at hm1_lo hm1_hi
  have h2s := divstepsSwarHalf_15_sound s1.m s1.f s1.g hm1_lo hm1_hi h1.f0 h1.g0
    (by rw [h15_f0]; exact h15_fg.2.1) (by rw [h15_g0]; exact h15_fg.2.2.1)
  have hcomp := divsteps_15_15_compose_30 m f g
  dsimp only at h2s hcomp
  rw [← h1s.1, hh2] at h2s; rw [hs1, hs30] at hcomp
  obtain ⟨s2, hs2⟩ : ∃ s, mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hs2] at h2s hcomp
  have hmul := swarMatMul_bv32_exact s2.mat s1.mat
  dsimp only at hmul
  rw [h1s.2.1, h1s.2.2.1, h1s.2.2.2.1, h1s.2.2.2.2,
    h2s.1, h2s.2.1, h2s.2.2.1, h2s.2.2.2.1, h2s.2.2.2.2, hcomp]
  exact ⟨rfl, hmul.1, hmul.2.1, hmul.2.2.1, hmul.2.2.2⟩

/-! ## 2. Instruction Sequence (`0x07b4..0x0860`), Static Certificate & PC/Obs Traces -/

noncomputable def dsPreSteps : List (Nat × XyzzFastOp) :=
  [ (2, .addi .x8 .x0 1#32), (2, .lui .x3 0x10#32)
  , (2, .addi .x4 .x0 0xf#32), (2, .addi .x0 .x0 0#32) ]

noncomputable def dsBodyA : List (Nat × XyzzFastOp) :=
  [ (4, .slli .x13 .x12 31), (4, .srai .x14 .x10 31), (2, .srai .x13 .x13 31)
  , (2, .and_ .x14 .x14 .x13), (2, .xor_ .x10 .x10 .x14), (2, .addi .x10 .x10 0xffffffff#32) ]

noncomputable def dsBodyB : List (Nat × XyzzFastOp) :=
  [ (4, .and_ .x15 .x8 .x13), (2, .and_ .x13 .x13 .x11), (2, .xor_ .x13 .x13 .x14)
  , (2, .sub .x13 .x13 .x14), (2, .xor_ .x15 .x15 .x14) ]

noncomputable def dsBodyC : List (Nat × XyzzFastOp) :=
  [ (4, .xor_ .x9 .x11 .x12), (2, .and_ .x9 .x9 .x14), (2, .xor_ .x11 .x11 .x9)
  , (2, .add .x12 .x12 .x13), (2, .srai .x12 .x12 1) ]

noncomputable def dsBodyD : List (Nat × XyzzFastOp) :=
  [ (4, .sub .x15 .x15 .x14), (4, .xor_ .x13 .x8 .x3), (2, .and_ .x13 .x13 .x14)
  , (2, .xor_ .x8 .x8 .x13), (2, .add .x3 .x3 .x15), (2, .slli .x8 .x8 1)
  , (4, .addi .x4 .x4 0xffffffff#32) ]

noncomputable def dsUnpA : List (Nat × XyzzFastOp) :=
  [ (4, .lui .x15 0x60000#32), (4, .lui .x14 6#32)
  , (4, .add .x13 .x8 .x14), (2, .slli .x13 .x13 16), (2, .srli .x13 .x13 16) ]

noncomputable def dsUnpB : List (Nat × XyzzFastOp) :=
  [ (2, .sub .x13 .x13 .x14), (2, .sub .x8 .x8 .x13), (2, .add .x8 .x8 .x15)
  , (2, .srli .x8 .x8 16), (2, .sub .x8 .x8 .x14) ]

noncomputable def dsUnpC : List (Nat × XyzzFastOp) :=
  [ (2, .add .x15 .x0 .x3), (2, .slli .x15 .x15 16), (2, .srai .x15 .x15 16)
  , (4, .sub .x9 .x3 .x15), (2, .srai .x9 .x9 16) ]

noncomputable def dsnSaveSteps : List (Nat × XyzzFastOp) :=
  [ (2, .add .x26 .x0 .x13), (2, .add .x27 .x0 .x8)
  , (2, .add .x5 .x0 .x15), (2, .add .x6 .x0 .x9) ]

noncomputable def dsnMulA : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x14 .x13 .x26), (4, .mul .x3 .x8 .x5), (4, .mul .x4 .x13 .x27)
  , (4, .mul .x11 .x8 .x6), (2, .add .x14 .x14 .x3), (2, .add .x4 .x4 .x11) ]

noncomputable def dsnMulB : List (Nat × XyzzFastOp) :=
  [ (4, .mul .x3 .x15 .x27), (4, .mul .x6 .x9 .x6), (4, .mul .x11 .x15 .x26)
  , (4, .mul .x5 .x9 .x5), (2, .add .x6 .x6 .x3), (2, .add .x5 .x5 .x11)
  , (2, .add .x8 .x0 .x14), (2, .add .x9 .x0 .x4) ]

noncomputable def divstepsAllSeq : List (Nat × XyzzFastOp) :=
  dsPreSteps ++ dsBodyA ++ dsBodyB ++ dsBodyC ++ dsBodyD ++
  [(4, .bne .x4 .x0 0xffffffc4#32)] ++ dsUnpA ++ dsUnpB ++ dsUnpC ++
  [(2, .jalr .x0 .x7 0#32), (4, .jal .x7 0xffffff90#32)] ++ dsnSaveSteps ++
  [(4, .jal .x7 0xffffff84#32)] ++ dsnMulA ++ dsnMulB ++ [(2, .jalr .x0 .x1 0#32)]

private theorem divstepsAllSeq_chk : checkXyzzSeq 0x07b4 divstepsAllSeq = true := by
  decide +kernel

private theorem divsteps_certs :
    checkXyzzBlock 0x07b4 dsPreSteps = true ∧
    checkXyzzBlock 0x07bc dsBodyA = true ∧ checkXyzzBlock 0x07cc dsBodyB = true ∧
    checkXyzzBlock 0x07d8 dsBodyC = true ∧ checkXyzzBlock 0x07e4 dsBodyD = true ∧
    checkXyzzStep 0x07f8 4 (.bne .x4 .x0 0xffffffc4#32) = true ∧
    checkXyzzBlock 0x07fc dsUnpA = true ∧ checkXyzzBlock 0x080c dsUnpB = true ∧
    checkXyzzBlock 0x0816 dsUnpC = true ∧
    checkXyzzStep 0x0822 2 (.jalr .x0 .x7 0#32) = true ∧
    checkXyzzStep 0x0824 4 (.jal .x7 0xffffff90#32) = true ∧
    checkXyzzBlock 0x0828 dsnSaveSteps = true ∧
    checkXyzzStep 0x0830 4 (.jal .x7 0xffffff84#32) = true ∧
    checkXyzzBlock 0x0834 dsnMulA = true ∧ checkXyzzBlock 0x0848 dsnMulB = true ∧
    checkXyzzStep 0x0860 2 (.jalr .x0 .x1 0#32) = true := by
  have h0 : checkXyzzSeq 0x07b4 (divstepsAllSeq.drop 0) = true := divstepsAllSeq_chk
  have ⟨bPre, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x07bc) h0 rfl
  have ⟨bBA, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x07cc) r rfl
  have ⟨bBB, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x07d8) r rfl
  have ⟨bBC, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x07e4) r rfl
  have ⟨bBD, r⟩ := checkXyzzSeq_split_drop (n := 7) (pc' := 0x07f8) r rfl
  have ⟨sBne, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .bne .x4 .x0 0xffffffc4#32) (pc' :=
    0x07fc) r rfl rfl
  have ⟨bUA, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x080c) r rfl
  have ⟨bUB, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0816) r rfl
  have ⟨bUC, r⟩ := checkXyzzSeq_split_drop (n := 5) (pc' := 0x0822) r rfl
  have ⟨sJr7, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x7 0#32) (pc' :=
    0x0824) r rfl rfl
  have ⟨sJ1, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0xffffff90#32) (pc' :=
    0x0828) r rfl rfl
  have ⟨bSav, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x0830) r rfl
  have ⟨sJ2, r⟩ := checkXyzzSeq_step_drop (sz := 4) (op := .jal .x7 0xffffff84#32) (pc' :=
    0x0834) r rfl rfl
  have ⟨bMA, r⟩ := checkXyzzSeq_split_drop (n := 6) (pc' := 0x0848) r rfl
  have ⟨bMB, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x0860) r rfl
  have ⟨sRet, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0862) r rfl rfl
  exact ⟨checkXyzzBlock_of_seq bPre (by decide),
    checkXyzzBlock_of_seq bBA (by decide), checkXyzzBlock_of_seq bBB (by decide),
    checkXyzzBlock_of_seq bBC (by decide), checkXyzzBlock_of_seq bBD (by decide), sBne,
    checkXyzzBlock_of_seq bUA (by decide), checkXyzzBlock_of_seq bUB (by decide),
    checkXyzzBlock_of_seq bUC (by decide), sJr7, sJ1, checkXyzzBlock_of_seq bSav (by decide),
    sJ2, checkXyzzBlock_of_seq bMA (by decide), checkXyzzBlock_of_seq bMB (by decide), sRet⟩

/-- Helper: map a PC list to pure ALU (`.none`) observation classes. -/
noncomputable def pureObs (pcs : List (BitVec 32)) : List XyzzObsStepClass :=
  pcs.map fun p => { pc := p, memClass := .none, status := some .stepped }

theorem pureObs_append (p1 p2 : List (BitVec 32)) :
    pureObs (p1 ++ p2) = pureObs p1 ++ pureObs p2 := List.map_append

theorem pureObs_singleton (p : BitVec 32) :
    pureObs [p] = [{ pc := p, memClass := .none, status := some .stepped }] := rfl

noncomputable def dsIterPcs : List (BitVec 32) :=
  blockPcs 0x07bc dsBodyA ++ blockPcs 0x07cc dsBodyB ++ blockPcs 0x07d8 dsBodyC ++
  blockPcs 0x07e4 dsBodyD ++ [0x07f8#32]

noncomputable def divstepsHalfPcs : List (BitVec 32) :=
  blockPcs 0x07b4 dsPreSteps ++ (List.range 15).flatMap (fun _ => dsIterPcs) ++
  blockPcs 0x07fc dsUnpA ++ blockPcs 0x080c dsUnpB ++ blockPcs 0x0816 dsUnpC ++ [0x0822#32]

/-- Exact constant-time PC trace of `divsteps_n` (`0x0824..0x0860`, `781` steps). -/
noncomputable def divstepsNPcs : List (BitVec 32) :=
  [0x0824#32] ++ divstepsHalfPcs ++ blockPcs 0x0828 dsnSaveSteps ++
  [0x0830#32] ++ divstepsHalfPcs ++ blockPcs 0x0834 dsnMulA ++ blockPcs 0x0848 dsnMulB ++
  [0x0860#32]

/-- Exact constant-time observation trace of `divsteps_n` (`781` pure `.none` steps). -/
noncomputable abbrev divstepsNObs : List XyzzObsStepClass := pureObs divstepsNPcs

/-! ## 3. Small Chunk Steppers (`O(1)` Elaboration!) & `divsteps_n` (`781` Steps) Proofs -/

private theorem run_pure_blk {pc endPc : Nat} {steps : List (Nat × XyzzFastOp)}
    {clks : List (BitVec 30)} {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hchk : checkXyzzBlock pc steps = true)
    (hpure : steps.all (fun p => match p.2 with
      | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
      | .slli .. | .srli .. | .srai .. | .lui .. | .mul .. => true | _ => false) = true)
    (hev : pc % 2 = 0)
    (hsz : steps.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true)
    (hend : pc + (steps.map Prod.fst).sum = endPc) (hclks : clks.length = steps.length) :
    let fs' := execXyzzBlock0 steps fs
    XyzzRun (blockPcs pc steps) (pureObs (blockPcs pc steps)) fs clks fs' ∧
    fs'.pc = BitVec.ofNat 32 endPc := by
  have hrdy : ∀ (s : List (Nat × XyzzFastOp)) (st : XyzzFastState),
      s.all (fun p => match p.2 with
        | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
        | .slli .. | .srli .. | .srai .. | .lui .. | .mul .. => true | _ => false) = true →
      blockReady0 s st := by
    intro s; induction s with
    | nil => intro _ _; trivial
    | cons p rest ih =>
      intro st ha; simp only [List.all_cons, Bool.and_eq_true] at ha; rcases p with ⟨sz, op⟩
      cases op <;> first | exact ⟨trivial, ih _ ha.2⟩ | cases ha.1
  have hobs : ∀ (s : List (Nat × XyzzFastOp)) (p0 : Nat) (st : XyzzFastState),
      s.all (fun p => match p.2 with
        | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
        | .slli .. | .srli .. | .srai .. | .lui .. | .mul .. => true | _ => false) = true →
      blockObs0 p0 s st = pureObs (blockPcs p0 s) := by
    intro s; induction s with
    | nil => intro _ _ _; rfl
    | cons p rest ih =>
      intro p0 st ha; simp only [List.all_cons, Bool.and_eq_true] at ha; rcases p with ⟨sz, op⟩
      cases op <;> first
        | (simp only [blockObs0, blockObs, pureObs, blockPcs, List.length_cons, List.replicate,
            fastOpObs, List.map_cons]; congr 1; exact ih (p0 + sz) _ ha.2)
        | cases ha.1
  have hclk : steps.all (fun p => isClkIndepOp p.2) = true := by
    rw [List.all_eq_true] at hpure ⊢; intro p hp; have h1 := hpure p hp
    cases h : p.2 <;> simp [h] at h1 <;> rfl
  have hRun := xyzzRun_block_anyClks pc steps clks fs hpc hclks hclk hchk (hrdy steps fs hpure)
  rw [hobs steps pc fs hpure] at hRun
  exact ⟨hRun, (execXyzzBlock0_pc steps pc fs hpc hev hsz).trans (by rw [hend])⟩

private theorem ds_body_a_step {fs : XyzzFastState} {m f0 g0 uv qr k4 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x07bc#32) (hx10 : fs.getR .x10 = m) (hx11 : fs.getR .x11 = f0)
    (hx12 : fs.getR .x12 = g0) (hx8 : fs.getR .x8 = uv) (hx3 : fs.getR .x3 = qr)
    (hx4 : fs.getR .x4 = k4) (hclks : clks.length = 6) :
    let a3 := (g0 <<< 31).sshiftRight 31
    let a4 := (m.sshiftRight 31) &&& a3
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x07bc dsBodyA) (pureObs (blockPcs 0x07bc dsBodyA)) fs clks fs' ∧
      fs'.pc = 0x07cc#32 ∧ fs'.getR .x13 = a3 ∧ fs'.getR .x14 = a4 ∧
      fs'.getR .x10 = (m ^^^ a4) + 0xffffffff#32 ∧ fs'.getR .x11 = f0 ∧ fs'.getR .x12 = g0 ∧
      fs'.getR .x8 = uv ∧ fs'.getR .x3 = qr ∧ fs'.getR .x4 = k4 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x5 = fs.getR .x5 ∧
      fs'.getR .x6 = fs.getR .x6 ∧ fs'.getR .x7 = fs.getR .x7 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  have ⟨rA, pcA⟩ := run_pure_blk (endPc := 0x07cc) (clks := clks) hpc divsteps_certs.2.1 (by decide)
    (by decide) (by decide) (by decide) (by simp [dsBodyA, hclks])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 dsBodyA fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rA pcA
  have hf1 : f1.getR .x13 = (g0 <<< 31).sshiftRight 31 ∧
      f1.getR .x14 = (m.sshiftRight 31) &&& (g0 <<< 31).sshiftRight 31 ∧
      f1.getR .x10 = (m ^^^ ((m.sshiftRight 31) &&& (g0 <<< 31).sshiftRight 31)) + 0xffffffff#32 ∧
      f1.getR .x11 = f0 ∧ f1.getR .x12 = g0 ∧ f1.getR .x8 = uv ∧ f1.getR .x3 = qr ∧
      f1.getR .x4 = k4 ∧ f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧
      f1.getR .x5 = fs.getR .x5 ∧ f1.getR .x6 = fs.getR .x6 ∧ f1.getR .x7 = fs.getR .x7 ∧
      f1.getR .x26 = fs.getR .x26 ∧ f1.getR .x27 = fs.getR .x27 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11 hx12 hx8 hx3 hx4
    simp only [execXyzzBlock0, execXyzzBlock, dsBodyA, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx11, hx12, hx8, hx3, hx4, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  exact ⟨f1, rA, pcA, hf1⟩

private theorem ds_body_b_step {fs : XyzzFastState} {m1 f0 g0 uv qr k4 a3 a4 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x07cc#32) (hx10 : fs.getR .x10 = m1) (hx11 : fs.getR .x11 = f0)
    (hx12 : fs.getR .x12 = g0) (hx8 : fs.getR .x8 = uv) (hx3 : fs.getR .x3 = qr)
    (hx4 : fs.getR .x4 = k4) (hx13 : fs.getR .x13 = a3) (hx14 : fs.getR .x14 = a4)
    (hclks : clks.length = 5) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x07cc dsBodyB) (pureObs (blockPcs 0x07cc dsBodyB)) fs clks fs' ∧
      fs'.pc = 0x07d8#32 ∧ fs'.getR .x10 = m1 ∧ fs'.getR .x11 = f0 ∧ fs'.getR .x12 = g0 ∧
      fs'.getR .x8 = uv ∧ fs'.getR .x3 = qr ∧ fs'.getR .x4 = k4 ∧ fs'.getR .x14 = a4 ∧
      fs'.getR .x13 = ((a3 &&& f0) ^^^ a4) - a4 ∧ fs'.getR .x15 = (uv &&& a3) ^^^ a4 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x5 = fs.getR .x5 ∧
      fs'.getR .x6 = fs.getR .x6 ∧ fs'.getR .x7 = fs.getR .x7 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  have ⟨rB, pcB⟩ := run_pure_blk (endPc := 0x07d8) (clks :=
    clks) hpc divsteps_certs.2.2.1 (by decide)
    (by decide) (by decide) (by decide) (by simp [dsBodyB, hclks])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 dsBodyB fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rB pcB
  have hf1 : f1.getR .x10 = m1 ∧ f1.getR .x11 = f0 ∧ f1.getR .x12 = g0 ∧
      f1.getR .x8 = uv ∧ f1.getR .x3 = qr ∧ f1.getR .x4 = k4 ∧ f1.getR .x14 = a4 ∧
      f1.getR .x13 = ((a3 &&& f0) ^^^ a4) - a4 ∧ f1.getR .x15 = (uv &&& a3) ^^^ a4 ∧
      f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x5 = fs.getR .x5 ∧
      f1.getR .x6 = fs.getR .x6 ∧ f1.getR .x7 = fs.getR .x7 ∧
      f1.getR .x26 = fs.getR .x26 ∧ f1.getR .x27 = fs.getR .x27 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11 hx12 hx8 hx3 hx4 hx13 hx14
    simp only [execXyzzBlock0, execXyzzBlock, dsBodyB, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx11, hx12, hx8, hx3, hx4, hx13, hx14, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩,
        trivial⟩
  clear hf1Eq
  exact ⟨f1, rB, pcB, hf1⟩

private theorem ds_body_c_step {fs : XyzzFastState} {m1 f0 g0 uv qr k4 a4 x13 x15 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x07d8#32) (hx10 : fs.getR .x10 = m1) (hx11 : fs.getR .x11 = f0)
    (hx12 : fs.getR .x12 = g0) (hx8 : fs.getR .x8 = uv) (hx3 : fs.getR .x3 = qr)
    (hx4 : fs.getR .x4 = k4) (hx14 : fs.getR .x14 = a4) (hx13 : fs.getR .x13 = x13)
    (hx15 : fs.getR .x15 = x15) (hclks : clks.length = 5) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x07d8 dsBodyC) (pureObs (blockPcs 0x07d8 dsBodyC)) fs clks fs' ∧
      fs'.pc = 0x07e4#32 ∧ fs'.getR .x10 = m1 ∧
      fs'.getR .x11 = f0 ^^^ ((f0 ^^^ g0) &&& a4) ∧
      fs'.getR .x12 = (g0 + x13).sshiftRight 1 ∧
      fs'.getR .x8 = uv ∧ fs'.getR .x3 = qr ∧ fs'.getR .x4 = k4 ∧
      fs'.getR .x14 = a4 ∧ fs'.getR .x15 = x15 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x5 = fs.getR .x5 ∧
      fs'.getR .x6 = fs.getR .x6 ∧ fs'.getR .x7 = fs.getR .x7 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  have ⟨rC, pcC⟩ := run_pure_blk (endPc := 0x07e4) (clks :=
    clks) hpc divsteps_certs.2.2.2.1 (by decide)
    (by decide) (by decide) (by decide) (by simp [dsBodyC, hclks])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 dsBodyC fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rC pcC
  have hf1 : f1.getR .x10 = m1 ∧
      f1.getR .x11 = f0 ^^^ ((f0 ^^^ g0) &&& a4) ∧
      f1.getR .x12 = (g0 + x13).sshiftRight 1 ∧
      f1.getR .x8 = uv ∧ f1.getR .x3 = qr ∧ f1.getR .x4 = k4 ∧
      f1.getR .x14 = a4 ∧ f1.getR .x15 = x15 ∧
      f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x5 = fs.getR .x5 ∧
      f1.getR .x6 = fs.getR .x6 ∧ f1.getR .x7 = fs.getR .x7 ∧
      f1.getR .x26 = fs.getR .x26 ∧ f1.getR .x27 = fs.getR .x27 ∧
      FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at hx10 hx11 hx12 hx8 hx3 hx4 hx14 hx13 hx15
    simp only [execXyzzBlock0, execXyzzBlock, dsBodyC, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx11, hx12, hx8, hx3, hx4, hx14, hx13, hx15, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  exact ⟨f1, rC, pcC, hf1⟩

private theorem ds_body_d_step {fs : XyzzFastState} {m1 f1 g1 uv qr k4 a4 x15 : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x07e4#32) (hx10 : fs.getR .x10 = m1) (hx11 : fs.getR .x11 = f1)
    (hx12 : fs.getR .x12 = g1) (hx8 : fs.getR .x8 = uv) (hx3 : fs.getR .x3 = qr)
    (hx4 : fs.getR .x4 = k4) (hx14 : fs.getR .x14 = a4) (hx15 : fs.getR .x15 = x15)
    (hclks : clks.length = 7) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs 0x07e4 dsBodyD) (pureObs (blockPcs 0x07e4 dsBodyD)) fs clks fs' ∧
      fs'.pc = 0x07f8#32 ∧ fs'.getR .x10 = m1 ∧ fs'.getR .x11 = f1 ∧ fs'.getR .x12 = g1 ∧
      fs'.getR .x8 = (uv ^^^ ((uv ^^^ qr) &&& a4)) <<< 1 ∧
      fs'.getR .x3 = qr + (x15 - a4) ∧ fs'.getR .x4 = k4 + 0xffffffff#32 ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x5 = fs.getR .x5 ∧
      fs'.getR .x6 = fs.getR .x6 ∧ fs'.getR .x7 = fs.getR .x7 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  have ⟨rD, pcD⟩ := run_pure_blk (endPc := 0x07f8) (clks :=
    clks) hpc divsteps_certs.2.2.2.2.1 (by decide)
    (by decide) (by decide) (by decide) (by simp [dsBodyD, hclks])
  obtain ⟨f1', hf1Eq⟩ : ∃ s, execXyzzBlock0 dsBodyD fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rD pcD
  have hf1 : f1'.getR .x10 = m1 ∧ f1'.getR .x11 = f1 ∧ f1'.getR .x12 = g1 ∧
      f1'.getR .x8 = (uv ^^^ ((uv ^^^ qr) &&& a4)) <<< 1 ∧
      f1'.getR .x3 = qr + (x15 - a4) ∧ f1'.getR .x4 = k4 + 0xffffffff#32 ∧
      f1'.getR .x1 = fs.getR .x1 ∧ f1'.getR .x2 = fs.getR .x2 ∧ f1'.getR .x5 = fs.getR .x5 ∧
      f1'.getR .x6 = fs.getR .x6 ∧ f1'.getR .x7 = fs.getR .x7 ∧
      f1'.getR .x26 = fs.getR .x26 ∧ f1'.getR .x27 = fs.getR .x27 ∧
      FifosEq f1' fs ∧ f1'.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11 hx12 hx8 hx3 hx4 hx14 hx15
    simp only [execXyzzBlock0, execXyzzBlock, dsBodyD, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx11, hx12, hx8, hx3, hx4, hx14, hx15, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  exact ⟨f1', rD, pcD, hf1⟩

private theorem ds_body_step {fs : XyzzFastState} {k : Nat} {st : SwarRegState}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x07bc#32)
    (hx10 : fs.getR .x10 = st.m) (hx11 : fs.getR .x11 = st.f0) (hx12 : fs.getR .x12 = st.g0)
    (hx8 : fs.getR .x8 = st.uv) (hx3 : fs.getR .x3 = st.qr)
    (hx4 : fs.getR .x4 = BitVec.ofNat 32 (k + 1)) (hk : k < 15)
    (hclks : clks.length = 24) :
    let st' := divstep2SwarStep st
    ∃ fs' : XyzzFastState,
      XyzzRun dsIterPcs (pureObs dsIterPcs) fs clks fs' ∧
      fs'.pc = (if k = 0 then 0x07fc#32 else 0x07bc#32) ∧
      fs'.getR .x10 = st'.m ∧ fs'.getR .x11 = st'.f0 ∧ fs'.getR .x12 = st'.g0 ∧
      fs'.getR .x8 = st'.uv ∧ fs'.getR .x3 = st'.qr ∧ fs'.getR .x4 = BitVec.ofNat 32 k ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x5 = fs.getR .x5 ∧ fs'.getR .x6 = fs.getR .x6 ∧
      fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  intro st'
  let cA := clks.take 6; let cB := (clks.drop 6).take 5
  let cC := (clks.drop 11).take 5; let cD := (clks.drop 16).take 7
  let cBr := clks[23]'(by omega)
  have hSplit : clks = cA ++ cB ++ cC ++ cD ++ [cBr] := by
    calc clks = cA ++ clks.drop 6 := (List.take_append_drop 6 clks).symm
      _ = cA ++ cB ++ clks.drop 11 := by rw [xyzz_drop_cut clks 6 5]; simp [cB]
      _ = cA ++ cB ++ cC ++ clks.drop 16 := by rw [xyzz_drop_cut clks 11 5]; simp [cC]
      _ = cA ++ cB ++ cC ++ cD ++ clks.drop 23 := by rw [xyzz_drop_cut clks 16 7]; simp [cD]
      _ = _ := by
          rw [xyzz_drop_split1 clks 23 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  obtain ⟨fA, rA, pcA, a13, a14, a10, a11, a12, a8, a3, a4, a1, a2, a5, a6, a7, a26, a27, ffA,
    mA⟩ :=
    ds_body_a_step (clks := cA) hpc hx10 hx11 hx12 hx8 hx3 hx4 (by simp [cA, hclks])
  obtain ⟨fB, rB, pcB, b10, b11, b12, b8, b3, b4, b14, b13, b15, b1, b2, b5, b6, b7, b26, b27, ffB,
    mB⟩ :=
    ds_body_b_step (fs := fA) (clks := cB) pcA a10 a11 a12 a8 a3 a4 a13 a14 (by simp [cB, hclks])
  obtain ⟨fC, rC, pcC, c10, c11, c12, c8, c3, c4, c14, c15, c1, c2, c5, c6, c7, c26, c27, ffC,
    mC⟩ :=
    ds_body_c_step (fs := fB) (clks :=
      cC) pcB b10 b11 b12 b8 b3 b4 b14 b13 b15 (by simp [cC, hclks])
  obtain ⟨fD, rD, pcD, d10, d11, d12, d8, d3, d4, d1, d2, d5, d6, d7, d26, d27, ffD, mD⟩ :=
    ds_body_d_step (fs := fC) (clks := cD) pcC c10 c11 c12 c8 c3 c4 c14 c15 (by simp [cD, hclks])
  have hdec : BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = BitVec.ofNat 32 k := by
    apply BitVec.eq_of_toNat_eq
    have hff : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide +kernel
    rw [BitVec.toNat_add, hff, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hdec] at d4
  have rBr := xyzzRun_step1 0x07f8 4 (.bne .x4 .x0 0xffffffc4#32) cBr fD pcD
    divsteps_certs.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x4 .x0 0xffffffc4#32) 4 fD =
      { fD with pc := if k = 0 then 0x07fc#32 else 0x07bc#32 } := by
    have hd4' : fD.regs.X4 = BitVec.ofNat 32 k := d4
    simp only [execXyzzOp, pcD, hd4', XyzzFastState.getR, SReg.toReg, BioRegs.get]
    by_cases hk0 : k = 0
    · subst hk0
      have hpc' : (0x07f8#32 + 4#32 : BitVec 32) &&& ~~~1#32 = 0x07fc#32 := by decide
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hpc']
    · have hne : (BitVec.ofNat 32 k != 0#32) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      have hpc' : (0x07f8#32 + 0xffffffc4#32 : BitVec 32) &&& ~~~1#32 = 0x07bc#32 := by decide
      simp only [hk0, ↓reduceIte, hne, hpc']
  rw [hBrEq] at rBr
  have hfull : XyzzRun dsIterPcs (pureObs dsIterPcs) fs clks
      { fD with pc := if k = 0 then 0x07fc#32 else 0x07bc#32 } :=
    xyzzRun_cast ((((rA.trans rB).trans rC).trans rD).trans rBr)
      (by simp only [dsIterPcs, List.append_assoc])
      (by simp only [dsIterPcs, pureObs_append, pureObs_singleton, fastOpObs, List.append_assoc])
      hSplit.symm
  have hm1 : BitVec.ofInt 32 (-1) = 0xffffffff#32 := by decide +kernel
  refine ⟨{ fD with pc := if k = 0 then 0x07fc#32 else 0x07bc#32 }, hfull, rfl, ?_, d11, ?_,
    d8, d3, d4,
    d1.trans (c1.trans (b1.trans a1)), d2.trans (c2.trans (b2.trans a2)),
    d5.trans (c5.trans (b5.trans a5)), d6.trans (c6.trans (b6.trans a6)),
    d7.trans (c7.trans (b7.trans a7)), d26.trans (c26.trans (b26.trans a26)),
    d27.trans (c27.trans (b27.trans a27)),
    ⟨ffD.1.trans (ffC.1.trans (ffB.1.trans ffA.1)),
     ffD.2.1.trans (ffC.2.1.trans (ffB.2.1.trans ffA.2.1)),
     ffD.2.2.1.trans (ffC.2.2.1.trans (ffB.2.2.1.trans ffA.2.2.1)),
     ffD.2.2.2.trans (ffC.2.2.2.trans (ffB.2.2.2.trans ffA.2.2.2))⟩,
    mD.trans (mC.trans (mB.trans mA))⟩
  · change fD.getR .x10 = st'.m; rw [d10]; unfold st' divstep2SwarStep; dsimp only; rw [hm1]
  · change fD.getR .x12 = st'.g0; rw [d12]; unfold st' divstep2SwarStep; dsimp only
    rw [BitVec.and_comm st.f0]

private theorem ds_body_loop (n : Nat) (hn : 1 ≤ n) (hn15 : n ≤ 15) :
    ∀ {fs : XyzzFastState} {st st' : SwarRegState} {clks : List (BitVec 30)},
      divstep2SwarN n st = st' →
      fs.pc = 0x07bc#32 →
      fs.getR .x10 = st.m → fs.getR .x11 = st.f0 → fs.getR .x12 = st.g0 →
      fs.getR .x8 = st.uv → fs.getR .x3 = st.qr → fs.getR .x4 = BitVec.ofNat 32 n →
      clks.length = 24 * n →
      ∃ fs' : XyzzFastState,
        XyzzRun ((List.range n).flatMap fun _ => dsIterPcs)
          (pureObs ((List.range n).flatMap fun _ => dsIterPcs)) fs clks fs' ∧
        fs'.pc = 0x07fc#32 ∧
        fs'.getR .x10 = st'.m ∧ fs'.getR .x11 = st'.f0 ∧ fs'.getR .x12 = st'.g0 ∧
        fs'.getR .x8 = st'.uv ∧ fs'.getR .x3 = st'.qr ∧
        fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
        fs'.getR .x5 = fs.getR .x5 ∧ fs'.getR .x6 = fs.getR .x6 ∧
        fs'.getR .x7 = fs.getR .x7 ∧ fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
        FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  induction n with
  | zero => omega
  | succ k ih =>
    intro fs st st' clks hst' hpc hx10 hx11 hx12 hx8 hx3 hx4 hclks
    let c0 := clks.take 24; let cr := clks.drop 24
    have hSplit : clks = c0 ++ cr := (List.take_append_drop 24 clks).symm
    obtain ⟨f1, r1, pc1, s10, s11, s12, s8, s3, s4, p1, p2, p5, p6, p7, p26, p27, ff1, m1⟩ :=
      ds_body_step (clks := c0) hpc hx10 hx11 hx12 hx8 hx3 hx4 (by omega)
        (by dsimp only [c0]; rw [List.length_take, hclks]; omega)
    cases k with
    | zero =>
      have hcr : cr = [] := List.drop_eq_nil_of_le (by omega)
      have hEq : clks = c0 := by rw [hSplit, hcr, List.append_nil]
      simp only [↓reduceIte] at pc1
      have hst1 : divstep2SwarStep st = st' := hst'
      rw [hst1] at s10 s11 s12 s8 s3
      have hR1 : dsIterPcs = (List.range 1).flatMap (fun _ => dsIterPcs) := by
        rw [List.range_one, List.flatMap_singleton]
      exact ⟨f1, xyzzRun_cast r1 hR1 (congrArg pureObs hR1) hEq.symm, pc1, s10, s11, s12, s8, s3,
        p1, p2, p5, p6, p7, p26, p27, ff1, m1⟩
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at pc1
      have h1 : 1 ≤ k' + 1 := Nat.succ_pos k'
      have h2 : k' + 1 ≤ 15 := Nat.le_of_succ_le hn15
      have hcrL : cr.length = 24 * (k' + 1) := by
        dsimp only [cr]; rw [List.length_drop, hclks, Nat.mul_succ, Nat.add_sub_cancel]
      obtain ⟨st1, hst1⟩ : ∃ s, divstep2SwarStep st = s := ⟨_, rfl⟩
      rw [hst1] at s10 s11 s12 s8 s3
      rw [divstep2SwarN, hst1] at hst'
      obtain ⟨f2, r2, pc2, t10, t11, t12, t8, t3, q1, q2, q5, q6, q7, q26, q27, ff2, m2⟩ :=
        ih h1 h2 hst' pc1 s10 s11 s12 s8 s3 s4 hcrL
      have hRng : dsIterPcs ++ (List.range (k' + 1)).flatMap (fun _ => dsIterPcs) =
          (List.range (k' + 2)).flatMap (fun _ => dsIterPcs) := by
        have hGen : ∀ {α : Type} (l : List α) (m : Nat),
            l ++ (List.range m).flatMap (fun _ => l) = (List.range (m + 1)).flatMap (fun _ => l) :=
              by
          intro α l m; rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        exact hGen dsIterPcs (k' + 1)
      have hfull := xyzzRun_cast (r1.trans r2) hRng
        ((pureObs_append _ _).symm.trans (congrArg pureObs hRng)) hSplit.symm
      exact ⟨f2, hfull, pc2, t10, t11, t12, t8, t3, q1.trans p1, q2.trans p2, q5.trans p5,
        q6.trans p6, q7.trans p7, q26.trans p26, q27.trans p27,
        ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.1.trans ff1.2.2.1,
         ff2.2.2.2.trans ff1.2.2.2⟩, m2.trans m1⟩

private theorem divsteps_swar_half_spec {fs : XyzzFastState} {m f0 g0 t2 : BitVec 32}
    {h : SwarUnpackState} {clks : List (BitVec 30)}
    (hhDef : divstepsSwarHalf 15 m f0 g0 = h)
    (hpc : fs.pc = 0x07b4#32)
    (hx10 : fs.getR .x10 = m) (hx11 : fs.getR .x11 = f0) (hx12 : fs.getR .x12 = g0)
    (hx7 : fs.getR .x7 = t2) (hret : ValidRetPc t2) (hclks : clks.length = 380) :
    ∃ fs' : XyzzFastState,
      XyzzRun divstepsHalfPcs (pureObs divstepsHalfPcs) fs clks fs' ∧
      fs'.pc = t2 ∧
      fs'.getR .x10 = h.m ∧ fs'.getR .x11 = h.f0 ∧ fs'.getR .x12 = h.g0 ∧
      fs'.getR .x13 = h.u ∧ fs'.getR .x8 = h.v ∧ fs'.getR .x15 = h.q ∧ fs'.getR .x9 = h.r ∧
      fs'.getR .x1 = fs.getR .x1 ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x5 = fs.getR .x5 ∧ fs'.getR .x6 = fs.getR .x6 ∧
      fs'.getR .x26 = fs.getR .x26 ∧ fs'.getR .x27 = fs.getR .x27 ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  let cPre := clks.take 4; let cLp := (clks.drop 4).take 360
  let cUA := (clks.drop 364).take 5; let cUB := (clks.drop 369).take 5
  let cUC := (clks.drop 374).take 5; let cJr := clks[379]'(by omega)
  have hSplit : clks = cPre ++ cLp ++ cUA ++ cUB ++ cUC ++ [cJr] := by
    calc clks = cPre ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = cPre ++ cLp ++ clks.drop 364 := by rw [xyzz_drop_cut clks 4 360]; simp [cLp]
      _ = cPre ++ cLp ++ cUA ++ clks.drop 369 := by rw [xyzz_drop_cut clks 364 5]; simp [cUA]
      _ = cPre ++ cLp ++ cUA ++ cUB ++ clks.drop 374 := by rw [xyzz_drop_cut clks 369 5]; simp [cUB]
      _ = cPre ++ cLp ++ cUA ++ cUB ++ cUC ++ clks.drop 379 := by
          rw [xyzz_drop_cut clks 374 5]; simp [cUC]
      _ = _ := by
          rw [xyzz_drop_split1 clks 379 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have ⟨rPre, pc1⟩ := run_pure_blk (endPc := 0x07bc) (clks := cPre) hpc divsteps_certs.1
    (by decide) (by decide) (by decide) (by decide) (by simp [cPre, dsPreSteps, hclks])
  obtain ⟨f1, hf1Eq⟩ : ∃ s, execXyzzBlock0 dsPreSteps fs = s := ⟨_, rfl⟩
  rw [hf1Eq] at rPre pc1
  have hf1 : f1.getR .x10 = m ∧ f1.getR .x11 = f0 ∧ f1.getR .x12 = g0 ∧
      f1.getR .x8 = 1#32 ∧ f1.getR .x3 = 0x00010000#32 ∧ f1.getR .x4 = BitVec.ofNat 32 15 ∧
      f1.getR .x1 = fs.getR .x1 ∧ f1.getR .x2 = fs.getR .x2 ∧ f1.getR .x5 = fs.getR .x5 ∧
      f1.getR .x6 = fs.getR .x6 ∧ f1.getR .x7 = t2 ∧ f1.getR .x26 = fs.getR .x26 ∧
      f1.getR .x27 = fs.getR .x27 ∧ FifosEq f1 fs ∧ f1.mem = fs.mem := by
    rw [← hf1Eq]
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11 hx12 hx7
    simp only [execXyzzBlock0, execXyzzBlock, dsPreSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx11, hx12, hx7, FifosEq]
    exact ⟨trivial, trivial, trivial, by decide, by decide, by decide, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf1Eq
  obtain ⟨st15, hst15⟩ : ∃ s, divstep2SwarN 15 ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = s :=
    ⟨_, rfl⟩
  obtain ⟨f2, rLp, pc2, s10, s11, s12, s8, s3, p1, p2, p5, p6, p7, p26, p27, ff2, m2⟩ :=
    ds_body_loop 15 (by decide) (by decide) (fs := f1)
      (st := ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩) (st' := st15) (clks := cLp)
      hst15 pc1 hf1.1 hf1.2.1 hf1.2.2.1 hf1.2.2.2.1 hf1.2.2.2.2.1 hf1.2.2.2.2.2.1
      (by simp [cLp, hclks])
  have hhEq : h = ⟨st15.m, st15.f0, st15.g0, (unpackBiasedUV st15.uv).1, (unpackBiasedUV st15.uv).2,
      (unpackSignedQR st15.qr).1, (unpackSignedQR st15.qr).2⟩ := by
    rw [← hhDef]; unfold divstepsSwarHalf; rw [hst15]
  clear hst15 hhDef
  have ⟨rUA, pcUA⟩ := run_pure_blk (endPc := 0x080c) (clks := cUA) pc2 divsteps_certs.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by simp [cUA, dsUnpA, hclks])
  obtain ⟨f2a, hf2aEq⟩ : ∃ s, execXyzzBlock0 dsUnpA f2 = s := ⟨_, rfl⟩
  rw [hf2aEq] at rUA pcUA
  have h6 : (6#32 : BitVec 32) <<< 12 = 0x00006000#32 := by decide
  have h6h : (0x60000#32 : BitVec 32) <<< 12 = 0x60000000#32 := by decide
  have hf2a : f2a.getR .x10 = st15.m ∧ f2a.getR .x11 = st15.f0 ∧ f2a.getR .x12 = st15.g0 ∧
      f2a.getR .x8 = st15.uv ∧ f2a.getR .x3 = st15.qr ∧
      f2a.getR .x15 = 0x60000000#32 ∧ f2a.getR .x14 = 0x00006000#32 ∧
      f2a.getR .x13 = (((st15.uv + 0x00006000#32) <<< 16) >>> 16) ∧
      f2a.getR .x1 = f2.getR .x1 ∧ f2a.getR .x2 = f2.getR .x2 ∧ f2a.getR .x5 = f2.getR .x5 ∧
      f2a.getR .x6 = f2.getR .x6 ∧ f2a.getR .x7 = f2.getR .x7 ∧
      f2a.getR .x26 = f2.getR .x26 ∧ f2a.getR .x27 = f2.getR .x27 ∧
      FifosEq f2a f2 ∧ f2a.mem = f2.mem := by
    rw [← hf2aEq]
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at s10 s11 s12 s8 s3
    simp only [execXyzzBlock0, execXyzzBlock, dsUnpA, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, s10, s11, s12, s8, s3, h6, h6h, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2aEq
  have ⟨rUB, pcUB⟩ := run_pure_blk (endPc := 0x0816) (clks :=
    cUB) pcUA divsteps_certs.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by simp [cUB, dsUnpB, hclks])
  obtain ⟨f2b, hf2bEq⟩ : ∃ s, execXyzzBlock0 dsUnpB f2a = s := ⟨_, rfl⟩
  rw [hf2bEq] at rUB pcUB
  have hf2b : f2b.getR .x10 = st15.m ∧ f2b.getR .x11 = st15.f0 ∧ f2b.getR .x12 = st15.g0 ∧
      f2b.getR .x13 = (unpackBiasedUV st15.uv).1 ∧ f2b.getR .x8 = (unpackBiasedUV st15.uv).2 ∧
      f2b.getR .x3 = st15.qr ∧
      f2b.getR .x1 = f2a.getR .x1 ∧ f2b.getR .x2 = f2a.getR .x2 ∧ f2b.getR .x5 = f2a.getR .x5 ∧
      f2b.getR .x6 = f2a.getR .x6 ∧ f2b.getR .x7 = f2a.getR .x7 ∧
      f2b.getR .x26 = f2a.getR .x26 ∧ f2b.getR .x27 = f2a.getR .x27 ∧
      FifosEq f2b f2a ∧ f2b.mem = f2a.mem := by
    rw [← hf2bEq]
    rcases f2a with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hf2a
    simp only [execXyzzBlock0, execXyzzBlock, dsUnpB, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hf2a.1, hf2a.2.1, hf2a.2.2.1, hf2a.2.2.2.1, hf2a.2.2.2.2.1, hf2a.2.2.2.2.2.1,
      hf2a.2.2.2.2.2.2.1, hf2a.2.2.2.2.2.2.2.1, FifosEq, unpackBiasedUV]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf2bEq
  have ⟨rUC, pc3⟩ := run_pure_blk (endPc := 0x0822) (clks :=
    cUC) pcUB divsteps_certs.2.2.2.2.2.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by simp [cUC, dsUnpC, hclks])
  obtain ⟨f3, hf3Eq⟩ : ∃ s, execXyzzBlock0 dsUnpC f2b = s := ⟨_, rfl⟩
  rw [hf3Eq] at rUC pc3
  have hf3 : f3.getR .x10 = h.m ∧ f3.getR .x11 = h.f0 ∧ f3.getR .x12 = h.g0 ∧
      f3.getR .x13 = h.u ∧ f3.getR .x8 = h.v ∧ f3.getR .x15 = h.q ∧ f3.getR .x9 = h.r ∧
      f3.getR .x1 = f2b.getR .x1 ∧ f3.getR .x2 = f2b.getR .x2 ∧ f3.getR .x5 = f2b.getR .x5 ∧
      f3.getR .x6 = f2b.getR .x6 ∧ f3.getR .x7 = f2b.getR .x7 ∧
      f3.getR .x26 = f2b.getR .x26 ∧ f3.getR .x27 = f2b.getR .x27 ∧
      FifosEq f3 f2b ∧ f3.mem = f2b.mem := by
    rw [← hf3Eq, hhEq]
    rcases f2b with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hf2b
    simp only [execXyzzBlock0, execXyzzBlock, dsUnpC, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hf2b.1, hf2b.2.1, hf2b.2.2.1, hf2b.2.2.2.1, hf2b.2.2.2.2.1, hf2b.2.2.2.2.2.1,
      BitVec.zero_add, FifosEq, unpackSignedQR]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hf3Eq
  have rJr := xyzzRun_jr_eq (r := .x7) (tgt := t2) (clk := cJr) pc3
    (hf3.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.2.2.2.2.1.trans
      (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (p7.trans hf1.2.2.2.2.2.2.2.2.2.2.1))))
    hret divsteps_certs.2.2.2.2.2.2.2.2.2.1
  have hfull : XyzzRun divstepsHalfPcs (pureObs divstepsHalfPcs) fs clks { f3 with pc := t2 } :=
    xyzzRun_cast (((((rPre.trans rLp).trans rUA).trans rUB).trans rUC).trans rJr)
      (by simp only [divstepsHalfPcs, List.append_assoc])
      (by simp only [divstepsHalfPcs, pureObs_append, pureObs_singleton, List.append_assoc])
      hSplit.symm
  exact ⟨{ f3 with pc := t2 }, hfull, rfl, hf3.1, hf3.2.1, hf3.2.2.1, hf3.2.2.2.1,
    hf3.2.2.2.2.1, hf3.2.2.2.2.2.1, hf3.2.2.2.2.2.2.1,
    hf3.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.1.trans (hf2a.2.2.2.2.2.2.2.2.1.trans
      (p1.trans hf1.2.2.2.2.2.2.1))),
    hf3.2.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.2.1.trans (hf2a.2.2.2.2.2.2.2.2.2.1.trans
      (p2.trans hf1.2.2.2.2.2.2.2.1))),
    hf3.2.2.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.2.2.1.trans (hf2a.2.2.2.2.2.2.2.2.2.2.1.trans
      (p5.trans hf1.2.2.2.2.2.2.2.2.1))),
    hf3.2.2.2.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.2.2.2.1.trans
      (hf2a.2.2.2.2.2.2.2.2.2.2.2.1.trans (p6.trans hf1.2.2.2.2.2.2.2.2.2.1))),
    hf3.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (p26.trans hf1.2.2.2.2.2.2.2.2.2.2.2.1))),
    hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (p27.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.1))),
    ⟨hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans
      (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans
        (ff2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1))),
     hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.trans
       (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.trans
         (ff2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1))),
     hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1.trans
       (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1.trans
         (ff2.2.2.1.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1))),
     hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.trans
       (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.trans
         (ff2.2.2.2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2)))⟩,
    hf3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (hf2b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
      (hf2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (m2.trans hf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))⟩

private theorem dsnRetPcs_ok : checkValidRetPcs [0x0828, 0x0834] = true := by decide +kernel

/-- **Exact `divsteps_n` (`0x0824..0x0860`, `781` steps) Contract:**
Pure constant-time 30-step SWAR divsteps returning `s30.m` in `x10` and transition matrix
`(u, v, q, r)` in `(x8, x9, x5, x6)`, preserving `ra`, `sp`, `mem`, and all FIFOs. -/
theorem xyzz_divsteps_n_spec {fs : XyzzFastState} {m f g : Int} {f0 g0 ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0824#32)
    (hx10 : fs.getR .x10 = BitVec.ofInt 32 m) (hx11 : fs.getR .x11 = f0) (hx12 : fs.getR .x12 = g0)
    (hra : fs.getR .x1 = ra)
    (hmLo : -(2 ^ 30 : Int) + 30 ≤ m) (hmHi : m ≤ (2 ^ 30 : Int) - 30)
    (hf0 : (f0.toNat : Int) % (2 ^ 30 : Int) = f % (2 ^ 30 : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ 30 : Int) = g % (2 ^ 30 : Int))
    (hret : ValidRetPc ra) (hclks : clks.length = 781) :
    let s30 := mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩
    ∃ fs' : XyzzFastState,
      XyzzRun divstepsNPcs divstepsNObs fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = fs.getR .x2 ∧
      fs'.getR .x10 = BitVec.ofInt 32 s30.m ∧
      fs'.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧
      fs'.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fs'.getR .x5 = BitVec.ofInt 32 s30.mat.q ∧
      fs'.getR .x6 = BitVec.ofInt 32 s30.mat.r ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  dsimp only
  obtain ⟨s30, hs30Def⟩ : ∃ s, mDivstep2N 30 ⟨m, f, g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hs30Def]
  let cJ1 := clks[0]'(by omega); let cH1 := (clks.drop 1).take 380
  let cSv := (clks.drop 381).take 4; let cJ2 := clks[385]'(by omega)
  let cH2 := (clks.drop 386).take 380; let cMA := (clks.drop 766).take 6
  let cMB := (clks.drop 772).take 8; let cRt := clks[780]'(by omega)
  have hSplit : clks = [cJ1] ++ cH1 ++ cSv ++ [cJ2] ++ cH2 ++ cMA ++ cMB ++ [cRt] := by
    calc clks = [cJ1] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cJ1] using h0
      _ = [cJ1] ++ cH1 ++ clks.drop 381 := by rw [xyzz_drop_cut clks 1 380]; simp [cH1]
      _ = [cJ1] ++ cH1 ++ cSv ++ clks.drop 385 := by rw [xyzz_drop_cut clks 381 4]; simp [cSv]
      _ = [cJ1] ++ cH1 ++ cSv ++ [cJ2] ++ clks.drop 386 := by
          rw [xyzz_drop_split1 clks 385 (by omega)]; simp [cJ2]
      _ = [cJ1] ++ cH1 ++ cSv ++ [cJ2] ++ cH2 ++ clks.drop 766 := by
          rw [xyzz_drop_cut clks 386 380]; simp [cH2]
      _ = [cJ1] ++ cH1 ++ cSv ++ [cJ2] ++ cH2 ++ cMA ++ clks.drop 772 := by
          rw [xyzz_drop_cut clks 766 6]; simp [cMA]
      _ = [cJ1] ++ cH1 ++ cSv ++ [cJ2] ++ cH2 ++ cMA ++ cMB ++ clks.drop 780 := by
          rw [xyzz_drop_cut clks 772 8]; simp [cMB]
      _ = _ := by
          rw [xyzz_drop_split1 clks 780 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  have rJ1 := xyzzRun_step1 0x0824 4 (.jal .x7 0xffffff90#32) cJ1 fs hpc
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJ1, hfJ1Eq⟩ : ∃ s, execXyzzOp cJ1 (.jal .x7 0xffffff90#32) 4 fs = s := ⟨_, rfl⟩
  rw [hfJ1Eq] at rJ1
  have hfJ1 : fJ1.pc = 0x07b4#32 ∧ fJ1.getR .x10 = BitVec.ofInt 32 m ∧ fJ1.getR .x11 = f0 ∧
      fJ1.getR .x12 = g0 ∧ fJ1.getR .x7 = 0x0828#32 ∧ fJ1.getR .x1 = ra ∧
      fJ1.getR .x2 = fs.getR .x2 ∧ FifosEq fJ1 fs ∧ fJ1.mem = fs.mem := by
    rw [← hfJ1Eq]
    rcases fs with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hx10 hx11 hx12 hra
    dsimp only at hpc; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hx10, hx11, hx12, hra, FifosEq]
    exact ⟨by decide +kernel, trivial, trivial, trivial, by decide +kernel, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJ1Eq
  obtain ⟨h1, hh1⟩ : ∃ x, divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0 = x := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x, divstepsSwarHalf 15 h1.m h1.f0 h1.g0 = x := ⟨_, rfl⟩
  obtain ⟨fH1, rH1, pcH1, h1m, h1f, h1g, h1u, h1v, h1q, h1r, r1H1, r2H1, _, _, _, _, ffH1, mH1⟩ :=
    divsteps_swar_half_spec (fs := fJ1) (h := h1) (clks := cH1) hh1 hfJ1.1 hfJ1.2.1 hfJ1.2.2.1
      hfJ1.2.2.2.1 hfJ1.2.2.2.2.1 (validRetPc_of_check dsnRetPcs_ok (by simp)) (by simp [cH1,
        hclks])
  have ⟨rSv, pcSv⟩ := run_pure_blk (endPc := 0x0830) (clks := cSv) pcH1
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cSv, dsnSaveSteps, hclks])
  obtain ⟨fSv, hfSvEq⟩ : ∃ s, execXyzzBlock0 dsnSaveSteps fH1 = s := ⟨_, rfl⟩
  rw [hfSvEq] at rSv pcSv
  have hfSv : fSv.getR .x10 = h1.m ∧ fSv.getR .x11 = h1.f0 ∧ fSv.getR .x12 = h1.g0 ∧
      fSv.getR .x26 = h1.u ∧ fSv.getR .x27 = h1.v ∧ fSv.getR .x5 = h1.q ∧ fSv.getR .x6 = h1.r ∧
      fSv.getR .x1 = ra ∧ fSv.getR .x2 = fs.getR .x2 ∧ FifosEq fSv fH1 ∧ fSv.mem = fH1.mem := by
    rw [← hfSvEq]
    have r1H1' := r1H1.trans hfJ1.2.2.2.2.2.1
    have r2H1' := r2H1.trans hfJ1.2.2.2.2.2.2.1
    rcases fH1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at h1m h1f h1g h1u h1v h1q h1r r1H1' r2H1'
    simp only [execXyzzBlock0, execXyzzBlock, dsnSaveSteps, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, h1m, h1f, h1g, h1u, h1v, h1q, h1r, r1H1', r2H1', BitVec.zero_add, FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfSvEq
  have rJ2 := xyzzRun_step1 0x0830 4 (.jal .x7 0xffffff84#32) cJ2 fSv pcSv
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  obtain ⟨fJ2, hfJ2Eq⟩ : ∃ s, execXyzzOp cJ2 (.jal .x7 0xffffff84#32) 4 fSv = s := ⟨_, rfl⟩
  rw [hfJ2Eq] at rJ2
  have hfJ2 : fJ2.pc = 0x07b4#32 ∧ fJ2.getR .x10 = h1.m ∧ fJ2.getR .x11 = h1.f0 ∧
      fJ2.getR .x12 = h1.g0 ∧ fJ2.getR .x7 = 0x0834#32 ∧ fJ2.getR .x1 = ra ∧
      fJ2.getR .x2 = fs.getR .x2 ∧ fJ2.getR .x5 = h1.q ∧ fJ2.getR .x6 = h1.r ∧
      fJ2.getR .x26 = h1.u ∧ fJ2.getR .x27 = h1.v ∧ FifosEq fJ2 fSv ∧ fJ2.mem = fSv.mem := by
    rw [← hfJ2Eq]
    rcases fSv with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hfSv
    dsimp only at pcSv; subst pc_
    simp only [execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hfSv.1, hfSv.2.1, hfSv.2.2.1, hfSv.2.2.2.1, hfSv.2.2.2.2.1, hfSv.2.2.2.2.2.1,
      hfSv.2.2.2.2.2.2.1, hfSv.2.2.2.2.2.2.2.1, hfSv.2.2.2.2.2.2.2.2.1, FifosEq]
    exact ⟨by decide +kernel, trivial, trivial, trivial, by decide +kernel, trivial, trivial,
      trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfJ2Eq
  obtain ⟨fH2, rH2, pcH2, h2m, _, _, h2u, h2v, h2q, h2r, r1H2, r2H2, r5H2, r6H2, r26H2, r27H2,
    ffH2, mH2⟩ := divsteps_swar_half_spec (fs := fJ2) (h := h2) (clks := cH2) hh2 hfJ2.1 hfJ2.2.1
      hfJ2.2.2.1 hfJ2.2.2.2.1 hfJ2.2.2.2.2.1 (validRetPc_of_check dsnRetPcs_ok (by simp))
      (by simp [cH2, hclks])
  have ⟨rMA, pcMA⟩ := run_pure_blk (endPc := 0x0848) (clks := cMA) pcH2
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cMA, dsnMulA, hclks])
  obtain ⟨fMA, hfMAEq⟩ : ∃ s, execXyzzBlock0 dsnMulA fH2 = s := ⟨_, rfl⟩
  rw [hfMAEq] at rMA pcMA
  have hfMA : fMA.getR .x1 = ra ∧ fMA.getR .x2 = fs.getR .x2 ∧ fMA.getR .x10 = h2.m ∧
      fMA.getR .x14 = h2.u * h1.u + h2.v * h1.q ∧ fMA.getR .x4 = h2.u * h1.v + h2.v * h1.r ∧
      fMA.getR .x15 = h2.q ∧ fMA.getR .x9 = h2.r ∧ fMA.getR .x5 = h1.q ∧ fMA.getR .x6 = h1.r ∧
      fMA.getR .x26 = h1.u ∧ fMA.getR .x27 = h1.v ∧ FifosEq fMA fH2 ∧ fMA.mem = fH2.mem := by
    rw [← hfMAEq]
    have r1H2' := r1H2.trans hfJ2.2.2.2.2.2.1
    have r2H2' := r2H2.trans hfJ2.2.2.2.2.2.2.1
    have r5H2' := r5H2.trans hfJ2.2.2.2.2.2.2.2.1
    have r6H2' := r6H2.trans hfJ2.2.2.2.2.2.2.2.2.1
    have r26H2' := r26H2.trans hfJ2.2.2.2.2.2.2.2.2.2.1
    have r27H2' := r27H2.trans hfJ2.2.2.2.2.2.2.2.2.2.2.1
    rcases fH2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg,
      BioRegs.get] at h2m h2u h2v h2q h2r r1H2' r2H2' r5H2' r6H2' r26H2' r27H2'
    simp only [execXyzzBlock0, execXyzzBlock, dsnMulA, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, h2m, h2u, h2v, h2q, h2r, r1H2', r2H2', r5H2', r6H2', r26H2', r27H2', FifosEq]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
  clear hfMAEq
  have ⟨rMB, pcMl⟩ := run_pure_blk (endPc := 0x0860) (clks := cMB) pcMA
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cMB, dsnMulB, hclks])
  obtain ⟨fMl, hfMlEq⟩ : ∃ s, execXyzzBlock0 dsnMulB fMA = s := ⟨_, rfl⟩
  rw [hfMlEq] at rMB pcMl
  have hSnd := divsteps_n_30_sound m f g hmLo hmHi f0 g0 hf0 hg0 hh1 hh2 hs30Def
  clear hh1 hh2 hs30Def
  have hfMl : fMl.getR .x1 = ra ∧ fMl.getR .x2 = fs.getR .x2 ∧
      fMl.getR .x10 = BitVec.ofInt 32 s30.m ∧
      fMl.getR .x8 = BitVec.ofInt 32 s30.mat.u ∧ fMl.getR .x9 = BitVec.ofInt 32 s30.mat.v ∧
      fMl.getR .x5 = BitVec.ofInt 32 s30.mat.q ∧ fMl.getR .x6 = BitVec.ofInt 32 s30.mat.r ∧
      FifosEq fMl fMA ∧ fMl.mem = fMA.mem := by
    rw [← hfMlEq]
    rcases fMA with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hfMA
    simp only [execXyzzBlock0, execXyzzBlock, dsnMulB, List.length_cons, List.length_nil,
      List.replicate, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, hfMA.1, hfMA.2.1, hfMA.2.2.1, hfMA.2.2.2.1, hfMA.2.2.2.2.1, hfMA.2.2.2.2.2.1,
      hfMA.2.2.2.2.2.2.1, hfMA.2.2.2.2.2.2.2.1, hfMA.2.2.2.2.2.2.2.2.1, hfMA.2.2.2.2.2.2.2.2.2.1,
      hfMA.2.2.2.2.2.2.2.2.2.2.1, BitVec.zero_add, FifosEq]
    refine ⟨trivial, trivial, hSnd.1, hSnd.2.1, hSnd.2.2.1, ?_, ?_,
      ⟨trivial, trivial, trivial, trivial⟩, trivial⟩
    · rw [BitVec.add_comm]; exact hSnd.2.2.2.1
    · rw [BitVec.add_comm]; exact hSnd.2.2.2.2
  clear hfMlEq
  have rRt := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRt) pcMl hfMl.1 hret
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfull : XyzzRun divstepsNPcs divstepsNObs fs clks { fMl with pc := ra } :=
    xyzzRun_cast
      (((((((rJ1.trans rH1).trans rSv).trans rJ2).trans rH2).trans rMA).trans rMB).trans rRt)
      (by simp only [divstepsNPcs, List.append_assoc])
      (by simp only [divstepsNObs, divstepsNPcs, pureObs_append, pureObs_singleton, fastOpObs,
            List.append_assoc])
      hSplit.symm
  exact ⟨{ fMl with pc := ra }, hfull, rfl, hfMl.1, hfMl.2.1, hfMl.2.2.1, hfMl.2.2.2.1,
    hfMl.2.2.2.2.1, hfMl.2.2.2.2.2.1, hfMl.2.2.2.2.2.2.1,
    ⟨hfMl.2.2.2.2.2.2.2.1.1.trans (hfMA.2.2.2.2.2.2.2.2.2.2.2.1.1.trans (ffH2.1.trans
      (hfJ2.2.2.2.2.2.2.2.2.2.2.2.1.1.trans
       (hfSv.2.2.2.2.2.2.2.2.2.1.1.trans (ffH1.1.trans hfJ1.2.2.2.2.2.2.2.1.1))))),
     hfMl.2.2.2.2.2.2.2.1.2.1.trans (hfMA.2.2.2.2.2.2.2.2.2.2.2.1.2.1.trans (ffH2.2.1.trans
       (hfJ2.2.2.2.2.2.2.2.2.2.2.2.1.2.1.trans
       (hfSv.2.2.2.2.2.2.2.2.2.1.2.1.trans (ffH1.2.1.trans hfJ1.2.2.2.2.2.2.2.1.2.1))))),
     hfMl.2.2.2.2.2.2.2.1.2.2.1.trans (hfMA.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1.trans (ffH2.2.2.1.trans
       (hfJ2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1.trans
       (hfSv.2.2.2.2.2.2.2.2.2.1.2.2.1.trans (ffH1.2.2.1.trans hfJ1.2.2.2.2.2.2.2.1.2.2.1))))),
     hfMl.2.2.2.2.2.2.2.1.2.2.2.trans (hfMA.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.trans (ffH2.2.2.2.trans
       (hfJ2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.trans
       (hfSv.2.2.2.2.2.2.2.2.2.1.2.2.2.trans (ffH1.2.2.2.trans hfJ1.2.2.2.2.2.2.2.1.2.2.2)))))⟩,
    hfMl.2.2.2.2.2.2.2.2.trans (hfMA.2.2.2.2.2.2.2.2.2.2.2.2.trans (mH2.trans
      (hfJ2.2.2.2.2.2.2.2.2.2.2.2.2.trans
      (hfSv.2.2.2.2.2.2.2.2.2.2.trans (mH1.trans hfJ1.2.2.2.2.2.2.2.2)))))⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
