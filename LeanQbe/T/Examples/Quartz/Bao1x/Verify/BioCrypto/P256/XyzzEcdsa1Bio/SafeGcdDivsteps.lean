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
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1,
      show n - (k + 1) = n - 1 - k by omega]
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
  have hid1 : packUV SwarMat.id.u SwarMat.id.v = 0x00000001#32 := by decide
  have hid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := by decide
  rw [hid1, hid2, show (30 : Nat) - 15 = 15 from rfl] at h15_fg
  obtain ⟨st15, hst15⟩ : ∃ s,
      divstep2SwarN 15 ⟨BitVec.ofInt 32 m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = s := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s, mDivstep2N 15 ⟨m, f, g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  dsimp only at h15_fg; rw [hst15, hs1] at h15_fg
  have h15_f0 : h1.f0 = st15.f0 := by rw [← hh1]; unfold divstepsSwarHalf; rw [hst15]
  have h15_g0 : h1.g0 = st15.g0 := by rw [← hh1]; unfold divstepsSwarHalf; rw [hst15]
  have hmod15 : ∀ {a b : Int}, a % (2 ^ 30 : Int) = b % (2 ^ 30 : Int) →
      a % (2 ^ 15 : Int) = b % (2 ^ 15 : Int) := fun h => by
    have h1' := congrArg (· % (2 ^ 15 : Int)) h
    rw [show (2 ^ 30 : Int) = (2 ^ 15 : Int) * (2 ^ 15 : Int) by decide,
      Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..),
      Int.emod_emod_of_dvd _ (Int.dvd_mul_right ..)] at h1'
    exact h1'
  have h1s := divstepsSwarHalf_15_sound m f g (by omega) (by omega) f0 g0
    (hmod15 hf0) (hmod15 hg0)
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
  dsimp only at h2s hcomp; rw [← h1s.1, hh2] at h2s; rw [hs1, hs30] at hcomp
  obtain ⟨s2, hs2⟩ : ∃ s, mDivstep2N 15 ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ = s := ⟨_, rfl⟩
  rw [hs2] at h2s hcomp
  have hmul := swarMatMul_bv32_exact s2.mat s1.mat; dsimp only at hmul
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
        | exact congrArg (_ :: ·) (ih (p0 + sz) _ ha.2)
        | cases ha.1
  have hclk : steps.all (fun p => isClkIndepOp p.2) = true := by
    rw [List.all_eq_true] at hpure ⊢; intro p hp; have h1 := hpure p hp
    cases h : p.2 <;> simp [h] at h1 <;> rfl
  have hRun := xyzzRun_block_anyClks pc steps clks fs hpc hclks hclk hchk (hrdy steps fs hpure)
  rw [hobs steps pc fs hpure] at hRun
  exact ⟨hRun, (execXyzzBlock0_pc steps pc fs hpc hev hsz).trans (by rw [hend])⟩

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
  let cC := (clks.drop 11).take 5; let cD := (clks.drop 16).take 7; let cBr := clks[23]'(by omega)
  have hSplit : clks = cA ++ cB ++ cC ++ cD ++ [cBr] := by
    calc clks = cA ++ clks.drop 6 := (List.take_append_drop 6 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 6 5, xyzz_drop_cut clks 11 5, xyzz_drop_cut clks 16 7,
          xyzz_drop_split1 clks 23 (by omega),
          show clks.drop (23 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cB, cC, cD, cBr]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  change pc0 = 0x07bc#32 at hpc; change r10 = st.m at hx10; change r11 = st.f0 at hx11
  change r12 = st.g0 at hx12; change r8 = st.uv at hx8; change r3 = st.qr at hx3
  change r4 = BitVec.ofNat 32 (k + 1) at hx4; subst pc0 r10 r11 r12 r8 r3 r4
  let fs0 : XyzzFastState :=
    ⟨0x07bc#32, ⟨r1, r2, st.qr, BitVec.ofNat 32 (k + 1), r5, r6, r7, st.uv, r9, st.m, st.f0, st.g0,
      r13, r14, r15⟩, r26, r27, m0, f0, f1, f2, f3⟩
  have ⟨rA, pcA⟩ := run_pure_blk (fs := fs0) (endPc := 0x07cc) (clks := cA) rfl divsteps_certs.2.1
    (by decide) (by decide) (by decide) (by decide) (by simp [cA, dsBodyA, hclks])
  let g0m := (st.g0 <<< 31).sshiftRight 31
  let c1 := st.m.sshiftRight 31 &&& g0m
  let m1 := (st.m ^^^ c1) + 0xffffffff#32
  let fsA : XyzzFastState := ⟨0x07cc#32, ⟨r1, r2, st.qr, BitVec.ofNat 32 (k + 1), r5, r6, r7,
    st.uv, r9, m1, st.f0, st.g0, g0m, c1, r15⟩, r26, r27, m0, f0, f1, f2, f3⟩
  have hAeq : execXyzzBlock0 dsBodyA fs0 = fsA := by
    cases h : execXyzzBlock0 dsBodyA fs0 with | mk pcA_ regsA x26A x27A mA f0A f1A f2A f3A =>
    have hpcA : pcA_ = 0x07cc#32 := (congrArg XyzzFastState.pc h.symm).trans pcA
    have hrgA : regsA = fsA.regs := (congrArg XyzzFastState.regs h.symm).trans rfl
    have hx26A : x26A = r26 := (congrArg XyzzFastState.x26 h.symm).trans rfl
    have hx27A : x27A = r27 := (congrArg XyzzFastState.x27 h.symm).trans rfl
    have hmA : mA = m0 := (congrArg XyzzFastState.mem h.symm).trans rfl
    have hf0A : f0A = f0 := (congrArg XyzzFastState.f0 h.symm).trans rfl
    have hf1A : f1A = f1 := (congrArg XyzzFastState.f1 h.symm).trans rfl
    have hf2A : f2A = f2 := (congrArg XyzzFastState.f2 h.symm).trans rfl
    have hf3A : f3A = f3 := (congrArg XyzzFastState.f3 h.symm).trans rfl
    subst hpcA hrgA hx26A hx27A hmA hf0A hf1A hf2A hf3A; rfl
  rw [hAeq] at rA
  have ⟨rB, pcB⟩ := run_pure_blk (fs := fsA) (endPc := 0x07d8) (clks := cB) rfl
    divsteps_certs.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cB, dsBodyB, hclks])
  let uv1 := (st.uv &&& g0m) ^^^ c1
  let f1_ := ((g0m &&& st.f0) ^^^ c1) - c1
  let fsB : XyzzFastState := ⟨0x07d8#32, ⟨r1, r2, st.qr, BitVec.ofNat 32 (k + 1), r5, r6, r7,
    st.uv, r9, m1, st.f0, st.g0, f1_, c1, uv1⟩, r26, r27, m0, f0, f1, f2, f3⟩
  have hBeq : execXyzzBlock0 dsBodyB fsA = fsB := by
    cases h : execXyzzBlock0 dsBodyB fsA with | mk pcB_ regsB x26B x27B mB f0B f1B f2B f3B =>
    have hpcB : pcB_ = 0x07d8#32 := (congrArg XyzzFastState.pc h.symm).trans pcB
    have hrgB : regsB = fsB.regs := (congrArg XyzzFastState.regs h.symm).trans rfl
    have hx26B : x26B = r26 := (congrArg XyzzFastState.x26 h.symm).trans rfl
    have hx27B : x27B = r27 := (congrArg XyzzFastState.x27 h.symm).trans rfl
    have hmB : mB = m0 := (congrArg XyzzFastState.mem h.symm).trans rfl
    have hf0B : f0B = f0 := (congrArg XyzzFastState.f0 h.symm).trans rfl
    have hf1B : f1B = f1 := (congrArg XyzzFastState.f1 h.symm).trans rfl
    have hf2B : f2B = f2 := (congrArg XyzzFastState.f2 h.symm).trans rfl
    have hf3B : f3B = f3 := (congrArg XyzzFastState.f3 h.symm).trans rfl
    subst hpcB hrgB hx26B hx27B hmB hf0B hf1B hf2B hf3B; rfl
  rw [hBeq] at rB
  have ⟨rC, pcC⟩ := run_pure_blk (fs := fsB) (endPc := 0x07e4) (clks := cC) rfl
    divsteps_certs.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cC, dsBodyC, hclks])
  let x9c := (st.f0 ^^^ st.g0) &&& c1
  let f0' := st.f0 ^^^ x9c
  let g0' := (st.g0 + f1_).sshiftRight 1
  let fsC : XyzzFastState := ⟨0x07e4#32, ⟨r1, r2, st.qr, BitVec.ofNat 32 (k + 1), r5, r6, r7,
    st.uv, x9c, m1, f0', g0', f1_, c1, uv1⟩,
    r26, r27, m0, f0, f1, f2, f3⟩
  have hCeq : execXyzzBlock0 dsBodyC fsB = fsC := by
    cases h : execXyzzBlock0 dsBodyC fsB with | mk pcC_ regsC x26C x27C mC f0C f1C f2C f3C =>
    have hpcC : pcC_ = 0x07e4#32 := (congrArg XyzzFastState.pc h.symm).trans pcC
    have hrgC : regsC = fsC.regs := (congrArg XyzzFastState.regs h.symm).trans rfl
    have hx26C : x26C = r26 := (congrArg XyzzFastState.x26 h.symm).trans rfl
    have hx27C : x27C = r27 := (congrArg XyzzFastState.x27 h.symm).trans rfl
    have hmC : mC = m0 := (congrArg XyzzFastState.mem h.symm).trans rfl
    have hf0C : f0C = f0 := (congrArg XyzzFastState.f0 h.symm).trans rfl
    have hf1C : f1C = f1 := (congrArg XyzzFastState.f1 h.symm).trans rfl
    have hf2C : f2C = f2 := (congrArg XyzzFastState.f2 h.symm).trans rfl
    have hf3C : f3C = f3 := (congrArg XyzzFastState.f3 h.symm).trans rfl
    subst hpcC hrgC hx26C hx27C hmC hf0C hf1C hf2C hf3C; rfl
  rw [hCeq] at rC
  have ⟨rD, pcD⟩ := run_pure_blk (fs := fsC) (endPc := 0x07f8) (clks := cD) rfl
    divsteps_certs.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cD, dsBodyD, hclks])
  obtain ⟨fD, hfD⟩ : ∃ s, execXyzzBlock0 dsBodyD fsC = s := ⟨_, rfl⟩
  rw [hfD] at rD pcD
  have hdec : BitVec.ofNat 32 (k + 1) + 0xffffffff#32 = BitVec.ofNat 32 k := bv32_sub1_ofNat k
  have hDx4 : fD.getR .x4 = BitVec.ofNat 32 k := by rw [← hfD]; exact hdec
  have hDx10 : fD.getR .x10 = m1 := by rw [← hfD]; rfl
  have hDx11 : fD.getR .x11 = f0' := by rw [← hfD]; rfl
  have hDx12 : fD.getR .x12 = g0' := by rw [← hfD]; rfl
  have hDx8 : fD.getR .x8 = (st.uv ^^^ ((st.uv ^^^ st.qr) &&& c1)) <<< 1 := by rw [← hfD]; rfl
  have hDx3 : fD.getR .x3 = st.qr + (uv1 - c1) := by rw [← hfD]; rfl
  have hDx1 : fD.getR .x1 = r1 := by rw [← hfD]; rfl
  have hDx2 : fD.getR .x2 = r2 := by rw [← hfD]; rfl
  have hDx5 : fD.getR .x5 = r5 := by rw [← hfD]; rfl
  have hDx6 : fD.getR .x6 = r6 := by rw [← hfD]; rfl
  have hDx7 : fD.getR .x7 = r7 := by rw [← hfD]; rfl
  have hDx26 : fD.getR .x26 = r26 := by rw [← hfD]; rfl
  have hDx27 : fD.getR .x27 = r27 := by rw [← hfD]; rfl
  have hDm : fD.mem = m0 := by rw [← hfD]; rfl
  have hDf0 : fD.f0 = f0 := by rw [← hfD]; rfl
  have hDf1 : fD.f1 = f1 := by rw [← hfD]; rfl
  have hDf2 : fD.f2 = f2 := by rw [← hfD]; rfl
  have hDf3 : fD.f3 = f3 := by rw [← hfD]; rfl
  clear hfD
  have rBr := xyzzRun_step1 0x07f8 4 (.bne .x4 .x0 0xffffffc4#32) cBr fD pcD
    divsteps_certs.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  have hBrEq : execXyzzOp cBr (.bne .x4 .x0 0xffffffc4#32) 4 fD =
      { fD with pc := if k = 0 then 0x07fc#32 else 0x07bc#32 } := by
    change { fD with pc := if (fD.getR .x4 != fD.getR .x0) = true
      then (fD.pc + 0xffffffc4#32) &&& ~~~1#32 else (fD.pc + 4#32) &&& ~~~1#32 } = _
    rw [pcD, hDx4, show fD.getR .x0 = 0#32 from rfl]
    by_cases hk0 : k = 0
    · subst hk0
      rw [show (BitVec.ofNat 32 0 != 0#32) = false by decide,
        show (0x07f8#32 + 4#32 : BitVec 32) &&& ~~~1#32 = 0x07fc#32 by decide]; rfl
    · rw [bne_iff_ne.mpr (bv32_ofNat_ne_zero (by omega) (by omega)),
        show (0x07f8#32 + 0xffffffc4#32 : BitVec 32) &&& ~~~1#32 = 0x07bc#32 by decide]
      simp [hk0]
  rw [hBrEq] at rBr
  have hBrObs : fastOpObs 0x07f8#32 (.bne .x4 .x0 0xffffffc4#32) fD =
      { pc := 0x07f8#32, memClass := .none, status := some .stepped } := rfl
  rw [hBrObs] at rBr
  have hfull : XyzzRun dsIterPcs (pureObs dsIterPcs) fs0 clks
      { fD with pc := if k = 0 then 0x07fc#32 else 0x07bc#32 } :=
    xyzzRun_cast ((((rA.trans rB).trans rC).trans rD).trans rBr)
      (by simp only [dsIterPcs, List.append_assoc])
      (by simp only [dsIterPcs, pureObs_append, pureObs_singleton, List.append_assoc]) hSplit.symm
  have hm1 : BitVec.ofInt 32 (-1) = 0xffffffff#32 := by decide +kernel
  refine ⟨{ fD with pc := if k = 0 then 0x07fc#32 else 0x07bc#32 }, hfull, rfl,
    ?_, ?_, ?_, ?_, ?_, hDx4,
    hDx1, hDx2, hDx5, hDx6, hDx7, hDx26, hDx27, ⟨hDf0, hDf1, hDf2, hDf3⟩, hDm⟩
  · change fD.getR .x10 = _; rw [hDx10]; unfold st' divstep2SwarStep; dsimp only [m1, c1, g0m]
    rw [hm1]
  · change fD.getR .x11 = _; rw [hDx11]; unfold st' divstep2SwarStep; rfl
  · change fD.getR .x12 = _; rw [hDx12]; unfold st' divstep2SwarStep; dsimp only [g0', f1_, c1, g0m]
    rw [BitVec.and_comm st.f0]
  · change fD.getR .x8 = _; rw [hDx8]; unfold st' divstep2SwarStep; rfl
  · change fD.getR .x3 = _; rw [hDx3]; unfold st' divstep2SwarStep; rfl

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
      obtain ⟨st1, hst1⟩ : ∃ s, divstep2SwarStep st = s := ⟨_, rfl⟩
      rw [hst1] at s10 s11 s12 s8 s3; rw [divstep2SwarN, hst1] at hst'
      obtain ⟨f2, r2, pc2, t10, t11, t12, t8, t3, q1, q2, q5, q6, q7, q26, q27, ff2, m2⟩ :=
        ih (Nat.succ_pos k') (Nat.le_of_succ_le hn15) hst' pc1 s10 s11 s12 s8 s3 s4
          (by rw [List.length_drop, hclks, Nat.mul_succ, Nat.add_sub_cancel])
      have hRng : dsIterPcs ++ (List.range (k' + 1)).flatMap (fun _ => dsIterPcs) =
          (List.range (k' + 2)).flatMap (fun _ => dsIterPcs) := by
        have hGen : ∀ {α : Type} (l : List α) (m : Nat),
            l ++ (List.range m).flatMap (fun _ => l) = (List.range (m + 1)).flatMap (fun _ => l) :=
          fun l m => by rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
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
      _ = _ := by
        rw [xyzz_drop_cut clks 4 360, xyzz_drop_cut clks 364 5, xyzz_drop_cut clks 369 5,
          xyzz_drop_cut clks 374 5, xyzz_drop_split1 clks 379 (by omega),
          show clks.drop (379 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cLp, cUA, cUB, cUC, cJr]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x07b4#32 at hpc; change r10 = m at hx10; change r11 = f0 at hx11
  change r12 = g0 at hx12; change r7 = t2 at hx7; subst pc0 r10 r11 r12 r7
  let fs0 : XyzzFastState :=
    ⟨0x07b4#32, ⟨r1, r2, r3, r4, r5, r6, t2, r8, r9, m, f0, g0, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have ⟨rPre, pc1⟩ := run_pure_blk (fs := fs0) (endPc := 0x07bc) (clks := cPre) rfl divsteps_certs.1
    (by decide) (by decide) (by decide) (by decide) (by simp [cPre, dsPreSteps, hclks])
  let f1 := execXyzzBlock0 dsPreSteps fs0
  obtain ⟨st15, hst15⟩ : ∃ s, divstep2SwarN 15 ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩ = s :=
    ⟨_, rfl⟩
  obtain ⟨f2, rLp, pc2, s10, s11, s12, s8, s3, p1, p2, p5, p6, p7, p26, p27, ff2, m2⟩ :=
    ds_body_loop 15 (by decide) (by decide) (fs := f1)
      (st := ⟨m, f0, g0, 0x00000001#32, 0x00010000#32⟩) (st' := st15) (clks := cLp)
      hst15 pc1 rfl rfl rfl (BitVec.zero_add 1#32)
      (by change (0x10#32 : BitVec 32) <<< 12 = 0x00010000#32; decide)
      (BitVec.zero_add 0xf#32) (by simp [cLp, hclks])
  have hhEq : h = ⟨st15.m, st15.f0, st15.g0, (unpackBiasedUV st15.uv).1, (unpackBiasedUV st15.uv).2,
      (unpackSignedQR st15.qr).1, (unpackSignedQR st15.qr).2⟩ := by
    rw [← hhDef]; unfold divstepsSwarHalf; rw [hst15]
  clear hst15 hhDef
  have p1' : f2.getR .x1 = r1 := p1.trans (rfl : f1.getR .x1 = r1)
  have p2' : f2.getR .x2 = r2 := p2.trans (rfl : f1.getR .x2 = r2)
  have p5' : f2.getR .x5 = r5 := p5.trans (rfl : f1.getR .x5 = r5)
  have p6' : f2.getR .x6 = r6 := p6.trans (rfl : f1.getR .x6 = r6)
  have p7' : f2.getR .x7 = t2 := p7.trans (rfl : f1.getR .x7 = t2)
  have p26' : f2.getR .x26 = r26 := p26.trans (rfl : f1.getR .x26 = r26)
  have p27' : f2.getR .x27 = r27 := p27.trans (rfl : f1.getR .x27 = r27)
  have m2' : f2.mem = m0 := m2.trans (rfl : f1.mem = m0)
  have ff2' : FifosEq f2 fs0 := ⟨ff2.1.trans (rfl : f1.f0 = bf0), ff2.2.1.trans (rfl : f1.f1 = bf1),
    ff2.2.2.1.trans (rfl : f1.f2 = bf2), ff2.2.2.2.trans (rfl : f1.f3 = bf3)⟩
  rcases f2 with ⟨pc2_, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15⟩,
    q26, q27, mq, qf0, qf1, qf2, qf3⟩
  change pc2_ = 0x07fc#32 at pc2; change q10 = st15.m at s10; change q11 = st15.f0 at s11
  change q12 = st15.g0 at s12; change q8 = st15.uv at s8; change q3 = st15.qr at s3
  change q1 = r1 at p1'; change q2 = r2 at p2'; change q5 = r5 at p5'; change q6 = r6 at p6'
  change q7 = t2 at p7'; change q26 = r26 at p26'; change q27 = r27 at p27'; change mq = m0 at m2'
  subst pc2_ q10 q11 q12 q8 q3 q1 q2 q5 q6 q7 q26 q27 mq
  let f2' : XyzzFastState :=
    ⟨0x07fc#32, ⟨r1, r2, st15.qr, q4, r5, r6, t2, st15.uv, q9, st15.m, st15.f0, st15.g0,
      q13, q14, q15⟩, r26, r27, m0, qf0, qf1, qf2, qf3⟩
  have ⟨rUA, pcUA⟩ := run_pure_blk (fs := f2') (endPc := 0x080c) (clks := cUA) rfl
    divsteps_certs.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cUA, dsUnpA, hclks])
  let f2a := execXyzzBlock0 dsUnpA f2'
  have ⟨rUB, pcUB⟩ := run_pure_blk (fs := f2a) (endPc := 0x0816) (clks := cUB) pcUA
    divsteps_certs.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cUB, dsUnpB, hclks])
  let f2b := execXyzzBlock0 dsUnpB f2a
  have ⟨rUC, pc3⟩ := run_pure_blk (fs := f2b) (endPc := 0x0822) (clks := cUC) pcUB
    divsteps_certs.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cUC, dsUnpC, hclks])
  obtain ⟨f3, hf3⟩ : ∃ s, execXyzzBlock0 dsUnpC f2b = s := ⟨_, rfl⟩
  rw [hf3] at rUC pc3
  have h14 : (6#32 : BitVec 32) <<< 12 = 0x6000#32 := by decide
  have h15 : (0x60000#32 : BitVec 32) <<< 12 = 0x60000000#32 := by decide
  have h3x7 : f3.getR .x7 = t2 := by rw [← hf3]; rfl
  have h3x10 : f3.getR .x10 = st15.m := by rw [← hf3]; rfl
  have h3x11 : f3.getR .x11 = st15.f0 := by rw [← hf3]; rfl
  have h3x12 : f3.getR .x12 = st15.g0 := by rw [← hf3]; rfl
  have h3x13 : f3.getR .x13 = (unpackBiasedUV st15.uv).1 := by
    rw [← hf3]; change (((st15.uv + (6#32 <<< 12)) <<< 16) >>> 16) - (6#32 <<< 12) = _
    rw [h14]; rfl
  have h3x8 : f3.getR .x8 = (unpackBiasedUV st15.uv).2 := by
    rw [← hf3]
    change ((st15.uv - ((((st15.uv + (6#32 <<< 12)) <<< 16) >>> 16) - (6#32 <<< 12))) +
      (0x60000#32 <<< 12)) >>> 16 - (6#32 <<< 12) = _
    rw [h14, h15]; rfl
  have h3x15 : f3.getR .x15 = (unpackSignedQR st15.qr).1 := by
    rw [← hf3]; change ((0#32 + st15.qr) <<< 16).sshiftRight 16 = _; rw [BitVec.zero_add]; rfl
  have h3x9 : f3.getR .x9 = (unpackSignedQR st15.qr).2 := by
    rw [← hf3]
    change (st15.qr - ((0#32 + st15.qr) <<< 16).sshiftRight 16).sshiftRight 16 = _
    rw [BitVec.zero_add]; rfl
  have h3x1 : f3.getR .x1 = r1 := by rw [← hf3]; rfl
  have h3x2 : f3.getR .x2 = r2 := by rw [← hf3]; rfl
  have h3x5 : f3.getR .x5 = r5 := by rw [← hf3]; rfl
  have h3x6 : f3.getR .x6 = r6 := by rw [← hf3]; rfl
  have h3x26 : f3.getR .x26 = r26 := by rw [← hf3]; rfl
  have h3x27 : f3.getR .x27 = r27 := by rw [← hf3]; rfl
  have h3m : f3.mem = m0 := by rw [← hf3]; rfl
  have h3ff : FifosEq f3 f2' := by rw [← hf3]; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hf3
  have rJr := xyzzRun_jr_eq (fs := f3) (r := .x7) (tgt := t2) (clk := cJr) pc3 h3x7 hret
    divsteps_certs.2.2.2.2.2.2.2.2.2.1
  have hfull : XyzzRun divstepsHalfPcs (pureObs divstepsHalfPcs) fs0 clks { f3 with pc := t2 } :=
    xyzzRun_cast (((((rPre.trans rLp).trans rUA).trans rUB).trans rUC).trans rJr)
      (by simp only [divstepsHalfPcs, List.append_assoc])
      (by simp only [divstepsHalfPcs, pureObs_append, pureObs_singleton, List.append_assoc])
      hSplit.symm
  rw [hhEq]
  exact ⟨{ f3 with pc := t2 }, hfull, rfl, h3x10, h3x11, h3x12, h3x13, h3x8, h3x15, h3x9,
    h3x1, h3x2, h3x5, h3x6, h3x26, h3x27,
    ⟨h3ff.1.trans ff2'.1, h3ff.2.1.trans ff2'.2.1, h3ff.2.2.1.trans ff2'.2.2.1,
     h3ff.2.2.2.trans ff2'.2.2.2⟩, h3m⟩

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
      _ = _ := by
        rw [xyzz_drop_cut clks 1 380, xyzz_drop_cut clks 381 4,
          xyzz_drop_split1 clks 385 (by omega), xyzz_drop_cut clks 386 380,
          xyzz_drop_cut clks 766 6, xyzz_drop_cut clks 772 8,
          xyzz_drop_split1 clks 780 (by omega),
          show clks.drop (780 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [cH1, cSv, cJ2, cH2, cMA, cMB, cRt]
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0824#32 at hpc; change r10 = BitVec.ofInt 32 m at hx10; change r11 = f0 at hx11
  change r12 = g0 at hx12; change r1 = ra at hra; subst pc0 r10 r11 r12 r1
  let fs0 : XyzzFastState :=
    ⟨0x0824#32, ⟨ra, r2, r3, r4, r5, r6, r7, r8, r9, BitVec.ofInt 32 m, f0, g0, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have rJ1 := xyzzRun_step1 0x0824 4 (.jal .x7 0xffffff90#32) cJ1 fs0 rfl
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let fJ1 := execXyzzOp cJ1 (.jal .x7 0xffffff90#32) 4 fs0
  obtain ⟨h1, hh1⟩ : ∃ x, divstepsSwarHalf 15 (BitVec.ofInt 32 m) f0 g0 = x := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x, divstepsSwarHalf 15 h1.m h1.f0 h1.g0 = x := ⟨_, rfl⟩
  obtain ⟨fH1, rH1, pcH1, h1m, h1f, h1g, h1u, h1v, h1q, h1r, r1H1, r2H1, _, _, _, _, ffH1, mH1⟩ :=
    divsteps_swar_half_spec (fs := fJ1) (h := h1) (clks := cH1) hh1
      (by change (0x0824#32 + 0xffffff90#32) &&& ~~~1#32 = 0x07b4#32; decide)
      rfl rfl rfl (by change (0x0824#32 + 4#32) &&& ~~~1#32 = 0x0828#32; decide)
      (validRetPc_of_check dsnRetPcs_ok (by simp)) (by simp [cH1, hclks])
  have r1H1' : fH1.getR .x1 = ra := r1H1.trans (rfl : fJ1.getR .x1 = ra)
  have r2H1' : fH1.getR .x2 = r2 := r2H1.trans (rfl : fJ1.getR .x2 = r2)
  have mH1' : fH1.mem = m0 := mH1.trans (rfl : fJ1.mem = m0)
  have ffH1' : FifosEq fH1 fs0 := ⟨ffH1.1.trans (rfl : fJ1.f0 = bf0),
    ffH1.2.1.trans (rfl : fJ1.f1 = bf1), ffH1.2.2.1.trans (rfl : fJ1.f2 = bf2),
    ffH1.2.2.2.trans (rfl : fJ1.f3 = bf3)⟩
  rcases fH1 with ⟨pcH1_, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a26, a27, ma, af0, af1, af2, af3⟩
  change pcH1_ = 0x0828#32 at pcH1; change a10 = h1.m at h1m; change a11 = h1.f0 at h1f
  change a12 = h1.g0 at h1g; change a13 = h1.u at h1u; change a8 = h1.v at h1v
  change a15 = h1.q at h1q; change a9 = h1.r at h1r; change a1 = ra at r1H1'
  change a2 = r2 at r2H1'; change ma = m0 at mH1'
  subst pcH1_ a10 a11 a12 a13 a8 a15 a9 a1 a2 ma
  let fH1' : XyzzFastState :=
    ⟨0x0828#32, ⟨ra, r2, a3, a4, a5, a6, a7, h1.v, h1.r, h1.m, h1.f0, h1.g0, h1.u, a14, h1.q⟩,
      a26, a27, m0, af0, af1, af2, af3⟩
  have ⟨rSv, pcSv⟩ := run_pure_blk (fs := fH1') (endPc := 0x0830) (clks := cSv) rfl
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cSv, dsnSaveSteps, hclks])
  let fSv := execXyzzBlock0 dsnSaveSteps fH1'
  have rJ2 := xyzzRun_step1 0x0830 4 (.jal .x7 0xffffff84#32) cJ2 fSv pcSv
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ _ h => by cases h) trivial
  let fJ2 := execXyzzOp cJ2 (.jal .x7 0xffffff84#32) 4 fSv
  obtain ⟨fH2, rH2, pcH2, h2m, _, _, h2u, h2v, h2q, h2r, r1H2, r2H2, r5H2, r6H2, r26H2, r27H2,
    ffH2, mH2⟩ := divsteps_swar_half_spec (fs := fJ2) (h := h2) (clks := cH2) hh2
      (by change (fSv.pc + 0xffffff84#32) &&& ~~~1#32 = 0x07b4#32; rw [pcSv]; decide)
      rfl rfl rfl (by change (fSv.pc + 4#32) &&& ~~~1#32 = 0x0834#32; rw [pcSv]; decide)
      (validRetPc_of_check dsnRetPcs_ok (by simp)) (by simp [cH2, hclks])
  have r1H2' : fH2.getR .x1 = ra := r1H2.trans (rfl : fJ2.getR .x1 = ra)
  have r2H2' : fH2.getR .x2 = r2 := r2H2.trans (rfl : fJ2.getR .x2 = r2)
  have r5H2' : fH2.getR .x5 = h1.q := r5H2.trans (BitVec.zero_add h1.q)
  have r6H2' : fH2.getR .x6 = h1.r := r6H2.trans (BitVec.zero_add h1.r)
  have r26H2' : fH2.getR .x26 = h1.u := r26H2.trans (BitVec.zero_add h1.u)
  have r27H2' : fH2.getR .x27 = h1.v := r27H2.trans (BitVec.zero_add h1.v)
  have mH2' : fH2.mem = m0 := mH2.trans (rfl : fJ2.mem = m0)
  have ffH2' : FifosEq fH2 fs0 := ⟨(ffH2.1.trans (rfl : fJ2.f0 = af0)).trans ffH1'.1,
    (ffH2.2.1.trans (rfl : fJ2.f1 = af1)).trans ffH1'.2.1,
    (ffH2.2.2.1.trans (rfl : fJ2.f2 = af2)).trans ffH1'.2.2.1,
    (ffH2.2.2.2.trans (rfl : fJ2.f3 = af3)).trans ffH1'.2.2.2⟩
  rcases fH2 with ⟨pcH2_, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩,
    b26, b27, mb, bf0', bf1', bf2', bf3'⟩
  change pcH2_ = 0x0834#32 at pcH2; change b10 = h2.m at h2m; change b13 = h2.u at h2u
  change b8 = h2.v at h2v; change b15 = h2.q at h2q; change b9 = h2.r at h2r
  change b1 = ra at r1H2'; change b2 = r2 at r2H2'; change b5 = h1.q at r5H2'
  change b6 = h1.r at r6H2'; change b26 = h1.u at r26H2'; change b27 = h1.v at r27H2'
  change mb = m0 at mH2'
  subst pcH2_ b10 b13 b8 b15 b9 b1 b2 b5 b6 b26 b27 mb
  let fH2' : XyzzFastState :=
    ⟨0x0834#32, ⟨ra, r2, b3, b4, h1.q, h1.r, b7, h2.v, h2.r, h2.m, b11, b12, h2.u, b14, h2.q⟩,
      h1.u, h1.v, m0, bf0', bf1', bf2', bf3'⟩
  have ⟨rMA, pcMA⟩ := run_pure_blk (fs := fH2') (endPc := 0x0848) (clks := cMA) rfl
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cMA, dsnMulA, hclks])
  let fMA := execXyzzBlock0 dsnMulA fH2'
  have ⟨rMB, pcMl⟩ := run_pure_blk (fs := fMA) (endPc := 0x0860) (clks := cMB) pcMA
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
    (by simp [cMB, dsnMulB, hclks])
  obtain ⟨fMl, hfMl⟩ : ∃ s, execXyzzBlock0 dsnMulB fMA = s := ⟨_, rfl⟩
  rw [hfMl] at rMB pcMl
  have hSnd := divsteps_n_30_sound m f g hmLo hmHi f0 g0 hf0 hg0 hh1 hh2 hs30Def
  have hMlx1 : fMl.getR .x1 = ra := by rw [← hfMl]; rfl
  have hMlx2 : fMl.getR .x2 = r2 := by rw [← hfMl]; rfl
  have hMlx10 : fMl.getR .x10 = BitVec.ofInt 32 s30.m := by rw [← hfMl]; exact hSnd.1
  have hMlx8 : fMl.getR .x8 = BitVec.ofInt 32 s30.mat.u := by
    rw [← hfMl]; exact (BitVec.zero_add _).trans hSnd.2.1
  have hMlx9 : fMl.getR .x9 = BitVec.ofInt 32 s30.mat.v := by
    rw [← hfMl]; exact (BitVec.zero_add _).trans hSnd.2.2.1
  have hMlx5 : fMl.getR .x5 = BitVec.ofInt 32 s30.mat.q := by
    rw [← hfMl]; exact (BitVec.add_comm _ _).trans hSnd.2.2.2.1
  have hMlx6 : fMl.getR .x6 = BitVec.ofInt 32 s30.mat.r := by
    rw [← hfMl]; exact (BitVec.add_comm _ _).trans hSnd.2.2.2.2
  have hMlm : fMl.mem = m0 := by rw [← hfMl]; rfl
  have hMlff : FifosEq fMl fH2' := by rw [← hfMl]; exact ⟨rfl, rfl, rfl, rfl⟩
  clear hfMl
  have rRt := xyzzRun_jr_eq (fs := fMl) (r := .x1) (tgt := ra) (clk := cRt) pcMl hMlx1 hret
    divsteps_certs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hJ1Obs : fastOpObs 0x0824#32 (.jal .x7 0xffffff90#32) fs0 =
      { pc := 0x0824#32, memClass := .none, status := some .stepped } := rfl
  have hJ2Obs : fastOpObs 0x0830#32 (.jal .x7 0xffffff84#32) fSv =
      { pc := 0x0830#32, memClass := .none, status := some .stepped } := rfl
  rw [hJ1Obs] at rJ1; rw [hJ2Obs] at rJ2
  have hfull : XyzzRun divstepsNPcs divstepsNObs fs0 clks { fMl with pc := ra } :=
    xyzzRun_cast
      (((((((rJ1.trans rH1).trans rSv).trans rJ2).trans rH2).trans rMA).trans rMB).trans rRt)
      (by simp only [divstepsNPcs, List.append_assoc])
      (by simp only [divstepsNObs, divstepsNPcs, pureObs_append, pureObs_singleton,
          List.append_assoc])
      hSplit.symm
  exact ⟨{ fMl with pc := ra }, hfull, rfl, hMlx1, hMlx2, hMlx10, hMlx8, hMlx9, hMlx5, hMlx6,
    ⟨hMlff.1.trans ffH2'.1, hMlff.2.1.trans ffH2'.2.1, hMlff.2.2.1.trans ffH2'.2.2.1,
     hMlff.2.2.2.trans ffH2'.2.2.2⟩, hMlm⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
