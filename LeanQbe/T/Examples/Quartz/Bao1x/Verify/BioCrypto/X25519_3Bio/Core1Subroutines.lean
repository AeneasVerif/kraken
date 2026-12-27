/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SwarDivstepMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Curve25519Math
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StepEngine

/-!
# Core 1 SafeGCD Subroutines (`X25519_3Bio.Core1Subroutines`)

Zero-Kraken-TCB `CoreExec` specifications for Core 1's pure SWAR Bernstein-Yang SafeGCD engine
on `x25519_3core_c1`:
- `divsteps_swar_half` (`0x0b4c`): `k`-step (`1 ≤ k ≤ 15`) `0x6000`-biased SWAR `divstep2` + unpack.
- `divsteps_n` (`0x0bbc`): `2k`-step (`k ∈ {10, 15}`, i.e. 30 or 20 steps) transition matrix via
  two calls to `divsteps_swar_half` + exact 2×2 `BitVec 32` matrix product, connected directly to
  `Curve25519Math.divstep2Iter`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Pure SWAR-to-`divstep2Iter` Algebraic Bridge -/

private theorem divstep2SwarN_preserves_fg (k r : Nat) (hkr : k + r ≤ 32) (s : DivstepState)
    (hm_lo : -(2 ^ 30 : Int) + (k : Int) ≤ s.m) (hm_hi : s.m ≤ (2 ^ 30 : Int) - (k : Int))
    (f0 g0 : BitVec 32)
    (hf0 : (f0.toNat : Int) % (2 ^ (k + r) : Int) = s.f % (2 ^ (k + r) : Int))
    (hg0 : (g0.toNat : Int) % (2 ^ (k + r) : Int) = s.g % (2 ^ (k + r) : Int)) :
    let s' := mDivstep2N k s
    let st' := divstep2SwarN k
      ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩
    st'.m = BitVec.ofInt 32 s'.m ∧
    (st'.f0.toNat : Int) % (2 ^ r : Int) = s'.f % (2 ^ r : Int) ∧
    (st'.g0.toNat : Int) % (2 ^ r : Int) = s'.g % (2 ^ r : Int) ∧
    st'.uv = packUV s'.mat.u s'.mat.v ∧
    st'.qr = packQR s'.mat.q s'.mat.r := by
  induction k generalizing s f0 g0 with
  | zero =>
    rw [Nat.zero_add] at hf0 hg0
    exact ⟨rfl, hf0, hg0, rfl, rfl⟩
  | succ k ih =>
    have hmlo' : -(2 ^ 31 : Int) + 2 ≤ s.m := by
      clear hf0 hg0
      omega
    have hmhi' : s.m < (2 ^ 31 : Int) - 2 := by
      clear hf0 hg0
      omega
    have hstep := divstep2SwarStep_preserves_pack s (k + 1 + r) (by omega) (by omega)
      hmlo' hmhi' f0 g0 hf0 hg0
    rcases hst : divstep2SwarStep
        ⟨BitVec.ofInt 32 s.m, f0, g0, packUV s.mat.u s.mat.v, packQR s.mat.q s.mat.r⟩ with
      ⟨m1, f1, g1, uv1, qr1⟩
    rw [hst] at hstep
    rcases hstep with ⟨hm1', hf1, hg1, huv1, hqr1⟩
    dsimp only at hm1' hf1 hg1 huv1 hqr1 ⊢
    have hsub : k + 1 + r - 1 = k + r := by omega
    rw [hsub] at hf1 hg1
    have hm1 : -(2 ^ 30 : Int) + (k : Int) ≤ (mDivstep2Step s).m ∧
        (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - (k : Int) := by
      clear hf0 hg0 hf1 hg1 hm1' huv1 hqr1 hst
      grind [mDivstep2Step]
    rw [mDivstep2N, divstep2SwarN, hst, hm1', huv1, hqr1]
    exact ih (by omega) (mDivstep2Step s) hm1.1 hm1.2 f1 g1 hf1 hg1

private theorem byDivstep2Step_eq_iter (s : DivstepState) :
    let (d', f', g') := divstep2Spec s.m s.f s.g
    let stepM := divstep2MatStep s.m s.f s.g
    let m' := stepM.mul ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩
    byDivstep2Step s = ⟨d', f', g', ⟨m'.u, m'.v, m'.q, m'.r⟩⟩ := by
  rcases s with ⟨m, f, g, ⟨u, v, q, r⟩⟩
  by_cases hg : g % 2 = 1
  · by_cases hm : 0 < m
    · simp [byDivstep2Step, divstep2Spec, divstep2MatStep, DivstepMat.mul, hg, hm]
      omega
    · simp [byDivstep2Step, divstep2Spec, divstep2MatStep, DivstepMat.mul, hg, hm]
      omega
  · have hg0 : g % 2 = 0 := by omega
    simp [byDivstep2Step, divstep2Spec, divstep2MatStep, DivstepMat.mul, hg0]

private theorem divstep2Iter_succ_left (n : Nat) (d0 f0 g0 : Int) :
    let (d1, f1, g1) := divstep2Spec d0 f0 g0
    let (dn, fn, gn, mn) := divstep2Iter n d1 f1 g1
    divstep2Iter (n + 1) d0 f0 g0 = (dn, fn, gn, mn.mul (divstep2MatStep d0 f0 g0)) := by
  induction n with
  | zero =>
    simp [divstep2Iter, DivstepMat.mul, DivstepMat.id]
  | succ n ihn =>
    dsimp only at ihn ⊢
    rcases h0 : divstep2Spec d0 f0 g0 with ⟨d1, f1, g1⟩
    dsimp only at ihn ⊢
    rcases h1 : divstep2Iter n d1 f1 g1 with ⟨dn, fn, gn, mn⟩
    rw [divstep2Iter, ihn, divstep2Iter, h0, h1]
    dsimp only
    rcases divstep2Spec dn fn gn with ⟨d2, f2, g2⟩
    dsimp only
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    cases divstep2MatStep dn fn gn
    cases mn
    cases divstep2MatStep d0 f0 g0
    simp only [DivstepMat.mul]
    congr 1 <;> grind

private theorem byDivstep2N_eq_divstep2Iter (k : Nat) (d f g : Int) :
    let (d', f', g', m) := divstep2Iter k d f g
    byDivstep2N k ⟨d, f, g, SwarMat.id⟩ = ⟨d', f', g', ⟨m.u, m.v, m.q, m.r⟩⟩ := by
  have hgen : ∀ (k : Nat) (s : DivstepState),
      let (d', f', g', m) := divstep2Iter k s.m s.f s.g
      let m' := m.mul ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩
      byDivstep2N k s = ⟨d', f', g', ⟨m'.u, m'.v, m'.q, m'.r⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro s
      cases s with
      | mk m f g mat =>
        cases mat
        simp [byDivstep2N, divstep2Iter, DivstepMat.id, DivstepMat.mul]
    | succ k ih =>
      intro s
      have hStep := byDivstep2Step_eq_iter s
      rcases hSpec : divstep2Spec s.m s.f s.g with ⟨d1, f1, g1⟩
      rw [hSpec] at hStep
      dsimp only at hStep
      have hIter := divstep2Iter_succ_left k s.m s.f s.g
      rw [hSpec] at hIter
      dsimp only at hIter
      rcases hTail : divstep2Iter k d1 f1 g1 with ⟨dk, fk, gk, mk⟩
      rw [hTail] at hIter
      dsimp only at hIter
      rw [hIter, byDivstep2N, hStep]
      have hih := ih ⟨d1, f1, g1,
        ⟨((divstep2MatStep s.m s.f s.g).mul ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩).u,
         ((divstep2MatStep s.m s.f s.g).mul ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩).v,
         ((divstep2MatStep s.m s.f s.g).mul ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩).q,
         ((divstep2MatStep s.m s.f s.g).mul ⟨s.mat.u, s.mat.v, s.mat.q, s.mat.r⟩).r⟩⟩
      rw [hTail] at hih
      dsimp only at hih ⊢
      rw [hih]
      congr 1
      cases mk
      cases divstep2MatStep s.m s.f s.g
      cases s.mat
      simp only [DivstepMat.mul]
      congr 1 <;> grind
  have h0 := hgen k ⟨d, f, g, SwarMat.id⟩
  rcases hIt : divstep2Iter k d f g with ⟨d', f', g', m⟩
  rw [hIt] at h0
  dsimp only at h0 ⊢
  rw [h0]
  cases m
  simp [SwarMat.id, DivstepMat.mul]

private theorem mDivstep2N_eq_divstep2Iter (k : Nat) (m f g : Int) :
    let (d', f', g', mat) := divstep2Iter k (-(2 * m + 1)) f g
    let s' := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
    d' = -(2 * s'.m + 1) ∧ s'.f = f' ∧ s'.g = g' ∧
    s'.mat.u = mat.u ∧ s'.mat.v = mat.v ∧ s'.mat.q = mat.q ∧ s'.mat.r = mat.r := by
  have h1 := mDivstep2N_equiv_byDivstep2N k ⟨m, f, g, SwarMat.id⟩
  have h2 := byDivstep2N_eq_divstep2Iter k (-(2 * m + 1)) f g
  dsimp only [DivstepState.toBY] at h1
  rcases hIt : divstep2Iter k (-(2 * m + 1)) f g with ⟨d', f', g', mat⟩
  rw [hIt] at h2
  dsimp only at h2 ⊢
  rw [h2] at h1
  rcases hs : mDivstep2N k ⟨m, f, g, SwarMat.id⟩ with ⟨m', f1, g1, mat1⟩
  cases mat1 with
  | mk u1 v1 q1 r1 =>
    rw [hs] at h1
    dsimp only [DivstepState.toBY] at h1
    cases h1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Core 1 Machine-Code Decode Certificates & Straight-Line Helpers -/

private theorem c1_coreExec_of_sl_eq (pc n : Nat) (ops : List (Nat × MiniOp3 × Nat))
    (hdec : c1Img.decodeSLBlock pc n = some ops)
    {c : BioCoreState} {im : Imem} {inVals : List (BitVec 32)}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre3 c1Img 1 ops c im inVals) :
    let (c', im', _, evs) := evalSLBlock3 1 ops c im inVals
    CoreExec c1Img 1 evs c im c' im' ∧ c1Img.Loaded im' ∧
      c'.trapped = false ∧ c'.pendingWb = none := by
  have hs : (c1Img.decodeSLBlock pc n).isSome = true := by
    rw [hdec]
    rfl
  have hg : (c1Img.decodeSLBlock pc n).get hs = ops := by
    simp [hdec]
  have h := coreExec_of_sl c1Img 1 pc n hload hnt hnp hpc hs (by rw [hg]; exact hpre)
  rw [hg] at h
  exact h

private theorem coreExec_castEvs {ci : CoreImg} {cid : CoreId}
    {e1 e2 : List (BitVec 32 × CommEvent)} {c0 c1 : BioCoreState} {im0 im1 : Imem}
    (h : CoreExec ci cid e1 c0 im0 c1 im1) (heq : e1 = e2) :
    CoreExec ci cid e2 c0 im0 c1 im1 :=
  heq ▸ h

private theorem bv32_sub_one_eq_ofNat {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    BitVec.ofNat 32 n + 0xffffffff#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 32)]
  rw [show n + (2 ^ 32 - 1) = (n - 1) + 2 ^ 32 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv32_ofNat_bne_zero {n : Nat} (h1 : 0 < n) (h2 : n < 2 ^ 32) :
    (BitVec.ofNat 32 n != 0#32) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at this
  omega

private def isPureMiniOp3 : MiniOp3 → Bool
  | .nop | .bin _ _ _ _ | .imm _ _ _ _ | .fifoPush _ _ | .evSet _ | .evClr _ => true
  | _ => false

private theorem slBlockPre3_of_pure (ci : CoreImg) (cid : CoreId)
    (ops : List (Nat × MiniOp3 × Nat)) (hp : ops.all (fun t => isPureMiniOp3 t.2.1) = true)
    (c : BioCoreState) (im : Imem) (inVals : List (BitVec 32)) :
    SLBlockPre3 ci cid ops c im inVals := by
  induction ops generalizing c im inVals with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at hp
    refine ⟨?_, ih hp.2 _ _ _⟩
    cases op <;> simp [isPureMiniOp3] at hp <;> trivial

private noncomputable def swarHalfProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b4c, .imm .addi .x8 .x0 1, 2), (0x0b4e, .imm .lui .x9 .x0 16, 2),
   (0x0b50, .bin .add .x4 .x0 .x7, 2), (0x0b52, .nop, 2)]

private noncomputable def swarStepAOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0b54, .imm .slli .x13 .x12 31, 4), (0x0b58, .imm .srai .x14 .x10 31, 4),
   (0x0b5c, .imm .srai .x13 .x13 31, 2), (0x0b5e, .bin .and .x14 .x14 .x13, 2),
   (0x0b60, .bin .xor .x10 .x10 .x14, 2), (0x0b62, .imm .addi .x10 .x10 (-1), 2)]

private noncomputable def swarStepB1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b64, .bin .and .x15 .x11 .x13, 4), (0x0b68, .bin .xor .x15 .x15 .x14, 2),
   (0x0b6a, .bin .sub .x15 .x15 .x14, 2), (0x0b6c, .bin .xor .x3 .x11 .x12, 4)]

private noncomputable def swarStepB2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b70, .bin .and .x3 .x3 .x14, 4), (0x0b74, .bin .xor .x11 .x11 .x3, 4),
   (0x0b78, .bin .add .x12 .x12 .x15, 2), (0x0b7a, .imm .srai .x12 .x12 1, 2)]

private noncomputable def swarStepC1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b7c, .bin .and .x15 .x8 .x13, 4), (0x0b80, .bin .xor .x15 .x15 .x14, 2),
   (0x0b82, .bin .sub .x15 .x15 .x14, 2), (0x0b84, .bin .xor .x13 .x8 .x9, 4)]

private noncomputable def swarStepC2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b88, .bin .and .x13 .x13 .x14, 2), (0x0b8a, .bin .xor .x8 .x8 .x13, 2),
   (0x0b8c, .bin .add .x9 .x9 .x15, 2), (0x0b8e, .imm .slli .x8 .x8 1, 2),
   (0x0b90, .imm .addi .x4 .x4 (-1), 4)]

private noncomputable def swarUnpUV1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0b98, .imm .lui .x14 .x0 6, 2), (0x0b9a, .bin .add .x13 .x8 .x14, 4),
   (0x0b9e, .imm .slli .x13 .x13 16, 2), (0x0ba0, .imm .srli .x13 .x13 16, 2),
   (0x0ba2, .bin .sub .x13 .x13 .x14, 2)]

private noncomputable def swarUnpUV2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0ba4, .bin .sub .x8 .x8 .x13, 2), (0x0ba6, .imm .lui .x15 .x0 0x60000, 4),
   (0x0baa, .bin .add .x8 .x8 .x15, 2), (0x0bac, .imm .srli .x8 .x8 16, 2),
   (0x0bae, .bin .sub .x8 .x8 .x14, 2)]

private noncomputable def swarUnpQROps : List (Nat × MiniOp3 × Nat) :=
  [(0x0bb0, .bin .add .x15 .x0 .x9, 2), (0x0bb2, .imm .slli .x15 .x15 16, 2),
   (0x0bb4, .imm .srai .x15 .x15 16, 2), (0x0bb6, .bin .sub .x9 .x9 .x15, 2),
   (0x0bb8, .imm .srai .x9 .x9 16, 2)]

private noncomputable def divstepsNProOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0bbc, .sw .x1 .x2 0, 4)]

private noncomputable def divstepsNMidOps : List (Nat × MiniOp3 × Nat) :=
  [(0x0bc2, .bin .add .x26 .x0 .x13, 2), (0x0bc4, .bin .add .x27 .x0 .x8, 2),
   (0x0bc6, .bin .add .x5 .x0 .x15, 2), (0x0bc8, .bin .add .x6 .x0 .x9, 2)]

private noncomputable def divstepsNEpi1Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bcc, .bin .mul .x14 .x13 .x26, 4), (0x0bd0, .bin .mul .x3 .x8 .x5, 4),
   (0x0bd4, .bin .add .x14 .x14 .x3, 4), (0x0bd8, .bin .mul .x3 .x13 .x27, 4),
   (0x0bdc, .bin .mul .x4 .x8 .x6, 4), (0x0be0, .bin .add .x3 .x3 .x4, 4)]

private noncomputable def divstepsNEpi2Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0be4, .bin .mul .x4 .x15 .x27, 4), (0x0be8, .bin .mul .x6 .x9 .x6, 4),
   (0x0bec, .bin .add .x6 .x6 .x4, 4), (0x0bf0, .bin .mul .x4 .x15 .x26, 4),
   (0x0bf4, .bin .mul .x5 .x9 .x5, 4), (0x0bf8, .bin .add .x5 .x5 .x4, 2)]

private noncomputable def divstepsNEpi3Ops : List (Nat × MiniOp3 × Nat) :=
  [(0x0bfa, .bin .add .x8 .x0 .x14, 2), (0x0bfc, .bin .add .x9 .x0 .x3, 2),
   (0x0bfe, .lw .x1 .x2 0, 2)]

private theorem swarHalfPro_chk : c1Img.decodeSLBlock 0x0b4c 4 = some swarHalfProOps := by decide
private theorem swarStepA_chk : c1Img.decodeSLBlock 0x0b54 6 = some swarStepAOps := by decide
private theorem swarStepB1_chk : c1Img.decodeSLBlock 0x0b64 4 = some swarStepB1Ops := by decide
private theorem swarStepB2_chk : c1Img.decodeSLBlock 0x0b70 4 = some swarStepB2Ops := by decide
private theorem swarStepC1_chk : c1Img.decodeSLBlock 0x0b7c 4 = some swarStepC1Ops := by decide
private theorem swarStepC2_chk : c1Img.decodeSLBlock 0x0b88 5 = some swarStepC2Ops := by decide
private theorem swarHalfBr_chk : c1Img.checkBranchAt 0x0b94 1 .x4 .x0 (-64) 4 = true := by decide
private theorem swarUnpUV1_chk : c1Img.decodeSLBlock 0x0b98 5 = some swarUnpUV1Ops := by decide
private theorem swarUnpUV2_chk : c1Img.decodeSLBlock 0x0ba4 5 = some swarUnpUV2Ops := by decide
private theorem swarUnpQR_chk : c1Img.decodeSLBlock 0x0bb0 5 = some swarUnpQROps := by decide
private theorem swarHalfRet_chk : c1Img.checkRetAt 0x0bba = true := by decide
private theorem divstepsNPro_chk : c1Img.decodeSLBlock 0x0bbc 1 = some divstepsNProOps := by decide
private theorem divstepsNJal1_chk : c1Img.checkJalAt 0x0bc0 .x1 (-116) 2 = true := by decide
private theorem divstepsNMid_chk : c1Img.decodeSLBlock 0x0bc2 4 = some divstepsNMidOps := by decide
private theorem divstepsNJal2_chk : c1Img.checkJalAt 0x0bca .x1 (-126) 2 = true := by decide
private theorem divstepsNEpi1_chk : c1Img.decodeSLBlock 0x0bcc 6 = some divstepsNEpi1Ops := by
  decide
private theorem divstepsNEpi2_chk : c1Img.decodeSLBlock 0x0be4 6 = some divstepsNEpi2Ops := by
  decide
private theorem divstepsNEpi3_chk : c1Img.decodeSLBlock 0x0bfa 3 = some divstepsNEpi3Ops := by
  decide
private theorem divstepsNRet_chk : c1Img.checkRetAt 0x0c00 = true := by decide

@[expose] public section

def c1LocEvs (pcs : List Nat) : List (BitVec 32 × CommEvent) :=
  pcs.map fun pc => (BitVec.ofNat 32 pc, .local)

def swarHalfStepEvs : List (BitVec 32 × CommEvent) :=
  c1LocEvs [0x0b54, 0x0b58, 0x0b5c, 0x0b5e, 0x0b60, 0x0b62, 0x0b64, 0x0b68, 0x0b6a, 0x0b6c,
    0x0b70, 0x0b74, 0x0b78, 0x0b7a, 0x0b7c, 0x0b80, 0x0b82, 0x0b84, 0x0b88, 0x0b8a, 0x0b8c,
    0x0b8e, 0x0b90, 0x0b94]

def swarHalfLoopEvs : Nat → List (BitVec 32 × CommEvent)
  | 0 => []
  | k + 1 => swarHalfStepEvs ++ swarHalfLoopEvs k

def c1DivstepsHalfEvs (k : Nat) : List (BitVec 32 × CommEvent) :=
  c1LocEvs [0x0b4c, 0x0b4e, 0x0b50, 0x0b52] ++ swarHalfLoopEvs k ++
  c1LocEvs [0x0b98, 0x0b9a, 0x0b9e, 0x0ba0, 0x0ba2, 0x0ba4, 0x0ba6, 0x0baa, 0x0bac, 0x0bae,
    0x0bb0, 0x0bb2, 0x0bb4, 0x0bb6, 0x0bb8, 0x0bba]

def c1DivstepsNEvs (k : Nat) : List (BitVec 32 × CommEvent) :=
  c1LocEvs [0x0bbc, 0x0bc0] ++ c1DivstepsHalfEvs k ++
  c1LocEvs [0x0bc2, 0x0bc4, 0x0bc6, 0x0bc8, 0x0bca] ++ c1DivstepsHalfEvs k ++
  c1LocEvs [0x0bcc, 0x0bd0, 0x0bd4, 0x0bd8, 0x0bdc, 0x0be0, 0x0be4, 0x0be8, 0x0bec, 0x0bf0,
    0x0bf4, 0x0bf8, 0x0bfa, 0x0bfc, 0x0bfe, 0x0c00]

end

/-! ## 3. `divsteps_swar_half` (`0x0b4c`) & `divsteps_n` (`0x0bbc`) Proofs -/

private theorem swar_step_a_exec {im : Imem} {ra sp x3 x4 t0 t1 t2 uv qr m f0 g0 x13 x14 x15
    x26 x27 : BitVec 32} (hload : c1Img.Loaded im) :
    let a3v : BitVec 32 := (g0 <<< 31).sshiftRight 31
    let a4v : BitVec 32 := m.sshiftRight 31 &&& a3v
    let m1 : BitVec 32 := (m ^^^ a4v) + 0xffffffff#32
    CoreExec c1Img 1 (c1LocEvs [0x0b54, 0x0b58, 0x0b5c, 0x0b5e, 0x0b60, 0x0b62])
      ⟨0x0b54#32, ⟨ra, sp, x3, x4, t0, t1, t2, uv, qr, m, f0, g0, x13, x14, x15⟩,
        x26, x27, false, none⟩ im
      ⟨0x0b64#32, ⟨ra, sp, x3, x4, t0, t1, t2, uv, qr, m1, f0, g0, a3v, a4v, x15⟩,
        x26, x27, false, none⟩ im := by
  obtain ⟨heA, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b54 6 swarStepAOps swarStepA_chk
    (c := ⟨0x0b54#32, ⟨ra, sp, x3, x4, t0, t1, t2, uv, qr, m, f0, g0, x13, x14, x15⟩,
      x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarStepAOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heA
  simp only [
    show (0x0b54#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0b64#32 from rfl,
    show (31 : Int64).toBitVec.toNat = 31 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl] at heA
  exact heA

private theorem swar_step_b_exec {im : Imem} {ra sp x3 x4 t0 t1 t2 uv qr m1 f0 g0 a3v a4v x15
    x26 x27 : BitVec 32} (hload : c1Img.Loaded im) :
    let a5b : BitVec 32 := ((f0 &&& a3v) ^^^ a4v) - a4v
    let x3b : BitVec 32 := (f0 ^^^ g0) &&& a4v
    let f1 : BitVec 32 := f0 ^^^ x3b
    let g1 : BitVec 32 := (g0 + a5b).sshiftRight 1
    CoreExec c1Img 1 (c1LocEvs [0x0b64, 0x0b68, 0x0b6a, 0x0b6c, 0x0b70, 0x0b74, 0x0b78, 0x0b7a])
      ⟨0x0b64#32, ⟨ra, sp, x3, x4, t0, t1, t2, uv, qr, m1, f0, g0, a3v, a4v, x15⟩,
        x26, x27, false, none⟩ im
      ⟨0x0b7c#32, ⟨ra, sp, x3b, x4, t0, t1, t2, uv, qr, m1, f1, g1, a3v, a4v, a5b⟩,
        x26, x27, false, none⟩ im := by
  obtain ⟨heB1, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b64 4 swarStepB1Ops swarStepB1_chk
    (c := ⟨0x0b64#32, ⟨ra, sp, x3, x4, t0, t1, t2, uv, qr, m1, f0, g0, a3v, a4v, x15⟩,
      x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarStepB1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heB1
  simp only [show (0x0b64#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 = 0x0b70#32 from rfl] at heB1
  let a5b : BitVec 32 := ((f0 &&& a3v) ^^^ a4v) - a4v
  let x3b0 : BitVec 32 := f0 ^^^ g0
  obtain ⟨heB2, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b70 4 swarStepB2Ops swarStepB2_chk
    (c := ⟨0x0b70#32, ⟨ra, sp, x3b0, x4, t0, t1, t2, uv, qr, m1, f0, g0, a3v, a4v, a5b⟩,
      x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarStepB2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heB2
  simp only [
    show (0x0b70#32 : BitVec 32) + 4#32 + 4#32 + 2#32 + 2#32 = 0x0b7c#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl] at heB2
  exact coreExec_castEvs (heB1.trans heB2) rfl

private theorem swar_step_c_exec {im : Imem} {ra sp x3b t0 t1 t2 uv qr m1 f1 g1 a3v a4v a5b
    x26 x27 : BitVec 32} {k : Nat} (hkLt : k + 1 < 2 ^ 32) (hload : c1Img.Loaded im) :
    let a5c : BitVec 32 := ((uv &&& a3v) ^^^ a4v) - a4v
    let x13c : BitVec 32 := (uv ^^^ qr) &&& a4v
    let uv1 : BitVec 32 := (uv ^^^ x13c) <<< 1
    let qr1 : BitVec 32 := qr + a5c
    CoreExec c1Img 1
      (c1LocEvs [0x0b7c, 0x0b80, 0x0b82, 0x0b84, 0x0b88, 0x0b8a, 0x0b8c, 0x0b8e, 0x0b90, 0x0b94])
      ⟨0x0b7c#32, ⟨ra, sp, x3b, BitVec.ofNat 32 (k + 1), t0, t1, t2, uv, qr, m1, f1, g1,
        a3v, a4v, a5b⟩, x26, x27, false, none⟩ im
      ⟨if k = 0 then 0x0b98#32 else 0x0b54#32,
        ⟨ra, sp, x3b, BitVec.ofNat 32 k, t0, t1, t2, uv1, qr1, m1, f1, g1, x13c, a4v, a5c⟩,
        x26, x27, false, none⟩ im := by
  obtain ⟨heC1, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b7c 4 swarStepC1Ops swarStepC1_chk
    (c := ⟨0x0b7c#32, ⟨ra, sp, x3b, BitVec.ofNat 32 (k + 1), t0, t1, t2, uv, qr, m1, f1, g1,
      a3v, a4v, a5b⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarStepC1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heC1
  simp only [show (0x0b7c#32 : BitVec 32) + 4#32 + 2#32 + 2#32 + 4#32 = 0x0b88#32 from rfl] at heC1
  let a5c : BitVec 32 := ((uv &&& a3v) ^^^ a4v) - a4v
  let x13c0 : BitVec 32 := uv ^^^ qr
  obtain ⟨heC2, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b88 5 swarStepC2Ops swarStepC2_chk
    (c := ⟨0x0b88#32, ⟨ra, sp, x3b, BitVec.ofNat 32 (k + 1), t0, t1, t2, uv, qr, m1, f1, g1,
      x13c0, a4v, a5c⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarStepC2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heC2
  simp only [
    show (0x0b88#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 4#32 = 0x0b94#32 from rfl,
    show (1 : Int64).toBitVec.toNat = 1 from rfl,
    show (-1 : Int64).toBitVec.setWidth 32 = 0xffffffff#32 from rfl,
    bv32_sub_one_eq_ofNat (Nat.succ_pos k) hkLt] at heC2
  let x13c : BitVec 32 := x13c0 &&& a4v
  let uv1 : BitVec 32 := (uv ^^^ x13c) <<< 1
  let qr1 : BitVec 32 := qr + a5c
  have hBr := coreExec_branch_tgt c1Img 1 (c := ⟨0x0b94#32,
    ⟨ra, sp, x3b, BitVec.ofNat 32 k, t0, t1, t2, uv1, qr1, m1, f1, g1, x13c, a4v, a5c⟩,
    x26, x27, false, none⟩) 0x0b94 1 .x4 .x0 (-64) 4 0x0b54#32 0x0b98#32
    swarHalfBr_chk (by decide) (by decide) hload rfl rfl rfl
  simp only [branchTaken, getSReg, BioRegs.get] at hBr
  cases k with
  | zero =>
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBr
    exact coreExec_castEvs ((heC1.trans heC2).trans hBr) rfl
  | succ k' =>
    simp only [bv32_ofNat_bne_zero (Nat.succ_pos k') (by omega), ↓reduceIte] at hBr
    exact coreExec_castEvs ((heC1.trans heC2).trans hBr) rfl

private theorem bv32_ofInt_neg1 : BitVec.ofInt 32 (-1) = 0xffffffff#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have h1 : (0xffffffff#32 : BitVec 32).toNat = 2 ^ 32 - 1 := rfl
  rw [h1]
  omega

private theorem swar_half_step_ev_eq :
    c1LocEvs [0x0b54, 0x0b58, 0x0b5c, 0x0b5e, 0x0b60, 0x0b62] ++
    c1LocEvs [0x0b64, 0x0b68, 0x0b6a, 0x0b6c, 0x0b70, 0x0b74, 0x0b78, 0x0b7a] ++
    c1LocEvs [0x0b7c, 0x0b80, 0x0b82, 0x0b84, 0x0b88, 0x0b8a, 0x0b8c, 0x0b8e, 0x0b90, 0x0b94] =
    swarHalfStepEvs := rfl

private theorem swar_half_loop_exec {im : Imem} {ra sp t0 t1 t2 x26 x27 : BitVec 32}
    (hload : c1Img.Loaded im) :
    ∀ (k : Nat) (_hk : 1 ≤ k) (_hkLt : k < 2 ^ 32) (st : SwarRegState)
      (x3 x13 x14 x15 : BitVec 32),
    let st' := divstep2SwarN k st
    ∃ x3' x13' x14' x15',
      CoreExec c1Img 1 (swarHalfLoopEvs k)
        ⟨0x0b54#32, ⟨ra, sp, x3, BitVec.ofNat 32 k, t0, t1, t2, st.uv, st.qr,
          st.m, st.f0, st.g0, x13, x14, x15⟩, x26, x27, false, none⟩ im
        ⟨0x0b98#32, ⟨ra, sp, x3', 0#32, t0, t1, t2, st'.uv, st'.qr,
          st'.m, st'.f0, st'.g0, x13', x14', x15'⟩, x26, x27, false, none⟩ im := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkLt st x3 x13 x14 x15
    have heA := swar_step_a_exec (ra := ra) (sp := sp) (x3 := x3) (x4 := BitVec.ofNat 32 (k + 1))
      (t0 := t0) (t1 := t1) (t2 := t2) (uv := st.uv) (qr := st.qr) (m := st.m) (f0 := st.f0)
      (g0 := st.g0) (x13 := x13) (x14 := x14) (x15 := x15) (x26 := x26) (x27 := x27) hload
    have heB := swar_step_b_exec (ra := ra) (sp := sp) (x3 := x3) (x4 := BitVec.ofNat 32 (k + 1))
      (t0 := t0) (t1 := t1) (t2 := t2) (uv := st.uv) (qr := st.qr)
      (m1 := (st.m ^^^ (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) + 0xffffffff#32)
      (f0 := st.f0) (g0 := st.g0)
      (a3v := (st.g0 <<< 31).sshiftRight 31)
      (a4v := st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)
      (x15 := x15) (x26 := x26) (x27 := x27) hload
    have heC := swar_step_c_exec (ra := ra) (sp := sp)
      (x3b := (st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))
      (t0 := t0) (t1 := t1) (t2 := t2) (uv := st.uv) (qr := st.qr)
      (m1 := (st.m ^^^ (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) + 0xffffffff#32)
      (f1 :=
        st.f0 ^^^ ((st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)))
      (g1 := (st.g0 + (((st.f0 &&& (st.g0 <<< 31).sshiftRight 31) ^^^
        (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
        (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))).sshiftRight 1)
      (a3v := (st.g0 <<< 31).sshiftRight 31)
      (a4v := st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)
      (a5b := ((st.f0 &&& (st.g0 <<< 31).sshiftRight 31) ^^^
        (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
        (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))
      (x26 := x26) (x27 := x27) hkLt hload
    have heStep := coreExec_castEvs ((heA.trans heB).trans heC) swar_half_step_ev_eq
    generalize hNext : divstep2SwarStep st = st1
    have hStEq : st1 =
        ⟨(st.m ^^^ (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) + 0xffffffff#32,
         st.f0 ^^^ ((st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)),
         (st.g0 + (((st.f0 &&& (st.g0 <<< 31).sshiftRight 31) ^^^
           (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
           (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))).sshiftRight 1,
         (st.uv ^^^ ((st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight
           31))) <<< 1,
         st.qr + (((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
           (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
           (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))⟩ := by
      rw [← hNext]
      unfold divstep2SwarStep
      rw [bv32_ofInt_neg1]
    cases k with
    | zero =>
      simp only [↓reduceIte] at heStep
      have hGoalN : divstep2SwarN 1 st = st1 := by
        rw [divstep2SwarN, divstep2SwarN, hNext]
      dsimp only
      rw [hGoalN]
      have hEndEq : (⟨0x0b98#32, ⟨ra, sp,
          (st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          0#32, t0, t1, t2,
          (st.uv ^^^ ((st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight
            31))) <<< 1,
          st.qr + (((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)),
          (st.m ^^^ (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) + 0xffffffff#32,
          st.f0 ^^^ ((st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)),
          (st.g0 + (((st.f0 &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))).sshiftRight 1,
          (st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31,
          ((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)⟩,
          x26, x27, false, none⟩ : BioCoreState) =
          ⟨0x0b98#32, ⟨ra, sp,
          (st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          0#32, t0, t1, t2,
          st1.uv, st1.qr, st1.m, st1.f0, st1.g0,
          (st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31,
          ((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)⟩,
          x26, x27, false, none⟩ := by rw [hStEq]
      rw [hEndEq] at heStep
      exact ⟨_, _, _, _, coreExec_castEvs heStep (by simp only [swarHalfLoopEvs, List.append_nil])⟩
    | succ k' =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at heStep
      have hGoalN : divstep2SwarN (k' + 1 + 1) st = divstep2SwarN (k' + 1) st1 := by
        rw [divstep2SwarN, hNext]
      dsimp only
      rw [hGoalN]
      have hEndEq : (⟨0x0b54#32, ⟨ra, sp,
          (st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          BitVec.ofNat 32 (k' + 1), t0, t1, t2,
          (st.uv ^^^ ((st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight
            31))) <<< 1,
          st.qr + (((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)),
          (st.m ^^^ (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) + 0xffffffff#32,
          st.f0 ^^^ ((st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)),
          (st.g0 + (((st.f0 &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))).sshiftRight 1,
          (st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31,
          ((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)⟩,
          x26, x27, false, none⟩ : BioCoreState) =
          ⟨0x0b54#32, ⟨ra, sp,
          (st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          BitVec.ofNat 32 (k' + 1), t0, t1, t2,
          st1.uv, st1.qr, st1.m, st1.f0, st1.g0,
          (st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31),
          st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31,
          ((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)⟩,
          x26, x27, false, none⟩ := by rw [hStEq]
      rw [hEndEq] at heStep
      obtain ⟨x3', x13', x14', x15', heRest⟩ :=
        ih (Nat.succ_pos k') (Nat.lt_of_succ_lt hkLt) st1
          ((st.f0 ^^^ st.g0) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))
          ((st.uv ^^^ st.qr) &&& (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))
          (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)
          (((st.uv &&& (st.g0 <<< 31).sshiftRight 31) ^^^
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31)) -
            (st.m.sshiftRight 31 &&& (st.g0 <<< 31).sshiftRight 31))
      exact ⟨x3', x13', x14', x15', heStep.trans heRest⟩

private theorem c1_divsteps_swar_half_exec {c : BioCoreState} {im : Imem} {k : Nat}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0b4c#32) (hk1 : 1 ≤ k) (hkLt : k < 2 ^ 32)
    (ht2 : c.regs.X7 = BitVec.ofNat 32 k) :
    let res := divstepsSwarHalf k c.regs.X10 c.regs.X11 c.regs.X12
    ∃ c',
      CoreExec c1Img 1 (c1DivstepsHalfEvs k) c im c' im ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.regs.X5 = c.regs.X5 ∧ c'.regs.X6 = c.regs.X6 ∧ c'.regs.X7 = c.regs.X7 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      c'.regs.X10 = res.m ∧ c'.regs.X11 = res.f0 ∧ c'.regs.X12 = res.g0 ∧
      c'.regs.X13 = res.u ∧ c'.regs.X8 = res.v ∧ c'.regs.X15 = res.q ∧ c'.regs.X9 = res.r := by
  rcases c with ⟨cpc, ⟨ra, sp, x3, x4, t0, t1, ct2, x8, x9, m, f0, g0, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc ht2 ⊢
  rcases hnt with rfl
  rcases hnp with rfl
  rcases hpc with rfl
  rcases ht2 with rfl
  obtain ⟨heP, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b4c 4 swarHalfProOps swarHalfPro_chk
    (c := ⟨0x0b4c#32, ⟨ra, sp, x3, x4, t0, t1, BitVec.ofNat 32 k, x8, x9, m, f0, g0,
      x13, x14, x15⟩, x26, x27, false, none⟩) (im := im) (inVals := []) hload rfl rfl rfl
    (by exact slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarHalfProOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heP
  simp only [show (0x0b4c#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0b54#32 from rfl,
    show (1 : Int64).toBitVec.setWidth 32 = 1#32 from rfl,
    show ((16 : Int64).toBitVec.setWidth 32) <<< 12 = 0x00010000#32 from rfl,
    BitVec.zero_add] at heP
  let st0 : SwarRegState := ⟨m, f0, g0, 1#32, 0x00010000#32⟩
  obtain ⟨x3', x13', x14', x15', heL⟩ :=
    swar_half_loop_exec (im := im) (ra := ra) (sp := sp) (t0 := t0) (t1 := t1)
      (t2 := BitVec.ofNat 32 k) (x26 := x26) (x27 := x27) hload k hk1 hkLt st0 x3 x13 x14 x15
  dsimp only [divstepsSwarHalf] at ⊢
  generalize divstep2SwarN k st0 = st1 at heL ⊢
  obtain ⟨heU1a, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0b98 5 swarUnpUV1Ops swarUnpUV1_chk
    (c := ⟨0x0b98#32, ⟨ra, sp, x3', 0#32, t0, t1, BitVec.ofNat 32 k, st1.uv, st1.qr,
      st1.m, st1.f0, st1.g0, x13', x14', x15'⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarUnpUV1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heU1a
  simp only [
    show (0x0b98#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x0ba4#32 from rfl,
    show ((6 : Int64).toBitVec.setWidth 32) <<< 12 = 0x00006000#32 from rfl,
    show (16 : Int64).toBitVec.toNat = 16 from rfl] at heU1a
  have hUnpUV1 : (((st1.uv + 0x00006000#32) <<< 16).ushiftRight 16) - 0x00006000#32 =
      (unpackBiasedUV st1.uv).1 := rfl
  rw [hUnpUV1] at heU1a
  let uvU : BitVec 32 := (unpackBiasedUV st1.uv).1
  obtain ⟨heU1b, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0ba4 5 swarUnpUV2Ops swarUnpUV2_chk
    (c := ⟨0x0ba4#32, ⟨ra, sp, x3', 0#32, t0, t1, BitVec.ofNat 32 k, st1.uv, st1.qr,
      st1.m, st1.f0, st1.g0, uvU, 0x00006000#32, x15'⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarUnpUV2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heU1b
  simp only [
    show (0x0ba4#32 : BitVec 32) + 2#32 + 4#32 + 2#32 + 2#32 + 2#32 = 0x0bb0#32 from rfl,
    show ((0x60000 : Int64).toBitVec.setWidth 32) <<< 12 = 0x60000000#32 from rfl,
    show (16 : Int64).toBitVec.toNat = 16 from rfl] at heU1b
  have hUnpUV2 : (((st1.uv - uvU) + 0x60000000#32).ushiftRight 16) - 0x00006000#32 =
      (unpackBiasedUV st1.uv).2 := rfl
  rw [hUnpUV2] at heU1b
  let uvV : BitVec 32 := (unpackBiasedUV st1.uv).2
  have heU1 := heU1a.trans heU1b
  obtain ⟨heU2, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0bb0 5 swarUnpQROps swarUnpQR_chk
    (c := ⟨0x0bb0#32, ⟨ra, sp, x3', 0#32, t0, t1, BitVec.ofNat 32 k, uvV, st1.qr,
      st1.m, st1.f0, st1.g0, uvU, 0x00006000#32, 0x60000000#32⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [swarUnpQROps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp, evalImmOp3,
    BioRegs.set, BioRegs.get] at heU2
  simp only [
    show (0x0bb0#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bba#32 from rfl,
    show (16 : Int64).toBitVec.toNat = 16 from rfl, BitVec.zero_add] at heU2
  have hUnpQR1 : (st1.qr <<< 16).sshiftRight 16 = (unpackSignedQR st1.qr).1 := rfl
  have hUnpQR2 : (st1.qr - (unpackSignedQR st1.qr).1).sshiftRight 16 =
      (unpackSignedQR st1.qr).2 := rfl
  rw [hUnpQR1, hUnpQR2] at heU2
  have heR := coreExec_ret_at c1Img 1 (c := ⟨0x0bba#32,
    ⟨ra, sp, x3', 0#32, t0, t1, BitVec.ofNat 32 k, uvV,
     (unpackSignedQR st1.qr).2, st1.m, st1.f0, st1.g0, uvU, 0x00006000#32,
     (unpackSignedQR st1.qr).1⟩, x26, x27, false, none⟩) 0x0bba swarHalfRet_chk hload rfl rfl rfl
  refine ⟨_, coreExec_castEvs ((((heP.trans heL).trans heU1).trans heU2).trans heR) ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [c1DivstepsHalfEvs, c1LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

public section

/-- Core 1 `divsteps_n` (`0x0bbc`): executes `2k` steps (`1 ≤ k ≤ 15`, used with `k ∈ {10, 15}`)
of Bernstein-Yang `divstep2` via two SWAR halves + exact 2×2 matrix multiplication, matching
`Curve25519Math.divstep2Iter (2 * k) (-(2 * m + 1)) f g`. -/
theorem c1_divsteps_n_spec {c : BioCoreState} {im : Imem} {sp : BitVec 32} {k : Nat}
    {m f g : Int}
    (hload : c1Img.Loaded im) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0bbc#32) (hsp : c.regs.X2 = sp)
    (hspLo : 0x0F64 ≤ sp.toNat) (hspHi : sp.toNat < 0x1000) (hspAl : sp.toNat % 4 = 0)
    (hk1 : 1 ≤ k) (hk15 : k ≤ 15) (ht2 : c.regs.X7 = BitVec.ofNat 32 k)
    (hmEq : c.regs.X10 = BitVec.ofInt 32 m)
    (hmlo : -(2 ^ 30 : Int) + (2 * k : Int) ≤ m) (hmhi : m ≤ (2 ^ 30 : Int) - (2 * k : Int))
    (hf0 : (c.regs.X11.toNat : Int) % (2 ^ (2 * k) : Int) = f % (2 ^ (2 * k) : Int))
    (hg0 : (c.regs.X12.toNat : Int) % (2 ^ (2 * k) : Int) = g % (2 ^ (2 * k) : Int)) :
    let (d', _, _, mat) := divstep2Iter (2 * k) (-(2 * m + 1)) f g
    let m' := (mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩).m
    ∃ c' im',
      CoreExec c1Img 1 (c1DivstepsNEvs k) c im c' im' ∧
      c1Img.Loaded im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧ c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = sp ∧
      c'.regs.X7 = BitVec.ofNat 32 k ∧
      imemAgreeOutside im im' (sp.toNat / 4) (sp.toNat / 4 + 1) ∧
      -(2 * m' + 1) = d' ∧
      c'.regs.X10 = BitVec.ofInt 32 m' ∧
      c'.regs.X8 = BitVec.ofInt 32 mat.u ∧ c'.regs.X9 = BitVec.ofInt 32 mat.v ∧
      c'.regs.X5 = BitVec.ofInt 32 mat.q ∧ c'.regs.X6 = BitVec.ofInt 32 mat.r ∧
      c'.regs.X8.toInt = mat.u ∧ c'.regs.X9.toInt = mat.v ∧
      c'.regs.X5.toInt = mat.q ∧ c'.regs.X6.toInt = mat.r ∧
      mat.u.natAbs + mat.v.natAbs ≤ 2 ^ (2 * k) ∧
      mat.q.natAbs + mat.r.natAbs ≤ 2 ^ (2 * k) := by
  rcases c with ⟨cpc, ⟨ra, csp, x3, x4, t0, t1, ct2, x8, x9, cm, f0, g0, x13, x14, x15⟩,
    x26, x27, ctr, cpw⟩
  dsimp only at hnt hnp hpc hsp ht2 hmEq hf0 hg0 ⊢
  rcases hnt with rfl
  rcases hnp with rfl
  rcases hpc with rfl
  rcases hsp.symm with rfl
  rcases ht2 with rfl
  rcases hmEq with rfl
  have hStkSp : c1Img.isStackAddr (sp + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨by dsimp [c1Img]; omega, hspHi, hspAl⟩
  obtain ⟨heP, hld1, _, _⟩ := c1_coreExec_of_sl_eq 0x0bbc 1 divstepsNProOps divstepsNPro_chk
    (c := ⟨0x0bbc#32, ⟨ra, sp, x3, x4, t0, t1, BitVec.ofNat 32 k, x8, x9,
      BitVec.ofInt 32 m, f0, g0, x13, x14, x15⟩, x26, x27, false, none⟩)
    (im := im) (inVals := []) hload rfl rfl rfl
    (by dsimp only [divstepsNProOps, SLBlockPre3, MiniPre3, execMini3, getSReg, BioRegs.get]
        exact ⟨hStkSp, trivial⟩)
  dsimp only [divstepsNProOps, evalSLBlock3, execMini3, setSReg, getSReg, BioRegs.set,
    BioRegs.get] at heP hld1
  simp only [show (0x0bbc#32 : BitVec 32) + 4#32 = 0x0bc0#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero] at heP hld1
  let im1 := im.writeWord (sp.extractLsb' 2 10) ra
  have heJ1 := coreExec_jal_tgt c1Img 1 (c := ⟨0x0bc0#32,
    ⟨ra, sp, x3, x4, t0, t1, BitVec.ofNat 32 k, x8, x9,
     BitVec.ofInt 32 m, f0, g0, x13, x14, x15⟩, x26, x27, false, none⟩)
    0x0bc0 .x1 (-116) 2 0x0bc2#32 0x0b4c#32 divstepsNJal1_chk
    (by decide) (by decide) hld1 rfl rfl rfl
  obtain ⟨c1, heH1, hnt1, hnp1, hpc1, _, hsp1, _, _, ht2_1, _, _, hm1, hf1, hg1,
    hu1, hv1, hq1, hr1⟩ := c1_divsteps_swar_half_exec (c := { setSReg ⟨0x0bc0#32,
      ⟨ra, sp, x3, x4, t0, t1, BitVec.ofNat 32 k, x8, x9,
       BitVec.ofInt 32 m, f0, g0, x13, x14, x15⟩, x26, x27, false, none⟩ .x1 0x0bc2#32 with
      pc := 0x0b4c#32 }) hld1 rfl rfl rfl hk1 (by omega) rfl
  simp only [setSReg, BioRegs.set,
    show (0x0bc2#32 : BitVec 32) &&& ~~~1#32 = 0x0bc2#32 from rfl] at hpc1 hm1 hf1 hg1
  simp only [setSReg, BioRegs.set] at hu1 hv1 hq1 hr1
  obtain ⟨heM, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0bc2 4 divstepsNMidOps divstepsNMid_chk
    (c := c1) (im := im1) (inVals := []) hld1 hnt1 hnp1 hpc1
    (by dsimp only [divstepsNMidOps, SLBlockPre3, MiniPre3, execMini3]; trivial)
  rcases c1 with ⟨c1pc, ⟨c1ra, c1sp, c1x3, c1x4, c1t0, c1t1, c1t2, c1x8, c1x9, c1m, c1f, c1g,
    c1x13, c1x14, c1x15⟩, c1x26, c1x27, c1tr, c1pw⟩
  dsimp only at hnt1 hnp1 hpc1 hsp1 ht2_1 hm1 hf1 hg1 hu1 hv1 hq1 hr1 heM
  rcases hnt1 with rfl
  rcases hnp1 with rfl
  rcases hpc1 with rfl
  rcases hsp1.symm with rfl
  rcases ht2_1 with rfl
  dsimp only [divstepsNMidOps, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heM
  simp only [show (0x0bc2#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32 = 0x0bca#32 from rfl,
    BitVec.zero_add] at heM
  have heJ2 := coreExec_jal_tgt c1Img 1 (c := ⟨0x0bca#32,
    ⟨c1ra, sp, c1x3, c1x4, c1x15, c1x9, BitVec.ofNat 32 k, c1x8, c1x9, c1m, c1f, c1g,
     c1x13, c1x14, c1x15⟩, c1x13, c1x8, false, none⟩)
    0x0bca .x1 (-126) 2 0x0bcc#32 0x0b4c#32 divstepsNJal2_chk
    (by decide) (by decide) hld1 rfl rfl rfl
  obtain ⟨c2, heH2, hnt2, hnp2, hpc2, _, hsp2, ht0_2, ht1_2, ht2_2, hx26_2, hx27_2,
    hm2, hf2, hg2, hu2, hv2, hq2, hr2⟩ :=
    c1_divsteps_swar_half_exec (c := { setSReg ⟨0x0bca#32,
      ⟨c1ra, sp, c1x3, c1x4, c1x15, c1x9, BitVec.ofNat 32 k, c1x8, c1x9, c1m, c1f, c1g,
       c1x13, c1x14, c1x15⟩, c1x13, c1x8, false, none⟩ .x1 0x0bcc#32 with
      pc := 0x0b4c#32 }) hld1 rfl rfl rfl hk1 (by omega) rfl
  simp only [setSReg, BioRegs.set,
    show (0x0bcc#32 : BitVec 32) &&& ~~~1#32 = 0x0bcc#32 from rfl] at hpc2 ht0_2 ht1_2 hx26_2 hx27_2
  simp only [setSReg, BioRegs.set] at hm2 hf2 hg2 hu2 hv2 hq2 hr2
  have hLocSp : isLocalWordAddr (sp + (0 : Int64).toBitVec.setWidth 32) := by
    simp only [show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero]
    exact ⟨hspHi, hspAl⟩
  rcases c2 with ⟨c2pc, ⟨c2ra, c2sp, c2x3, c2x4, c2t0, c2t1, c2t2, c2x8, c2x9, c2m, c2f, c2g,
    c2x13, c2x14, c2x15⟩, c2x26, c2x27, c2tr, c2pw⟩
  dsimp only at hnt2 hnp2 hpc2 hsp2 ht0_2 ht1_2 ht2_2 hx26_2 hx27_2 hm2 hu2 hv2 hq2 hr2
  rcases hnt2 with rfl
  rcases hnp2 with rfl
  rcases hpc2 with rfl
  rcases hsp2.symm with rfl
  rcases ht2_2 with rfl
  obtain ⟨heE1, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0bcc 6 divstepsNEpi1Ops divstepsNEpi1_chk
    (c := ⟨0x0bcc#32, ⟨c2ra, sp, c2x3, c2x4, c2t0, c2t1, BitVec.ofNat 32 k, c2x8, c2x9, c2m,
      c2f, c2g, c2x13, c2x14, c2x15⟩, c2x26, c2x27, false, none⟩)
    (im := im1) (inVals := []) hld1 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [divstepsNEpi1Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heE1
  simp only [
    show (0x0bcc#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 = 0x0be4#32 from rfl]
    at heE1
  let e14 := c2x13 * c2x26 + c2x8 * c2t0
  let e3 := c2x13 * c2x27 + c2x8 * c2t1
  obtain ⟨heE2, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0be4 6 divstepsNEpi2Ops divstepsNEpi2_chk
    (c := ⟨0x0be4#32, ⟨c2ra, sp, e3, c2x8 * c2t1, c2t0, c2t1, BitVec.ofNat 32 k, c2x8, c2x9, c2m,
      c2f, c2g, c2x13, e14, c2x15⟩, c2x26, c2x27, false, none⟩)
    (im := im1) (inVals := []) hld1 rfl rfl rfl
    (slBlockPre3_of_pure _ _ _ (by decide) _ _ _)
  dsimp only [divstepsNEpi2Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heE2
  simp only [
    show (0x0be4#32 : BitVec 32) + 4#32 + 4#32 + 4#32 + 4#32 + 4#32 + 2#32 = 0x0bfa#32 from rfl]
    at heE2
  let e6 := c2x9 * c2t1 + c2x15 * c2x27
  let e5 := c2x9 * c2t0 + c2x15 * c2x26
  obtain ⟨heE3, _, _, _⟩ := c1_coreExec_of_sl_eq 0x0bfa 3 divstepsNEpi3Ops divstepsNEpi3_chk
    (c := ⟨0x0bfa#32, ⟨c2ra, sp, e3, c2x15 * c2x26, e5, e6, BitVec.ofNat 32 k, c2x8, c2x9, c2m,
      c2f, c2g, c2x13, e14, c2x15⟩, c2x26, c2x27, false, none⟩)
    (im := im1) (inVals := []) hld1 rfl rfl rfl
    (by dsimp only [divstepsNEpi3Ops, SLBlockPre3, MiniPre3, execMini3, setSReg, getSReg,
          evalBinOp, BioRegs.set, BioRegs.get]
        exact ⟨trivial, trivial, hLocSp, trivial⟩)
  dsimp only [divstepsNEpi3Ops, evalSLBlock3, execMini3, setSReg, getSReg, evalBinOp,
    BioRegs.set, BioRegs.get] at heE3
  simp only [
    show (0x0bfa#32 : BitVec 32) + 2#32 + 2#32 + 2#32 = 0x0c00#32 from rfl,
    show (0 : Int64).toBitVec.setWidth 32 = 0#32 from rfl, BitVec.add_zero, BitVec.zero_add,
    show im1.readWord (sp.extractLsb' 2 10) = ra from
      WordMem.readWord_writeWord_same im _ ra] at heE3
  have heE := (heE1.trans heE2).trans heE3
  have heR := coreExec_ret_at c1Img 1 (c := ⟨0x0c00#32,
    ⟨ra, sp, e3, c2x15 * c2x26, e5, e6, BitVec.ofNat 32 k, e14, e3, c2m, c2f, c2g,
      c2x13, e14, c2x15⟩,
    c2x26, c2x27, false, none⟩) 0x0c00 divstepsNRet_chk hld1 rfl rfl rfl
  -- Algebraic proof: connect the two SWAR halves to divstep2Iter (2 * k)
  let s1 := mDivstep2N k ⟨m, f, g, SwarMat.id⟩
  let s2 := mDivstep2N k ⟨s1.m, s1.f, s1.g, SwarMat.id⟩
  have h2k : k + k = 2 * k := by omega
  have hHalf1 := divstepsSwarHalf_sound k hk1 hk15 m f g (by omega) (by omega) f0 g0
    (by
      have hdvd : (2 ^ k : Int) ∣ (2 ^ (2 * k) : Int) :=
        Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
      rw [← Int.emod_emod_of_dvd _ hdvd, hf0, Int.emod_emod_of_dvd _ hdvd])
    (by
      have hdvd : (2 ^ k : Int) ∣ (2 ^ (2 * k) : Int) :=
        Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
      rw [← Int.emod_emod_of_dvd _ hdvd, hg0, Int.emod_emod_of_dvd _ hdvd])
  have hFg1 := divstep2SwarN_preserves_fg k k (by omega) ⟨m, f, g, SwarMat.id⟩
    (by dsimp only; omega) (by dsimp only; omega) f0 g0
    (by rw [h2k]; exact hf0) (by rw [h2k]; exact hg0)
  have hM1bounds : -(2 ^ 30 : Int) + (k : Int) ≤ s1.m ∧ s1.m ≤ (2 ^ 30 : Int) - (k : Int) := by
    clear hf0 hg0 hFg1 hHalf1
    have hdrift : ∀ (n : Nat) (s : DivstepState),
        -(2 ^ 30 : Int) + (n + k : Int) ≤ s.m → s.m ≤ (2 ^ 30 : Int) - (n + k : Int) →
        -(2 ^ 30 : Int) + (k : Int) ≤ (mDivstep2N n s).m ∧
          (mDivstep2N n s).m ≤ (2 ^ 30 : Int) - (k : Int) := by
      intro n
      induction n with
      | zero =>
        intro s h1 h2
        simp only [mDivstep2N]
        exact ⟨by omega, by omega⟩
      | succ n ihn =>
        intro s h1 h2
        have hstep : -(2 ^ 30 : Int) + (n + k : Int) ≤ (mDivstep2Step s).m ∧
            (mDivstep2Step s).m ≤ (2 ^ 30 : Int) - (n + k : Int) := by
          unfold mDivstep2Step
          split
          · dsimp only; omega
          · split <;> (dsimp only; omega)
        exact ihn (mDivstep2Step s) hstep.1 hstep.2
    exact hdrift k ⟨m, f, g, SwarMat.id⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hHid1 : packUV SwarMat.id.u SwarMat.id.v = 1#32 := rfl
  have hHid2 : packQR SwarMat.id.q SwarMat.id.r = 0x00010000#32 := rfl
  rw [hHid1, hHid2] at hFg1
  have hHalf2 := divstepsSwarHalf_sound k hk1 hk15 s1.m s1.f s1.g hM1bounds.1 hM1bounds.2
    c1f c1g
    (by
      rw [hf1]
      dsimp only [divstepsSwarHalf]
      exact hFg1.2.1)
    (by
      rw [hg1]
      dsimp only [divstepsSwarHalf]
      exact hFg1.2.2.1)
  have hComb : mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩ = s2.mulRight s1.mat := by
    rw [← h2k, mDivstep2N_add]
    have hEq : s1 = DivstepState.mulRight ⟨s1.m, s1.f, s1.g, SwarMat.id⟩ s1.mat := by
      cases s1
      simp [DivstepState.mulRight, SwarMat.mul_id_left]
    change mDivstep2N k s1 = _
    conv => lhs; rw [hEq]
    rw [mDivstep2N_mul_right]
  have hMatMul := swarMatMul_bv32_exact s2.mat s1.mat
  have hExact := divsteps_s32_exact (2 * k) (by omega) m f g
  have hIter := mDivstep2N_eq_divstep2Iter (2 * k) m f g
  have hc1mEq : c1m = BitVec.ofInt 32 s1.m := hm1.trans hHalf1.1
  rw [hc1mEq] at hm2 hu2 hv2 hq2 hr2
  have hM2Eq : c2m = BitVec.ofInt 32 (mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩).m := by
    rw [hm2, hHalf2.1, hComb]
    rfl
  have hUEq : c2x13 * c2x26 + c2x8 * c2t0 =
      BitVec.ofInt 32 (mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩).mat.u := by
    rw [hu2, hHalf2.2.1, hv2, hHalf2.2.2.1, hx26_2, hu1, hHalf1.2.1, ht0_2, hq1, hHalf1.2.2.2.1,
      hComb]
    exact hMatMul.1
  have hVEq : c2x13 * c2x27 + c2x8 * c2t1 =
      BitVec.ofInt 32 (mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩).mat.v := by
    rw [hu2, hHalf2.2.1, hv2, hHalf2.2.2.1, hx27_2, hv1, hHalf1.2.2.1, ht1_2, hr1, hHalf1.2.2.2.2,
      hComb]
    exact hMatMul.2.1
  have hQEq : c2x9 * c2t0 + c2x15 * c2x26 =
      BitVec.ofInt 32 (mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩).mat.q := by
    rw [hr2, hHalf2.2.2.2.2, ht0_2, hq1, hHalf1.2.2.2.1, hq2, hHalf2.2.2.2.1, hx26_2, hu1,
      hHalf1.2.1, BitVec.add_comm, hComb]
    exact hMatMul.2.2.1
  have hREq : c2x9 * c2t1 + c2x15 * c2x27 =
      BitVec.ofInt 32 (mDivstep2N (2 * k) ⟨m, f, g, SwarMat.id⟩).mat.r := by
    rw [hr2, hHalf2.2.2.2.2, ht1_2, hr1, hHalf1.2.2.2.2, hq2, hHalf2.2.2.2.1, hx27_2, hv1,
      hHalf1.2.2.1, BitVec.add_comm, hComb]
    exact hMatMul.2.2.2
  have hAg : imemAgreeOutside im im1 (sp.toNat / 4) (sp.toNat / 4 + 1) := by
    intro idx hOut
    apply WordMem.readWord_writeWord_ne
    intro heq
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at h1
    omega
  rcases hIt : divstep2Iter (2 * k) (-(2 * m + 1)) f g with ⟨d', f', g', mat⟩
  rw [hIt] at hIter
  dsimp only at hIter hExact ⊢
  obtain ⟨hd', _, _, hmu, hmv, hmq, hmr⟩ := hIter
  obtain ⟨hl1, hl2, htu, htv, htq, htr⟩ := hExact
  dsimp only [SwarMat.l1Row1, SwarMat.l1Row2] at hl1 hl2
  rw [hmu] at hUEq htu hl1
  rw [hmv] at hVEq htv hl1
  rw [hmq] at hQEq htq hl2
  rw [hmr] at hREq htr hl2
  refine ⟨_, im1,
    coreExec_castEvs (((((heP.trans heJ1).trans heH1).trans heM).trans heJ2).trans heH2 |>.trans
      (heE.trans heR)) ?_,
    hld1, rfl, rfl, rfl, rfl, rfl, rfl, hAg, hd'.symm, hM2Eq, hUEq, hVEq, hQEq, hREq,
    by dsimp only [e14]; rw [hUEq]; exact htu, by dsimp only [e3]; rw [hVEq]; exact htv,
    by dsimp only [e5]; rw [hQEq]; exact htq, by dsimp only [e6]; rw [hREq]; exact htr, hl1, hl2⟩
  simp only [c1DivstepsNEvs, c1LocEvs, List.map, List.cons_append, List.nil_append,
    List.append_assoc]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
