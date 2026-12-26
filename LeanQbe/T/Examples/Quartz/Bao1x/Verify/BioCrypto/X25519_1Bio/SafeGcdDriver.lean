/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldBasic
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldFreeze
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldAddSub
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.SafeGcdDivsteps
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.SafeGcdUpdate
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioX25519
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine

/-!
# X25519 1-Core SafeGCD 590-Step Inversion Driver + Final Multiply & Freeze

Proves `BioExecPCs` for the entire 20-round (19 × 30 + 20 = 590 step) SafeGCD inversion loop,
sign correction, final `x2 * z2⁻¹`, and `fe_freeze` (`0x07ca..0x088c`) in `x25519_tput_1core_sg`,
over pure `BioIsa.stepCore` (zero Kraken types in any public signature).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519 (feMul)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Pure SafeGCD Math & 9-Limb Helpers -/

def inv2_590Words : List (BitVec 32) :=
  [0x75022099#32, 0xa0f99e23#32, 0x1d132595#32, 0xa8c68f3f#32,
   0x05ac5242#32, 0x6c6c8938#32, 0x41770615#32, 0x276508b2#32]

theorem limbs32Val_inv2_590Words : limbs32Val inv2_590Words = inv2_590 := by decide

theorem divstep2Iter_add (m n : Nat) (d f g : Int) :
    let (d1, f1, g1, M1) := divstep2Iter m d f g
    let (d2, f2, g2, M2) := divstep2Iter n d1 f1 g1
    divstep2Iter (m + n) d f g = (d2, f2, g2, M2.mul M1) := by
  induction n with
  | zero =>
    rcases h1 : divstep2Iter m d f g with ⟨d1, f1, g1, M1⟩
    simp only [divstep2Iter, DivstepMat.mul, DivstepMat.id]
    grind
  | succ k ih =>
    rcases h1 : divstep2Iter m d f g with ⟨d1, f1, g1, M1⟩
    rcases h2 : divstep2Iter k d1 f1 g1 with ⟨d2, f2, g2, M2⟩
    simp only [h1, h2] at ih
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    dsimp only [divstep2Iter]
    rw [ih, h2]
    dsimp only
    rcases divstep2Spec d2 f2 g2 with ⟨d3, f3, g3⟩
    simp only [Prod.mk.injEq, true_and]
    rcases divstep2MatStep d2 f2 g2 with ⟨au, av, aq, ar⟩
    rcases M2 with ⟨bu, bv, bq, br⟩
    rcases M1 with ⟨cu, cv, cq, cr⟩
    simp only [DivstepMat.mul, DivstepMat.mk.injEq]
    grind

theorem divstep2Iter_bounds (k : Nat) (d f g : Int) (hf : f % 2 = 1)
    (hfb : -2 ^ 255 < f ∧ f < 2 ^ 255) (hgb : -2 ^ 255 < g ∧ g < 2 ^ 255) :
    let (d', f', g', _) := divstep2Iter k d f g
    f' % 2 = 1 ∧ (-2 ^ 255 < f' ∧ f' < 2 ^ 255) ∧
      (-2 ^ 255 < g' ∧ g' < 2 ^ 255) ∧
      (-(d.natAbs : Int) - 2 * (k : Int) ≤ d' ∧ d' ≤ (d.natAbs : Int) + 2 * (k : Int)) := by
  induction k with
  | zero => exact ⟨hf, hfb, hgb, by omega⟩
  | succ k ih =>
    rcases h : divstep2Iter k d f g with ⟨d1, f1, g1, M1⟩
    rw [h] at ih
    rcases ih with ⟨hf1, hfb1, hgb1, hd1⟩
    simp only [divstep2Iter, h, divstep2Spec]
    by_cases h1 : 0 < d1 ∧ g1 % 2 = 1
    · simp only [h1.1, h1.2, and_self, ↓reduceIte]
      exact ⟨trivial, hgb1, ⟨by omega, by omega⟩, by omega, by omega⟩
    · simp only [h1, ↓reduceIte]
      by_cases hg1 : g1 % 2 = 1
      · simp only [hg1, Int.one_mul]
        exact ⟨hf1, hfb1, ⟨by omega, by omega⟩, by omega, by omega⟩
      · have hg0 : g1 % 2 = 0 := by omega
        simp only [hg0, Int.zero_mul, Int.add_zero]
        exact ⟨hf1, hfb1, ⟨by omega, by omega⟩, by omega, by omega⟩

private theorem limbs9Signed_eq_lo_hi (ws : List (BitVec 32)) (hlen : ws.length = 9) :
    limbs9Signed ws =
      (limbs32Val (ws.take 8) : Int) + (2 ^ 256 : Int) * (ws[8]'(by omega)).toInt := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  rfl

private theorem limbs9Signed_head_mod (ws : List (BitVec 32)) (hlen : ws.length = 9)
    {n : Nat} (hn : n ≤ 30) :
    ((ws[0]'(by omega)).toNat : Int) % (2 ^ (n + 1) : Int) =
      limbs9Signed ws % (2 ^ (n + 1) : Int) := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  have hq : (2 ^ 32 : Int) = (2 ^ (n + 1) : Int) * (2 ^ (31 - n) : Int) := by
    rw [← Int.pow_add, show n + 1 + (31 - n) = 32 by omega]
  simp only [limbs9Signed, limbs32Val, List.getElem_cons_zero]
  let tail : Int := (w1.toNat : Int) + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat +
    2 ^ 32 * (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat + 2 ^ 32 * w7.toNat))))) +
    2 ^ 224 * w8.toInt
  have h1 : (((w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat +
      2 ^ 32 * (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat +
      2 ^ 32 * (w7.toNat + 2 ^ 32 * 0)))))))) : Nat) : Int) + 2 ^ 256 * w8.toInt =
      (w0.toNat : Int) + (2 ^ 32 : Int) * tail := by omega
  rw [h1, hq, Int.mul_assoc, Int.add_mul_emod_self_left]

private theorem limbs9Signed_top_bound (ws : List (BitVec 32)) (hlen : ws.length = 9)
    (hb : -2 ^ 255 < limbs9Signed ws ∧ limbs9Signed ws < 2 ^ 255) :
    (ws[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28 := by
  have heq := limbs9Signed_eq_lo_hi ws hlen
  have hlo : limbs32Val (ws.take 8) < 2 ^ 256 := by
    have := limbs32Val_lt_pow (ws.take 8)
    rw [List.length_take, hlen, Nat.min_eq_left (by omega)] at this
    simpa using this
  omega

private theorem limbs9Signed_eq_zero_word2 (ws : List (BitVec 32)) (hlen : ws.length = 9)
    (hz : limbs9Signed ws = 0) :
    ws[2]'(by omega) = 0#32 := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  have h0 := w0.isLt
  have h1 := w1.isLt
  have h2 := w2.isLt
  have h3 := w3.isLt
  have h4 := w4.isLt
  have h5 := w5.isLt
  have h6 := w6.isLt
  have h7 := w7.isLt
  simp only [limbs9Signed, limbs32Val] at hz
  have : w2.toNat = 0 := by omega
  exact BitVec.eq_of_toNat_eq this

private theorem limbs9Signed_eq_neg1_word2 (ws : List (BitVec 32)) (hlen : ws.length = 9)
    (hn : limbs9Signed ws = -1) :
    ws[2]'(by omega) = 0xffffffff#32 := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  have h0 := w0.isLt
  have h1 := w1.isLt
  have h2 := w2.isLt
  have h3 := w3.isLt
  have h4 := w4.isLt
  have h5 := w5.isLt
  have h6 := w6.isLt
  have h7 := w7.isLt
  simp only [limbs9Signed, limbs32Val] at hn
  have : w2.toNat = 0xffffffff := by omega
  exact BitVec.eq_of_toNat_eq this

private theorem limbs9Signed_append_zero (ws : List (BitVec 32)) (hlen : ws.length = 8) :
    limbs9Signed (ws ++ [0#32]) = (limbs32Val ws : Int) := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  simp only [List.cons_append, List.nil_append, limbs9Signed, limbs32Val]
  have hz : (0#32 : BitVec 32).toInt = 0 := rfl
  rw [hz]
  omega

private theorem readWords_e0_eq {sh : BioSharedState} (hload : x25519Loaded sh) :
    readWords (sh.imems.get 0) 0x07e4#32 8 = inv2_590Words := by
  simp only [readWords, inv2_590Words]
  have h0 : (sh.imems.get 0).readWord ((0x07e4#32 : BitVec 32).extractLsb' 2 10) = 0x75022099#32 :=
    (x25519Loaded_readWord hload (i := 505) (by decide)).trans (by decide)
  have h1 : (sh.imems.get 0).readWord ((0x07e8#32 : BitVec 32).extractLsb' 2 10) = 0xa0f99e23#32 :=
    (x25519Loaded_readWord hload (i := 506) (by decide)).trans (by decide)
  have h2 : (sh.imems.get 0).readWord ((0x07ec#32 : BitVec 32).extractLsb' 2 10) = 0x1d132595#32 :=
    (x25519Loaded_readWord hload (i := 507) (by decide)).trans (by decide)
  have h3 : (sh.imems.get 0).readWord ((0x07f0#32 : BitVec 32).extractLsb' 2 10) = 0xa8c68f3f#32 :=
    (x25519Loaded_readWord hload (i := 508) (by decide)).trans (by decide)
  have h4 : (sh.imems.get 0).readWord ((0x07f4#32 : BitVec 32).extractLsb' 2 10) = 0x05ac5242#32 :=
    (x25519Loaded_readWord hload (i := 509) (by decide)).trans (by decide)
  have h5 : (sh.imems.get 0).readWord ((0x07f8#32 : BitVec 32).extractLsb' 2 10) = 0x6c6c8938#32 :=
    (x25519Loaded_readWord hload (i := 510) (by decide)).trans (by decide)
  have h6 : (sh.imems.get 0).readWord ((0x07fc#32 : BitVec 32).extractLsb' 2 10) = 0x41770615#32 :=
    (x25519Loaded_readWord hload (i := 511) (by decide)).trans (by decide)
  have h7 : (sh.imems.get 0).readWord ((0x0800#32 : BitVec 32).extractLsb' 2 10) = 0x276508b2#32 :=
    (x25519Loaded_readWord hload (i := 512) (by decide)).trans (by decide)
  simp only [show (0x07e4#32 : BitVec 32) + 4#32 = 0x07e8#32 from rfl,
    show (0x07e8#32 : BitVec 32) + 4#32 = 0x07ec#32 from rfl,
    show (0x07ec#32 : BitVec 32) + 4#32 = 0x07f0#32 from rfl,
    show (0x07f0#32 : BitVec 32) + 4#32 = 0x07f4#32 from rfl,
    show (0x07f4#32 : BitVec 32) + 4#32 = 0x07f8#32 from rfl,
    show (0x07f8#32 : BitVec 32) + 4#32 = 0x07fc#32 from rfl,
    show (0x07fc#32 : BitVec 32) + 4#32 = 0x0800#32 from rfl,
    h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## 2. Exact Constant-Time PC Traces -/

def sgInitPCs : List (BitVec 32) :=
  [0x07ca#32, 0x07cc#32, 0x07ce#32, 0x07d0#32, 0x07d2#32] ++ copyWPCs 8 ++
  [0x07d4#32, 0x07d6#32, 0x07d8#32] ++ zeroWPCs 28 ++
  [0x07da#32, 0x07dc#32] ++ initPPCs ++
  [0x07de#32, 0x07e0#32, 0x0804#32, 0x0806#32, 0x0808#32] ++ copyWPCs 8 ++
  [0x080a#32, 0x080c#32, 0x080e#32]

def sgIterFullPCs : List (BitVec 32) :=
  [0x0810#32, 0x0812#32, 0x0814#32, 0x081a#32, 0x081c#32, 0x081e#32, 0x0820#32] ++
  divstepsNPCs 30 ++
  [0x0822#32, 0x0824#32, 0x0828#32, 0x082a#32, 0x082c#32, 0x082e#32] ++ sgUpdateFgPCs ++
  [0x0830#32, 0x0832#32] ++ sgUpdateDePCs ++
  [0x0834#32, 0x0838#32, 0x083a#32, 0x083c#32, 0x083e#32] ++ sgUpdateFgPCs ++
  [0x0840#32, 0x0842#32] ++ sgUpdateDePCs ++
  [0x0844#32, 0x0846#32, 0x0848#32, 0x084a#32] ++ copyWPCs 9 ++
  [0x084c#32, 0x084e#32, 0x0850#32, 0x0852#32] ++ copyWPCs 8 ++
  [0x0854#32]

def sgIterLastPCs : List (BitVec 32) :=
  [0x0810#32, 0x0812#32, 0x0814#32, 0x0818#32, 0x081a#32, 0x081c#32, 0x081e#32, 0x0820#32] ++
  divstepsNPCs 20 ++
  [0x0822#32, 0x0824#32, 0x082c#32, 0x082e#32] ++ sgUpdateFgPCs ++
  [0x0830#32, 0x0832#32] ++ sgUpdateDePCs ++
  [0x0834#32]

def sgLoopFullPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => sgIterFullPCs ++ sgLoopFullPCs k

def popX2LoopPCs : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => [0x0876#32, 0x0878#32, 0x087a#32, 0x087c#32, 0x087e#32] ++ popX2LoopPCs k

def sgDonePCs : List (BitVec 32) :=
  [0x0856#32, 0x0858#32] ++ feFreezePCs ++
  [0x085a#32, 0x085c#32] ++ initPPCs ++
  [0x085e#32, 0x0860#32, 0x0862#32] ++ feAddsubPCs ++
  [0x0864#32, 0x0866#32] ++ push8X18PCs ++
  [0x0868#32, 0x086a#32, 0x086c#32, 0x086e#32] ++ feFreezeCmovPCs ++
  [0x0870#32, 0x0872#32, 0x0874#32] ++ popX2LoopPCs 8 ++
  [0x0880#32, 0x0882#32, 0x0884#32, 0x0886#32] ++ feMulPCs ++
  [0x0888#32, 0x088a#32] ++ feFreezePCs

def safeGcdDriverPCs : List (BitVec 32) :=
  sgInitPCs ++ sgLoopFullPCs 19 ++ sgIterLastPCs ++ sgDonePCs

/-! ## 3. SafeGCD Loop Invariant, Init & Full Round Proofs -/

private def SgLoopInv (d f g : Int) (M : DivstepMat) (c : BioCoreState)
    (sh : BioSharedState) : Prop :=
  x25519Loaded sh ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.regs.X2 = 0x0f30#32 ∧ (sh.fifos.get 2).entries = [] ∧
  d = -(2 * ((sh.imems.get 0).readWord 999#10).toInt + 1) ∧
  limbs9Signed (readWords (sh.imems.get 0) 0x0f78#32 9) = f ∧
  limbs9Signed (readWords (sh.imems.get 0) 0x0f30#32 9) = g ∧
  limbs32Val (readWords (sh.imems.get 0) 0x0fa0#32 8) < 7 * 2 ^ 253 ∧
  limbs32Val (readWords (sh.imems.get 0) 0x0fc0#32 8) < 7 * 2 ^ 253 ∧
  (limbs32Val (readWords (sh.imems.get 0) 0x0fa0#32 8) : Int) % p25519 =
    (M.v * inv2_590 : Int) % p25519 ∧
  (limbs32Val (readWords (sh.imems.get 0) 0x0fc0#32 8) : Int) % p25519 =
    (M.r * inv2_590 : Int) % p25519

private theorem divsteps_n_spec_of {c : BioCoreState} {sh : BioSharedState} {n : Nat}
    {d f g d' f' g' : Int} {M : DivstepMat}
    (hiter : divstep2Iter n d f g = (d', f', g', M))
    (hn0 : 0 < n) (hn30 : n ≤ 30)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0dbc#32) (hcnt : c.regs.X7 = BitVec.ofNat 32 n)
    (hmB : -2 ^ 27 ≤ c.regs.X10.toInt ∧ c.regs.X10.toInt ≤ 2 ^ 27)
    (hdEq : d = -(2 * c.regs.X10.toInt + 1)) (hfOdd : f % 2 = 1)
    (hfMod : (c.regs.X11.toNat : Int) % (2 ^ (n + 1) : Int) = f % (2 ^ (n + 1) : Int))
    (hgMod : (c.regs.X12.toNat : Int) % (2 ^ (n + 1) : Int) = g % (2 ^ (n + 1) : Int)) :
    ∃ c',
      BioExecPCs (divstepsNPCs n) c sh c' sh ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = c.regs.X1 &&& ~~~1#32 ∧
      c'.regs.X1 = c.regs.X1 ∧ c'.regs.X2 = c.regs.X2 ∧
      c'.gpioMask = c.gpioMask ∧ c'.eventMask = c.eventMask ∧
      d' = -(2 * c'.regs.X10.toInt + 1) ∧
      c'.regs.X8.toInt = M.u ∧ c'.regs.X9.toInt = M.v ∧
      c'.regs.X5.toInt = M.q ∧ c'.regs.X6.toInt = M.r ∧
      c'.regs.X8.toInt.natAbs + c'.regs.X9.toInt.natAbs ≤ 2 ^ n ∧
      c'.regs.X5.toInt.natAbs + c'.regs.X6.toInt.natAbs ≤ 2 ^ n := by
  have h := divsteps_n_spec hn0 hn30 hload hnt hnp hpc hcnt hmB hdEq hfOdd hfMod hgMod
  rw [hiter] at h
  rcases h with ⟨c', hex, hnt', hnp', hpc', hx1, hx2, hgm, hem, hd', _, _, hu, hv, hq, hr, huv, hqr⟩
  exact ⟨c', hex, hnt', hnp', hpc', hx1, hx2, hgm, hem, hd', hu, hv, hq, hr, huv, hqr⟩

private theorem bioExecPCs_nop_07de {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x07de#32) :
    BioExecPCs [0x07de#32] c sh { c with pc := 0x07e0#32 } sh := by
  have hchk : (match x25519DecodeAt 0x07de with
      | some d => bioWellFormedInstr d && (d.size == 2) &&
          (match d.instr.op with | .ADDI .x0 .x0 (.int64 0) => true | _ => false)
      | none => false) = true := by decide
  cases hd : x25519DecodeAt 0x07de with
  | none =>
    rw [hd] at hchk
    cases hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hwf, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | ADDI rd rs1 ce =>
      rw [hop] at hopm
      cases rd <;> try cases hopm
      cases rs1 <;> try cases hopm
      cases ce with
      | int64 v =>
        by_cases hv : v = 0
        · subst hv
          have hstep : ∀ env : BioCoreEnv,
              stepCore 0 c sh env = ({ c with pc := 0x07e0#32 }, sh, .stepped) := by
            intro env
            have hbd : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
                (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some d := by
              rw [hpc, bioDecode_x25519 (pc := 0x07de) hload (by decide) (by decide)
                (Or.inl (by decide))]
              exact hd
            rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hbd hwf, hop]
            unfold stepCoreCleanOp
            rw [show checkArchReadBlock c sh (.ADDI .x0 .x0 (.int64 0)) = none from rfl,
              show archFifoRdMask (.ADDI .x0 .x0 (.int64 0)) = 0#4 from rfl,
              show popMaskedFifos sh 0#4 = sh from rfl]
            unfold execBioDatapathOp
            dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg,
              evalBioEffects, opArchRd, bioDestReg]
            rw [hpc, hsz]
            simp only [show isFenceOp (.ADDI .x0 .x0 (.int64 0)) = false from rfl,
              show (Kraken.RISCV.Reg.x0 == Kraken.RISCV.Reg.x0) = true from rfl,
              ↓reduceIte, Option.map_none]
            rfl
          simpa [hpc] using BioExecPCs.single hstep
        · simp [hv] at hopm
      | _ => cases hopm
    | _ =>
      rw [hop] at hopm
      cases hopm

private theorem exec_sl_call {c : BioCoreState} {sh : BioSharedState}
    (n pc pcJ : Nat) (ops : List (Nat × MiniOp × Nat))
    (ofs : Int64) (sz : Nat) (link tgt : BitVec 32)
    (hdec : decodeSLBlock pc n = some ops)
    (hchk : checkJalAt pcJ .x1 ofs sz = true)
    (hlink : BitVec.ofNat 32 pcJ + BitVec.ofNat 32 sz = link)
    (htgt : (BitVec.ofNat 32 pcJ + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hpcJ : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcJ) :
    ∃ c2 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcJ]) c sh c2 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧ c2.pc = tgt ∧ c2.regs.X1 = link ∧
      c2 = { setSReg (evalSLBlock ops c sh).1 .x1 link with pc := tgt } ∧
      sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  rcases hev : evalSLBlock ops c sh with ⟨c1, sh1⟩
  rw [hev] at hex0 hld0 hfr0 hnt0 hnp0 hpcJ
  have hexJ := bioExecPCs_jal_tgt pcJ .x1 ofs sz link tgt hchk hlink htgt hld0 hnt0 hnp0 hpcJ
  refine ⟨_, sh1, hex0.trans hexJ, hld0, hfr0, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simpa [setSReg] using hnt0
  · simpa [setSReg] using hnp0

private def brCond (kind : Nat) (a b : BitVec 32) : Bool :=
  match kind with
  | 0 => a == b
  | 1 => a != b
  | _ => a.slt b

private theorem exec_sl_branch {c : BioCoreState} {sh : BioSharedState}
    (n pc pcB kind : Nat) (ops : List (Nat × MiniOp × Nat)) (rs1 rs2 : Kraken.RISCV.Reg)
    (ofs : Int64) (sz : Nat) (tgt fall : BitVec 32) (taken : Bool)
    (hdec : decodeSLBlock pc n = some ops)
    (hchk : checkBranchAt pcB kind rs1 rs2 ofs sz = true)
    (htgt : (BitVec.ofNat 32 pcB + ofs.toBitVec.setWidth 32) &&& ~~~1#32 = tgt)
    (hfall : BitVec.ofNat 32 pcB + BitVec.ofNat 32 sz = fall)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 pc) (hpre : SLBlockPre ops c sh)
    (hpcB : (evalSLBlock ops c sh).1.pc = BitVec.ofNat 32 pcB)
    (htk : brCond kind (getSReg (evalSLBlock ops c sh).1 rs1)
        (getSReg (evalSLBlock ops c sh).1 rs2) = taken) :
    ∃ c2 sh1,
      BioExecPCs (ops.map (fun t => BitVec.ofNat 32 t.1) ++ [BitVec.ofNat 32 pcB]) c sh c2 sh1 ∧
      x25519Loaded sh1 ∧ BioNonFifoFrame sh sh1 ∧
      c2.trapped = false ∧ c2.pendingWb = none ∧
      c2.pc = (if taken then tgt else fall) ∧
      c2 = { (evalSLBlock ops c sh).1 with pc := if taken then tgt else fall } ∧
      sh1 = (evalSLBlock ops c sh).2 := by
  obtain ⟨hex0, hld0, hfr0, hnt0, hnp0⟩ :=
    bioExecPCs_of_slBlock n pc ops c sh hdec hload hnt hnp hpc hpre
  rcases hev : evalSLBlock ops c sh with ⟨c1, sh1⟩
  rw [hev] at hex0 hld0 hfr0 hnt0 hnp0 hpcB htk
  rcases kind with _ | _ | k
  · have hexB := bioExecPCs_branch_tgt pcB 0 rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [brCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩
  · have hexB := bioExecPCs_branch_tgt pcB 1 rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [brCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩
  · have hexB := bioExecPCs_branch_tgt pcB (k + 2) rs1 rs2 ofs sz tgt fall hchk htgt hfall
      hld0 hnt0 hnp0 hpcB
    simp only [brCond] at hexB htk
    rw [htk] at hexB
    exact ⟨_, sh1, hex0.trans hexB, hld0, hfr0, hnt0, hnp0, rfl, rfl, rfl⟩

private noncomputable def sgI0Ops : List (Nat × MiniOp × Nat) :=
  [(0x07ca, .imm .addi .x2 .x2 (-16), 2), (0x07cc, .imm .addi .x10 .x2 48, 2),
   (0x07ce, .bin .add .x11 .x0 .x2, 2), (0x07d0, .imm .addi .x12 .x0 8, 2)]
private noncomputable def sgI1Ops : List (Nat × MiniOp × Nat) :=
  [(0x07d4, .imm .addi .x10 .x2 32, 2), (0x07d6, .imm .addi .x11 .x0 28, 2)]
private noncomputable def sgI2Ops : List (Nat × MiniOp × Nat) :=
  [(0x07da, .imm .addi .x10 .x2 72, 2)]
private noncomputable def sgI3Ops : List (Nat × MiniOp × Nat) :=
  [(0x0804, .imm .addi .x11 .x2 144, 2), (0x0806, .imm .addi .x12 .x0 8, 2)]
private noncomputable def sgI4Ops : List (Nat × MiniOp × Nat) :=
  [(0x080a, .imm .addi .x13 .x0 (-1), 2), (0x080c, .sw .x13 .x2 108, 2),
   (0x080e, .imm .addi .x27 .x0 20, 2)]

private theorem sgI0_dec : decodeSLBlock 0x07ca 4 = some sgI0Ops := by decide
private theorem sgI1_dec : decodeSLBlock 0x07d4 2 = some sgI1Ops := by decide
private theorem sgI2_dec : decodeSLBlock 0x07da 1 = some sgI2Ops := by decide
private theorem sgI3_dec : decodeSLBlock 0x0804 2 = some sgI3Ops := by decide
private theorem sgI4_dec : decodeSLBlock 0x080a 3 = some sgI4Ops := by decide

private theorem sg_init_spec {c : BioCoreState} {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x07ca#32) (hsp : c.regs.X2 = 0x0f40#32)
    (hf2 : (sh.fifos.get 2).entries = []) :
    let z := limbs32Val (readWords (sh.imems.get 0) 0x0f60#32 8)
    ∃ c' sh',
      BioExecPCs sgInitPCs c sh c' sh' ∧
      SgLoopInv 1 p25519 (z : Int) .id c' sh' ∧ BioFullFrame sh sh' ∧
      c'.pc = 0x0810#32 ∧ c'.eventMask = 20#32 := by
  intro z
  -- 1. 0x07ca..0x07d2 -> copy_w(0x0f60, 0x0f30, 8)
  obtain ⟨c0, sh0, hex0j, hld0, _, hnt0, hnp0, hpc0, hra0, hc0, hsh0⟩ :=
    exec_sl_call 4 0x07ca 0x07d2 sgI0Ops (-1604) 2 0x07d4#32 0x018e#32 sgI0_dec
      (by decide) rfl rfl hload hnt hnp hpc ⟨trivial, trivial, trivial, trivial, trivial⟩
      (by dsimp [sgI0Ops, evalSLBlock, execMini, setSReg]; rw [hpc]; decide)
  rw [show (evalSLBlock sgI0Ops c sh).2 = sh from rfl] at hsh0
  subst sh0
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, hag1, hrw1⟩ :=
    copy_w_spec (src := 0x0f60#32) (dst := 0x0f30#32) (n := 8) hld0 hnt0 hnp0 hpc0
      (by
        rw [hc0]
        dsimp [sgI0Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp]
        decide)
      (by
        rw [hc0]
        dsimp [sgI0Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp]
        decide)
      (by
        rw [hc0]
        dsimp [sgI0Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hex01 := hex0j.trans hex1
  have hpc1' : c1.pc = 0x07d4#32 := by
    rw [hpc1, hra0]
    decide
  have hsp1' : c1.regs.X2 = 0x0f30#32 := by
    rw [hsp1, hc0]
    dsimp [sgI0Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp]
    decide
  -- 2. 0x07d4..0x07d8 -> zero_w(0x0f50, 28)
  obtain ⟨c2a, sh2a, hex2j, hld2a, _, hnt2a, hnp2a, hpc2a, hra2a, hc2a, hsh2a⟩ :=
    exec_sl_call 2 0x07d4 0x07d8 sgI1Ops 220 2 0x07da#32 0x08b4#32 sgI1_dec
      (by decide) rfl rfl hld1 hnt1 hnp1 hpc1' ⟨trivial, trivial, trivial⟩
      (by dsimp [sgI1Ops, evalSLBlock, execMini, setSReg]; rw [hpc1']; decide)
  rw [show (evalSLBlock sgI1Ops c1 sh1).2 = sh1 from rfl] at hsh2a
  subst sh2a
  obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, _, hsp2, _, _, hag2, hrw2⟩ :=
    zero_w_spec (dst := 0x0f50#32) (n := 28) hld2a hnt2a hnp2a hpc2a
      (by
        rw [hc2a]
        dsimp [sgI1Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp1']
        decide)
      (by
        rw [hc2a]
        dsimp [sgI1Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        decide)
      (by decide) (by decide) (by decide) (by decide)
  have hex02 := (hex01.trans hex2j).trans hex2
  have hpc2' : c2.pc = 0x07da#32 := by
    rw [hpc2, hra2a]
    decide
  have hsp2' : c2.regs.X2 = 0x0f30#32 := by
    rw [hsp2, hc2a]
    simpa [sgI1Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp1'
  -- 3. 0x07da..0x07dc -> init_p(0x0f78)
  obtain ⟨c3a, sh3a, hex3j, hld3a, _, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    exec_sl_call 1 0x07da 0x07dc sgI2Ops 194 2 0x07de#32 0x089e#32 sgI2_dec
      (by decide) rfl rfl hld2 hnt2 hnp2 hpc2' ⟨trivial, trivial⟩
      (by dsimp [sgI2Ops, evalSLBlock, execMini, setSReg]; rw [hpc2']; decide)
  rw [show (evalSLBlock sgI2Ops c2 sh2).2 = sh2 from rfl] at hsh3a
  subst sh3a
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, _, _, hag3, hrw3⟩ :=
    init_p_spec (dst := 0x0f78#32) hld3a hnt3a hnp3a hpc3a
      (by
        rw [hc3a]
        dsimp [sgI2Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp2']
        decide)
      (by decide) (by decide) (by decide)
  have hex03 := (hex02.trans hex3j).trans hex3
  have hpc3' : c3.pc = 0x07de#32 := by
    rw [hpc3, hra3a]
    decide
  have hsp3' : c3.regs.X2 = 0x0f30#32 := by
    rw [hsp3, hc3a]
    simpa [sgI2Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp2'
  -- 4. 0x07de (nop) + 0x07e0 (jal a0, 0x0804) + 0x0804..0x0808 -> copy_w(0x07e4, 0x0fc0, 8)
  have hex3n := (hex03.trans (bioExecPCs_nop_07de hld3 hnt3 hnp3 hpc3')).trans
    (bioExecPCs_jal_tgt 0x07e0 .x10 36 4 0x07e4#32 0x0804#32 (by decide) rfl rfl hld3 hnt3 hnp3 rfl)
  let c3b : BioCoreState :=
    { setSReg { c3 with pc := 0x07e0#32 } .x10 0x07e4#32 with pc := 0x0804#32 }
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    exec_sl_call (c := c3b) 2 0x0804 0x0808 sgI3Ops (-1658) 2 0x080a#32 0x018e#32 sgI3_dec
      (by decide) rfl rfl hld3 (by simpa [c3b, setSReg] using hnt3)
      (by simpa [c3b, setSReg] using hnp3) rfl ⟨trivial, trivial, trivial⟩
      (by dsimp [c3b, sgI3Ops, evalSLBlock, execMini, setSReg])
  rw [show (evalSLBlock sgI3Ops c3b sh3).2 = sh3 from rfl] at hsh4a
  subst sh4a
  obtain ⟨c4, sh4, hex4, hld4, hfr4, hnt4, hnp4, hpc4, _, hsp4, _, _, hag4, hrw4⟩ :=
    copy_w_spec (src := 0x07e4#32) (dst := 0x0fc0#32) (n := 8) hld4a hnt4a hnp4a hpc4a
      (by rw [hc4a]; rfl)
      (by
        rw [hc4a]
        dsimp [c3b, sgI3Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        rw [hsp3']
        decide)
      (by
        rw [hc4a]
        dsimp [c3b, sgI3Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp,
          BioRegs.set, BioRegs.get]
        decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hex04 := (hex3n.trans hex4j).trans hex4
  have hpc4' : c4.pc = 0x080a#32 := by
    rw [hpc4, hra4a]
    decide
  have hsp4' : c4.regs.X2 = 0x0f30#32 := by
    rw [hsp4, hc4a]
    simpa [c3b, sgI3Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp3'
  -- 5. 0x080a..0x080e (3 insns: li a3, -1; sw a3, 108(sp); li x27, 20)
  have hpre5 : SLBlockPre sgI4Ops c4 sh4 := by
    dsimp only [sgI4Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp4']
    exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial⟩
  obtain ⟨hex5, hld5, hfr5, hnt5, hnp5⟩ :=
    bioExecPCs_of_slBlock 3 0x080a sgI4Ops c4 sh4 sgI4_dec hld4 hnt4 hnp4 hpc4' hpre5
  dsimp only [sgI4Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get, List.map] at hex5 hld5 hfr5 hnt5 hnp5
  simp only [hsp4', hpc4'] at hex5 hld5 hfr5 hnt5 hnp5
  have hexAll := hex04.trans hex5
  have hffAll : BioFullFrame sh sh4 := hfr1.trans (hfr2.trans (hfr3.trans hfr4))
  -- Check memory contents after step 5 (write at 0x0f9c = word 999)
  have hidx999 : ((0x0f30#32 + (Int64.toBitVec 108).setWidth 32).extractLsb' 2 10) = 999#10 := by
    decide
  have hm1v : (0#32 + (Int64.toBitVec (-1)).setWidth 32) = 0xffffffff#32 := by decide
  rw [hidx999, hm1v] at hex5 hld5 hfr5 hexAll
  have hm999 : (((sh4.imems.get 0).writeWord 999#10 0xffffffff#32).readWord 999#10) =
      0xffffffff#32 := by simp [WordMem.readWord_writeWord_same]
  have hag5 : imemAgreeOutside (sh4.imems.get 0)
      ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 999 1000 :=
    imemAgreeOutside_writeWord (by decide) (by decide) 0xffffffff#32
  have hg_lo : readWords ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 0x0f30#32 8 =
      readWords (sh.imems.get 0) 0x0f60#32 8 := by
    rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)]
    exact hrw1
  have hg_hi : ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32).readWord 980#10 = 0#32 := by
    rw [hag5 980#10 (by decide), hag4 980#10 (by decide), hag3 980#10 (by decide)]
    have h0 := readWords_getElem (sh2.imems.get 0) 0x0f50#32 28 0 (by decide) (by decide)
    simp only [hrw2] at h0
    exact h0.symm
  have hf_lo : readWords ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 0x0f78#32 8 =
      p25519Words := by
    rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide)]
    exact hrw3
  have hf_hi : ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32).readWord 998#10 = 0#32 := by
    rw [hag5 998#10 (by decide), hag4 998#10 (by decide), hag3 998#10 (by decide)]
    have h18 := readWords_getElem (sh2.imems.get 0) 0x0f50#32 28 18 (by decide) (by decide)
    simp only [hrw2] at h18
    exact h18.symm
  have hd_eq : readWords ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 0x0fa0#32 8 =
      List.replicate 8 0#32 := by
    rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide)]
    have hs := readWords_append (sh2.imems.get 0) 0x0f50#32 20 8 (by decide)
    rw [hrw2] at hs
    have := congrArg (List.drop 20) hs
    simp only [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
      show (0x0f50#32 : BitVec 32) + BitVec.ofNat 32 (4 * 20) = 0x0fa0#32 from rfl] at this
    exact this.symm
  have he_eq : readWords ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 0x0fc0#32 8 =
      inv2_590Words := by
    rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide), hrw4]
    exact readWords_e0_eq hld3
  refine ⟨_, _, by simpa [sgInitPCs, sgI0Ops, sgI1Ops, sgI2Ops, sgI3Ops, List.append_assoc]
      using hexAll, ?_, ?_, ?_, ?_⟩
  · refine ⟨hld5, hnt5, hnp5, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Vec4.get_set_same, hffAll.1] using hf2
    · simp only [Vec4.get_set_same, hm999]
      decide
    · have hf9 : readWords ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 0x0f78#32 9 =
          p25519Words ++ [0#32] := by
        rw [readWords_append _ 0x0f78#32 8 1 (by decide), hf_lo]
        simp only [readWords, show (0x0f78#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0f98#32
          from rfl, show (0x0f98#32 : BitVec 32).extractLsb' 2 10 = 998#10 from rfl, hf_hi]
      simp only [Vec4.get_set_same, hf9, limbs9Signed_append_zero p25519Words rfl,
        limbs32Val_p25519Words]
    · have hg9 : readWords ((sh4.imems.get 0).writeWord 999#10 0xffffffff#32) 0x0f30#32 9 =
          readWords (sh.imems.get 0) 0x0f60#32 8 ++ [0#32] := by
        rw [readWords_append _ 0x0f30#32 8 1 (by decide), hg_lo]
        simp only [readWords, show (0x0f30#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0f50#32
          from rfl, show (0x0f50#32 : BitVec 32).extractLsb' 2 10 = 980#10 from rfl, hg_hi]
      simp only [Vec4.get_set_same, hg9, limbs9Signed_append_zero _ (readWords_length _ _ _)]
      rfl
    · simp only [Vec4.get_set_same, hd_eq, show limbs32Val (List.replicate 8 0#32) = 0 from rfl]
      omega
    · simp only [Vec4.get_set_same, he_eq, limbs32Val_inv2_590Words, inv2_590]
      omega
    · simp only [Vec4.get_set_same, hd_eq, show limbs32Val (List.replicate 8 0#32) = 0 from rfl,
        DivstepMat.id]
      simp
    · simp only [Vec4.get_set_same, he_eq, limbs32Val_inv2_590Words, DivstepMat.id]
      simp
  · exact hffAll.trans ⟨rfl, hfr5⟩
  · rfl
  · rfl

/-! ## 4. SafeGCD Loop Rounds (19 Full 30-Step Rounds + 20th 20-Step Round) -/

private noncomputable def sgL0Ops : List (Nat × MiniOp × Nat) :=
  [(0x0810, .imm .addi .x27 .x27 (-1), 2), (0x0812, .imm .addi .x7 .x0 30, 2)]
private noncomputable def sgL0bOps : List (Nat × MiniOp × Nat) :=
  [(0x0818, .imm .addi .x7 .x0 20, 2)]
private noncomputable def sgL1Ops : List (Nat × MiniOp × Nat) :=
  [(0x081a, .lw .x10 .x2 108, 2), (0x081c, .lw .x11 .x2 72, 2), (0x081e, .lw .x12 .x2 0, 2)]
private noncomputable def sgL2Ops : List (Nat × MiniOp × Nat) :=
  [(0x0822, .sw .x10 .x2 108, 2)]
private noncomputable def sgL3Ops : List (Nat × MiniOp × Nat) :=
  [(0x0828, .fifoPush 2 .x5, 2), (0x082a, .fifoPush 2 .x6, 2), (0x082c, .imm .addi .x10 .x2 36, 2)]
private noncomputable def sgL3bOps : List (Nat × MiniOp × Nat) :=
  [(0x082c, .imm .addi .x10 .x2 36, 2)]
private noncomputable def sgL4Ops : List (Nat × MiniOp × Nat) :=
  [(0x0830, .imm .addi .x10 .x2 176, 2)]
private noncomputable def sgL5Ops : List (Nat × MiniOp × Nat) :=
  [(0x0838, .fifoPop .x8 2, 2), (0x083a, .fifoPop .x9 2, 2), (0x083c, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def sgL6Ops : List (Nat × MiniOp × Nat) :=
  [(0x0840, .imm .addi .x10 .x2 144, 2)]
private noncomputable def sgL7Ops : List (Nat × MiniOp × Nat) :=
  [(0x0844, .imm .addi .x10 .x2 36, 2), (0x0846, .imm .addi .x11 .x2 72, 2),
   (0x0848, .imm .addi .x12 .x0 9, 2)]
private noncomputable def sgL8Ops : List (Nat × MiniOp × Nat) :=
  [(0x084c, .imm .addi .x10 .x2 176, 2), (0x084e, .imm .addi .x11 .x2 112, 2),
   (0x0850, .imm .addi .x12 .x0 8, 2)]

private theorem sgL0_dec : decodeSLBlock 0x0810 2 = some sgL0Ops := by decide
private theorem sgL0b_dec : decodeSLBlock 0x0818 1 = some sgL0bOps := by decide
private theorem sgL1_dec : decodeSLBlock 0x081a 3 = some sgL1Ops := by decide
private theorem sgL2_dec : decodeSLBlock 0x0822 1 = some sgL2Ops := by decide
private theorem sgL3_dec : decodeSLBlock 0x0828 3 = some sgL3Ops := by decide
private theorem sgL3b_dec : decodeSLBlock 0x082c 1 = some sgL3bOps := by decide
private theorem sgL4_dec : decodeSLBlock 0x0830 1 = some sgL4Ops := by decide
private theorem sgL5_dec : decodeSLBlock 0x0838 3 = some sgL5Ops := by decide
private theorem sgL6_dec : decodeSLBlock 0x0840 1 = some sgL6Ops := by decide
private theorem sgL7_dec : decodeSLBlock 0x0844 3 = some sgL7Ops := by decide
private theorem sgL8_dec : decodeSLBlock 0x084c 3 = some sgL8Ops := by decide

private theorem evalSL_sgL0 (c : BioCoreState) (sh : BioSharedState) :
    let r := evalSLBlock sgL0Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧ r.1.regs.X7 = 30#32 ∧
    r.1.eventMask = c.eventMask + (Int64.toBitVec (-1)).setWidth 32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [sgL0Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, rfl, rfl⟩

private theorem evalSL_sgL0b (c : BioCoreState) (sh : BioSharedState) :
    let r := evalSLBlock sgL0bOps c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧ r.1.regs.X7 = 20#32 ∧
    r.1.eventMask = c.eventMask ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [sgL0bOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  exact ⟨rfl, rfl, by decide, rfl, rfl⟩

private theorem evalSL_sgL1 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgL1Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X7 = c.regs.X7 ∧
    r.1.regs.X10 = (sh.imems.get 0).readWord 999#10 ∧
    r.1.regs.X11 = (sh.imems.get 0).readWord 990#10 ∧
    r.1.regs.X12 = (sh.imems.get 0).readWord 972#10 ∧
    r.1.eventMask = c.eventMask ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL1Ops, evalSLBlock, execMini, setSReg, getSReg, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, rfl,
    by rw [show ((0x0f30#32 + (Int64.toBitVec 108).setWidth 32).extractLsb' 2 10) =
      999#10 from by decide],
    by rw [show ((0x0f30#32 + (Int64.toBitVec 72).setWidth 32).extractLsb' 2 10) =
      990#10 from by decide],
    by rw [show ((0x0f30#32 + (Int64.toBitVec 0).setWidth 32).extractLsb' 2 10) =
      972#10 from by decide],
    rfl, rfl⟩

private theorem evalSL_sgL2 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgL2Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs = c.regs ∧ r.1.eventMask = c.eventMask ∧
    r.2.imems.get 0 = (sh.imems.get 0).writeWord 999#10 c.regs.X10 ∧ r.2.fifos = sh.fifos := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  dsimp only [sgL2Ops, evalSLBlock, execMini, getSReg, BioRegs.get]
  rw [Vec4.get_set_same, show ((0x0f30#32 + (Int64.toBitVec 108).setWidth 32).extractLsb' 2 10) =
    999#10 from by decide]

private theorem evalSL_sgL3 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32)
    (hf2 : (sh.fifos.get 2).entries = []) :
    let r := evalSLBlock sgL3Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X8 = c.regs.X8 ∧
    r.1.regs.X9 = c.regs.X9 ∧ r.1.regs.X10 = 0x0f54#32 ∧ r.1.eventMask = c.eventMask ∧
    r.2.imems = sh.imems ∧ (r.2.fifos.get 2).entries = [c.regs.X5, c.regs.X6] ∧
    (∀ fid : FifoId, fid ≠ 2 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL3Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  refine ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl, ?_, ?_⟩
  · simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf2]
    simp
  · intro fid hne
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne)]

private theorem evalSL_sgL3b (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 =
  0x0f30#32) :
    let r := evalSLBlock sgL3bOps c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X8 = c.regs.X8 ∧
    r.1.regs.X9 = c.regs.X9 ∧ r.1.regs.X10 = 0x0f54#32 ∧ r.1.eventMask = c.eventMask ∧
    r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL3bOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩

private theorem evalSL_sgL4 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgL4Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X8 = c.regs.X8 ∧
    r.1.regs.X9 = c.regs.X9 ∧ r.1.regs.X10 = 0x0fe0#32 ∧ r.1.eventMask = c.eventMask ∧
    r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL4Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩

private theorem evalSL_sgL5 (c : BioCoreState) (sh : BioSharedState) {q r0 : BitVec 32}
    (hsp : c.regs.X2 = 0x0f30#32) (hf2 : (sh.fifos.get 2).entries = [q, r0]) :
    let res := evalSLBlock sgL5Ops c sh
    res.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ res.1.regs.X2 = 0x0f30#32 ∧
    res.1.regs.X8 = q ∧ res.1.regs.X9 = r0 ∧ res.1.regs.X10 = 0x0f30#32 ∧
    res.1.eventMask = c.eventMask ∧ res.2.imems = sh.imems ∧ (res.2.fifos.get 2).entries = [] ∧
    (∀ fid : FifoId, fid ≠ 2 → res.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL5Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, BioRegs.set, BioRegs.get]
  refine ⟨rfl, rfl, ?_, ?_, by decide, rfl, rfl, ?_, ?_⟩
  · simp only [BioFifo.pop, hf2]
  · simp only [BioFifo.pop, Vec4.get_set_same, hf2]
  · simp only [BioFifo.pop, Vec4.get_set_same, hf2]
  · intro fid hne
    rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne)]

private theorem evalSL_sgL6 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgL6Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X8 = c.regs.X8 ∧
    r.1.regs.X9 = c.regs.X9 ∧ r.1.regs.X10 = 0x0fc0#32 ∧ r.1.eventMask = c.eventMask ∧
    r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL6Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩

private theorem evalSL_sgL7 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgL7Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0f54#32 ∧
    r.1.regs.X11 = 0x0f78#32 ∧ r.1.regs.X12 = 9#32 ∧ r.1.eventMask = c.eventMask ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL7Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

private theorem evalSL_sgL8 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgL8Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0fe0#32 ∧
    r.1.regs.X11 = 0x0fa0#32 ∧ r.1.regs.X12 = 8#32 ∧ r.1.eventMask = c.eventMask ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgL8Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

private theorem bv32_dec_ofNat (rem : Nat) :
    BitVec.ofNat 32 (rem + 1) + (Int64.toBitVec (-1)).setWidth 32 = BitVec.ofNat 32 rem := by
  rw [show (Int64.toBitVec (-1)).setWidth 32 = 0xffffffff#32 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem bv32_ofNat_ne_zero {rem : Nat} (h0 : 0 < rem) (hhi : rem < 2 ^ 32) :
    BitVec.ofNat 32 rem ≠ 0#32 := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat] at this
  simp at this
  omega

private theorem sg_m_bound {d m : Int} {k : Nat} (hk : k ≤ 570)
    (hd : -((1 : Int).natAbs : Int) - 2 * (k : Int) ≤ d ∧
      d ≤ ((1 : Int).natAbs : Int) + 2 * (k : Int))
    (hm : d = -(2 * m + 1)) :
    -2 ^ 27 ≤ m ∧ m ≤ 2 ^ 27 := by omega

private theorem sg_fg_exact {x y : Int} {r : Nat} (hr : r < 2 ^ 30)
    (h : 2 ^ 30 * x + (r : Int) = 2 ^ 30 * y) : x = y := by omega

private theorem mul_mod_combine {a b u v c d e : Int} {p : Nat}
    (hc : c % p = (a * e) % p) (hd : d % p = (b * e) % p) :
    (u * c + v * d) % p = ((u * a + v * b) * e) % p := by
  have h1 : (u * c + v * d) % p = (u * (c % p) + v * (d % p)) % p := by
    rw [Int.add_emod, Int.mul_emod u c, Int.mul_emod v d,
      Int.add_emod (u * (c % p)), Int.mul_emod u (c % p), Int.mul_emod v (d % p),
      Int.emod_emod, Int.emod_emod]
  rw [h1, hc, hd]
  have h2 : (u * (a * e % p) + v * (b * e % p)) % p = (u * (a * e) + v * (b * e)) % p := by
    rw [Int.add_emod, Int.mul_emod u (a * e % p), Int.mul_emod v (b * e % p),
      Int.emod_emod, Int.emod_emod,
      Int.add_emod (u * (a * e)), Int.mul_emod u (a * e), Int.mul_emod v (b * e)]
  rw [h2, show u * (a * e) + v * (b * e) = (u * a + v * b) * e by grind]

private theorem sg_round_copy_tail {rem : Nat} {c6 : BioCoreState} {sh6 : BioSharedState}
    (hld6 : x25519Loaded sh6) (hnt6 : c6.trapped = false) (hnp6 : c6.pendingWb = none)
    (hpc6' : c6.pc = 0x0844#32) (hsp6 : c6.regs.X2 = 0x0f30#32)
    (hem6 : c6.eventMask = BitVec.ofNat 32 rem) :
    ∃ (c8 : BioCoreState) (sh8 : BioSharedState),
      BioExecPCs
        ((List.map (fun t => BitVec.ofNat 32 t.1) sgL7Ops ++ [0x084a#32]) ++ copyWPCs 9 ++
          (List.map (fun t => BitVec.ofNat 32 t.1) sgL8Ops ++ [0x0852#32]) ++ copyWPCs 8 ++
          [0x0854#32]) c6 sh6 { c8 with pc := 0x0810#32 } sh8 ∧
      x25519Loaded sh8 ∧ BioFullFrame sh6 sh8 ∧
      c8.trapped = false ∧ c8.pendingWb = none ∧
      c8.regs.X2 = 0x0f30#32 ∧ c8.eventMask = BitVec.ofNat 32 rem ∧
      (sh8.imems.get 0).readWord 999#10 = (sh6.imems.get 0).readWord 999#10 ∧
      readWords (sh8.imems.get 0) 0x0f78#32 9 = readWords (sh6.imems.get 0) 0x0f54#32 9 ∧
      readWords (sh8.imems.get 0) 0x0f30#32 9 = readWords (sh6.imems.get 0) 0x0f30#32 9 ∧
      readWords (sh8.imems.get 0) 0x0fa0#32 8 = readWords (sh6.imems.get 0) 0x0fe0#32 8 ∧
      readWords (sh8.imems.get 0) 0x0fc0#32 8 = readWords (sh6.imems.get 0) 0x0fc0#32 8 := by
  obtain ⟨h7pc, h7sp, h7a0, h7a1, h7a2, h7em, h7sh⟩ := evalSL_sgL7 c6 sh6 hsp6
  obtain ⟨c7a, sh7a, hex7j, hld7a, _, hnt7a, hnp7a, hpc7a, hra7a, hc7a, hsh7a⟩ :=
    exec_sl_call (c := c6) (sh := sh6) 3 0x0844 0x084a sgL7Ops (-1724) 2 0x084c#32 0x018e#32
      sgL7_dec (by decide) rfl rfl hld6 hnt6 hnp6 hpc6' ⟨trivial, trivial, trivial, trivial⟩
      (by rw [h7pc, hpc6']; decide)
  rw [h7sh] at hsh7a
  subst sh7a
  have hsp7a : c7a.regs.X2 = 0x0f30#32 := by rw [hc7a]; exact h7sp
  have hem7a : c7a.eventMask = BitVec.ofNat 32 rem := by rw [hc7a]; exact h7em.trans hem6
  obtain ⟨c7, sh7, hex7, hld7, hfr7, hnt7, hnp7, hpc7, _, hsp7, _, hem7, hag7, hrw7⟩ :=
    copy_w_spec (src := 0x0f54#32) (dst := 0x0f78#32) (n := 9) hld7a hnt7a hnp7a hpc7a
      (by rw [hc7a]; exact h7a0) (by rw [hc7a]; exact h7a1) (by rw [hc7a]; exact h7a2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc7' : c7.pc = 0x084c#32 := by rw [hpc7, hra7a]; decide
  rw [hsp7a] at hsp7
  rw [hem7a] at hem7
  obtain ⟨h8pc, h8sp, h8a0, h8a1, h8a2, h8em, h8sh⟩ := evalSL_sgL8 c7 sh7 hsp7
  obtain ⟨c8a, sh8a, hex8j, hld8a, _, hnt8a, hnp8a, hpc8a, hra8a, hc8a, hsh8a⟩ :=
    exec_sl_call (c := c7) (sh := sh7) 3 0x084c 0x0852 sgL8Ops (-1732) 2 0x0854#32 0x018e#32
      sgL8_dec (by decide) rfl rfl hld7 hnt7 hnp7 hpc7' ⟨trivial, trivial, trivial, trivial⟩
      (by rw [h8pc, hpc7']; decide)
  rw [h8sh] at hsh8a
  subst sh8a
  have hsp8a : c8a.regs.X2 = 0x0f30#32 := by rw [hc8a]; exact h8sp
  have hem8a : c8a.eventMask = BitVec.ofNat 32 rem := by rw [hc8a]; exact h8em.trans hem7
  obtain ⟨c8, sh8, hex8, hld8, hfr8, hnt8, hnp8, hpc8, _, hsp8, _, hem8, hag8, hrw8⟩ :=
    copy_w_spec (src := 0x0fe0#32) (dst := 0x0fa0#32) (n := 8) hld8a hnt8a hnp8a hpc8a
      (by rw [hc8a]; exact h8a0) (by rw [hc8a]; exact h8a1) (by rw [hc8a]; exact h8a2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc8' : c8.pc = 0x0854#32 := by rw [hpc8, hra8a]; decide
  rw [hsp8a] at hsp8
  rw [hem8a] at hem8
  have hexJ := bioExecPCs_jal_tgt (c := c8) (sh := sh8) 0x0854 .x0 (-68) 2 0x0856#32 0x0810#32
    (by decide) rfl rfl hld8 hnt8 hnp8 hpc8'
  refine ⟨c8, sh8, (hex7j.trans hex7).trans (hex8j.trans hex8) |>.trans hexJ,
    hld8, hfr7.trans hfr8, hnt8, hnp8, hsp8, hem8,
    by rw [hag8 999#10 (by decide), hag7 999#10 (by decide)],
    by rw [readWords_eq_of_agreeOutside hag8 (by decide) (by decide) (by decide), hrw7],
    by rw [readWords_eq_of_agreeOutside hag8 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag7 (by decide) (by decide) (by decide)],
    by rw [hrw8, readWords_eq_of_agreeOutside hag7 (by decide) (by decide) (by decide)],
    by rw [readWords_eq_of_agreeOutside hag8 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag7 (by decide) (by decide) (by decide)]⟩

private theorem sg_round_full_spec {z k rem : Nat} {d f g : Int} {M : DivstepMat}
    {c : BioCoreState} {sh : BioSharedState}
    (hz : z < p25519) (hk : k ≤ 540) (hrem0 : 0 < rem) (hrem19 : rem ≤ 19)
    (hiter : divstep2Iter k 1 p25519 (z : Int) = (d, f, g, M))
    (hinv : SgLoopInv d f g M c sh) (hpc : c.pc = 0x0810#32)
    (hcnt : c.eventMask = BitVec.ofNat 32 (rem + 1)) :
    ∃ c' sh' d' f' g' M',
      divstep2Iter (k + 30) 1 p25519 (z : Int) = (d', f', g', M') ∧
      BioExecPCs sgIterFullPCs c sh c' sh' ∧
      SgLoopInv d' f' g' M' c' sh' ∧ BioNonFifoFrame sh sh' ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
      c'.pc = 0x0810#32 ∧ c'.eventMask = BitVec.ofNat 32 rem := by
  rcases hinv with ⟨hld, hnt, hnp, hsp, hf2, hdEq, hfEq, hgEq, hdB, heB, hdM, heM⟩
  have hbd := divstep2Iter_bounds k 1 p25519 (z : Int) rfl (by unfold p25519; omega)
    (by unfold p25519 at hz; omega)
  rw [hiter] at hbd
  rcases hbd with ⟨hfOdd, hfBnd, hgBnd, hdBnd⟩
  suffices hgen : ∀ (n30 : Nat), n30 = 30 →
      ∃ c' sh' d' f' g' M',
        divstep2Iter (k + n30) 1 p25519 (z : Int) = (d', f', g', M') ∧
        BioExecPCs sgIterFullPCs c sh c' sh' ∧
        SgLoopInv d' f' g' M' c' sh' ∧ BioNonFifoFrame sh sh' ∧
        (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
        c'.pc = 0x0810#32 ∧ c'.eventMask = BitVec.ofNat 32 rem from hgen 30 rfl
  intro n30 hn30
  have hsi := divstep2_iter_invariant n30 d f g hfOdd
  have hadd := divstep2Iter_add k n30 1 p25519 (z : Int)
  rcases hiter30 : divstep2Iter n30 d f g with ⟨d', f', g', M30⟩
  rw [hiter30] at hsi
  have hstepApply := hsi.2.2
  rw [hiter] at hadd
  dsimp only at hadd
  rw [hiter30] at hadd
  -- 1. 0x0810..0x0814 (x27 -= 1, t2 = 30, bnez x27 -> 0x081a)
  have hremNe : BitVec.ofNat 32 rem ≠ 0#32 :=
    bv32_ofNat_ne_zero hrem0 (Nat.lt_of_le_of_lt hrem19 (by decide))
  obtain ⟨h0pc, h0sp, h0t2, h0em, h0sh⟩ := evalSL_sgL0 c sh
  have hem0_val : getSReg (evalSLBlock sgL0Ops c sh).1 .x27 = BitVec.ofNat 32 rem := by
    change (evalSLBlock sgL0Ops c sh).1.eventMask = _
    rw [h0em, hcnt]
    exact bv32_dec_ofNat rem
  obtain ⟨c0b, sh0b, hex0b, hld0, _, hnt0b, hnp0b, hpc0b, hc0b, hsh0b⟩ :=
    exec_sl_branch 2 0x0810 0x0814 1 sgL0Ops .x27 .x0 6 4 0x081a#32 0x0818#32 true sgL0_dec
      (by decide) rfl rfl hld hnt hnp hpc ⟨trivial, trivial, trivial⟩
      (by rw [h0pc, hpc]; decide)
      (by dsimp only [brCond]; rw [hem0_val]; simp only [getSReg, BioRegs.get, bne_iff_ne, ne_eq]
          exact hremNe)
  rw [h0sh] at hsh0b
  subst sh0b
  have hsp0b : c0b.regs.X2 = 0x0f30#32 := by
    rw [hc0b]
    exact h0sp.trans hsp
  have ht20b : c0b.regs.X7 = 30#32 := by
    rw [hc0b]
    exact h0t2
  have hem0b : c0b.eventMask = BitVec.ofNat 32 rem := by
    rw [hc0b]
    exact hem0_val
  -- 2. 0x081a..0x0820 (lw m, f0, g0 + jal divsteps_n)
  obtain ⟨h1pc, h1sp, h1t2, h1a0, h1a1, h1a2, h1em, h1sh⟩ := evalSL_sgL1 c0b sh hsp0b
  have hpre1 : SLBlockPre sgL1Ops c0b sh := by
    dsimp only [sgL1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg, BioRegs.set, BioRegs.get]
    rw [hsp0b]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, trivial⟩
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    exec_sl_call (c := c0b) 3 0x081a 0x0820 sgL1Ops 1436 2 0x0822#32 0x0dbc#32 sgL1_dec
      (by decide) rfl rfl hld0 hnt0b hnp0b hpc0b hpre1 (by rw [h1pc, hpc0b]; decide)
  rw [h1sh] at hsh1a
  subst sh1a
  have ha0_1 : c1a.regs.X10 = (sh.imems.get 0).readWord 999#10 := by
    rw [hc1a]
    exact h1a0
  have ha1_1 : c1a.regs.X11 = (sh.imems.get 0).readWord 990#10 := by
    rw [hc1a]
    exact h1a1
  have ha2_1 : c1a.regs.X12 = (sh.imems.get 0).readWord 972#10 := by
    rw [hc1a]
    exact h1a2
  have ht2_1 : c1a.regs.X7 = 30#32 := by
    rw [hc1a]
    exact h1t2.trans ht20b
  have hsp_1 : c1a.regs.X2 = 0x0f30#32 := by
    rw [hc1a]
    exact h1sp
  have hem_1 : c1a.eventMask = BitVec.ofNat 32 rem := by
    rw [hc1a]
    exact h1em.trans hem0b
  have hfMod : (c1a.regs.X11.toNat : Int) % (2 ^ (n30 + 1) : Int) = f % (2 ^ (n30 + 1) : Int) := by
    rw [← hfEq, ← limbs9Signed_head_mod _ (readWords_length _ _ _) (by rw [hn30]; decide), ha1_1]
    rfl
  have hgMod : (c1a.regs.X12.toNat : Int) % (2 ^ (n30 + 1) : Int) = g % (2 ^ (n30 + 1) : Int) := by
    rw [← hgEq, ← limbs9Signed_head_mod _ (readWords_length _ _ _) (by rw [hn30]; decide), ha2_1]
    rfl
  obtain ⟨c1, hex1, hnt1, hnp1, hpc1, _, hsp1, _, hem1, hd1', hu1, hv1, hq1, hr1, huvB1, hqrB1⟩ :=
    divsteps_n_spec_of hiter30 (by rw [hn30]; decide) (by rw [hn30]; decide)
      hld1a hnt1a hnp1a hpc1a (by rw [hn30]; exact ht2_1)
      (by rw [ha0_1]; exact sg_m_bound (Nat.le_trans hk (by decide)) hdBnd hdEq)
      (by rw [ha0_1]; exact hdEq) hfOdd hfMod hgMod
  rw [hn30] at hex1 huvB1 hqrB1 hstepApply
  have hpc1' : c1.pc = 0x0822#32 := by
    rw [hpc1, hra1a]
    decide
  rw [hsp_1] at hsp1
  rw [hem_1] at hem1
  -- 3. 0x0822..0x0824 (sw a0, 108(sp); beqz x27 -> not taken -> 0x0828)
  obtain ⟨h2pc, h2regs, h2em, h2im, h2f⟩ := evalSL_sgL2 c1 sh hsp1
  have hpre2 : SLBlockPre sgL2Ops c1 sh := by
    dsimp only [sgL2Ops, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
    rw [hsp1]
    exact ⟨⟨by decide, by decide, by decide⟩, trivial⟩
  obtain ⟨c2b, sh2, hex2b, hld2, hfr2, hnt2, hnp2, hpc2b, hc2b, hsh2⟩ :=
    exec_sl_branch 1 0x0822 0x0824 0 sgL2Ops .x27 .x0 8 4 0x082c#32 0x0828#32 false sgL2_dec
      (by decide) rfl rfl hld1a hnt1 hnp1 hpc1' hpre2 (by rw [h2pc, hpc1']; decide)
      (by
        dsimp only [brCond]
        change ((evalSLBlock sgL2Ops c1 sh).1.eventMask == 0#32) = false
        rw [h2em, hem1, beq_eq_false_iff_ne]
        exact hremNe)
  have hsp2 : c2b.regs.X2 = 0x0f30#32 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
    exact hsp1
  have hem2 : c2b.eventMask = BitVec.ofNat 32 rem := by
    rw [hc2b]
    exact h2em.trans hem1
  have hx5_2 : c2b.regs.X5 = c1.regs.X5 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
  have hx6_2 : c2b.regs.X6 = c1.regs.X6 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
  have hu2 : c2b.regs.X8 = c1.regs.X8 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
  have hv2 : c2b.regs.X9 = c1.regs.X9 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
  have hsh2_eq : sh2.imems.get 0 = (sh.imems.get 0).writeWord 999#10 c1.regs.X10 := by
    rw [hsh2]
    exact h2im
  have hag2 : imemAgreeOutside (sh.imems.get 0) (sh2.imems.get 0) 999 1000 := by
    rw [hsh2_eq]
    exact imemAgreeOutside_writeWord (by decide) (by decide) _
  have hm2 : (sh2.imems.get 0).readWord 999#10 = c1.regs.X10 := by
    rw [hsh2_eq, WordMem.readWord_writeWord_same]
  have hsh2_f : sh2.fifos = sh.fifos := by
    rw [hsh2]
    exact h2f
  -- 4. 0x0828..0x082e (push q, r -> x18; a0 = sp+36; jal sg_update_fg)
  obtain ⟨h3pc, h3sp, h3u, h3v, h3a0, h3em, h3im, h3f2, h3fo⟩ :=
    evalSL_sgL3 c2b sh2 hsp2 (by rw [hsh2_f]; exact hf2)
  have hpre3 : SLBlockPre sgL3Ops c2b sh2 := by
    dsimp only [sgL3Ops, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
    simp only [hsh2_f, BioFifo.writable, BioFifo.push, bioFifoDepth, Vec4.get_set_same, hf2]
    exact ⟨by decide, by simp, trivial, trivial⟩
  obtain ⟨c3a, sh3a, hex3j, hld3a, hfr3a, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    exec_sl_call (c := c2b) (sh := sh2) 3 0x0828 0x082e sgL3Ops 1572 2 0x0830#32 0x0e52#32 sgL3_dec
      (by decide) rfl rfl hld2 hnt2 hnp2 hpc2b hpre3 (by rw [h3pc, hpc2b]; decide)
  have hsh3a_im : sh3a.imems = sh2.imems := by
    rw [hsh3a]
    exact h3im
  have hsh3a_f2 : (sh3a.fifos.get 2).entries = [c1.regs.X5, c1.regs.X6] := by
    rw [hsh3a, h3f2, hx5_2, hx6_2]
  have hsh3a_fo : ∀ fid : FifoId, fid ≠ 2 → sh3a.fifos.get fid = sh.fifos.get fid := by
    intro fid hne
    rw [hsh3a, h3fo fid hne, hsh2_f]
  have hf_im2 : readWords (sh3a.imems.get 0) 0x0f78#32 9 = readWords (sh.imems.get 0) 0x0f78#32 9 :=
    by
    rw [hsh3a_im]
    exact readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hg_im2 : readWords (sh3a.imems.get 0) 0x0f30#32 9 = readWords (sh.imems.get 0) 0x0f30#32 9 :=
    by
    rw [hsh3a_im]
    exact readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hd_im2 : readWords (sh3a.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [hsh3a_im]
    exact readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have he_im2 : readWords (sh3a.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [hsh3a_im]
    exact readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hf8B : ((sh3a.imems.get 0).readWord ((0x0f30#32 + 104#32).extractLsb' 2 10)).toInt.natAbs ≤
    2 ^ 28 := by
    have h8 := readWords_getElem (sh3a.imems.get 0) 0x0f78#32 9 8 (by decide) (by decide)
    have h8b := limbs9Signed_top_bound (readWords (sh3a.imems.get 0) 0x0f78#32 9)
      (readWords_length _ _ _) (by rw [hf_im2, hfEq]; exact hfBnd)
    simpa [h8] using h8b
  have hg8B : ((sh3a.imems.get 0).readWord ((0x0f30#32 + 32#32).extractLsb' 2 10)).toInt.natAbs ≤
    2 ^ 28 := by
    have h8 := readWords_getElem (sh3a.imems.get 0) 0x0f30#32 9 8 (by decide) (by decide)
    have h8b := limbs9Signed_top_bound (readWords (sh3a.imems.get 0) 0x0f30#32 9)
      (readWords_length _ _ _) (by rw [hg_im2, hgEq]; exact hgBnd)
    simpa [h8] using h8b
  have hsp3a : c3a.regs.X2 = 0x0f30#32 := by
    rw [hc3a]
    exact h3sp
  have hu3a : c3a.regs.X8 = c1.regs.X8 := by
    rw [hc3a]
    exact h3u.trans hu2
  have hv3a : c3a.regs.X9 = c1.regs.X9 := by
    rw [hc3a]
    exact h3v.trans hv2
  have hem3a : c3a.eventMask = BitVec.ofNat 32 rem := by
    rw [hc3a]
    exact h3em.trans hem2
  obtain ⟨c3, sh3, rem3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, hu3, hv3, hem3, hag3, hrem3,
    hfg3⟩ :=
    sg_update_fg_spec (sp := 0x0f30#32) (out := 0x0f54#32) hld3a hnt3a hnp3a hpc3a hsp3a
      (by rw [hc3a]; exact h3a0)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hu3a, hv3a]; exact huvB1) hf8B hg8B
  have hpc3' : c3.pc = 0x0830#32 := by
    rw [hpc3, hra3a]
    decide
  rw [hu3a] at hu3
  rw [hv3a] at hv3
  rw [hem3a] at hem3
  have hfnew3 : limbs9Signed (readWords (sh3.imems.get 0) 0x0f54#32 9) = f' := by
    rw [hu3a, hv3a, show (0x0f30#32 : BitVec 32) + 72#32 = 0x0f78#32 from rfl,
      hf_im2, hg_im2, hfEq, hgEq, hu1, hv1] at hfg3
    have hfmul : M30.u * f + M30.v * g = 2 ^ 30 * f' := by
      have := congrArg Prod.fst hstepApply
      simpa [DivstepMat.apply] using this
    rw [hfmul] at hfg3
    exact sg_fg_exact hrem3 hfg3
  -- 5. 0x0830..0x0832 (a0 = sp+176; jal sg_update_de)
  obtain ⟨h4pc, h4sp, h4u, h4v, h4a0, h4em, h4sh⟩ := evalSL_sgL4 c3 sh3 hsp3
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    exec_sl_call (c := c3) (sh := sh3) 1 0x0830 0x0832 sgL4Ops 1654 2 0x0834#32 0x0ea8#32 sgL4_dec
      (by decide) rfl rfl hld3 hnt3 hnp3 hpc3' ⟨trivial, trivial⟩ (by rw [h4pc, hpc3']; decide)
  rw [h4sh] at hsh4a
  subst sh4a
  have hsp4a : c4a.regs.X2 = 0x0f30#32 := by
    rw [hc4a]
    exact h4sp
  have hu4a : c4a.regs.X8 = c1.regs.X8 := by
    rw [hc4a]
    exact h4u.trans hu3
  have hv4a : c4a.regs.X9 = c1.regs.X9 := by
    rw [hc4a]
    exact h4v.trans hv3
  have hem4a : c4a.eventMask = BitVec.ofNat 32 rem := by
    rw [hc4a]
    exact h4em.trans hem3
  have hd_im3 : readWords (sh3.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), hd_im2]
  have he_im3 : readWords (sh3.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), he_im2]
  obtain ⟨c4, sh4, hex4, hld4, hfr4, hnt4, hnp4, hpc4, _, hsp4, _, _, hem4, hag4, hdnewB, hdnewM⟩ :=
    sg_update_de_spec (sp := 0x0f30#32) (out := 0x0fe0#32) hld4a hnt4a hnp4a hpc4a hsp4a
      (by rw [hc4a]; exact h4a0)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hu4a, hv4a]; exact huvB1)
      (by simpa [show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl, hd_im3] using hdB)
      (by simpa [show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, he_im3] using heB)
  have hpc4' : c4.pc = 0x0834#32 := by
    rw [hpc4, hra4a]
    decide
  rw [hem4a] at hem4
  have hdnewM' : (limbs32Val (readWords (sh4.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
      ((M30.mul M).v * inv2_590 : Int) % p25519 := by
    rw [hu4a, hv4a, hu1, hv1, show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl,
      show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, hd_im3, he_im3] at hdnewM
    rw [hdnewM]
    exact mul_mod_combine hdM heM
  -- 6. 0x0834 (beqz x27 -> 0x0856, not taken -> 0x0838)
  have hexB4 :=
    bioExecPCs_branch_tgt (c := c4) (sh := sh4) 0x0834 0 .x27 .x0 34 4 0x0856#32 0x0838#32
    (by decide) rfl rfl hld4 hnt4 hnp4 hpc4'
  have htk4 : (getSReg c4 .x27 == getSReg c4 .x0) = false := by
    simp only [getSReg, BioRegs.get, hem4, beq_eq_false_iff_ne, ne_eq]
    exact hremNe
  simp only [htk4, Bool.false_eq_true, ↓reduceIte] at hexB4
  let c4b : BioCoreState := { c4 with pc := 0x0838#32 }
  -- 7. 0x0838..0x083e (pop q, r <- x18; a0 = sp; jal sg_update_fg)
  have hsh4_f2 : (sh4.fifos.get 2).entries = [c1.regs.X5, c1.regs.X6] := by
    rw [hfr4.1, hfr3.1, hsh3a_f2]
  obtain ⟨h5pc, h5sp, h5u, h5v, h5a0, h5em, h5im, h5f2, h5fo⟩ := evalSL_sgL5 c4b sh4 hsp4 hsh4_f2
  have hpre5 : SLBlockPre sgL5Ops c4b sh4 := by
    dsimp only [sgL5Ops, SLBlockPre, MiniPre, execMini]
    simp only [BioFifo.readable, BioFifo.pop, Vec4.get_set_same, hsh4_f2]
    exact ⟨rfl, rfl, trivial, trivial⟩
  obtain ⟨c5a, sh5a, hex5j, hld5a, hfr5a, hnt5a, hnp5a, hpc5a, hra5a, hc5a, hsh5a⟩ :=
    exec_sl_call (c := c4b) (sh := sh4) 3 0x0838 0x083e sgL5Ops 1556 2 0x0840#32 0x0e52#32 sgL5_dec
      (by decide) rfl rfl hld4 hnt4 hnp4 rfl hpre5 (by rw [h5pc]; dsimp only [c4b]; decide)
  have hsh5a_im : sh5a.imems = sh4.imems := by
    rw [hsh5a]
    exact h5im
  have hsh5a_f2 : (sh5a.fifos.get 2).entries = [] := by
    rw [hsh5a]
    exact h5f2
  have hsh5a_fo : ∀ fid : FifoId, fid ≠ 2 → sh5a.fifos.get fid = sh.fifos.get fid := by
    intro fid hne
    rw [hsh5a, h5fo fid hne, hfr4.1, hfr3.1]
    exact hsh3a_fo fid hne
  have hsp5a : c5a.regs.X2 = 0x0f30#32 := by
    rw [hc5a]
    exact h5sp
  have hu5a : c5a.regs.X8 = c1.regs.X5 := by
    rw [hc5a]
    exact h5u
  have hv5a : c5a.regs.X9 = c1.regs.X6 := by
    rw [hc5a]
    exact h5v
  have hem5a : c5a.eventMask = BitVec.ofNat 32 rem := by
    rw [hc5a]
    exact h5em.trans hem4
  have hf_im4 : readWords (sh5a.imems.get 0) 0x0f78#32 9 = readWords (sh.imems.get 0) 0x0f78#32 9 :=
    by
    rw [hsh5a_im, readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), hf_im2]
  have hg_im4 : readWords (sh5a.imems.get 0) 0x0f30#32 9 = readWords (sh.imems.get 0) 0x0f30#32 9 :=
    by
    rw [hsh5a_im, readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), hg_im2]
  have hf8B4 : ((sh5a.imems.get 0).readWord ((0x0f30#32 + 104#32).extractLsb' 2 10)).toInt.natAbs ≤
    2 ^ 28 := by
    have h8 := readWords_getElem (sh5a.imems.get 0) 0x0f78#32 9 8 (by decide) (by decide)
    have h8b := limbs9Signed_top_bound (readWords (sh5a.imems.get 0) 0x0f78#32 9)
      (readWords_length _ _ _) (by rw [hf_im4, hfEq]; exact hfBnd)
    simpa [h8] using h8b
  have hg8B4 : ((sh5a.imems.get 0).readWord ((0x0f30#32 + 32#32).extractLsb' 2 10)).toInt.natAbs ≤
    2 ^ 28 := by
    have h8 := readWords_getElem (sh5a.imems.get 0) 0x0f30#32 9 8 (by decide) (by decide)
    have h8b := limbs9Signed_top_bound (readWords (sh5a.imems.get 0) 0x0f30#32 9)
      (readWords_length _ _ _) (by rw [hg_im4, hgEq]; exact hgBnd)
    simpa [h8] using h8b
  obtain ⟨c5, sh5, rem5, hex5, hld5, hfr5, hnt5, hnp5, hpc5, _, hsp5, hu5, hv5, hem5, hag5, hrem5,
    hfg5⟩ :=
    sg_update_fg_spec (sp := 0x0f30#32) (out := 0x0f30#32) hld5a hnt5a hnp5a hpc5a hsp5a
      (by rw [hc5a]; exact h5a0)
      (by decide) (by decide) (by decide) (Or.inr rfl)
      (by rw [hu5a, hv5a]; exact hqrB1) hf8B4 hg8B4
  have hpc5' : c5.pc = 0x0840#32 := by
    rw [hpc5, hra5a]
    decide
  rw [hu5a] at hu5
  rw [hv5a] at hv5
  rw [hem5a] at hem5
  have hgnew5 : limbs9Signed (readWords (sh5.imems.get 0) 0x0f30#32 9) = g' := by
    rw [hu5a, hv5a, show (0x0f30#32 : BitVec 32) + 72#32 = 0x0f78#32 from rfl,
      hf_im4, hg_im4, hfEq, hgEq, hq1, hr1] at hfg5
    have hgmul : M30.q * f + M30.r * g = 2 ^ 30 * g' := by
      have := congrArg Prod.snd hstepApply
      simpa [DivstepMat.apply] using this
    rw [hgmul] at hfg5
    exact sg_fg_exact hrem5 hfg5
  -- 8. 0x0840..0x0842 (a0 = sp+144; jal sg_update_de)
  obtain ⟨h6pc, h6sp, h6u, h6v, h6a0, h6em, h6sh⟩ := evalSL_sgL6 c5 sh5 hsp5
  obtain ⟨c6a, sh6a, hex6j, hld6a, _, hnt6a, hnp6a, hpc6a, hra6a, hc6a, hsh6a⟩ :=
    exec_sl_call (c := c5) (sh := sh5) 1 0x0840 0x0842 sgL6Ops 1638 2 0x0844#32 0x0ea8#32 sgL6_dec
      (by decide) rfl rfl hld5 hnt5 hnp5 hpc5' ⟨trivial, trivial⟩ (by rw [h6pc, hpc5']; decide)
  rw [h6sh] at hsh6a
  subst sh6a
  have hsp6a : c6a.regs.X2 = 0x0f30#32 := by
    rw [hc6a]
    exact h6sp
  have hu6a : c6a.regs.X8 = c1.regs.X5 := by
    rw [hc6a]
    exact h6u.trans hu5
  have hv6a : c6a.regs.X9 = c1.regs.X6 := by
    rw [hc6a]
    exact h6v.trans hv5
  have hem6a : c6a.eventMask = BitVec.ofNat 32 rem := by
    rw [hc6a]
    exact h6em.trans hem5
  have hd_im5 : readWords (sh5.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide), hsh5a_im,
      readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide), hd_im3]
  have he_im5 : readWords (sh5.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide), hsh5a_im,
      readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide), he_im3]
  obtain ⟨c6, sh6, hex6, hld6, hfr6, hnt6, hnp6, hpc6, _, hsp6, _, _, hem6, hag6, henewB, henewM⟩ :=
    sg_update_de_spec (sp := 0x0f30#32) (out := 0x0fc0#32) hld6a hnt6a hnp6a hpc6a hsp6a
      (by rw [hc6a]; exact h6a0)
      (by decide) (by decide) (by decide) (Or.inr rfl)
      (by rw [hu6a, hv6a]; exact hqrB1)
      (by simpa [show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl, hd_im5] using hdB)
      (by simpa [show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, he_im5] using heB)
  have hpc6' : c6.pc = 0x0844#32 := by
    rw [hpc6, hra6a]
    decide
  rw [hem6a] at hem6
  have henewM' : (limbs32Val (readWords (sh6.imems.get 0) 0x0fc0#32 8) : Int) % p25519 =
      ((M30.mul M).r * inv2_590 : Int) % p25519 := by
    rw [hu6a, hv6a, hq1, hr1, show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl,
      show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, hd_im5, he_im5] at henewM
    rw [henewM]
    exact mul_mod_combine hdM heM
  -- 9 & 10. 0x0844..0x0854 (copy f_new -> f, d_new -> d, j 0x0810)
  obtain ⟨c8, sh8, hexTail, hld8, hfr78, hnt8, hnp8, hsp8, hem8, hm78, hf78, hg78, hd78, he78⟩ :=
    sg_round_copy_tail hld6 hnt6 hnp6 hpc6' hsp6 hem6
  have hexAll :=
    hex0b.trans hex1j |>.trans hex1 |>.trans hex2b |>.trans
      hex3j |>.trans hex3 |>.trans hex4j |>.trans hex4 |>.trans hexB4 |>.trans hex5j |>.trans
      hex5 |>.trans hex6j |>.trans hex6 |>.trans hexTail
  -- Verify SgLoopInv z (k + 30) on sh8
  have hff34 : BioFullFrame sh3a sh4 := hfr3.trans hfr4
  have hff58 : BioFullFrame sh5a sh8 := hfr5.trans (hfr6.trans hfr78)
  have hm8 : (sh8.imems.get 0).readWord 999#10 = c1.regs.X10 := by
    rw [hm78, hag6 999#10 (by decide), hag5 999#10 (by decide), hsh5a_im,
      hag4 999#10 (by decide), hag3 999#10 (by decide), hsh3a_im, hm2]
  have hf8 : readWords (sh8.imems.get 0) 0x0f78#32 9 = readWords (sh3.imems.get 0) 0x0f54#32 9 := by
    rw [hf78, readWords_eq_of_agreeOutside hag6 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide), hsh5a_im,
      readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide)]
  have hg8 : readWords (sh8.imems.get 0) 0x0f30#32 9 = readWords (sh5.imems.get 0) 0x0f30#32 9 := by
    rw [hg78, readWords_eq_of_agreeOutside hag6 (by decide) (by decide) (by decide)]
  have hd8 : readWords (sh8.imems.get 0) 0x0fa0#32 8 = readWords (sh4.imems.get 0) 0x0fe0#32 8 := by
    rw [hd78, readWords_eq_of_agreeOutside hag6 (by decide) (by decide) (by decide),
      readWords_eq_of_agreeOutside hag5 (by decide) (by decide) (by decide), hsh5a_im]
  have he8 : readWords (sh8.imems.get 0) 0x0fc0#32 8 = readWords (sh6.imems.get 0) 0x0fc0#32 8 :=
    he78
  have hpcList : ((List.map (fun t => BitVec.ofNat 32 t.1) sgL0Ops ++ [0x0814#32]) ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL1Ops ++ [0x0820#32]) ++ divstepsNPCs 30 ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL2Ops ++ [0x0824#32]) ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL3Ops ++ [0x082e#32]) ++ sgUpdateFgPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL4Ops ++ [0x0832#32]) ++ sgUpdateDePCs ++
      [0x0834#32] ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL5Ops ++ [0x083e#32]) ++ sgUpdateFgPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL6Ops ++ [0x0842#32]) ++ sgUpdateDePCs ++
      ((List.map (fun t => BitVec.ofNat 32 t.1) sgL7Ops ++ [0x084a#32]) ++ copyWPCs 9 ++
        (List.map (fun t => BitVec.ofNat 32 t.1) sgL8Ops ++ [0x0852#32]) ++ copyWPCs 8 ++
        [0x0854#32])) = sgIterFullPCs := by
    simp only [sgIterFullPCs, sgL0Ops, sgL1Ops, sgL2Ops, sgL3Ops, sgL4Ops, sgL5Ops,
      sgL6Ops, sgL7Ops, sgL8Ops, List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  refine ⟨{ c8 with pc := 0x0810#32 }, sh8, d', f', g', M30.mul M, hadd,
      hexAll, ?_, ?_, ?_, rfl, hem8⟩
  · refine ⟨hld8, hnt8, hnp8, hsp8, by rw [hff58.1, hsh5a_f2], by rw [hm8]; exact hd1',
      by rw [hf8]; exact hfnew3, by rw [hg8]; exact hgnew5,
      by rw [hd8]; exact hdnewB, by rw [he8]; exact henewB,
      by rw [hd8]; exact hdnewM', by rw [he8]; exact henewM'⟩
  · exact hfr2.trans (hfr3a.trans (hff34.2.trans (hfr5a.trans hff58.2)))
  · intro fid hne
    rw [hff58.1]
    exact hsh5a_fo fid hne

private theorem sg_loop_19_spec {z : Nat} {c : BioCoreState} {sh : BioSharedState}
    (hz : z < p25519) (hinv : SgLoopInv 1 p25519 (z : Int) .id c sh)
    (hpc : c.pc = 0x0810#32) (hcnt : c.eventMask = 20#32) :
    ∃ c' sh' d' f' g' M',
      divstep2Iter 570 1 p25519 (z : Int) = (d', f', g', M') ∧
      BioExecPCs (sgLoopFullPCs 19) c sh c' sh' ∧
      SgLoopInv d' f' g' M' c' sh' ∧ BioNonFifoFrame sh sh' ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
      c'.pc = 0x0810#32 ∧ c'.eventMask = 1#32 := by
  suffices h : ∀ (r k : Nat) (d f g : Int) (M : DivstepMat) (cr : BioCoreState)
    (shr : BioSharedState),
      k + 30 * r = 570 → divstep2Iter k 1 p25519 (z : Int) = (d, f, g, M) →
      SgLoopInv d f g M cr shr →
      cr.pc = 0x0810#32 → cr.eventMask = BitVec.ofNat 32 (r + 1) →
      ∃ c' sh' d' f' g' M',
        divstep2Iter 570 1 p25519 (z : Int) = (d', f', g', M') ∧
        BioExecPCs (sgLoopFullPCs r) cr shr c' sh' ∧
        SgLoopInv d' f' g' M' c' sh' ∧ BioNonFifoFrame shr sh' ∧
        (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = shr.fifos.get fid) ∧
        c'.pc = 0x0810#32 ∧ c'.eventMask = 1#32 from
    h 19 0 1 p25519 (z : Int) .id c sh rfl rfl hinv hpc hcnt
  intro r
  induction r with
  | zero =>
    intro k d f g M cr shr hk hit hi hp hc
    have hk' : k = 570 := by omega
    subst hk'
    exact ⟨cr, shr, d, f, g, M, hit, .nil _ _, hi, .refl _, fun _ _ => rfl, hp, hc⟩
  | succ m ih =>
    intro k d f g M cr shr hk hit hi hp hc
    obtain ⟨c1, sh1, d1, f1, g1, M1, hit1, hex1, hi1, hfr1, hfo1, hp1, hc1⟩ :=
      sg_round_full_spec (rem := m + 1) hz (by omega) (by omega) (by omega) hit hi hp hc
    obtain ⟨c2, sh2, d2, f2, g2, M2, hit2, hex2, hi2, hfr2, hfo2, hp2, hc2⟩ :=
      ih (k + 30) d1 f1 g1 M1 c1 sh1 (by omega) hit1 hi1 hp1 hc1
    exact ⟨c2, sh2, d2, f2, g2, M2, hit2, hex1.trans hex2, hi2, hfr1.trans hfr2,
      fun fid hne => (hfo2 fid hne).trans (hfo1 fid hne), hp2, hc2⟩

private theorem sg_round_last_spec {z k : Nat} {d f g : Int} {M : DivstepMat}
    {c : BioCoreState} {sh : BioSharedState}
    (hz : z < p25519) (hk : k = 570) (hiter : divstep2Iter k 1 p25519 (z : Int) = (d, f, g, M))
    (hinv : SgLoopInv d f g M c sh) (hpc : c.pc = 0x0810#32) (hcnt : c.eventMask = 1#32) :
    ∃ c' sh' d' f' g' M', ∃ rem : Nat,
      divstep2Iter (k + 20) 1 p25519 (z : Int) = (d', f', g', M') ∧
      BioExecPCs sgIterLastPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x0856#32 ∧ c'.regs.X2 = 0x0f30#32 ∧
      (sh'.fifos.get 2).entries = [] ∧ rem < 2 ^ 30 ∧
      2 ^ 30 * limbs9Signed (readWords (sh'.imems.get 0) 0x0f54#32 9) + (rem : Int) = 2 ^ 20 * f' ∧
      (limbs32Val (readWords (sh'.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
        (M'.v * inv2_590 : Int) % p25519 := by
  rcases hinv with ⟨hld, hnt, hnp, hsp, hf2, hdEq, hfEq, hgEq, hdB, heB, hdM, heM⟩
  have hbd := divstep2Iter_bounds k 1 p25519 (z : Int) rfl (by unfold p25519; omega)
    (by unfold p25519 at hz; omega)
  rw [hiter] at hbd
  rcases hbd with ⟨hfOdd, hfBnd, hgBnd, hdBnd⟩
  suffices hgen : ∀ (n20 : Nat), n20 = 20 →
      ∃ c' sh' d' f' g' M', ∃ rem : Nat,
        divstep2Iter (k + n20) 1 p25519 (z : Int) = (d', f', g', M') ∧
        BioExecPCs sgIterLastPCs c sh c' sh' ∧
        x25519Loaded sh' ∧ BioFullFrame sh sh' ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = 0x0856#32 ∧ c'.regs.X2 = 0x0f30#32 ∧
        (sh'.fifos.get 2).entries = [] ∧ rem < 2 ^ 30 ∧
        2 ^ 30 * limbs9Signed (readWords (sh'.imems.get 0) 0x0f54#32 9) + (rem : Int) =
          2 ^ 20 * f' ∧
        (limbs32Val (readWords (sh'.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
          (M'.v * inv2_590 : Int) % p25519 from hgen 20 rfl
  intro n20 hn20
  have hsi := divstep2_iter_invariant n20 d f g hfOdd
  have hadd := divstep2Iter_add k n20 1 p25519 (z : Int)
  rcases hiter20 : divstep2Iter n20 d f g with ⟨d', f', g', M20⟩
  rw [hiter20] at hsi
  have hstepApply := hsi.2.2
  rw [hiter] at hadd
  dsimp only at hadd
  rw [hiter20] at hadd
  -- 1. 0x0810..0x0814 (x27 = 0, t2 = 30, bnez x27 -> not taken -> 0x0818) + 0x0818 (t2 = 20)
  obtain ⟨h0pc, h0sp, _, h0em, h0sh⟩ := evalSL_sgL0 c sh
  have hem0_val : getSReg (evalSLBlock sgL0Ops c sh).1 .x27 = 0#32 := by
    change (evalSLBlock sgL0Ops c sh).1.eventMask = 0#32
    rw [h0em, hcnt]
    decide
  obtain ⟨c0a, sh0a, hex0a, hld0, _, hnt0a, hnp0a, hpc0a, hc0a, hsh0a⟩ :=
    exec_sl_branch 2 0x0810 0x0814 1 sgL0Ops .x27 .x0 6 4 0x081a#32 0x0818#32 false sgL0_dec
      (by decide) rfl rfl hld hnt hnp hpc ⟨trivial, trivial, trivial⟩
      (by rw [h0pc, hpc]; decide)
      (by dsimp only [brCond]; rw [hem0_val]; simp only [getSReg, BioRegs.get]; decide)
  rw [h0sh] at hsh0a
  subst sh0a
  have hsp0a : c0a.regs.X2 = 0x0f30#32 := by
    rw [hc0a]
    exact h0sp.trans hsp
  have hem0a : c0a.eventMask = 0#32 := by
    rw [hc0a]
    exact hem0_val
  obtain ⟨h0bpc, h0bsp, h0bt2, h0bem, h0bsh⟩ := evalSL_sgL0b c0a sh
  obtain ⟨hex0b, hld0b, _, hnt0b, hnp0b⟩ :=
    bioExecPCs_of_slBlock 1 0x0818 sgL0bOps c0a sh sgL0b_dec hld0 hnt0a hnp0a hpc0a ⟨trivial,
      trivial⟩
  let c0b := (evalSLBlock sgL0bOps c0a sh).1
  have hpc0b : c0b.pc = 0x081a#32 := by
    rw [show c0b = _ from rfl, h0bpc, hpc0a]
    decide
  have hsp0b : c0b.regs.X2 = 0x0f30#32 := h0bsp.trans hsp0a
  have ht20b : c0b.regs.X7 = 20#32 := h0bt2
  have hem0b : c0b.eventMask = 0#32 := h0bem.trans hem0a
  -- 2. 0x081a..0x0820 (lw m, f0, g0 + jal divsteps_n 20)
  obtain ⟨h1pc, h1sp, h1t2, h1a0, h1a1, h1a2, h1em, h1sh⟩ := evalSL_sgL1 c0b sh hsp0b
  have hpre1 : SLBlockPre sgL1Ops c0b sh := by
    dsimp only [sgL1Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg, BioRegs.set, BioRegs.get]
    rw [hsp0b]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, trivial⟩
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    exec_sl_call (c := c0b) 3 0x081a 0x0820 sgL1Ops 1436 2 0x0822#32 0x0dbc#32 sgL1_dec
      (by decide) rfl rfl hld0b hnt0b hnp0b hpc0b hpre1 (by rw [h1pc, hpc0b]; decide)
  rw [h1sh] at hsh1a
  subst sh1a
  have ha0_1 : c1a.regs.X10 = (sh.imems.get 0).readWord 999#10 := by
    rw [hc1a]
    exact h1a0
  have ha1_1 : c1a.regs.X11 = (sh.imems.get 0).readWord 990#10 := by
    rw [hc1a]
    exact h1a1
  have ha2_1 : c1a.regs.X12 = (sh.imems.get 0).readWord 972#10 := by
    rw [hc1a]
    exact h1a2
  have ht2_1 : c1a.regs.X7 = 20#32 := by
    rw [hc1a]
    exact h1t2.trans ht20b
  have hsp_1 : c1a.regs.X2 = 0x0f30#32 := by
    rw [hc1a]
    exact h1sp
  have hem_1 : c1a.eventMask = 0#32 := by
    rw [hc1a]
    exact h1em.trans hem0b
  have hfMod : (c1a.regs.X11.toNat : Int) % (2 ^ (n20 + 1) : Int) = f % (2 ^ (n20 + 1) : Int) := by
    rw [← hfEq, ← limbs9Signed_head_mod _ (readWords_length _ _ _) (by rw [hn20]; decide), ha1_1]
    rfl
  have hgMod : (c1a.regs.X12.toNat : Int) % (2 ^ (n20 + 1) : Int) = g % (2 ^ (n20 + 1) : Int) := by
    rw [← hgEq, ← limbs9Signed_head_mod _ (readWords_length _ _ _) (by rw [hn20]; decide), ha2_1]
    rfl
  obtain ⟨c1, hex1, hnt1, hnp1, hpc1, _, hsp1, _, hem1, _, hu1, hv1, _, _, huvB1, _⟩ :=
    divsteps_n_spec_of hiter20 (by rw [hn20]; decide) (by rw [hn20]; decide)
      hld1a hnt1a hnp1a hpc1a (by rw [hn20]; exact ht2_1)
      (by rw [ha0_1]; exact sg_m_bound (hk ▸ Nat.le_refl _) hdBnd hdEq)
      (by rw [ha0_1]; exact hdEq) hfOdd hfMod hgMod
  rw [hn20] at hex1 huvB1 hstepApply
  have hpc1' : c1.pc = 0x0822#32 := by
    rw [hpc1, hra1a]
    decide
  rw [hsp_1] at hsp1
  rw [hem_1] at hem1
  -- 3. 0x0822..0x0824 (sw a0, 108(sp); beqz x27 -> TAKEN -> 0x082c)
  obtain ⟨h2pc, h2regs, h2em, h2im, h2f⟩ := evalSL_sgL2 c1 sh hsp1
  have hpre2 : SLBlockPre sgL2Ops c1 sh := by
    dsimp only [sgL2Ops, SLBlockPre, MiniPre, execMini, getSReg, BioRegs.get]
    rw [hsp1]
    exact ⟨⟨by decide, by decide, by decide⟩, trivial⟩
  obtain ⟨c2b, sh2, hex2b, hld2, hfr2, hnt2b, hnp2b, hpc2b, hc2b, hsh2⟩ :=
    exec_sl_branch 1 0x0822 0x0824 0 sgL2Ops .x27 .x0 8 4 0x082c#32 0x0828#32 true sgL2_dec
      (by decide) rfl rfl hld1a hnt1 hnp1 hpc1' hpre2 (by rw [h2pc, hpc1']; decide)
      (by
        dsimp only [brCond]
        change ((evalSLBlock sgL2Ops c1 sh).1.eventMask == 0#32) = true
        rw [h2em, hem1]
        rfl)
  have hsp2b : c2b.regs.X2 = 0x0f30#32 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
    exact hsp1
  have hu2b : c2b.regs.X8 = c1.regs.X8 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
  have hv2b : c2b.regs.X9 = c1.regs.X9 := by
    rw [hc2b]
    dsimp only
    rw [h2regs]
  have hem2b : c2b.eventMask = 0#32 := by
    rw [hc2b]
    exact h2em.trans hem1
  have hsh2_eq : sh2.imems.get 0 = (sh.imems.get 0).writeWord 999#10 c1.regs.X10 := by
    rw [hsh2]
    exact h2im
  have hag2 : imemAgreeOutside (sh.imems.get 0) (sh2.imems.get 0) 999 1000 := by
    rw [hsh2_eq]
    exact imemAgreeOutside_writeWord (by decide) (by decide) _
  have hsh2_f : sh2.fifos = sh.fifos := by
    rw [hsh2]
    exact h2f
  -- 4. 0x082c..0x082e (a0 = sp+36; jal sg_update_fg)
  obtain ⟨h3pc, h3sp, h3u, h3v, h3a0, h3em, h3sh⟩ := evalSL_sgL3b c2b sh2 hsp2b
  obtain ⟨c3a, sh3a, hex3j, hld3a, _, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    exec_sl_call (c := c2b) (sh :=
      sh2) 1 0x082c 0x082e sgL3bOps 1572 2 0x0830#32 0x0e52#32 sgL3b_dec
      (by decide) rfl rfl hld2 hnt2b hnp2b hpc2b ⟨trivial, trivial⟩ (by rw [h3pc, hpc2b]; decide)
  rw [h3sh] at hsh3a
  subst sh3a
  have hf_im2 : readWords (sh2.imems.get 0) 0x0f78#32 9 = readWords (sh.imems.get 0) 0x0f78#32 9 :=
    readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hg_im2 : readWords (sh2.imems.get 0) 0x0f30#32 9 = readWords (sh.imems.get 0) 0x0f30#32 9 :=
    readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hd_im2 : readWords (sh2.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have he_im2 : readWords (sh2.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
  have hf8B : ((sh2.imems.get 0).readWord ((0x0f30#32 + 104#32).extractLsb' 2 10)).toInt.natAbs ≤
    2 ^ 28 := by
    have h8 := readWords_getElem (sh2.imems.get 0) 0x0f78#32 9 8 (by decide) (by decide)
    have h8b := limbs9Signed_top_bound (readWords (sh2.imems.get 0) 0x0f78#32 9)
      (readWords_length _ _ _) (by rw [hf_im2, hfEq]; exact hfBnd)
    simpa [h8] using h8b
  have hg8B : ((sh2.imems.get 0).readWord ((0x0f30#32 + 32#32).extractLsb' 2 10)).toInt.natAbs ≤
    2 ^ 28 := by
    have h8 := readWords_getElem (sh2.imems.get 0) 0x0f30#32 9 8 (by decide) (by decide)
    have h8b := limbs9Signed_top_bound (readWords (sh2.imems.get 0) 0x0f30#32 9)
      (readWords_length _ _ _) (by rw [hg_im2, hgEq]; exact hgBnd)
    simpa [h8] using h8b
  have hsp3a : c3a.regs.X2 = 0x0f30#32 := by
    rw [hc3a]
    exact h3sp
  have hu3a : c3a.regs.X8 = c1.regs.X8 := by
    rw [hc3a]
    exact h3u.trans hu2b
  have hv3a : c3a.regs.X9 = c1.regs.X9 := by
    rw [hc3a]
    exact h3v.trans hv2b
  have hem3a : c3a.eventMask = 0#32 := by
    rw [hc3a]
    exact h3em.trans hem2b
  obtain ⟨c3, sh3, rem3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, hu3, hv3, hem3, hag3, hrem3,
    hfg3⟩ :=
    sg_update_fg_spec (sp := 0x0f30#32) (out := 0x0f54#32) hld3a hnt3a hnp3a hpc3a hsp3a
      (by rw [hc3a]; exact h3a0)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hu3a, hv3a]; exact Nat.le_trans huvB1 (by decide)) hf8B hg8B
  have hpc3' : c3.pc = 0x0830#32 := by
    rw [hpc3, hra3a]
    decide
  rw [hu3a] at hu3
  rw [hv3a] at hv3
  rw [hem3a] at hem3
  have hfnew3 : 2 ^ 30 * limbs9Signed (readWords (sh3.imems.get 0) 0x0f54#32 9) + (rem3 : Int) =
      2 ^ 20 * f' := by
    rw [hu3a, hv3a, show (0x0f30#32 : BitVec 32) + 72#32 = 0x0f78#32 from rfl,
      hf_im2, hg_im2, hfEq, hgEq, hu1, hv1] at hfg3
    have hfmul : M20.u * f + M20.v * g = 2 ^ 20 * f' := by
      have := congrArg Prod.fst hstepApply
      simpa [DivstepMat.apply] using this
    rw [hfmul] at hfg3
    exact hfg3
  -- 5. 0x0830..0x0832 (a0 = sp+176; jal sg_update_de) + 0x0834 (beqz x27 -> TAKEN -> 0x0856)
  obtain ⟨h4pc, h4sp, h4u, h4v, h4a0, h4em, h4sh⟩ := evalSL_sgL4 c3 sh3 hsp3
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    exec_sl_call (c := c3) (sh := sh3) 1 0x0830 0x0832 sgL4Ops 1654 2 0x0834#32 0x0ea8#32 sgL4_dec
      (by decide) rfl rfl hld3 hnt3 hnp3 hpc3' ⟨trivial, trivial⟩ (by rw [h4pc, hpc3']; decide)
  rw [h4sh] at hsh4a
  subst sh4a
  have hsp4a : c4a.regs.X2 = 0x0f30#32 := by
    rw [hc4a]
    exact h4sp
  have hu4a : c4a.regs.X8 = c1.regs.X8 := by
    rw [hc4a]
    exact h4u.trans hu3
  have hv4a : c4a.regs.X9 = c1.regs.X9 := by
    rw [hc4a]
    exact h4v.trans hv3
  have hem4a : c4a.eventMask = 0#32 := by
    rw [hc4a]
    exact h4em.trans hem3
  have hd_im3 : readWords (sh3.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), hd_im2]
  have he_im3 : readWords (sh3.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide), he_im2]
  obtain ⟨c4, sh4, hex4, hld4, hfr4, hnt4, hnp4, hpc4, _, hsp4, _, _, hem4, hag4, _, hdnewM⟩ :=
    sg_update_de_spec (sp := 0x0f30#32) (out := 0x0fe0#32) hld4a hnt4a hnp4a hpc4a hsp4a
      (by rw [hc4a]; exact h4a0)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hu4a, hv4a]; exact Nat.le_trans huvB1 (by decide))
      (by simpa [show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl, hd_im3] using hdB)
      (by simpa [show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, he_im3] using heB)
  have hpc4' : c4.pc = 0x0834#32 := by
    rw [hpc4, hra4a]
    decide
  rw [hem4a] at hem4
  have hdnewM' : (limbs32Val (readWords (sh4.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
      ((M20.mul M).v * inv2_590 : Int) % p25519 := by
    rw [hu4a, hv4a, hu1, hv1, show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl,
      show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, hd_im3, he_im3] at hdnewM
    rw [hdnewM]
    exact mul_mod_combine hdM heM
  have hexB4 :=
    bioExecPCs_branch_tgt (c := c4) (sh := sh4) 0x0834 0 .x27 .x0 34 4 0x0856#32 0x0838#32
    (by decide) rfl rfl hld4 hnt4 hnp4 hpc4'
  have htk4 : (getSReg c4 .x27 == getSReg c4 .x0) = true := by
    simp only [getSReg, BioRegs.get, hem4]
    decide
  simp only [htk4, ↓reduceIte] at hexB4
  have hexAll :=
    hex0a.trans hex0b |>.trans hex1j |>.trans hex1 |>.trans hex2b |>.trans
      hex3j |>.trans hex3 |>.trans hex4j |>.trans hex4 |>.trans hexB4
  have hpcList : ((List.map (fun t => BitVec.ofNat 32 t.1) sgL0Ops ++ [0x0814#32]) ++
      List.map (fun t => BitVec.ofNat 32 t.1) sgL0bOps ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL1Ops ++ [0x0820#32]) ++ divstepsNPCs 20 ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL2Ops ++ [0x0824#32]) ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL3bOps ++ [0x082e#32]) ++ sgUpdateFgPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgL4Ops ++ [0x0832#32]) ++ sgUpdateDePCs ++
      [0x0834#32]) = sgIterLastPCs := by
    simp only [sgIterLastPCs, sgL0Ops, sgL0bOps, sgL1Ops, sgL2Ops, sgL3bOps, sgL4Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  have hffAll : BioFullFrame sh sh4 := BioFullFrame.trans ⟨hsh2_f, hfr2⟩ (hfr3.trans hfr4)
  have hfnew4 : readWords (sh4.imems.get 0) 0x0f54#32 9 = readWords (sh3.imems.get 0) 0x0f54#32 9 :=
    readWords_eq_of_agreeOutside hag4 (by decide) (by decide) (by decide)
  exact ⟨{ c4 with pc := 0x0856#32 }, sh4, d', f', g', M20.mul M, rem3, hadd, hexAll,
    hld4, hffAll, hnt4, hnp4, rfl, hsp4, by rw [hffAll.1, hf2], hrem3,
    (by
      rw [hfnew4]
      exact hfnew3),
    hdnewM'⟩

/-! ## 5. SafeGCD Final Sign Correction, `x2 * z2⁻¹`, `fe_freeze`, & Top-Level Spec -/

private noncomputable def sgD0Ops : List (Nat × MiniOp × Nat) := [(0x0856, .imm .addi .x10 .x2 176,
  2)]
private noncomputable def sgD1Ops : List (Nat × MiniOp × Nat) := [(0x085a, .imm .addi .x10 .x2 144,
  2)]
private noncomputable def sgD2Ops : List (Nat × MiniOp × Nat) :=
  [(0x085e, .imm .addi .x10 .x2 72, 2), (0x0860, .imm .addi .x11 .x2 144, 2)]
private noncomputable def sgD3Ops : List (Nat × MiniOp × Nat) := [(0x0864, .imm .addi .x10 .x2 104,
  2)]
private noncomputable def sgD4Ops : List (Nat × MiniOp × Nat) :=
  [(0x0868, .imm .addi .x10 .x2 176, 2), (0x086a, .lw .x8 .x2 44, 2),
   (0x086c, .imm .srai .x8 .x8 31, 2)]
private noncomputable def sgD5Ops : List (Nat × MiniOp × Nat) :=
  [(0x0870, .imm .addi .x2 .x2 144, 2), (0x0872, .bin .add .x10 .x0 .x2, 2),
   (0x0874, .imm .addi .x12 .x0 8, 2)]
private noncomputable def sgPopOps : List (Nat × MiniOp × Nat) :=
  [(0x0876, .fifoPop .x13 1, 2), (0x0878, .sw .x13 .x10 0, 2),
   (0x087a, .imm .addi .x10 .x10 4, 2), (0x087c, .imm .addi .x12 .x12 (-1), 2)]
private noncomputable def sgD6Ops : List (Nat × MiniOp × Nat) :=
  [(0x0880, .bin .add .x10 .x0 .x2, 2), (0x0882, .bin .add .x11 .x0 .x2, 2),
   (0x0884, .imm .addi .x12 .x2 32, 2)]
private noncomputable def sgD7Ops : List (Nat × MiniOp × Nat) := [(0x0888, .bin .add .x10 .x0 .x2,
  2)]

private theorem sgD0_dec : decodeSLBlock 0x0856 1 = some sgD0Ops := by decide
private theorem sgD1_dec : decodeSLBlock 0x085a 1 = some sgD1Ops := by decide
private theorem sgD2_dec : decodeSLBlock 0x085e 2 = some sgD2Ops := by decide
private theorem sgD3_dec : decodeSLBlock 0x0864 1 = some sgD3Ops := by decide
private theorem sgD4_dec : decodeSLBlock 0x0868 3 = some sgD4Ops := by decide
private theorem sgD5_dec : decodeSLBlock 0x0870 3 = some sgD5Ops := by decide
private theorem sgPop_dec : decodeSLBlock 0x0876 4 = some sgPopOps := by decide
private theorem sgD6_dec : decodeSLBlock 0x0880 3 = some sgD6Ops := by decide
private theorem sgD7_dec : decodeSLBlock 0x0888 1 = some sgD7Ops := by decide

private theorem evalSL_sgD0 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgD0Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0fe0#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD0Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, rfl⟩

private theorem evalSL_sgD1 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgD1Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0fc0#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD1Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, rfl⟩

private theorem evalSL_sgD2 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgD2Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0f78#32 ∧
    r.1.regs.X11 = 0x0fc0#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD2Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, by decide, rfl⟩

private theorem evalSL_sgD3 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgD3Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0f98#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD3Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, rfl⟩

private theorem evalSL_sgD4 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgD4Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X10 = 0x0fe0#32 ∧
    r.1.regs.X8 = ((sh.imems.get 0).readWord 983#10).sshiftRight 31 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD4Ops, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide,
    by rw [show ((0x0f30#32 + (Int64.toBitVec 44).setWidth 32).extractLsb' 2 10) = 983#10 from
      by decide, show (Int64.toBitVec 31).toNat = 31 from rfl], rfl⟩

private theorem evalSL_sgD5 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0f30#32) :
    let r := evalSLBlock sgD5Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0fc0#32 ∧ r.1.regs.X10 = 0x0fc0#32 ∧
    r.1.regs.X12 = 8#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD5Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get]
  exact ⟨rfl, by decide, by decide, by decide, rfl⟩

private theorem evalSL_sgD6 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0fc0#32) :
    let r := evalSLBlock sgD6Ops c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = 0x0fc0#32 ∧ r.1.regs.X10 = 0x0fc0#32 ∧
    r.1.regs.X11 = 0x0fc0#32 ∧ r.1.regs.X12 = 0x0fe0#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD6Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
    BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, by decide, by decide, rfl⟩

private theorem evalSL_sgD7 (c : BioCoreState) (sh : BioSharedState) (hsp : c.regs.X2 = 0x0fc0#32) :
    let r := evalSLBlock sgD7Ops c sh
    r.1.pc = c.pc + 2#32 ∧ r.1.regs.X2 = 0x0fc0#32 ∧ r.1.regs.X10 = 0x0fc0#32 ∧ r.2 = sh := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only at hsp
  subst hsp
  dsimp only [sgD7Ops, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, BioRegs.set, BioRegs.get]
  exact ⟨rfl, rfl, by decide, rfl⟩

private theorem bv32_sshiftRight31_cases (w : BitVec 32) :
    w.sshiftRight 31 = 0#32 ∨ w.sshiftRight 31 = 0xffffffff#32 := by
  have h1 := w.le_toInt
  have h2 := w.toInt_lt
  by_cases h : w.toInt < 0
  · right
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight]
    have hm1 : (0xffffffff#32 : BitVec 32).toInt = -1 := rfl
    rw [hm1]
    simp only [Int.shiftRight_eq_div_pow]
    omega
  · left
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight]
    have h0 : (0#32 : BitVec 32).toInt = 0 := rfl
    rw [h0]
    simp only [Int.shiftRight_eq_div_pow]
    omega

private theorem divstep2_zero_v_eq_zero_of {k : Nat} {d f d' f' g' : Int} {M : DivstepMat}
    (h : divstep2Iter k d f 0 = (d', f', g', M)) : M.v = 0 := by
  have h0 := divstep2_zero_v_eq_zero k d f
  rw [h] at h0
  exact h0.2.2

private theorem sg_fnew_eq_zero {x : Int} {r : Nat} (hr : r < 2 ^ 30)
    (h : 2 ^ 30 * x + (r : Int) = 2 ^ 20 * 1) : x = 0 := by omega

private theorem sg_fnew_eq_neg1 {x : Int} {r : Nat} (hr : r < 2 ^ 30)
    (h : 2 ^ 30 * x + (r : Int) = 2 ^ 20 * (-1)) : x = -1 := by omega

private theorem sg_done_zero_mod {a b : Nat} {p : Nat}
    (ha : (a : Int) % p = 0) (hab : ((b : Int) + (a : Int)) % p = 0) (cond : Bool) :
    (if cond then a else b) % p = 0 := by
  have ha0 : a % p = 0 := Int.ofNat.inj (by simpa [Int.natCast_emod] using ha)
  have hb0 : b % p = 0 := by
    have h1 : ((b : Int) % p + (a : Int) % p) % p = 0 := by
      rw [← Int.add_emod]
      exact hab
    rw [ha, Int.add_zero, Int.emod_emod] at h1
    exact Int.ofNat.inj (by simpa [Int.natCast_emod] using h1)
  cases cond <;> assumption

private theorem sg_done_pos_mod {a : Nat} {v : Int} {p : Nat} (hp : 0 < p)
    (ha : (a : Int) % p = v % p) : a % p = (v % p).toNat := by
  have hnn : 0 ≤ v % p := Int.emod_nonneg v (by omega)
  exact Int.natCast_inj.mp (by rw [Int.natCast_emod, ha, Int.toNat_of_nonneg hnn])

private theorem sg_done_neg_mod {a b : Nat} {v : Int} {p : Nat} (hp : 0 < p)
    (ha : (a : Int) % p = v % p) (hab : ((b : Int) + (a : Int)) % p = 0) :
    b % p = ((-v) % p).toNat := by
  have h1 : ((b : Int) - (-v)) % p = 0 := by
    rw [Int.sub_neg, Int.add_emod, ← ha, ← Int.add_emod]
    exact hab
  have h2 : (b : Int) % p = (-v) % p := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
  have hnn : 0 ≤ (-v) % p := Int.emod_nonneg (-v) (by omega)
  exact Int.natCast_inj.mp (by rw [Int.natCast_emod, h2, Int.toNat_of_nonneg hnn])

private theorem evalSL_sgPop (c : BioCoreState) (sh : BioSharedState) {w : BitVec 32}
    {rest : List (BitVec 32)} (hf1 : (sh.fifos.get 1).entries = w :: rest) :
    let r := evalSLBlock sgPopOps c sh
    r.1.pc = c.pc + 2#32 + 2#32 + 2#32 + 2#32 ∧ r.1.regs.X2 = c.regs.X2 ∧
    r.1.regs.X10 = c.regs.X10 + 4#32 ∧
    r.1.regs.X12 = c.regs.X12 + (Int64.toBitVec (-1)).setWidth 32 ∧
    r.2.imems.get 0 = (sh.imems.get 0).writeWord (c.regs.X10.extractLsb' 2 10) w ∧
    (r.2.fifos.get 1).entries = rest ∧
    (∀ fid : FifoId, fid ≠ 1 → r.2.fifos.get fid = sh.fifos.get fid) := by
  rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
    gm, em, tr, pw⟩
  dsimp only [sgPopOps, evalSLBlock, execMini, setSReg, getSReg, evalImmOp, BioRegs.set,
    BioRegs.get]
  refine ⟨rfl, rfl, by rw [show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl], rfl, ?_, ?_, ?_⟩
  · simp only [BioFifo.pop, hf1, Vec4.get_set_same,
      show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero]
  · simp only [BioFifo.pop, Vec4.get_set_same, hf1]
  · intro fid hne
    rw [Vec4.get_set_of_ne _ (Ne.symm hne)]

private theorem pop_x2_loop_spec :
    ∀ (k : Nat) (dst : BitVec 32) (ws rest : List (BitVec 32)) (c : BioCoreState)
      (sh : BioSharedState),
      0 < k → ws.length = k → x25519Loaded sh → c.trapped = false → c.pendingWb = none →
      c.pc = 0x0876#32 → c.regs.X10 = dst → c.regs.X12 = BitVec.ofNat 32 k →
      0x0F10 ≤ dst.toNat → dst.toNat + 4 * k ≤ 0x1000 → dst.toNat % 4 = 0 →
      (sh.fifos.get 1).entries = ws ++ rest →
      ∃ c' sh',
        BioExecPCs (popX2LoopPCs k) c sh c' sh' ∧
        x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
        (∀ fid : FifoId, fid ≠ 1 → sh'.fifos.get fid = sh.fifos.get fid) ∧
        (sh'.fifos.get 1).entries = rest ∧
        c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x0880#32 ∧ c'.regs.X2 = c.regs.X2 ∧
        imemAgreeOutside (sh.imems.get 0) (sh'.imems.get 0) (dst.toNat / 4) (dst.toNat / 4 + k) ∧
        readWords (sh'.imems.get 0) dst k = ws := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _ hk
    omega
  | succ m ih =>
    intro dst ws rest c sh _ hlen hld hnt hnp hpc ha0 ha2 hlo hhi hal hf1
    rcases ws with _ | ⟨w, wt⟩
    · cases hlen
    rcases c with ⟨pc0, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩,
      gm, em, tr, pw⟩
    dsimp only at hnt hnp hpc ha0 ha2
    subst tr pw pc0 x10 x12
    have hf1' : (sh.fifos.get 1).entries = w :: (wt ++ rest) := by simpa using hf1
    let cIn : BioCoreState :=
      ⟨0x0876#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, dst, x11, BitVec.ofNat 32 (m + 1),
        x13, x14, x15⟩, gm, em, false, none⟩
    obtain ⟨hpopPc, hpopSp, hpopA0, hpopA2, hpopIm, hpopF1, hpopFo⟩ := evalSL_sgPop cIn sh hf1'
    have hpre : SLBlockPre sgPopOps cIn sh := by
      dsimp only [cIn, sgPopOps, SLBlockPre, MiniPre, execMini, setSReg, getSReg, evalImmOp,
        BioRegs.set, BioRegs.get]
      simp only [BioFifo.readable, hf1', show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
        BitVec.add_zero]
      exact ⟨rfl, ⟨hlo, by omega, hal⟩, trivial, trivial, trivial⟩
    have hm_dec : (evalSLBlock sgPopOps cIn sh).1.regs.X12 = BitVec.ofNat 32 m := by
      rw [hpopA2]
      exact bv32_dec_ofNat m
    by_cases hm0 : m = 0
    · subst hm0
      cases wt with
      | cons _ _ => cases hlen
      | nil =>
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        exec_sl_branch (c := cIn) 4 0x0876 0x087e 1 sgPopOps .x12 .x0 (-8) 2 0x0876#32 0x0880#32
          false sgPop_dec (by decide) rfl rfl hld rfl rfl rfl hpre
          (by
            rw [hpopPc]
            dsimp only [cIn]
            decide)
          (by
            dsimp only [brCond]
            change ((evalSLBlock sgPopOps cIn sh).1.regs.X12 != 0#32) = false
            rw [hm_dec]
            decide)
      have him1 : sh1.imems.get 0 = (sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w := by
        rw [hsh1]
        exact hpopIm
      have hf1o : (sh1.fifos.get 1).entries = rest := by
        rw [hsh1]
        simpa using hpopF1
      have hfo1 : ∀ fid : FifoId, fid ≠ 1 → sh1.fifos.get fid = sh.fifos.get fid := by
        intro fid hne
        rw [hsh1]
        exact hpopFo fid hne
      have hsp1 : c1.regs.X2 = x2 := by
        rw [hc1]
        exact hpopSp
      have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
        simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        omega
      have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + 1) := by
        rw [him1]
        exact imemAgreeOutside_writeWord (by omega) (by omega) w
      have hrw1 : readWords (sh1.imems.get 0) dst 1 = [w] := by
        simp only [readWords, him1, WordMem.readWord_writeWord_same]
      exact ⟨c1, sh1, by simpa [popX2LoopPCs, sgPopOps] using hex1, hld1, hfr1, hfo1, hf1o,
        hnt1, hnp1, hpc1, hsp1, hag1, hrw1⟩
    · have hmPos : 0 < m := by omega
      have hmLt : m < 2 ^ 32 := by omega
      obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, hc1, hsh1⟩ :=
        exec_sl_branch (c := cIn) 4 0x0876 0x087e 1 sgPopOps .x12 .x0 (-8) 2 0x0876#32 0x0880#32
          true sgPop_dec (by decide) rfl rfl hld rfl rfl rfl hpre
          (by
            rw [hpopPc]
            dsimp only [cIn]
            decide)
          (by
            dsimp only [brCond]
            change ((evalSLBlock sgPopOps cIn sh).1.regs.X12 != 0#32) = true
            rw [hm_dec, bne_iff_ne]
            exact bv32_ofNat_ne_zero hmPos hmLt)
      have him1 : sh1.imems.get 0 = (sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w := by
        rw [hsh1]
        exact hpopIm
      have hf1o : (sh1.fifos.get 1).entries = wt ++ rest := by
        rw [hsh1]
        exact hpopF1
      have hfo1 : ∀ fid : FifoId, fid ≠ 1 → sh1.fifos.get fid = sh.fifos.get fid := by
        intro fid hne
        rw [hsh1]
        exact hpopFo fid hne
      have hsp1 : c1.regs.X2 = x2 := by
        rw [hc1]
        exact hpopSp
      have ha01 : c1.regs.X10 = dst + 4#32 := by
        rw [hc1]
        exact hpopA0
      have ha21 : c1.regs.X12 = BitVec.ofNat 32 m := by
        rw [hc1]
        exact hm_dec
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
        simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
        omega
      have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + (m + 1)) := by
        rw [him1]
        exact imemAgreeOutside_writeWord (by omega) (by omega) w
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hfo2, hf12, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
        ih (dst + 4#32) wt rest c1 sh1 hmPos (by simp at hlen; omega) hld1 hnt1 hnp1 hpc1
          ha01 ha21 (by omega) (by omega) (by omega) hf1o
      have hag2m : imemAgreeOutside (sh1.imems.get 0) (sh2.imems.get 0) (dst.toNat / 4)
          (dst.toNat / 4 + (m + 1)) := hag2.mono (by omega) (by omega)
      have hw0 : (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) = w := by
        rw [hag2 _ (Or.inl (by omega)), him1, WordMem.readWord_writeWord_same]
      have hrwAll : readWords (sh2.imems.get 0) dst (m + 1) = w :: wt := by
        simp only [readWords, hw0, hrw2]
      exact ⟨c2, sh2, by simpa [popX2LoopPCs, sgPopOps, List.append_assoc] using hex1.trans hex2,
        hld2, hfr1.trans hfr2, fun fid hne => (hfo2 fid hne).trans (hfo1 fid hne), hf12,
        hnt2, hnp2, hpc2, hsp2.trans hsp1, hag1.trans hag2m, hrwAll⟩

private theorem sg_done_mul_freeze_spec {z : Nat} {d' f' g' : Int} {M' : DivstepMat} {rem : Nat}
    {x2Words : List (BitVec 32)} {c : BioCoreState} {sh : BioSharedState}
    (hsg : SafeGcd590Assumptions) (hz : z < p25519)
    (hiter : divstep2Iter safeGcdSteps590 1 p25519 (z : Int) = (d', f', g', M'))
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x0856#32) (hsp : c.regs.X2 = 0x0f30#32)
    (hx2Len : x2Words.length = 8) (hf1 : (sh.fifos.get 1).entries = x2Words)
    (hf2 : (sh.fifos.get 2).entries = [])
    (hrem : rem < 2 ^ 30)
    (hfnew : 2 ^ 30 * limbs9Signed (readWords (sh.imems.get 0) 0x0f54#32 9) + (rem : Int) =
      2 ^ 20 * f')
    (hdnew : (limbs32Val (readWords (sh.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
      (M'.v * inv2_590 : Int) % p25519) :
    ∃ c' sh',
      BioExecPCs sgDonePCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = [] ∧ sh'.fifos.get 3 = sh.fifos.get 3 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x088c#32 ∧ c'.regs.X2 = 0x0fc0#32 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0fc0#32 8) =
        feMul (limbs32Val x2Words) (safeGcdInv590 z) := by
  -- 1. fe_freeze(0x0fe0)
  obtain ⟨h0pc, h0sp, h0a0, h0sh⟩ := evalSL_sgD0 c sh hsp
  obtain ⟨c0a, sh0a, hex0j, hld0a, _, hnt0a, hnp0a, hpc0a, hra0a, hc0a, hsh0a⟩ :=
    exec_sl_call 1 0x0856 0x0858 sgD0Ops 104 2 0x085a#32 0x08c0#32 sgD0_dec
      (by decide) rfl rfl hload hnt hnp hpc ⟨trivial, trivial⟩ (by rw [h0pc, hpc]; decide)
  rw [h0sh] at hsh0a
  subst sh0a
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hfo1, hf21, hnt1, hnp1, hpc1, _, hsp1, _, _, hag1, hfrz1⟩ :=
    fe_freeze_spec (dst := 0x0fe0#32) hld0a hnt0a hnp0a hpc0a (by rw [hc0a]; exact h0a0)
      (by decide) (by decide) (by decide) hf2
  have hpc1' : c1.pc = 0x085a#32 := by
    rw [hpc1, hra0a]
    decide
  have hsp1' : c1.regs.X2 = 0x0f30#32 := by
    rw [hsp1, hc0a]
    exact h0sp
  -- 2. init_p(0x0fc0)
  obtain ⟨h1pc, h1sp, h1a0, h1sh⟩ := evalSL_sgD1 c1 sh1 hsp1'
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    exec_sl_call 1 0x085a 0x085c sgD1Ops 66 2 0x085e#32 0x089e#32 sgD1_dec
      (by decide) rfl rfl hld1 hnt1 hnp1 hpc1' ⟨trivial, trivial⟩ (by rw [h1pc, hpc1']; decide)
  rw [h1sh] at hsh1a
  subst sh1a
  obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, _, hsp2, _, _, hag2, hp2⟩ :=
    init_p_spec (dst := 0x0fc0#32) hld1a hnt1a hnp1a hpc1a (by rw [hc1a]; exact h1a0)
      (by decide) (by decide) (by decide)
  have hpc2' : c2.pc = 0x085e#32 := by
    rw [hpc2, hra1a]
    decide
  have hsp2' : c2.regs.X2 = 0x0f30#32 := by
    rw [hsp2, hc1a]
    exact h1sp
  -- 3. fe_addsub(0x0f78, 0x0fc0) -> 0x0f98 has p - d_new
  obtain ⟨h2pc, h2sp, h2a0, h2a1, h2sh⟩ := evalSL_sgD2 c2 sh2 hsp2'
  obtain ⟨c2a, sh2a, hex2j, hld2a, _, hnt2a, hnp2a, hpc2a, hra2a, hc2a, hsh2a⟩ :=
    exec_sl_call 2 0x085e 0x0862 sgD2Ops (-1918) 2 0x0864#32 0x00e4#32 sgD2_dec
      (by decide) rfl rfl hld2 hnt2 hnp2 hpc2' ⟨trivial, trivial,
        trivial⟩ (by rw [h2pc, hpc2']; decide)
  rw [h2sh] at hsh2a
  subst sh2a
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, _, _, hag3, _, hsub3⟩ :=
    fe_addsub_spec (out := 0x0f78#32) (inp := 0x0fc0#32) hld2a hnt2a hnp2a hpc2a
      (by rw [hc2a]; exact h2a0) (by rw [hc2a]; exact h2a1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inl (by decide)))
  have hpc3' : c3.pc = 0x0864#32 := by
    rw [hpc3, hra2a]
    decide
  have hsp3' : c3.regs.X2 = 0x0f30#32 := by
    rw [hsp3, hc2a]
    exact h2sp
  -- 4. push8_x18(0x0f98)
  obtain ⟨h3pc, h3sp, h3a0, h3sh⟩ := evalSL_sgD3 c3 sh3 hsp3'
  obtain ⟨c3a, sh3a, hex3j, hld3a, _, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    exec_sl_call 1 0x0864 0x0866 sgD3Ops 1352 2 0x0868#32 0x0dae#32 sgD3_dec
      (by decide) rfl rfl hld3 hnt3 hnp3 hpc3' ⟨trivial, trivial⟩ (by rw [h3pc, hpc3']; decide)
  rw [h3sh] at hsh3a
  subst sh3a
  have hf23 : (sh3.fifos.get 2).entries = [] := by rw [hfr3.1, hfr2.1, hf21]
  obtain ⟨c4, sh4, hex4, hld4, hfr4, him4, hfo4, hf24, hnt4, hnp4, hpc4, _, hsp4, _, _⟩ :=
    push8_x18_spec (src := 0x0f98#32) hld3a hnt3a hnp3a hpc3a (by rw [hc3a]; exact h3a0)
      (by decide) (by decide) (by rw [hf23]; decide)
  have hpc4' : c4.pc = 0x0868#32 := by
    rw [hpc4, hra3a]
    decide
  have hsp4' : c4.regs.X2 = 0x0f30#32 := by
    rw [hsp4, hc3a]
    exact h3sp
  -- 5. lw s0, 44(sp); srai s0, s0, 31; fe_freeze_cmov(0x0fe0, s0)
  obtain ⟨h4pc, h4sp, h4a0, h4s0, h4sh⟩ := evalSL_sgD4 c4 sh4 hsp4'
  have hpre4 : SLBlockPre sgD4Ops c4 sh4 := by
    dsimp only [sgD4Ops, SLBlockPre, MiniPre, execMini, setSReg, getSReg, evalImmOp,
      BioRegs.set, BioRegs.get]
    rw [hsp4']
    exact ⟨trivial, ⟨by decide, by decide⟩, trivial, trivial⟩
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    exec_sl_call 3 0x0868 0x086e sgD4Ops 162 2 0x0870#32 0x0910#32 sgD4_dec
      (by decide) rfl rfl hld4 hnt4 hnp4 hpc4' hpre4 (by rw [h4pc, hpc4']; decide)
  rw [h4sh] at hsh4a
  subst sh4a
  let mask : BitVec 32 := ((sh4.imems.get 0).readWord 983#10).sshiftRight 31
  have hys4 : (sh4.fifos.get 2).entries = readWords (sh3.imems.get 0) 0x0f98#32 8 ++ [] := by
    rw [hf24, hf23]
    simp
  obtain ⟨c5, sh5, hex5, hld5, hfr5, hfo5, hf25, hnt5, hnp5, hpc5, _, hsp5, _, _, _, _, hag5,
    hcmov5⟩ :=
    fe_freeze_cmov_spec (dst := 0x0fe0#32) (mask := mask)
      (ys := readWords (sh3.imems.get 0) 0x0f98#32 8) (rest := [])
      hld4a hnt4a hnp4a hpc4a (by rw [hc4a]; exact h4a0) (by rw [hc4a]; exact h4s0)
      (bv32_sshiftRight31_cases _) (by decide) (by decide) (by decide) (readWords_length _ _ _) hys4
  have hpc5' : c5.pc = 0x0870#32 := by
    rw [hpc5, hra4a]
    decide
  have hsp5' : c5.regs.X2 = 0x0f30#32 := by
    rw [hsp5, hc4a]
    exact h4sp
  -- Verify z2_inv at 0x0fe0 in sh5 equals safeGcdInv590 z (mod p25519)
  have hzInvMod : limbs32Val (readWords (sh5.imems.get 0) 0x0fe0#32 8) % p25519 =
      safeGcdInv590 z := by
    have hd1_eq : readWords (sh4.imems.get 0) 0x0fe0#32 8 =
      readWords (sh1.imems.get 0) 0x0fe0#32 8 := by
      rw [him4, readWords_eq_of_agreeOutside hag3 (by decide) (by decide) (by decide),
        readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)]
    have hd2_eq : readWords (sh2.imems.get 0) 0x0fe0#32 8 =
      readWords (sh1.imems.get 0) 0x0fe0#32 8 :=
      readWords_eq_of_agreeOutside hag2 (by decide) (by decide) (by decide)
    have hsub3' : ((limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) +
        (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int)) % p25519 = 0 := by
      rw [show (0x0f78#32 : BitVec 32) + 32#32 = 0x0f98#32 from rfl,
        show (0x0fc0#32 : BitVec 32) + 32#32 = 0x0fe0#32 from rfl,
        hp2, limbs32Val_p25519Words, hd2_eq] at hsub3
      have hrw : (limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) -
          ((p25519 : Int) - (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int)) =
          ((limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) +
            (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int)) +
          (-1) * (p25519 : Int) := by omega
      rw [hrw, Int.add_mul_emod_self_right] at hsub3
      exact hsub3
    have hd1_mod : (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
        (M'.v * inv2_590 : Int) % p25519 := by
      rw [hfrz1, Int.natCast_emod, Int.emod_emod, hdnew]
    have hw983 : (sh4.imems.get 0).readWord 983#10 =
        (readWords (sh.imems.get 0) 0x0f54#32 9)[2]'(by simp [readWords_length]) := by
      rw [him4, hag3 983#10 (by decide), hag2 983#10 (by decide), hag1 983#10 (by decide)]
      have h2 := readWords_getElem (sh.imems.get 0) 0x0f54#32 9 2 (by decide) (by decide)
      simpa using h2.symm
    have hzMod : z % p25519 = z := Nat.mod_eq_of_lt hz
    have hpPos : 0 < p25519 := by
      unfold p25519
      omega
    unfold safeGcdInv590 safeGcdInvGen modP
    rw [hzMod, hiter]
    dsimp only
    by_cases hz0 : z = 0
    · subst hz0
      have hmv0 : M'.v = 0 := divstep2_zero_v_eq_zero_of hiter
      rw [hmv0] at hd1_mod ⊢
      simp only [Int.zero_mul, Int.mul_zero, Int.zero_emod, Int.toNat_zero] at hd1_mod ⊢
      rw [hcmov5]
      have hif : limbs32Val (if mask = 0#32 then readWords (sh4.imems.get 0) 0x0fe0#32 8
          else readWords (sh3.imems.get 0) 0x0f98#32 8) =
          if mask == 0#32 then limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8)
          else limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) := by
        by_cases hm : mask = 0#32 <;> simp [hm, hd1_eq]
      rw [hif]
      exact sg_done_zero_mod hd1_mod hsub3' (mask == 0#32)
    · have ⟨hfs,
        _⟩ := hsg.converges z (by rw [hzMod]; exact hz0) d' f' g' M' (by rw [hzMod]; exact hiter)
      rcases hfs with rfl | rfl
      · have hfn0 : limbs9Signed (readWords (sh.imems.get 0) 0x0f54#32 9) = 0 :=
          sg_fnew_eq_zero hrem hfnew
        have hm0 : mask = 0#32 := by
          dsimp only [mask]
          rw [hw983, limbs9Signed_eq_zero_word2 _ (readWords_length _ _ _) hfn0]
          decide
        rw [hcmov5, hm0, hd1_eq]
        have h1lt : (1 : Int) < 0 ↔ False := by decide
        simp only [↓reduceIte, h1lt, Int.one_mul]
        exact sg_done_pos_mod hpPos hd1_mod
      · have hfnm1 : limbs9Signed (readWords (sh.imems.get 0) 0x0f54#32 9) = -1 :=
          sg_fnew_eq_neg1 hrem hfnew
        have hmm1 : mask = 0xffffffff#32 := by
          dsimp only [mask]
          rw [hw983, limbs9Signed_eq_neg1_word2 _ (readWords_length _ _ _) hfnm1]
          decide
        rw [hcmov5, hmm1]
        have hne0 : (0xffffffff#32 : BitVec 32) = 0#32 ↔ False := by decide
        have hm1lt : (-1 : Int) < 0 := by decide
        simp only [hne0, hm1lt, ↓reduceIte]
        rw [show (-1 : Int) * M'.v * (inv2_590 : Int) = -(M'.v * (inv2_590 : Int)) by
          rw [Int.neg_mul, Int.one_mul, Int.neg_mul]]
        exact sg_done_neg_mod hpPos hd1_mod hsub3'
  -- 6. 0x0870..0x0874 (sp = 0x0fc0, a0 = 0x0fc0, a2 = 8) + .Lpop_x2 (8w from FIFO1 -> 0x0fc0)
  obtain ⟨h5pc, h5sp, h5a0, h5a2, h5sh⟩ := evalSL_sgD5 c5 sh5 hsp5'
  obtain ⟨hex5p, hld5p, _, hnt5p, hnp5p⟩ :=
    bioExecPCs_of_slBlock 3 0x0870 sgD5Ops c5 sh5 sgD5_dec hld5 hnt5 hnp5 hpc5'
      ⟨trivial, trivial, trivial, trivial⟩
  have hf1_5 : (sh5.fifos.get 1).entries = x2Words ++ [] := by
    rw [hfo5 1 (by decide), hfo4 1 (by decide), hfr3.1, hfr2.1, hfo1 1 (by decide), hf1]
    simp
  obtain ⟨c6, sh6, hex6, hld6, hfr6, hfo6, hf16, hnt6, hnp6, hpc6, hsp6, hag6, hx26⟩ :=
    pop_x2_loop_spec 8 0x0fc0#32 x2Words [] (evalSLBlock sgD5Ops c5 sh5).1 sh5 (by decide) hx2Len
      hld5 hnt5p hnp5p (by rw [h5pc, hpc5']; decide) h5a0 h5a2
      (by decide) (by decide) (by decide) hf1_5
  rw [h5sp] at hsp6
  have hzInv6 : readWords (sh6.imems.get 0) 0x0fe0#32 8 = readWords (sh5.imems.get 0) 0x0fe0#32 8 :=
    readWords_eq_of_agreeOutside hag6 (by decide) (by decide) (by decide)
  -- 7. fe_mul(0x0fc0, 0x0fc0, 0x0fe0)
  obtain ⟨h6pc, h6sp, h6a0, h6a1, h6a2, h6sh⟩ := evalSL_sgD6 c6 sh6 hsp6
  obtain ⟨c6a, sh6a, hex6j, hld6a, _, hnt6a, hnp6a, hpc6a, hra6a, hc6a, hsh6a⟩ :=
    exec_sl_call 3 0x0880 0x0886 sgD6Ops 162 2 0x0888#32 0x0928#32 sgD6_dec
      (by decide) rfl rfl hld6 hnt6 hnp6 hpc6 ⟨trivial, trivial, trivial, trivial⟩
      (by rw [h6pc, hpc6]; decide)
  rw [h6sh] at hsh6a
  subst sh6a
  have hf26 : (sh6.fifos.get 2).entries = [] := by rw [hfo6 2 (by decide), hf25]
  obtain ⟨c7, sh7, hex7, hld7, hfr7, h7f0, h7f1, h7f2, h7f3, hnt7, hnp7, hpc7, _, hsp7, _, hmul7⟩ :=
    fe_mul_spec (sp := 0x0fc0#32) (out := 0x0fc0#32) (pa := 0x0fc0#32) (pb := 0x0fe0#32)
      hld6a hnt6a hnp6a hpc6a (by rw [hc6a]; exact h6sp) (by rw [hc6a]; exact h6a0)
      (by rw [hc6a]; exact h6a1) (by rw [hc6a]; exact h6a2) hf26
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc7' : c7.pc = 0x0888#32 := by
    rw [hpc7, hra6a]
    decide
  -- 8. fe_freeze(0x0fc0)
  obtain ⟨h7pc, h7sp, h7a0, h7sh⟩ := evalSL_sgD7 c7 sh7 hsp7
  obtain ⟨c7a, sh7a, hex7j, hld7a, _, hnt7a, hnp7a, hpc7a, hra7a, hc7a, hsh7a⟩ :=
    exec_sl_call 1 0x0888 0x088a sgD7Ops 54 2 0x088c#32 0x08c0#32 sgD7_dec
      (by decide) rfl rfl hld7 hnt7 hnp7 hpc7' ⟨trivial, trivial⟩ (by rw [h7pc, hpc7']; decide)
  rw [h7sh] at hsh7a
  subst sh7a
  obtain ⟨c8, sh8, hex8, hld8, hfr8, hfo8, hf28, hnt8, hnp8, hpc8, _, hsp8, _, _, _, hfrz8⟩ :=
    fe_freeze_spec (dst := 0x0fc0#32) hld7a hnt7a hnp7a hpc7a (by rw [hc7a]; exact h7a0)
      (by decide) (by decide) (by decide) h7f2
  have hpc8' : c8.pc = 0x088c#32 := by
    rw [hpc8, hra7a]
    decide
  have hsp8' : c8.regs.X2 = 0x0fc0#32 := by
    rw [hsp8, hc7a]
    exact h7sp
  have hexAll :=
    hex0j.trans hex1 |>.trans hex1j |>.trans hex2 |>.trans hex2j |>.trans hex3 |>.trans
      hex3j |>.trans hex4 |>.trans hex4j |>.trans hex5 |>.trans hex5p |>.trans hex6 |>.trans
      hex6j |>.trans hex7 |>.trans hex7j |>.trans hex8
  have hpcList : ((List.map (fun t => BitVec.ofNat 32 t.1) sgD0Ops ++ [0x0858#32]) ++ feFreezePCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgD1Ops ++ [0x085c#32]) ++ initPPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgD2Ops ++ [0x0862#32]) ++ feAddsubPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgD3Ops ++ [0x0866#32]) ++ push8X18PCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgD4Ops ++ [0x086e#32]) ++ feFreezeCmovPCs ++
      List.map (fun t => BitVec.ofNat 32 t.1) sgD5Ops ++ popX2LoopPCs 8 ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgD6Ops ++ [0x0886#32]) ++ feMulPCs ++
      (List.map (fun t => BitVec.ofNat 32 t.1) sgD7Ops ++ [0x088a#32]) ++ feFreezePCs) =
      sgDonePCs := by
    simp only [sgDonePCs, sgD0Ops, sgD1Ops, sgD2Ops, sgD3Ops, sgD4Ops, sgD5Ops, sgD6Ops, sgD7Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc]
  rw [hpcList] at hexAll
  have hres : limbs32Val (readWords (sh8.imems.get 0) 0x0fc0#32 8) =
      feMul (limbs32Val x2Words) (safeGcdInv590 z) := by
    rw [hfrz8, hmul7, hx26, hzInv6, ← Nat.mul_mod_mod, hzInvMod]
    rfl
  refine ⟨c8, sh8, hexAll, hld8,
    hfr1.trans
      (hfr2.2.trans (hfr3.2.trans (hfr4.trans (hfr5.trans (hfr6.trans (hfr7.trans hfr8)))))),
    ?_, ?_, hf28, ?_, hnt8, hnp8, hpc8', hsp8', hres⟩
  · rw [hfo8 0 (by decide), h7f0, hfo6 0 (by decide), hfo5 0 (by decide), hfo4 0 (by decide),
      hfr3.1, hfr2.1, hfo1 0 (by decide)]
  · rw [hfo8 1 (by decide), h7f1, hf16]
  · rw [hfo8 3 (by decide), h7f3, hfo6 3 (by decide), hfo5 3 (by decide), hfo4 3 (by decide),
      hfr3.1, hfr2.1, hfo1 3 (by decide)]

/-- **Full 590-Step SafeGCD Inversion + Final `x2 * z2⁻¹` + `fe_freeze` (`0x07ca..0x088c`):**
Pure `BioExecPCs` specification over `BioIsa.stepCore` (zero Kraken types). -/
theorem safeGcd_driver_spec {x2Words : List (BitVec 32)} {c : BioCoreState} {sh : BioSharedState}
    (hsg : SafeGcd590Assumptions)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x07ca#32) (hsp : c.regs.X2 = 0x0f40#32)
    (hz : limbs32Val (readWords (sh.imems.get 0) 0x0f60#32 8) < p25519)
    (hx2Len : x2Words.length = 8) (hf1 : (sh.fifos.get 1).entries = x2Words)
    (hf2 : (sh.fifos.get 2).entries = []) :
    let z := limbs32Val (readWords (sh.imems.get 0) 0x0f60#32 8)
    ∃ c' sh',
      BioExecPCs safeGcdDriverPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      sh'.fifos.get 0 = sh.fifos.get 0 ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = [] ∧ sh'.fifos.get 3 = sh.fifos.get 3 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = 0x088c#32 ∧ c'.regs.X2 = 0x0fc0#32 ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0fc0#32 8) =
        feMul (limbs32Val x2Words) (safeGcdInv590 z) := by
  intro z
  obtain ⟨c1, sh1, hex1, hinv1, hfr1, hpc1, hem1⟩ := sg_init_spec hload hnt hnp hpc hsp hf2
  obtain ⟨c2, sh2, d2, f2, g2, M2, hit2, hex2, hinv2, hfr2, hfo2, hpc2, hem2⟩ :=
    sg_loop_19_spec hz hinv1 hpc1 hem1
  obtain ⟨c3, sh3, d3, f3, g3, M3, rem3, hit3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, hsp3,
      hf23, hrem3, hfnew3, hdnew3⟩ := sg_round_last_spec hz rfl hit2 hinv2 hpc2 hem2
  obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4, hsp4, hres⟩ :=
    sg_done_mul_freeze_spec hsg hz hit3 hld3 hnt3 hnp3 hpc3 hsp3 hx2Len
      (by rw [hfr3.1, hfo2 1 (by decide), hfr1.1, hf1]) hf23 hrem3 hfnew3 hdnew3
  refine ⟨c4, sh4, by simpa [safeGcdDriverPCs, List.append_assoc] using
      ((hex1.trans hex2).trans hex3).trans hex4,
    hld4, hfr1.2.trans (hfr2.trans (hfr3.2.trans hfr4)), ?_, h4f1, h4f2, ?_,
    hnt4, hnp4, hpc4, hsp4, hres⟩
  · rw [h4f0, hfr3.1, hfo2 0 (by decide), hfr1.1]
  · rw [h4f3, hfr3.1, hfo2 3 (by decide), hfr1.1]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
