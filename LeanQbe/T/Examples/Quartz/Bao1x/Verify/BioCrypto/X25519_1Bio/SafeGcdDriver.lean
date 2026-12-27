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
    rcases divstep2Iter m d f g with ⟨d1, f1, g1, M1⟩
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
      · rw [show g1 % 2 = 0 by omega, Int.zero_mul, Int.add_zero]
        exact ⟨hf1, hfb1, ⟨by omega, by omega⟩, by omega, by omega⟩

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
  rw [show (((w0.toNat + 2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat +
      2 ^ 32 * (w4.toNat + 2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat +
      2 ^ 32 * (w7.toNat + 2 ^ 32 * 0)))))))) : Nat) : Int) + 2 ^ 256 * w8.toInt =
      (w0.toNat : Int) + (2 ^ 32 : Int) * tail by omega, hq, Int.mul_assoc,
    Int.add_mul_emod_self_left]

private theorem limbs9Signed_top_bound (ws : List (BitVec 32)) (hlen : ws.length = 9)
    (hb : -2 ^ 255 < limbs9Signed ws ∧ limbs9Signed ws < 2 ^ 255) :
    (ws[8]'(by omega)).toInt.natAbs ≤ 2 ^ 28 := by
  have heq : limbs9Signed ws =
      (limbs32Val (ws.take 8) : Int) + (2 ^ 256 : Int) * (ws[8]'(by omega)).toInt := by
    rcases ws with _ | ⟨_,
      _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try cases hlen
    rfl
  have hlo : limbs32Val (ws.take 8) < 2 ^ 256 := by
    have := limbs32Val_lt_pow (ws.take 8)
    rw [List.length_take, hlen, Nat.min_eq_left (by omega)] at this
    simpa using this
  omega

private theorem limbs9Signed_word2_of_val (ws : List (BitVec 32)) (hlen : ws.length = 9)
    (isNeg : Bool) (h : limbs9Signed ws = if isNeg then -1 else 0) :
    ws[2]'(by omega) = if isNeg then 0xffffffff#32 else 0#32 := by
  rcases ws with _ | ⟨w0,
    _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  have := w0.isLt
  have := w1.isLt
  have := w2.isLt
  have := w3.isLt
  have := w4.isLt
  have := w5.isLt
  have := w6.isLt
  have := w7.isLt
  simp only [limbs9Signed, limbs32Val] at h
  cases isNeg <;> exact BitVec.eq_of_toNat_eq (by simp at h ⊢; omega)

private theorem limbs9Signed_append_zero (ws : List (BitVec 32)) (hlen : ws.length = 8) :
    limbs9Signed (ws ++ [0#32]) = (limbs32Val ws : Int) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases hlen
  simp only [List.cons_append, List.nil_append, limbs9Signed, limbs32Val,
    show (0#32 : BitVec 32).toInt = 0 from rfl]
  omega

private theorem readWords_e0_eq {sh : BioSharedState} (hload : x25519Loaded sh) :
    readWords (sh.imems.get 0) 0x07e4#32 8 = inv2_590Words := by
  simp only [readWords, inv2_590Words,
    show (0x07e4#32 : BitVec 32) + 4#32 = 0x07e8#32 from rfl,
    show (0x07e8#32 : BitVec 32) + 4#32 = 0x07ec#32 from rfl,
    show (0x07ec#32 : BitVec 32) + 4#32 = 0x07f0#32 from rfl,
    show (0x07f0#32 : BitVec 32) + 4#32 = 0x07f4#32 from rfl,
    show (0x07f4#32 : BitVec 32) + 4#32 = 0x07f8#32 from rfl,
    show (0x07f8#32 : BitVec 32) + 4#32 = 0x07fc#32 from rfl,
    show (0x07fc#32 : BitVec 32) + 4#32 = 0x0800#32 from rfl]
  simp only [List.cons.injEq, and_true]
  exact ⟨(x25519Loaded_readWord hload (i := 505) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 506) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 507) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 508) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 509) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 510) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 511) (by decide)).trans (by decide),
    (x25519Loaded_readWord hload (i := 512) (by decide)).trans (by decide)⟩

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

/-! ## 3. SafeGCD Loop Invariant, Helpers & Initialization (`0x07ca..0x0810`) -/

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

local macro "sg_reg " hc:term "," ops:term "," hsp:term : tactic =>
  `(tactic| (
    rw [$hc:term]
    dsimp [$ops:term, evalSLBlock, execMini, setSReg, getSReg,
      evalBinOp, evalImmOp, BioRegs.set, BioRegs.get]
    rw [$hsp:term]
    decide))
local macro "sg_sp " hsp':term "," hc:term "," ops:term "," hsp:term : tactic =>
  `(tactic| (
    rw [$hsp':term, $hc:term]
    simpa [$ops:term, evalSLBlock, execMini, setSReg, BioRegs.set] using $hsp:term))
local macro "sg_set " hc:term "," h:term : tactic =>
  `(tactic| (
    rw [$hc:term]
    dsimp only [setSReg, BioRegs.set]
    exact $h:term))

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
  obtain ⟨c0, sh0, hex0j, hld0, _, hnt0, hnp0, hpc0, hra0, hc0, hsh0⟩ :=
    bioExecPCs_sl_call 4 0x07ca 0x07d2 sgI0Ops (-1604) 2 0x07d4#32 0x018e#32 sgI0_dec
      hload hnt hnp hpc ⟨trivial, trivial, trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgI0Ops c sh).2 = sh from rfl] at hsh0
  subst sh0
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hnt1, hnp1, hpc1, _, hsp1, _, _, hag1, hrw1⟩ :=
    copy_w_spec (src := 0x0f60#32) (dst := 0x0f30#32) (n := 8) hld0 hnt0 hnp0 hpc0
      (by rw [hc0]; sl_dsimp [sgI0Ops]; rw [hsp]; decide)
      (by rw [hc0]; sl_dsimp [sgI0Ops]; rw [hsp]; decide)
      (by rw [hc0]; sl_dsimp [sgI0Ops]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc1' : c1.pc = 0x07d4#32 := by
    rw [hpc1, hra0]
    decide
  have hsp1' : c1.regs.X2 = 0x0f30#32 := by
    rw [hsp1, hc0]
    sl_dsimp [sgI0Ops]
    rw [hsp]
    decide
  obtain ⟨c2a, sh2a, hex2j, hld2a, _, hnt2a, hnp2a, hpc2a, hra2a, hc2a, hsh2a⟩ :=
    bioExecPCs_sl_call 2 0x07d4 0x07d8 sgI1Ops 220 2 0x07da#32 0x08b4#32 sgI1_dec
      hld1 hnt1 hnp1 hpc1' ⟨trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgI1Ops c1 sh1).2 = sh1 from rfl] at hsh2a
  subst sh2a
  obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, _, hsp2, _, _, hag2, hrw2⟩ :=
    zero_w_spec (dst := 0x0f50#32) (n := 28) hld2a hnt2a hnp2a hpc2a
      (by sg_reg hc2a, sgI1Ops, hsp1')
      (by rw [hc2a]; sl_dsimp [sgI1Ops]; decide)
      (by decide) (by decide) (by decide) (by decide)
  have hpc2' : c2.pc = 0x07da#32 := by
    rw [hpc2, hra2a]
    decide
  have hsp2' : c2.regs.X2 = 0x0f30#32 := by sg_sp hsp2, hc2a, sgI1Ops, hsp1'
  obtain ⟨c3a, sh3a, hex3j, hld3a, _, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    bioExecPCs_sl_call 1 0x07da 0x07dc sgI2Ops 194 2 0x07de#32 0x089e#32 sgI2_dec
      hld2 hnt2 hnp2 hpc2' ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgI2Ops c2 sh2).2 = sh2 from rfl] at hsh3a
  subst sh3a
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, _, _, hag3, hrw3⟩ :=
    init_p_spec (dst := 0x0f78#32) hld3a hnt3a hnp3a hpc3a
      (by sg_reg hc3a, sgI2Ops, hsp2') (by decide) (by decide) (by decide)
  have hpc3' : c3.pc = 0x07de#32 := by
    rw [hpc3, hra3a]
    decide
  have hsp3' : c3.regs.X2 = 0x0f30#32 := by sg_sp hsp3, hc3a, sgI2Ops, hsp2'
  have hex3n := ((((hex0j.trans hex1).trans hex2j).trans hex2).trans hex3j).trans hex3
    |>.trans (bioExecPCs_nop_07de hld3 hnt3 hnp3 hpc3')
    |>.trans (bioExecPCs_jal0 0x07e0 .x10 36 4 0x07e4#32 0x0804#32 hld3 hnt3 hnp3 rfl)
  let c3b : BioCoreState :=
    { setSReg { c3 with pc := 0x07e0#32 } .x10 0x07e4#32 with pc := 0x0804#32 }
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    bioExecPCs_sl_call (c := c3b) 2 0x0804 0x0808 sgI3Ops (-1658) 2 0x080a#32 0x018e#32 sgI3_dec
      hld3 (by simpa [c3b, setSReg] using hnt3) (by simpa [c3b, setSReg] using hnp3) rfl
      ⟨trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgI3Ops c3b sh3).2 = sh3 from rfl] at hsh4a
  subst sh4a
  obtain ⟨c4, sh4, hex4, hld4, hfr4, hnt4, hnp4, hpc4, _, hsp4, _, _, hag4, hrw4⟩ :=
    copy_w_spec (src := 0x07e4#32) (dst := 0x0fc0#32) (n := 8) hld4a hnt4a hnp4a hpc4a
      (by rw [hc4a]; rfl)
      (by rw [hc4a]; sl_dsimp [c3b, sgI3Ops]; rw [hsp3']; decide)
      (by rw [hc4a]; sl_dsimp [c3b, sgI3Ops]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc4' : c4.pc = 0x080a#32 := by
    rw [hpc4, hra4a]
    decide
  have hsp4' : c4.regs.X2 = 0x0f30#32 := by
    rw [hsp4, hc4a]
    simpa [c3b, sgI3Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp3'
  obtain ⟨hex5, hld5, hfr5, hnt5, hnp5⟩ :=
    bioExecPCs_of_slBlock 3 0x080a sgI4Ops c4 sh4 sgI4_dec hld4 hnt4 hnp4 hpc4' (by
      sl_dsimp [sgI4Ops]
      rw [hsp4']
      exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial, trivial⟩)
  sl_dsimp [sgI4Ops] at hex5 hld5 hfr5 hnt5 hnp5
  simp only [hsp4', hpc4',
    show ((0x0f30#32 + (Int64.toBitVec 108).setWidth 32).extractLsb' 2 10) = 999#10 from by decide,
    show (0#32 + (Int64.toBitVec (-1)).setWidth 32) =
      0xffffffff#32 from by decide] at hex5 hld5 hfr5 hnt5 hnp5
  have hffAll : BioFullFrame sh sh4 := hfr1.trans (hfr2.trans (hfr3.trans hfr4))
  let im5 := (sh4.imems.get 0).writeWord 999#10 0xffffffff#32
  have hag5 : imemAgreeOutside (sh4.imems.get 0) im5 999 1000 :=
    imemAgreeOutside_writeWord (by decide) (by decide) 0xffffffff#32
  have hg_lo : readWords im5 0x0f30#32 8 = readWords (sh.imems.get 0) 0x0f60#32 8 := by
    rw [readWords_agree hag5,
      readWords_agree hag4,
      readWords_agree hag3,
      readWords_agree hag2, hrw1]
  have hg_hi : im5.readWord 980#10 = 0#32 := by
    rw [hag5 980#10 (by decide), hag4 980#10 (by decide), hag3 980#10 (by decide)]
    have h0 := readWords_getElem (sh2.imems.get 0) 0x0f50#32 28 0 (by decide) (by decide)
    simp only [hrw2] at h0
    exact h0.symm
  have hf_lo : readWords im5 0x0f78#32 8 = p25519Words := by
    rw [readWords_agree hag5,
      readWords_agree hag4, hrw3]
  have hf_hi : im5.readWord 998#10 = 0#32 := by
    rw [hag5 998#10 (by decide), hag4 998#10 (by decide), hag3 998#10 (by decide)]
    have h18 := readWords_getElem (sh2.imems.get 0) 0x0f50#32 28 18 (by decide) (by decide)
    simp only [hrw2] at h18
    exact h18.symm
  have hd_eq : readWords im5 0x0fa0#32 8 = List.replicate 8 0#32 := by
    rw [readWords_agree hag5,
      readWords_agree hag4,
      readWords_agree hag3]
    have hs :=
      congrArg (List.drop 20) (readWords_append (sh2.imems.get 0) 0x0f50#32 20 8 (by decide))
    rw [hrw2] at hs
    simp only [List.drop_append_of_le_length (Nat.le_of_eq (readWords_length _ _ _).symm),
      show (0x0f50#32 : BitVec 32) + BitVec.ofNat 32 (4 * 20) = 0x0fa0#32 from rfl] at hs
    exact hs.symm
  have he_eq : readWords im5 0x0fc0#32 8 = inv2_590Words := by
    rw [readWords_agree hag5, hrw4]
    exact readWords_e0_eq hld3
  have hexAll : BioExecPCs sgInitPCs c sh
      { c4 with
        pc := 0x0810#32
        regs := { c4.regs with X2 := 0x0f30#32, X13 := 0xffffffff#32 }
        eventMask := 20#32 }
      { sh4 with imems := sh4.imems.set 0 im5 } := by
    simpa [sgInitPCs, sgI0Ops, sgI1Ops, sgI2Ops, sgI3Ops, sgI4Ops, List.append_assoc, im5]
      using ((hex3n.trans hex4j).trans hex4).trans hex5
  refine ⟨_, _, hexAll,
    ⟨hld5, hnt5, hnp5, rfl, by simpa [hffAll.1] using hf2,
      by simp only [Vec4.get_set_same, im5, WordMem.readWord_writeWord_same]
         decide,
      ?_, ?_,
      by simp only [Vec4.get_set_same, hd_eq, show limbs32Val (List.replicate 8 0#32) = 0 from rfl]
         omega,
      by simp only [Vec4.get_set_same, he_eq, limbs32Val_inv2_590Words, inv2_590]
         omega,
      by simp only [Vec4.get_set_same, hd_eq, show limbs32Val (List.replicate 8 0#32) = 0 from rfl,
        DivstepMat.id]
         simp,
      by simp only [Vec4.get_set_same, he_eq, limbs32Val_inv2_590Words, DivstepMat.id]
         simp⟩,
    hffAll.trans ⟨rfl, hfr5⟩, rfl, rfl⟩
  · have hf9 : readWords im5 0x0f78#32 9 = p25519Words ++ [0#32] := by
      rw [readWords_append _ 0x0f78#32 8 1 (by decide), hf_lo]
      simp only [readWords, show (0x0f78#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0f98#32
        from rfl, show (0x0f98#32 : BitVec 32).extractLsb' 2 10 = 998#10 from rfl, hf_hi]
    simp only [Vec4.get_set_same, hf9, limbs9Signed_append_zero p25519Words rfl,
      limbs32Val_p25519Words]
  · have hg9 : readWords im5 0x0f30#32 9 = readWords (sh.imems.get 0) 0x0f60#32 8 ++ [0#32] := by
      rw [readWords_append _ 0x0f30#32 8 1 (by decide), hg_lo]
      simp only [readWords, show (0x0f30#32 : BitVec 32) + BitVec.ofNat 32 (4 * 8) = 0x0f50#32
        from rfl, show (0x0f50#32 : BitVec 32).extractLsb' 2 10 = 980#10 from rfl, hg_hi]
    simp only [Vec4.get_set_same, hg9, limbs9Signed_append_zero _ (readWords_length _ _ _)]
    rfl

/-! ## 4. SafeGCD Loop Rounds (Unified Head + Full 30-Step & 20th 20-Step Rounds) -/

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

private theorem mul_mod_combine {a b u v c d e : Int} {p : Nat}
    (hc : c % p = (a * e) % p) (hd : d % p = (b * e) % p) :
    (u * c + v * d) % p = ((u * a + v * b) * e) % p := by
  rw [Int.add_emod, Int.mul_emod u c, Int.mul_emod v d, hc, hd,
    ← Int.mul_emod u (a * e), ← Int.mul_emod v (b * e), ← Int.add_emod]
  rw [show u * (a * e) + v * (b * e) = (u * a + v * b) * e by grind]

private theorem top_limb_bound_of_eq {im : Imem} {base topAddr : BitVec 32} {v : Int}
    (htop : topAddr = base + 32#32) (hhi : base.toNat + 36 ≤ 0x1000)
    (heq : limbs9Signed (readWords im base 9) = v) (hb : -2 ^ 255 < v ∧ v < 2 ^ 255) :
    (im.readWord (topAddr.extractLsb' 2 10)).toInt.natAbs ≤ 2 ^ 28 := by
  have h8 := readWords_getElem im base 9 8 (by decide) hhi
  have h8b :=
    limbs9Signed_top_bound (readWords im base 9) (readWords_length _ _ _) (by rw [heq]; exact hb)
  subst htop
  simpa [h8, show BitVec.ofNat 32 (4 * 8) = 32#32 from rfl] using h8b

/-- Unified first half of a SafeGCD round (`0x0810..0x0834` branch):
handles both full 30-step rounds (`isLast = false`, `rem > 0`) and the final 20-step round
(`isLast = true`, `rem = 0`). -/
private theorem sg_round_head_spec (isLast : Bool) {z k rem : Nat} {d f g : Int} {M : DivstepMat}
    {c : BioCoreState} {sh : BioSharedState}
    (hz : z < p25519) (hk : k ≤ 570)
    (hrem : if isLast then rem = 0 else 0 < rem ∧ rem ≤ 19)
    (hiter : divstep2Iter k 1 p25519 (z : Int) = (d, f, g, M))
    (hinv : SgLoopInv d f g M c sh) (hpc : c.pc = 0x0810#32)
    (hcnt : c.eventMask = BitVec.ofNat 32 (rem + 1)) :
    let n := if isLast then 20 else 30
    let headPCs :=
      [0x0810#32, 0x0812#32, 0x0814#32] ++ (if isLast then [0x0818#32] else []) ++
      [0x081a#32, 0x081c#32, 0x081e#32, 0x0820#32] ++ divstepsNPCs n ++
      [0x0822#32, 0x0824#32] ++ (if isLast then [] else [0x0828#32, 0x082a#32]) ++
      [0x082c#32, 0x082e#32] ++ sgUpdateFgPCs ++
      [0x0830#32, 0x0832#32] ++ sgUpdateDePCs ++ [0x0834#32]
    ∃ c' sh' d' f' g', ∃ (Msub : DivstepMat) (rem3 : Nat),
      divstep2Iter (k + n) 1 p25519 (z : Int) = (d', f', g', Msub.mul M) ∧
      Msub.apply f g = (2 ^ n * f', 2 ^ n * g') ∧
      BioExecPCs headPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) ∧
      (if isLast then (sh'.fifos.get 2).entries = []
       else ∃ qv rv : BitVec 32, (sh'.fifos.get 2).entries = [qv, rv] ∧
         qv.toInt = Msub.q ∧ rv.toInt = Msub.r ∧ qv.toInt.natAbs + rv.toInt.natAbs ≤ 2 ^ 30) ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧
      c'.pc = (if isLast then 0x0856#32 else 0x0838#32) ∧
      c'.regs.X2 = 0x0f30#32 ∧ c'.eventMask = BitVec.ofNat 32 rem ∧
      d' = -(2 * ((sh'.imems.get 0).readWord 999#10).toInt + 1) ∧
      readWords (sh'.imems.get 0) 0x0f78#32 9 = readWords (sh.imems.get 0) 0x0f78#32 9 ∧
      readWords (sh'.imems.get 0) 0x0f30#32 9 = readWords (sh.imems.get 0) 0x0f30#32 9 ∧
      readWords (sh'.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 ∧
      readWords (sh'.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 ∧
      rem3 < 2 ^ 30 ∧
      2 ^ 30 * limbs9Signed (readWords (sh'.imems.get 0) 0x0f54#32 9) + (rem3 : Int) = 2 ^ n * f' ∧
      limbs32Val (readWords (sh'.imems.get 0) 0x0fe0#32 8) < 7 * 2 ^ 253 ∧
      (limbs32Val (readWords (sh'.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
        ((Msub.mul M).v * inv2_590 : Int) % p25519 := by
  intro n headPCs
  rcases hinv with ⟨hld, hnt, hnp, hsp, hf2, hdEq, hfEq, hgEq, hdB, heB, hdM, heM⟩
  have hbd := divstep2Iter_bounds k 1 p25519 (z : Int) rfl (by unfold p25519; omega)
    (by unfold p25519 at hz; omega)
  rw [hiter] at hbd
  rcases hbd with ⟨hfOdd, hfBnd, hgBnd, hdBnd⟩
  have hsi := divstep2_iter_invariant n d f g hfOdd
  have hadd := divstep2Iter_add k n 1 p25519 (z : Int)
  rcases hiterN : divstep2Iter n d f g with ⟨d', f', g', Msub⟩
  rw [hiterN] at hsi
  rw [hiter] at hadd
  dsimp only at hadd
  rw [hiterN] at hadd
  have hremEq : (BitVec.ofNat 32 rem == 0#32) = isLast := by
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrem
      exact beq_eq_false_iff_ne.mpr (bv32_ne_zero hrem.1 (by omega))
    · simp only [↓reduceIte] at hrem
      subst hrem
      rfl
  -- Step 1: 0x0810..0x0814 (+ optional 0x0818) -> 0x081a with X7 = n
  have h01 : ∃ c0b,
      BioExecPCs ([0x0810#32, 0x0812#32,
        0x0814#32] ++ if isLast then [0x0818#32] else []) c sh c0b sh ∧
      c0b.trapped = false ∧ c0b.pendingWb = none ∧ c0b.pc = 0x081a#32 ∧
      c0b.regs.X2 = 0x0f30#32 ∧ c0b.regs.X7 = BitVec.ofNat 32 n ∧
      c0b.eventMask = BitVec.ofNat 32 rem := by
    have he0 : let r := evalSLBlock sgL0Ops c sh
        r.1.pc = 0x0814#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X7 = 30#32 ∧
        r.1.eventMask = BitVec.ofNat 32 rem ∧ r.2 = sh := by
      rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
      dsimp only at hpc hsp hcnt
      subst hpc hsp hcnt
      sl_dsimp [sgL0Ops]
      exact ⟨by decide, rfl, by decide, bv32_dec rem, rfl⟩
    obtain ⟨c0a, sh0a, hex0a, hld0a, _, hnt0a, hnp0a, hpc0a, hc0a, hsh0a⟩ :=
      bioExecPCs_sl_branch 2 0x0810 0x0814 1 sgL0Ops .x27 .x0 6 4 0x081a#32 0x0818#32 (!isLast)
        sgL0_dec hld hnt hnp hpc ⟨trivial, trivial, trivial⟩
        (by dsimp only [brCond]; change ((evalSLBlock sgL0Ops c sh).1.eventMask != 0#32) = !isLast
            rw [he0.2.2.2.1]; cases isLast <;> simp [bne, hremEq])
    rw [he0.2.2.2.2] at hsh0a
    subst sh0a
    cases isLast
    · exact ⟨c0a, by simpa [sgL0Ops] using hex0a, hnt0a, hnp0a, hpc0a, by rw [hc0a]; exact he0.2.1,
        by
          rw [hc0a]
          exact he0.2.2.1,
        by
          rw [hc0a]
          exact he0.2.2.2.1⟩
    · obtain ⟨hex0b, _, _, hnt0b, hnp0b⟩ := bioExecPCs_of_slBlock 1 0x0818 sgL0bOps c0a sh
        sgL0b_dec hld0a hnt0a hnp0a hpc0a ⟨trivial, trivial⟩
      refine ⟨_, by simpa [sgL0Ops, sgL0bOps, List.append_assoc] using hex0a.trans hex0b,
        hnt0b, hnp0b, ?_, ?_, ?_, ?_⟩
      · sl_dsimp [sgL0bOps]
        rw [hpc0a]
        decide
      · rw [hc0a] at *
        exact he0.2.1
      · sl_dsimp [sgL0bOps]
        decide
      · rw [hc0a] at *
        exact he0.2.2.2.1
  obtain ⟨c0b, hex01, hnt0b, hnp0b, hpc0b, hsp0b, ht20b, hem0b⟩ := h01
  -- Step 2: 0x081a..0x0820 + divsteps_n
  have he1 : let r := evalSLBlock sgL1Ops c0b sh
      r.1.pc = 0x0820#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X7 = BitVec.ofNat 32 n ∧
      r.1.regs.X10 = (sh.imems.get 0).readWord 999#10 ∧
      r.1.regs.X11 = (sh.imems.get 0).readWord 990#10 ∧
      r.1.regs.X12 = (sh.imems.get 0).readWord 972#10 ∧
      r.1.eventMask = BitVec.ofNat 32 rem ∧ r.2 = sh := by
    rcases c0b with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc0b hsp0b ht20b hem0b
    subst hpc0b hsp0b ht20b hem0b
    sl_dsimp [sgL1Ops]
    exact ⟨by decide, rfl, rfl,
      by rw [show ((0x0f30#32 + (Int64.toBitVec 108).setWidth 32).extractLsb' 2 10) =
        999#10 from by decide],
      by rw [show ((0x0f30#32 + (Int64.toBitVec 72).setWidth 32).extractLsb' 2 10) =
        990#10 from by decide],
      by rw [show ((0x0f30#32 + (Int64.toBitVec 0).setWidth 32).extractLsb' 2 10) =
        972#10 from by decide],
      rfl, rfl⟩
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    bioExecPCs_sl_call (c := c0b) 3 0x081a 0x0820 sgL1Ops 1436 2 0x0822#32 0x0dbc#32 sgL1_dec
      hld hnt0b hnp0b hpc0b (by
        sl_dsimp [sgL1Ops]
        rw [hsp0b]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
          trivial⟩)
  rw [he1.2.2.2.2.2.2.2] at hsh1a
  subst sh1a
  have hn0 : 0 < n := by cases isLast <;> decide
  have hn30 : n ≤ 30 := by cases isLast <;> decide
  obtain ⟨c1, hex1, hnt1, hnp1, hpc1, _, hsp1, _, hem1, hd1', hu1, hv1, hq1, hr1, huvB1, hqrB1⟩ :=
    divsteps_n_spec_of hiterN hn0 hn30 hld1a hnt1a hnp1a hpc1a
      (by sg_set hc1a, he1.2.2.1)
      (by rw [hc1a]; dsimp only [setSReg, BioRegs.set]; rw [he1.2.2.2.1]; omega)
      (by rw [hc1a]; dsimp only [setSReg, BioRegs.set]; rw [he1.2.2.2.1]; exact hdEq) hfOdd
      (by rw [← hfEq, ← limbs9Signed_head_mod _ (readWords_length _ _ _) hn30, hc1a];
          dsimp only [setSReg, BioRegs.set]; rw [he1.2.2.2.2.1]; rfl)
      (by rw [← hgEq, ← limbs9Signed_head_mod _ (readWords_length _ _ _) hn30, hc1a];
          dsimp only [setSReg, BioRegs.set]; rw [he1.2.2.2.2.2.1]; rfl)
  have hpc1' : c1.pc = 0x0822#32 := by
    rw [hpc1, hra1a]
    decide
  have hsp1' : c1.regs.X2 = 0x0f30#32 := hsp1.trans (by sg_set hc1a, he1.2.1)
  have hem1' : c1.eventMask = BitVec.ofNat 32 rem := hem1.trans (by sg_set hc1a, he1.2.2.2.2.2.2.1)
  -- Step 3: 0x0822..0x0824 + (0x0828..0x082e or 0x082c..0x082e) -> 0x0e52
  have he2 : let r := evalSLBlock sgL2Ops c1 sh
      r.1.pc = 0x0824#32 ∧ r.1.regs = c1.regs ∧ r.1.eventMask = BitVec.ofNat 32 rem ∧
      r.2.imems.get 0 = (sh.imems.get 0).writeWord 999#10 c1.regs.X10 ∧ r.2.fifos = sh.fifos := by
    rcases c1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc1' hsp1' hem1'
    subst hpc1' hsp1' hem1'
    sl_dsimp [sgL2Ops]
    exact ⟨by decide, rfl, rfl, by rw [Vec4.get_set_same,
      show ((0x0f30#32 + (Int64.toBitVec 108).setWidth 32).extractLsb' 2 10) =
        999#10 from by decide], rfl⟩
  obtain ⟨c2b, sh2, hex2b, hld2, hfr2, hnt2, hnp2, hpc2b, hc2b, hsh2⟩ :=
    bioExecPCs_sl_branch 1 0x0822 0x0824 0 sgL2Ops .x27 .x0 8 4 0x082c#32 0x0828#32 isLast sgL2_dec
      hld1a hnt1 hnp1 hpc1' (by
        sl_dsimp [sgL2Ops]
        rw [hsp1']
        exact ⟨⟨by decide, by decide, by decide⟩, trivial⟩)
      (by dsimp only [brCond]; change ((evalSLBlock sgL2Ops c1 sh).1.eventMask == 0#32) = isLast
          rw [he2.2.2.1]; exact hremEq)
  have hsh2_eq : sh2.imems.get 0 = (sh.imems.get 0).writeWord 999#10 c1.regs.X10 := by
    rw [hsh2]
    exact he2.2.2.2.1
  have hag2 : imemAgreeOutside (sh.imems.get 0) (sh2.imems.get 0) 999 1000 := by
    rw [hsh2_eq]
    exact imemAgreeOutside_writeWord (by decide) (by decide) _
  have hsh2_f : sh2.fifos = sh.fifos := by
    rw [hsh2]
    exact he2.2.2.2.2
  have h2regs : c2b.regs = c1.regs := by
    rw [hc2b]
    exact he2.2.1
  have h2em : c2b.eventMask = BitVec.ofNat 32 rem := by
    rw [hc2b]
    exact he2.2.2.1
  have hcall3 : ∃ c3a sh3a,
      BioExecPCs ((if isLast then [] else [0x0828#32, 0x082a#32]) ++ [0x082c#32, 0x082e#32])
        c2b sh2 c3a sh3a ∧
      x25519Loaded sh3a ∧ BioNonFifoFrame sh2 sh3a ∧ sh3a.imems = sh2.imems ∧
      (∀ fid : FifoId, fid ≠ 2 → sh3a.fifos.get fid = sh.fifos.get fid) ∧
      (if isLast then (sh3a.fifos.get 2).entries = []
       else (sh3a.fifos.get 2).entries = [c1.regs.X5, c1.regs.X6]) ∧
      c3a.trapped = false ∧ c3a.pendingWb = none ∧ c3a.pc = 0x0e52#32 ∧ c3a.regs.X1 = 0x0830#32 ∧
      c3a.regs.X2 = 0x0f30#32 ∧ c3a.regs.X8 = c1.regs.X8 ∧ c3a.regs.X9 = c1.regs.X9 ∧
      c3a.regs.X10 = 0x0f54#32 ∧ c3a.eventMask = BitVec.ofNat 32 rem := by
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpc2b ⊢
      have he3 : let r := evalSLBlock sgL3Ops c2b sh2
          r.1.pc = 0x082e#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X8 = c1.regs.X8 ∧
          r.1.regs.X9 = c1.regs.X9 ∧ r.1.regs.X10 = 0x0f54#32 ∧ r.1.eventMask =
            BitVec.ofNat 32 rem ∧
          r.2.imems = sh2.imems ∧ (r.2.fifos.get 2).entries = [c1.regs.X5, c1.regs.X6] ∧
          (∀ fid : FifoId, fid ≠ 2 → r.2.fifos.get fid = sh.fifos.get fid) := by
        rcases c2b with ⟨_, regs2b, _, _, _, _⟩
        dsimp only at hpc2b h2regs h2em
        subst hpc2b h2regs h2em
        sl_dsimp [sgL3Ops]
        rw [hsp1']
        refine ⟨by decide, rfl, rfl, rfl, by decide, rfl, rfl,
          by simp [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hsh2_f, hf2],
          fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne),
            Vec4.get_set_of_ne _ (Ne.symm hne), hsh2_f]⟩
      obtain ⟨c3a, sh3a, hex3j, hld3a, hfr3a, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
        bioExecPCs_sl_call (c := c2b) (sh := sh2) 3 0x0828 0x082e sgL3Ops 1572 2 0x0830#32 0x0e52#32
          sgL3_dec hld2 hnt2 hnp2 hpc2b (by
            sl_dsimp [sgL3Ops]
            simp only [hsh2_f, BioFifo.writable, BioFifo.push, bioFifoDepth, Vec4.get_set_same, hf2]
            exact ⟨by decide, by simp, trivial, trivial⟩)
      exact ⟨c3a, sh3a, by simpa [sgL3Ops] using hex3j, hld3a, hfr3a,
        by rw [hsh3a]; exact he3.2.2.2.2.2.2.1,
        fun fid hne => by
          rw [hsh3a]
          exact he3.2.2.2.2.2.2.2.2 fid hne,
        by rw [hsh3a]
           exact he3.2.2.2.2.2.2.2.1, hnt3a, hnp3a, hpc3a, hra3a,
        by sg_set hc3a, he3.2.1, by sg_set hc3a, he3.2.2.1, by sg_set hc3a, he3.2.2.2.1,
        by sg_set hc3a, he3.2.2.2.2.1, by sg_set hc3a, he3.2.2.2.2.2.1⟩
    · simp only [↓reduceIte, List.nil_append] at hpc2b ⊢
      obtain ⟨c3a, sh3a, hex3j, hld3a, hfr3a, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
        bioExecPCs_sl_call (c := c2b) (sh := sh2) 1 0x082c 0x082e sgL3bOps 1572 2 0x0830#32
          0x0e52#32 sgL3b_dec hld2 hnt2 hnp2 hpc2b ⟨trivial, trivial⟩
      rw [show (evalSLBlock sgL3bOps c2b sh2).2 = sh2 from rfl] at hsh3a
      subst sh3a
      exact ⟨c3a, sh2, by simpa [sgL3bOps] using hex3j, hld3a, hfr3a, rfl,
        fun _ _ => by rw [hsh2_f], by rw [hsh2_f, hf2], hnt3a, hnp3a, hpc3a, hra3a,
        by rw [hc3a]
           sl_dsimp [sgL3bOps]
           rw [h2regs, hsp1'],
        by rw [hc3a]
           sl_dsimp [sgL3bOps]
           rw [h2regs],
        by rw [hc3a]
           sl_dsimp [sgL3bOps]
           rw [h2regs],
        by rw [hc3a]
           sl_dsimp [sgL3bOps]
           rw [h2regs, hsp1']
           decide,
        by rw [hc3a]
           sl_dsimp [sgL3bOps]
           exact h2em⟩
  obtain ⟨c3a, sh3a, hex3j, hld3a, hfr3a, hsh3a_im, hsh3a_fo, hsh3a_f2, hnt3a, hnp3a, hpc3a,
    hra3a, hsp3a, hu3a, hv3a, ha03a, hem3a⟩ := hcall3
  -- Step 4: sg_update_fg(0x0f54) + 0x0830..0x0832 + sg_update_de(0x0fe0) + 0x0834 branch
  have hf_im2 : readWords (sh3a.imems.get 0) 0x0f78#32 9 = readWords (sh.imems.get 0) 0x0f78#32 9 :=
    by
    rw [hsh3a_im]
    exact readWords_agree hag2
  have hg_im2 : readWords (sh3a.imems.get 0) 0x0f30#32 9 = readWords (sh.imems.get 0) 0x0f30#32 9 :=
    by
    rw [hsh3a_im]
    exact readWords_agree hag2
  have hd_im2 : readWords (sh3a.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [hsh3a_im]
    exact readWords_agree hag2
  have he_im2 : readWords (sh3a.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [hsh3a_im]
    exact readWords_agree hag2
  have huvB30 : c1.regs.X8.toInt.natAbs + c1.regs.X9.toInt.natAbs ≤ 2 ^ 30 :=
    Nat.le_trans huvB1 (Nat.pow_le_pow_right (by decide) hn30)
  obtain ⟨c3, sh3, rem3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, hu3, hv3, hem3, hag3, hrem3,
    hfg3⟩ := sg_update_fg_spec (sp := 0x0f30#32) (out := 0x0f54#32) hld3a hnt3a hnp3a hpc3a hsp3a
      ha03a (by decide) (by decide) (by decide) (Or.inl rfl) (by rw [hu3a, hv3a]; exact huvB30)
      (top_limb_bound_of_eq (base := 0x0f78#32) rfl (by decide) (by rw [hf_im2, hfEq]) hfBnd)
      (top_limb_bound_of_eq (base := 0x0f30#32) rfl (by decide) (by rw [hg_im2, hgEq]) hgBnd)
  have hpc3' : c3.pc = 0x0830#32 := by
    rw [hpc3, hra3a]
    decide
  rw [hu3a] at hu3
  rw [hv3a] at hv3
  rw [hem3a] at hem3
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    bioExecPCs_sl_call (c := c3) (sh := sh3) 1 0x0830 0x0832 sgL4Ops 1654 2 0x0834#32 0x0ea8#32
      sgL4_dec hld3 hnt3 hnp3 hpc3' ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgL4Ops c3 sh3).2 = sh3 from rfl] at hsh4a
  subst sh4a
  have hd_im3 : readWords (sh3.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [readWords_agree hag3, hd_im2]
  have he_im3 : readWords (sh3.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [readWords_agree hag3, he_im2]
  obtain ⟨c4, sh4, hex4, hld4, hfr4, hnt4, hnp4, hpc4, _, hsp4, _, _, hem4, hag4, hdnewB, hdnewM⟩ :=
    sg_update_de_spec (sp := 0x0f30#32) (out := 0x0fe0#32) hld4a hnt4a hnp4a hpc4a
      (by rw [hc4a]; sl_dsimp [sgL4Ops]; exact hsp3)
      (by sg_reg hc4a, sgL4Ops, hsp3)
      (by decide) (by decide) (by decide) (Or.inl rfl)
      (by rw [hc4a]; sl_dsimp [sgL4Ops]; rw [hu3, hv3]; exact huvB30)
      (by simpa [show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl, hd_im3] using hdB)
      (by simpa [show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, he_im3] using heB)
  have hpc4' : c4.pc = 0x0834#32 := by
    rw [hpc4, hra4a]
    decide
  have hem4' : c4.eventMask = BitVec.ofNat 32 rem :=
    hem4.trans (by rw [hc4a]; sl_dsimp [sgL4Ops]; exact hem3)
  have hexB4 : BioExecPCs [0x0834#32] c4 sh4
      { c4 with pc := if (c4.eventMask == 0#32) then 0x0856#32 else 0x0838#32 } sh4 :=
    bioExecPCs_br (c := c4) (sh := sh4) 0x0834 0 .x27 .x0 34 4
      0x0856#32 0x0838#32 hld4 hnt4 hnp4 hpc4'
  rw [hem4', hremEq] at hexB4
  have hexAll : BioExecPCs headPCs c sh
      { c4 with pc := if isLast then 0x0856#32 else 0x0838#32 } sh4 := by
    have h0 := (((((((hex01.trans hex1j).trans hex1).trans hex2b).trans hex3j).trans hex3).trans
      hex4j).trans hex4).trans hexB4
    cases isLast <;>
      simpa [headPCs, n, sgL1Ops, sgL2Ops, sgL4Ops, List.append_assoc, hem4'] using h0
  refine ⟨{ c4 with pc := if isLast then 0x0856#32 else 0x0838#32 }, sh4, d', f', g', Msub, rem3,
    hadd, hsi.2.2, hexAll, hld4, hfr2.trans (hfr3a.trans (hfr3.2.trans hfr4.2)),
    fun fid hne => by
      rw [hfr4.1, hfr3.1]
      exact hsh3a_fo fid hne,
    by cases isLast
       · exact ⟨c1.regs.X5, c1.regs.X6, by rw [hfr4.1, hfr3.1]; exact hsh3a_f2, hq1, hr1, hqrB1⟩
       · rw [hfr4.1, hfr3.1]
         exact hsh3a_f2,
    hnt4, hnp4, rfl, hsp4, hem4',
    by rw [hag4 999#10 (by decide), hag3 999#10 (by decide), hsh3a_im, hsh2_eq,
      WordMem.readWord_writeWord_same]; exact hd1',
    by rw [readWords_agree hag4,
      readWords_agree hag3, hf_im2],
    by rw [readWords_agree hag4,
      readWords_agree hag3, hg_im2],
    by rw [readWords_agree hag4, hd_im3],
    by rw [readWords_agree hag4, he_im3],
    hrem3, ?_, hdnewB, ?_⟩
  · rw [readWords_agree hag4]
    rw [hu3a, hv3a, show (0x0f30#32 : BitVec 32) + 72#32 = 0x0f78#32 from rfl,
      hf_im2, hg_im2, hfEq, hgEq, hu1, hv1] at hfg3
    have hfmul : Msub.u * f + Msub.v * g = 2 ^ n * f' := by
      simpa [DivstepMat.apply] using congrArg Prod.fst hsi.2.2
    rw [hfmul] at hfg3
    exact hfg3
  · rw [hc4a] at hdnewM
    sl_dsimp [sgL4Ops] at hdnewM
    rw [hu3, hv3, hu1, hv1,
      show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl,
      show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, hd_im3, he_im3] at hdnewM
    rw [hdnewM]
    exact mul_mod_combine hdM heM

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
  have hbd := divstep2Iter_bounds k 1 p25519 (z : Int) rfl (by unfold p25519; omega)
    (by unfold p25519 at hz; omega)
  rw [hiter] at hbd
  obtain ⟨_, hfBnd, hgBnd, _⟩ := hbd
  have ⟨_, _, _, _, _, _, hfEq, hgEq, hdB, heB, hdM, heM⟩ := hinv
  obtain ⟨c4b, sh4, d', f', g', M30, rem3, hadd, happly, hexH, hld4, hfrH, hfoH,
    ⟨qv, rv, hf2_4, hq1, hr1, hqrB1⟩, hnt4, hnp4, hpc4b, hsp4, hem4, hd1', hf_im4, hg_im4,
    hd_im4, he_im4, hrem3, hfnew4, hdnewB, hdnewM'⟩ :=
    sg_round_head_spec false hz (by omega) ⟨hrem0, hrem19⟩ hiter hinv hpc hcnt
  -- Tail: pop (q, r) <- x18, update fg/de, copy_w(9), copy_w(8), j 0x0810
  have he5 : let r := evalSLBlock sgL5Ops c4b sh4
      r.1.pc = 0x083e#32 ∧ r.1.regs.X2 = 0x0f30#32 ∧ r.1.regs.X8 = qv ∧ r.1.regs.X9 = rv ∧
      r.1.regs.X10 = 0x0f30#32 ∧ r.1.eventMask = BitVec.ofNat 32 rem ∧ r.2.imems = sh4.imems ∧
      (r.2.fifos.get 2).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 2 → r.2.fifos.get fid = sh4.fifos.get fid) := by
    rcases c4b with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc4b hsp4 hem4
    subst hpc4b hsp4 hem4
    sl_dsimp [sgL5Ops]
    exact ⟨by decide, rfl, by simp [BioFifo.pop, hf2_4],
      by simp [BioFifo.pop, Vec4.get_set_same, hf2_4], by decide, rfl, rfl,
      by simp [BioFifo.pop, Vec4.get_set_same, hf2_4],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne), Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨c5a, sh5a, hex5j, hld5a, hfr5a, hnt5a, hnp5a, hpc5a, hra5a, hc5a, hsh5a⟩ :=
    bioExecPCs_sl_call (c := c4b) (sh := sh4) 3 0x0838 0x083e sgL5Ops 1556 2 0x0840#32 0x0e52#32
      sgL5_dec hld4 hnt4 hnp4 hpc4b (by
        sl_dsimp [sgL5Ops]
        simp only [BioFifo.readable, BioFifo.pop, Vec4.get_set_same, hf2_4]
        exact ⟨rfl, rfl, trivial, trivial⟩)
  have hsh5a_im : sh5a.imems = sh4.imems := by
    rw [hsh5a]
    exact he5.2.2.2.2.2.2.1
  obtain ⟨c5, sh5, rem5, hex5, hld5, hfr5, hnt5, hnp5, hpc5, _, hsp5, hu5, hv5, hem5, hag5, hrem5,
    hfg5⟩ := sg_update_fg_spec (sp := 0x0f30#32) (out := 0x0f30#32) hld5a hnt5a hnp5a hpc5a
      (by sg_set hc5a, he5.2.1) (by sg_set hc5a, he5.2.2.2.2.1)
      (by decide) (by decide) (by decide) (Or.inr rfl)
      (by rw [hc5a]; dsimp only [setSReg, BioRegs.set]; rw [he5.2.2.1, he5.2.2.2.1]; exact hqrB1)
      (top_limb_bound_of_eq (base := 0x0f78#32) rfl (by decide) (by rw [hsh5a_im, hf_im4,
        hfEq]) hfBnd)
      (top_limb_bound_of_eq (base := 0x0f30#32) rfl (by decide) (by rw [hsh5a_im, hg_im4,
        hgEq]) hgBnd)
  have hpc5' : c5.pc = 0x0840#32 := by
    rw [hpc5, hra5a]
    decide
  have hu5' : c5.regs.X8 = qv := hu5.trans (by sg_set hc5a, he5.2.2.1)
  have hv5' : c5.regs.X9 = rv := hv5.trans (by sg_set hc5a, he5.2.2.2.1)
  have hem5' : c5.eventMask = BitVec.ofNat 32 rem := hem5.trans (by sg_set hc5a, he5.2.2.2.2.2.1)
  have hgnew5 : limbs9Signed (readWords (sh5.imems.get 0) 0x0f30#32 9) = g' := by
    rw [hc5a] at hfg5
    dsimp only [setSReg, BioRegs.set] at hfg5
    rw [he5.2.2.1, he5.2.2.2.1, hsh5a_im, show (0x0f30#32 : BitVec 32) + 72#32 = 0x0f78#32
      from rfl, hf_im4, hg_im4, hfEq, hgEq, hq1, hr1] at hfg5
    have hgmul : M30.q * f + M30.r * g = 2 ^ 30 * g' := by
      simpa [DivstepMat.apply] using congrArg Prod.snd happly
    rw [hgmul] at hfg5
    omega
  obtain ⟨c6a, sh6a, hex6j, hld6a, _, hnt6a, hnp6a, hpc6a, hra6a, hc6a, hsh6a⟩ :=
    bioExecPCs_sl_call (c := c5) (sh := sh5) 1 0x0840 0x0842 sgL6Ops 1638 2 0x0844#32 0x0ea8#32
      sgL6_dec hld5 hnt5 hnp5 hpc5' ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgL6Ops c5 sh5).2 = sh5 from rfl] at hsh6a
  subst sh6a
  have hd_im5 : readWords (sh5.imems.get 0) 0x0fa0#32 8 = readWords (sh.imems.get 0) 0x0fa0#32 8 :=
    by
    rw [readWords_agree hag5, hsh5a_im, hd_im4]
  have he_im5 : readWords (sh5.imems.get 0) 0x0fc0#32 8 = readWords (sh.imems.get 0) 0x0fc0#32 8 :=
    by
    rw [readWords_agree hag5, hsh5a_im, he_im4]
  obtain ⟨c6, sh6, hex6, hld6, hfr6, hnt6, hnp6, hpc6, _, hsp6, _, _, hem6, hag6, henewB, henewM⟩ :=
    sg_update_de_spec (sp := 0x0f30#32) (out := 0x0fc0#32) hld6a hnt6a hnp6a hpc6a
      (by rw [hc6a]; sl_dsimp [sgL6Ops]; exact hsp5) (by sg_reg hc6a, sgL6Ops, hsp5)
      (by decide) (by decide) (by decide) (Or.inr rfl)
      (by rw [hc6a]; sl_dsimp [sgL6Ops]; rw [hu5', hv5']; exact hqrB1)
      (by simpa [show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl, hd_im5] using hdB)
      (by simpa [show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, he_im5] using heB)
  have hpc6' : c6.pc = 0x0844#32 := by
    rw [hpc6, hra6a]
    decide
  have hem6' : c6.eventMask = BitVec.ofNat 32 rem :=
    hem6.trans (by rw [hc6a]; sl_dsimp [sgL6Ops]; exact hem5')
  have henewM' : (limbs32Val (readWords (sh6.imems.get 0) 0x0fc0#32 8) : Int) % p25519 =
      ((M30.mul M).r * inv2_590 : Int) % p25519 := by
    rw [hc6a] at henewM
    sl_dsimp [sgL6Ops] at henewM
    rw [hu5', hv5', hq1, hr1,
      show (0x0f30#32 : BitVec 32) + 112#32 = 0x0fa0#32 from rfl,
      show (0x0f30#32 : BitVec 32) + 144#32 = 0x0fc0#32 from rfl, hd_im5, he_im5] at henewM
    rw [henewM]
    exact mul_mod_combine hdM heM
  -- Copy f_new -> f (9w) and d_new -> d (8w) + j 0x0810
  obtain ⟨c7a, sh7a, hex7j, hld7a, _, hnt7a, hnp7a, hpc7a, hra7a, hc7a, hsh7a⟩ :=
    bioExecPCs_sl_call (c := c6) (sh := sh6) 3 0x0844 0x084a sgL7Ops (-1724) 2 0x084c#32 0x018e#32
      sgL7_dec hld6 hnt6 hnp6 hpc6' ⟨trivial, trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgL7Ops c6 sh6).2 = sh6 from rfl] at hsh7a
  subst sh7a
  obtain ⟨c7, sh7, hex7, hld7, hfr7, hnt7, hnp7, hpc7, _, hsp7, _, hem7, hag7, hrw7⟩ :=
    copy_w_spec (src := 0x0f54#32) (dst := 0x0f78#32) (n := 9) hld7a hnt7a hnp7a hpc7a
      (by sg_reg hc7a, sgL7Ops, hsp6) (by sg_reg hc7a, sgL7Ops, hsp6)
      (by rw [hc7a]; sl_dsimp [sgL7Ops]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc7' : c7.pc = 0x084c#32 := by
    rw [hpc7, hra7a]
    decide
  have hsp7' : c7.regs.X2 = 0x0f30#32 := by sg_sp hsp7, hc7a, sgL7Ops, hsp6
  have hem7' : c7.eventMask = BitVec.ofNat 32 rem :=
    hem7.trans (by rw [hc7a]; sl_dsimp [sgL7Ops]; exact hem6')
  obtain ⟨c8a, sh8a, hex8j, hld8a, _, hnt8a, hnp8a, hpc8a, hra8a, hc8a, hsh8a⟩ :=
    bioExecPCs_sl_call (c := c7) (sh := sh7) 3 0x084c 0x0852 sgL8Ops (-1732) 2 0x0854#32 0x018e#32
      sgL8_dec hld7 hnt7 hnp7 hpc7' ⟨trivial, trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgL8Ops c7 sh7).2 = sh7 from rfl] at hsh8a
  subst sh8a
  obtain ⟨c8, sh8, hex8, hld8, hfr8, hnt8, hnp8, hpc8, _, hsp8, _, hem8, hag8, hrw8⟩ :=
    copy_w_spec (src := 0x0fe0#32) (dst := 0x0fa0#32) (n := 8) hld8a hnt8a hnp8a hpc8a
      (by sg_reg hc8a, sgL8Ops, hsp7') (by sg_reg hc8a, sgL8Ops, hsp7')
      (by rw [hc8a]; sl_dsimp [sgL8Ops]; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc8' : c8.pc = 0x0854#32 := by
    rw [hpc8, hra8a]
    decide
  have hexJ :=
    bioExecPCs_jal0 (c := c8) (sh :=
      sh8) 0x0854 .x0 (-68) 2 0x0856#32 0x0810#32 hld8 hnt8 hnp8 hpc8'
  have hff58 : BioFullFrame sh5a sh8 := hfr5.trans (hfr6.trans (hfr7.trans hfr8))
  have hexAll : BioExecPCs sgIterFullPCs c sh { c8 with pc := 0x0810#32 } sh8 := by
    have h0 := (((((((hexH.trans hex5j).trans hex5).trans hex6j).trans hex6).trans hex7j).trans
      hex7).trans hex8j).trans hex8 |>.trans hexJ
    simpa [sgIterFullPCs, sgL5Ops, sgL6Ops, sgL7Ops, sgL8Ops, List.append_assoc, setSReg] using h0
  refine ⟨{ c8 with pc := 0x0810#32 }, sh8, d', f', g', M30.mul M, hadd, hexAll,
    ⟨hld8, hnt8, hnp8, by sg_sp hsp8, hc8a, sgL8Ops, hsp7',
      by rw [hff58.1, hsh5a]
         exact he5.2.2.2.2.2.2.2.1,
      by rw [hag8 999#10 (by decide), hag7 999#10 (by decide), hag6 999#10 (by decide),
        hag5 999#10 (by decide), hsh5a_im]; exact hd1',
      by rw [readWords_agree hag8, hrw7, readWords_agree hag6, readWords_agree hag5, hsh5a_im]
         simp only [Bool.false_eq_true, ↓reduceIte] at hfnew4
         omega,
      by rw [readWords_agree hag8, readWords_agree hag7, readWords_agree hag6]
         exact hgnew5,
      by rw [hrw8, readWords_agree hag7, readWords_agree hag6, readWords_agree hag5, hsh5a_im]
         exact hdnewB,
      by rw [readWords_agree hag8, readWords_agree hag7]
         exact henewB,
      by rw [hrw8, readWords_agree hag7, readWords_agree hag6, readWords_agree hag5, hsh5a_im]
         exact hdnewM',
      by rw [readWords_agree hag8, readWords_agree hag7]
         exact henewM'⟩,
    hfrH.trans (hfr5a.trans hff58.2),
    fun fid hne => by
      rw [hff58.1, hsh5a, he5.2.2.2.2.2.2.2.2 fid hne]
      exact hfoH fid hne,
    rfl, hem8.trans (by rw [hc8a]; sl_dsimp [sgL8Ops]; exact hem7')⟩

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
      SgLoopInv d f g M cr shr → cr.pc = 0x0810#32 → cr.eventMask = BitVec.ofNat 32 (r + 1) →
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
    have hk570 : k = 570 := by omega
    subst hk570
    exact ⟨cr, shr, d, f, g, M, hit, .nil _ _, hi, .refl _, fun _ _ => rfl, hp, hc⟩
  | succ m ih =>
    intro k d f g M cr shr hk hit hi hp hc
    obtain ⟨c1, sh1, d1, f1, g1, M1, hit1, hex1, hi1, hfr1, hfo1, hp1, hc1⟩ :=
      sg_round_full_spec (rem := m + 1) hz (by omega) (by omega) (by omega) hit hi hp hc
    obtain ⟨c2, sh2, d2, f2, g2, M2, hit2, hex2, hi2, hfr2, hfo2, hp2, hc2⟩ :=
      ih (k + 30) d1 f1 g1 M1 c1 sh1 (by omega) hit1 hi1 hp1 hc1
    exact ⟨c2, sh2, d2, f2, g2, M2, hit2, hex1.trans hex2, hi2, hfr1.trans hfr2,
      fun fid hne => (hfo2 fid hne).trans (hfo1 fid hne), hp2, hc2⟩

/-! ## 5. SafeGCD Final Sign Correction, `x2 * z2⁻¹`, `fe_freeze`, & Top-Level Spec -/

private noncomputable def sgD0Ops : List (Nat × MiniOp × Nat) :=
  [(0x0856, .imm .addi .x10 .x2 176, 2)]
private noncomputable def sgD1Ops : List (Nat × MiniOp × Nat) :=
  [(0x085a, .imm .addi .x10 .x2 144, 2)]
private noncomputable def sgD2Ops : List (Nat × MiniOp × Nat) :=
  [(0x085e, .imm .addi .x10 .x2 72, 2), (0x0860, .imm .addi .x11 .x2 144, 2)]
private noncomputable def sgD3Ops : List (Nat × MiniOp × Nat) :=
  [(0x0864, .imm .addi .x10 .x2 104, 2)]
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
private noncomputable def sgD7Ops : List (Nat × MiniOp × Nat) :=
  [(0x0888, .bin .add .x10 .x0 .x2, 2)]

private theorem sgD0_dec : decodeSLBlock 0x0856 1 = some sgD0Ops := by decide
private theorem sgD1_dec : decodeSLBlock 0x085a 1 = some sgD1Ops := by decide
private theorem sgD2_dec : decodeSLBlock 0x085e 2 = some sgD2Ops := by decide
private theorem sgD3_dec : decodeSLBlock 0x0864 1 = some sgD3Ops := by decide
private theorem sgD4_dec : decodeSLBlock 0x0868 3 = some sgD4Ops := by decide
private theorem sgD5_dec : decodeSLBlock 0x0870 3 = some sgD5Ops := by decide
private theorem sgPop_dec : decodeSLBlock 0x0876 4 = some sgPopOps := by decide
private theorem sgD6_dec : decodeSLBlock 0x0880 3 = some sgD6Ops := by decide
private theorem sgD7_dec : decodeSLBlock 0x0888 1 = some sgD7Ops := by decide

private theorem bv32_sshiftRight31_cases (w : BitVec 32) :
    w.sshiftRight 31 = 0#32 ∨ w.sshiftRight 31 = 0xffffffff#32 := by
  have := w.le_toInt
  have := w.toInt_lt
  by_cases h : w.toInt < 0
  · exact Or.inr (BitVec.eq_of_toInt_eq (by
      rw [BitVec.toInt_sshiftRight, show (0xffffffff#32 : BitVec 32).toInt = -1 from rfl,
        Int.shiftRight_eq_div_pow]
      omega))
  · exact Or.inl (BitVec.eq_of_toInt_eq (by
      rw [BitVec.toInt_sshiftRight, show (0#32 : BitVec 32).toInt = 0 from rfl,
        Int.shiftRight_eq_div_pow]
      omega))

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
    obtain ⟨hex1, hld1, hfr1, _, _⟩ := bioExecPCs_of_slBlock 4 0x0876 sgPopOps
      ⟨0x0876#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, dst, x11, BitVec.ofNat 32 (m + 1),
        x13, x14, x15⟩, gm, em, false, none⟩ sh sgPop_dec hld rfl rfl rfl (by
        sl_dsimp [sgPopOps]
        simp only [BioFifo.readable, hf1', show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
          BitVec.add_zero]
        exact ⟨rfl, ⟨hlo, by omega, hal⟩, trivial, trivial, trivial⟩)
    sl_dsimp [sgPopOps] at hex1 hld1 hfr1
    simp only [hf1', show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl,
      show (Int64.toBitVec 4).setWidth 32 = 4#32 from rfl, BitVec.add_zero, bv32_dec]
      at hex1 hld1 hfr1
    rw [show ((0x0876#32 : BitVec 32) + 2#32 + 2#32 + 2#32 + 2#32) = 0x087e#32 from rfl] at hex1
    let sh1 : BioSharedState :=
      { sh with
        imems := sh.imems.set 0 ((sh.imems.get 0).writeWord (dst.extractLsb' 2 10) w),
        fifos := sh.fifos.set 1 ⟨wt ++ rest, w⟩ }
    let cBr : BioCoreState :=
      ⟨0x087e#32, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, dst + 4#32, x11, BitVec.ofNat 32 m,
        w, x14, x15⟩, gm, em, false, none⟩
    have hbr := bioExecPCs_br (c := cBr) (sh := sh1) 0x087e 1 .x12 .x0 (-8) 2
      0x0876#32 0x0880#32 hld1 rfl rfl rfl
    dsimp only [cBr, getSReg, BioRegs.get] at hbr
    have hexStep := hex1.trans hbr
    have hidx : (dst.extractLsb' 2 10).toNat = dst.toNat / 4 := by
      simp [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      omega
    have hag1 : imemAgreeOutside (sh.imems.get 0) (sh1.imems.get 0)
        (dst.toNat / 4) (dst.toNat / 4 + (m + 1)) := by
      dsimp only [sh1]
      rw [Vec4.get_set_same]
      exact imemAgree_wr w
    cases m with
    | zero =>
      cases wt with
      | cons _ _ => cases hlen
      | nil =>
      simp only [show (BitVec.ofNat 32 0 != 0#32) = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hexStep
      exact ⟨_, sh1, hexStep, hld1, hfr1,
        fun fid hne => by
          dsimp only [sh1]
          rw [Vec4.get_set_of_ne _ (Ne.symm hne)],
        by dsimp only [sh1]
           rw [Vec4.get_set_same]
           rfl, rfl, rfl, rfl, rfl, hag1,
        by dsimp only [sh1, readWords]
           rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]⟩
    | succ m' =>
      simp only [bne_iff_ne, ne_eq, bv32_ne_zero (m := m' + 1) (by omega) (by omega),
        not_false_eq_true, ↓reduceIte] at hexStep
      have hd4 : (dst + 4#32).toNat = dst.toNat + 4 := by
        rw [BitVec.toNat_add]
        simp
        omega
      obtain ⟨c2, sh2, hex2, hld2, hfr2, hfo2, hf12, hnt2, hnp2, hpc2, hsp2, hag2, hrw2⟩ :=
        ih (dst + 4#32) wt rest { cBr with pc := 0x0876#32 } sh1 (by omega) (by simp at hlen; omega)
          hld1 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega)
          (by dsimp only [sh1]; rw [Vec4.get_set_same])
      have hw0 : (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) = w := by
        rw [hag2 _ (Or.inl (by omega))]
        dsimp only [sh1]
        rw [Vec4.get_set_same, WordMem.readWord_writeWord_same]
      exact ⟨c2, sh2, hexStep.trans hex2, hld2, hfr1.trans hfr2,
        fun fid hne =>
          (hfo2 fid hne).trans (by dsimp only [sh1]; rw [Vec4.get_set_of_ne _ (Ne.symm hne)]),
        hf12, hnt2, hnp2, hpc2, hsp2, hag1.trans hag2.widen,
        by change (sh2.imems.get 0).readWord (dst.extractLsb' 2 10) ::
            readWords (sh2.imems.get 0) (dst + 4#32) (m' + 1) = w :: wt
           rw [hw0, hrw2]⟩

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
  obtain ⟨c0a, sh0a, hex0j, hld0a, _, hnt0a, hnp0a, hpc0a, hra0a, hc0a, hsh0a⟩ :=
    bioExecPCs_sl_call 1 0x0856 0x0858 sgD0Ops 104 2 0x085a#32 0x08c0#32 sgD0_dec
      hload hnt hnp hpc ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgD0Ops c sh).2 = sh from rfl] at hsh0a
  subst sh0a
  obtain ⟨c1, sh1, hex1, hld1, hfr1, hfo1, hf21, hnt1, hnp1, hpc1, _, hsp1, _, _, hag1, hfrz1⟩ :=
    fe_freeze_spec (dst := 0x0fe0#32) hld0a hnt0a hnp0a hpc0a (by sg_reg hc0a, sgD0Ops, hsp)
      (by decide) (by decide) (by decide) hf2
  have hpc1' : c1.pc = 0x085a#32 := by
    rw [hpc1, hra0a]
    decide
  have hsp1' : c1.regs.X2 = 0x0f30#32 := by sg_sp hsp1, hc0a, sgD0Ops, hsp
  -- 2. init_p(0x0fc0)
  obtain ⟨c1a, sh1a, hex1j, hld1a, _, hnt1a, hnp1a, hpc1a, hra1a, hc1a, hsh1a⟩ :=
    bioExecPCs_sl_call 1 0x085a 0x085c sgD1Ops 66 2 0x085e#32 0x089e#32 sgD1_dec
      hld1 hnt1 hnp1 hpc1' ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgD1Ops c1 sh1).2 = sh1 from rfl] at hsh1a
  subst sh1a
  obtain ⟨c2, sh2, hex2, hld2, hfr2, hnt2, hnp2, hpc2, _, hsp2, _, _, hag2, hp2⟩ :=
    init_p_spec (dst := 0x0fc0#32) hld1a hnt1a hnp1a hpc1a (by sg_reg hc1a, sgD1Ops, hsp1')
      (by decide) (by decide) (by decide)
  have hpc2' : c2.pc = 0x085e#32 := by
    rw [hpc2, hra1a]
    decide
  have hsp2' : c2.regs.X2 = 0x0f30#32 := by sg_sp hsp2, hc1a, sgD1Ops, hsp1'
  -- 3. fe_addsub(0x0f78, 0x0fc0) -> 0x0f98 has p - d_new
  obtain ⟨c2a, sh2a, hex2j, hld2a, _, hnt2a, hnp2a, hpc2a, hra2a, hc2a, hsh2a⟩ :=
    bioExecPCs_sl_call 2 0x085e 0x0862 sgD2Ops (-1918) 2 0x0864#32 0x00e4#32 sgD2_dec
      hld2 hnt2 hnp2 hpc2' ⟨trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgD2Ops c2 sh2).2 = sh2 from rfl] at hsh2a
  subst sh2a
  obtain ⟨c3, sh3, hex3, hld3, hfr3, hnt3, hnp3, hpc3, _, hsp3, _, _, hag3, _, hsub3⟩ :=
    fe_addsub_spec (out := 0x0f78#32) (inp := 0x0fc0#32) hld2a hnt2a hnp2a hpc2a
      (by sg_reg hc2a, sgD2Ops, hsp2') (by sg_reg hc2a, sgD2Ops, hsp2')
      (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (Or.inl (by decide)))
  have hpc3' : c3.pc = 0x0864#32 := by
    rw [hpc3, hra2a]
    decide
  have hsp3' : c3.regs.X2 = 0x0f30#32 := by sg_sp hsp3, hc2a, sgD2Ops, hsp2'
  -- 4. push8_x18(0x0f98)
  obtain ⟨c3a, sh3a, hex3j, hld3a, _, hnt3a, hnp3a, hpc3a, hra3a, hc3a, hsh3a⟩ :=
    bioExecPCs_sl_call 1 0x0864 0x0866 sgD3Ops 1352 2 0x0868#32 0x0dae#32 sgD3_dec
      hld3 hnt3 hnp3 hpc3' ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgD3Ops c3 sh3).2 = sh3 from rfl] at hsh3a
  subst sh3a
  have hf23 : (sh3.fifos.get 2).entries = [] := by rw [hfr3.1, hfr2.1, hf21]
  obtain ⟨c4, sh4, hex4, hld4, hfr4, him4, hfo4, hf24, hnt4, hnp4, hpc4, _, hsp4, _, _⟩ :=
    push8_x18_spec (src := 0x0f98#32) hld3a hnt3a hnp3a hpc3a (by sg_reg hc3a, sgD3Ops, hsp3')
      (by decide) (by decide) (by rw [hf23]; decide)
  have hpc4' : c4.pc = 0x0868#32 := by
    rw [hpc4, hra3a]
    decide
  have hsp4' : c4.regs.X2 = 0x0f30#32 := by sg_sp hsp4, hc3a, sgD3Ops, hsp3'
  -- 5. lw s0, 44(sp); srai s0, s0, 31; fe_freeze_cmov(0x0fe0, s0)
  obtain ⟨c4a, sh4a, hex4j, hld4a, _, hnt4a, hnp4a, hpc4a, hra4a, hc4a, hsh4a⟩ :=
    bioExecPCs_sl_call 3 0x0868 0x086e sgD4Ops 162 2 0x0870#32 0x0910#32 sgD4_dec
      hld4 hnt4 hnp4 hpc4' (by
        sl_dsimp [sgD4Ops]
        rw [hsp4']
        exact ⟨trivial, ⟨by decide, by decide⟩, trivial, trivial⟩)
  rw [show (evalSLBlock sgD4Ops c4 sh4).2 = sh4 from rfl] at hsh4a
  subst sh4a
  let mask : BitVec 32 := ((sh4.imems.get 0).readWord 983#10).sshiftRight 31
  obtain ⟨c5, sh5, hex5, hld5, hfr5, hfo5, hf25, hnt5, hnp5, hpc5, _, hsp5, _, _, _, _, hag5,
    hcmov5⟩ := fe_freeze_cmov_spec (dst := 0x0fe0#32) (mask := mask)
      (ys := readWords (sh3.imems.get 0) 0x0f98#32 8) (rest := []) hld4a hnt4a hnp4a hpc4a
      (by sg_reg hc4a, sgD4Ops, hsp4')
      (by rw [hc4a]; sl_dsimp [sgD4Ops]
          rw [hsp4', show ((0x0f30#32 + (Int64.toBitVec 44).setWidth 32).extractLsb' 2 10) =
            983#10 from by decide, show (Int64.toBitVec 31).toNat = 31 from rfl])
      (bv32_sshiftRight31_cases _) (by decide) (by decide) (by decide) (readWords_length _ _ _)
      (by rw [hf24, hf23]; simp)
  have hpc5' : c5.pc = 0x0870#32 := by
    rw [hpc5, hra4a]
    decide
  have hsp5' : c5.regs.X2 = 0x0f30#32 := by sg_sp hsp5, hc4a, sgD4Ops, hsp4'
  -- Verify z2_inv at 0x0fe0 in sh5 equals safeGcdInv590 z (mod p25519)
  have hzInvMod : limbs32Val (readWords (sh5.imems.get 0) 0x0fe0#32 8) % p25519 =
      safeGcdInv590 z := by
    have hd2_eq : readWords (sh2.imems.get 0) 0x0fe0#32 8 =
        readWords (sh1.imems.get 0) 0x0fe0#32 8 :=
      readWords_agree hag2
    have hd1_eq : readWords (sh4.imems.get 0) 0x0fe0#32 8 =
        readWords (sh1.imems.get 0) 0x0fe0#32 8 := by
      rw [him4, readWords_agree hag3, hd2_eq]
    have hsub3' : ((limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) +
        (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int)) % p25519 = 0 := by
      rw [show (0x0f78#32 : BitVec 32) + 32#32 = 0x0f98#32 from rfl,
        show (0x0fc0#32 : BitVec 32) + 32#32 = 0x0fe0#32 from rfl,
        hp2, limbs32Val_p25519Words, hd2_eq] at hsub3
      rw [show (limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) -
          ((p25519 : Int) - (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int)) =
          ((limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) +
            (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int)) +
          (-1) * (p25519 : Int) by omega, Int.add_mul_emod_self_right] at hsub3
      exact hsub3
    have hd1_mod : (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int) % p25519 =
        (M'.v * inv2_590 : Int) % p25519 := by
      rw [hfrz1, Int.natCast_emod, Int.emod_emod, hdnew]
    have hw983 : (sh4.imems.get 0).readWord 983#10 =
        (readWords (sh.imems.get 0) 0x0f54#32 9)[2]'(by simp [readWords_length]) := by
      rw [him4, hag3 983#10 (by decide), hag2 983#10 (by decide), hag1 983#10 (by decide)]
      have h := (readWords_getElem (sh.imems.get 0) 0x0f54#32 9 2 (by decide) (by decide)).symm
      rw [show ((0x0f54#32 : BitVec 32) + BitVec.ofNat 32 (4 * 2)).extractLsb' 2 10 = 983#10
        from by decide] at h
      exact h
    have hzMod : z % p25519 = z := Nat.mod_eq_of_lt hz
    have hpPos : 0 < p25519 := by
      unfold p25519
      omega
    unfold safeGcdInv590 safeGcdInvGen modP
    rw [hzMod, hiter]
    dsimp only
    by_cases hz0 : z = 0
    · subst hz0
      have hmv0 : M'.v = 0 := by
        rw [Int.natCast_zero] at hiter
        generalize safeGcdSteps590 = k at hiter
        have h0 := divstep2_zero_v_eq_zero k 1 p25519
        rw [hiter] at h0
        exact h0.2.2
      rw [hmv0] at hd1_mod ⊢
      simp only [Int.zero_mul, Int.mul_zero, Int.zero_emod, Int.toNat_zero] at hd1_mod ⊢
      rw [hcmov5]
      by_cases hm : mask = 0#32
      · simp only [hm, ↓reduceIte, hd1_eq]
        exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hd1_mod)
      · simp only [hm, ↓reduceIte]
        have h1 : ((limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) % p25519 +
            (limbs32Val (readWords (sh1.imems.get 0) 0x0fe0#32 8) : Int) % p25519) % p25519 = 0 :=
              by
          rw [← Int.add_emod]
          exact hsub3'
        rw [hd1_mod, Int.add_zero, Int.emod_emod] at h1
        exact Int.ofNat.inj (by simpa [Int.natCast_emod] using h1)
    · have ⟨hfs,
      _⟩ := hsg.converges z (by rw [hzMod]; exact hz0) d' f' g' M' (by rw [hzMod]; exact hiter)
      rcases hfs with rfl | rfl
      · have hm0 : mask = 0#32 := by
          dsimp only [mask]
          rw [hw983, limbs9Signed_word2_of_val (readWords (sh.imems.get 0) 0x0f54#32 9)
            (readWords_length _ _ _) false (by dsimp; omega)]
          decide
        rw [hcmov5, hm0, hd1_eq]
        simp only [↓reduceIte, show (1 : Int) < 0 ↔ False by decide, Int.one_mul]
        exact Int.natCast_inj.mp (by
          rw [Int.natCast_emod, hd1_mod,
            Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpPos)))])
      · have hmm1 : mask = 0xffffffff#32 := by
          dsimp only [mask]
          rw [hw983, limbs9Signed_word2_of_val (readWords (sh.imems.get 0) 0x0f54#32 9)
            (readWords_length _ _ _) true (by dsimp; omega)]
          decide
        rw [hcmov5, hmm1]
        simp only [show (0xffffffff#32 : BitVec 32) = 0#32 ↔ False by decide,
          show (-1 : Int) < 0 by decide, ↓reduceIte]
        rw [show (-1 : Int) * M'.v * (inv2_590 : Int) = -(M'.v * (inv2_590 : Int)) by
          rw [Int.neg_mul, Int.one_mul, Int.neg_mul]]
        have h2 : (limbs32Val (readWords (sh3.imems.get 0) 0x0f98#32 8) : Int) % p25519 =
            (-(M'.v * inv2_590 : Int)) % p25519 :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
            rw [Int.sub_neg, Int.add_emod, ← hd1_mod, ← Int.add_emod]; exact hsub3')
        exact Int.natCast_inj.mp (by
          rw [Int.natCast_emod, h2,
            Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpPos)))])
  -- 6. 0x0870..0x0874 + .Lpop_x2 (8w from FIFO1 -> 0x0fc0)
  obtain ⟨hex5p, hld5p, _, hnt5p, hnp5p⟩ := bioExecPCs_of_slBlock 3 0x0870 sgD5Ops c5 sh5 sgD5_dec
    hld5 hnt5 hnp5 hpc5' ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨c6, sh6, hex6, hld6, hfr6, hfo6, hf16, hnt6, hnp6, hpc6, hsp6, hag6, hx26⟩ :=
    pop_x2_loop_spec 8 0x0fc0#32 x2Words [] (evalSLBlock sgD5Ops c5 sh5).1 sh5 (by decide) hx2Len
      hld5 hnt5p hnp5p
      (by sl_dsimp [sgD5Ops]; rw [hpc5']; decide)
      (by sl_dsimp [sgD5Ops]; rw [hsp5']; decide)
      (by sl_dsimp [sgD5Ops]; decide)
      (by decide) (by decide) (by decide)
      (by rw [hfo5 1 (by decide), hfo4 1 (by decide), hfr3.1, hfr2.1, hfo1 1 (by decide),
        hf1]; simp)
  have hsp6' : c6.regs.X2 = 0x0fc0#32 := by
    rw [hsp6]
    sl_dsimp [sgD5Ops]
    rw [hsp5']
    decide
  -- 7. fe_mul(0x0fc0, 0x0fc0, 0x0fe0)
  obtain ⟨c6a, sh6a, hex6j, hld6a, _, hnt6a, hnp6a, hpc6a, hra6a, hc6a, hsh6a⟩ :=
    bioExecPCs_sl_call 3 0x0880 0x0886 sgD6Ops 162 2 0x0888#32 0x0928#32 sgD6_dec
      hld6 hnt6 hnp6 hpc6 ⟨trivial, trivial, trivial, trivial⟩
  rw [show (evalSLBlock sgD6Ops c6 sh6).2 = sh6 from rfl] at hsh6a
  subst sh6a
  obtain ⟨c7, sh7, hex7, hld7, hfr7, h7f0, h7f1, h7f2, h7f3, hnt7, hnp7, hpc7, _, hsp7, _, hmul7⟩ :=
    fe_mul_spec (sp := 0x0fc0#32) (out := 0x0fc0#32) (pa := 0x0fc0#32) (pb := 0x0fe0#32)
      hld6a hnt6a hnp6a hpc6a
      (by rw [hc6a]; simpa [sgD6Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp6')
      (by sg_reg hc6a, sgD6Ops, hsp6') (by sg_reg hc6a, sgD6Ops, hsp6')
      (by sg_reg hc6a, sgD6Ops, hsp6') (by rw [hfo6 2 (by decide), hf25])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpc7' : c7.pc = 0x0888#32 := by
    rw [hpc7, hra6a]
    decide
  -- 8. fe_freeze(0x0fc0)
  obtain ⟨c7a, sh7a, hex7j, hld7a, _, hnt7a, hnp7a, hpc7a, hra7a, hc7a, hsh7a⟩ :=
    bioExecPCs_sl_call 1 0x0888 0x088a sgD7Ops 54 2 0x088c#32 0x08c0#32 sgD7_dec
      hld7 hnt7 hnp7 hpc7' ⟨trivial, trivial⟩
  rw [show (evalSLBlock sgD7Ops c7 sh7).2 = sh7 from rfl] at hsh7a
  subst sh7a
  obtain ⟨c8, sh8, hex8, hld8, hfr8, hfo8, hf28, hnt8, hnp8, hpc8, _, hsp8, _, _, _, hfrz8⟩ :=
    fe_freeze_spec (dst := 0x0fc0#32) hld7a hnt7a hnp7a hpc7a (by sg_reg hc7a, sgD7Ops, hsp7)
      (by decide) (by decide) (by decide) h7f2
  have hexAll : BioExecPCs sgDonePCs c sh c8 sh8 := by
    have h0 := hex0j.trans hex1 |>.trans hex1j |>.trans hex2 |>.trans hex2j |>.trans hex3
      |>.trans hex3j |>.trans hex4 |>.trans hex4j |>.trans hex5 |>.trans hex5p |>.trans hex6
      |>.trans hex6j |>.trans hex7 |>.trans hex7j |>.trans hex8
    simpa only [sgDonePCs, sgD0Ops, sgD1Ops, sgD2Ops, sgD3Ops, sgD4Ops, sgD5Ops, sgD6Ops, sgD7Ops,
      List.map, List.cons_append, List.nil_append, List.append_assoc] using h0
  refine ⟨c8, sh8, hexAll, hld8,
    hfr1.trans
      (hfr2.2.trans (hfr3.2.trans (hfr4.trans (hfr5.trans (hfr6.trans (hfr7.trans hfr8)))))),
    by rw [hfo8 0 (by decide), h7f0, hfo6 0 (by decide), hfo5 0 (by decide), hfo4 0 (by decide),
      hfr3.1, hfr2.1, hfo1 0 (by decide)],
    by rw [hfo8 1 (by decide), h7f1, hf16], hf28,
    by rw [hfo8 3 (by decide), h7f3, hfo6 3 (by decide), hfo5 3 (by decide), hfo4 3 (by decide),
      hfr3.1, hfr2.1, hfo1 3 (by decide)],
    hnt8, hnp8, by
      rw [hpc8, hra7a]
      decide,
    by rw [hsp8, hc7a]
       simpa [sgD7Ops, evalSLBlock, execMini, setSReg, BioRegs.set] using hsp7,
    ?_⟩
  rw [hfrz8, hmul7, hx26, readWords_agree hag6,
    ← Nat.mul_mod_mod, hzInvMod]
  rfl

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
  obtain ⟨c3, sh3, d3, f3, g3, Msub3, rem3, hit3, _, hex3, hld3, hfr3, hfo3, hf23, hnt3, hnp3,
    hpc3, hsp3, _, _, _, _, _, _, hrem3, hfnew3, _, hdnew3⟩ :=
    sg_round_head_spec true (rem := 0) hz (by decide) rfl hit2 hinv2 hpc2 hem2
  obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4, hsp4, hres⟩ :=
    sg_done_mul_freeze_spec hsg hz hit3 hld3 hnt3 hnp3 hpc3 hsp3 hx2Len
      (by rw [hfo3 1 (by decide), hfo2 1 (by decide), hfr1.1, hf1]) hf23 hrem3 hfnew3 hdnew3
  refine ⟨c4, sh4, by simpa [safeGcdDriverPCs, sgIterLastPCs, List.append_assoc] using
      ((hex1.trans hex2).trans hex3).trans hex4,
    hld4, hfr1.2.trans (hfr2.trans (hfr3.trans hfr4)),
    by rw [h4f0, hfo3 0 (by decide), hfo2 0 (by decide), hfr1.1], h4f1, h4f2,
    by rw [h4f3, hfo3 3 (by decide), hfo2 3 (by decide), hfr1.1], hnt4, hnp4, hpc4, hsp4, hres⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
