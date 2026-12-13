/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Asm
public import Kraken.RISCV.ByteSem
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas

/-!
# `Kraken.RISCV.stepB` Embedding into `BioMachine` (`BioIsa.KrakenBridge`)

Provides 1-lemma simulation (`stepCore_simulates_byteStep1`) and multi-step `Eventually` lifts
(`bioCore_runs_of_kraken_eventually`, `bioCore_runs_of_kraken_eventually_anyEnv`) from
`Kraken.RISCV.byteStep1 .rv32imc` to `BioIsa.stepCore` for pure RV32E+C+Zmmul code
(`isPureRv32eBioInstr`), framing BIO device state (`fifos`, `gpio`, `eventBits`, `fifoEvents`,
`filter`, `irqCfg`, `gpioMask`, `eventMask`, other cores' `imems`) and off-`dmem` memory
(`bioOffDmemPreserved`), plus `stepCore_env_irrelevant_of_pureRv32e` and the symbolic 3-instruction
`MUL` + `ADDI` + `SW` witness (`bio_mul_add_sw_witness`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV

/-! ## 1. Memory Coupling, Code Agreement, and `BioKrakenRel` -/

/-- Every byte present in `dmem` lies in the injective writable BIO address set
(`isFlatBioAddr`: canonical local 4 KiB RAM `[0, 0x1000)` or allowed BDMA addresses). -/
@[expose] def BioNoAliasDom (cfg : FilterConfig) (dmem : Mem 32) : Prop :=
  ∀ a : BitVec 32, a ∈ dmem → isFlatBioAddr cfg a

/-- Stronger plain-RAM domain predicate (`isFlatRamBioAddr`): every byte in `dmem` lies in
canonical local 4 KiB RAM `[0, 0x1000)` or unfiltered BDMA memory (`0x6000_0000/29`),
excluding the BDMA peripheral MMIO window (`0x4000_0000/29`). -/
@[expose] def BioNoAliasRamDom (cfg : FilterConfig) (dmem : Mem 32) : Prop :=
  ∀ a : BitVec 32, a ∈ dmem → isFlatRamBioAddr cfg a

/-- Every plain-RAM domain (`BioNoAliasRamDom`) satisfies `BioNoAliasDom`. -/
theorem bioNoAliasDom_of_ramDom {cfg : FilterConfig} {dmem : Mem 32}
    (h : BioNoAliasRamDom cfg dmem) : BioNoAliasDom cfg dmem :=
  fun a ha => isFlatBioAddr_of_isFlatRamBioAddr (h a ha)

/-- Off-`dmem` memory preservation: every flat byte outside `dmem`, every word of core `cid`'s
own `imem` disjoint from `dmem`, and every word of `extMem` disjoint from `dmem` is unchanged. -/
@[expose] def bioOffDmemPreserved (cid : CoreId) (dmem : Mem 32)
    (sh₀ sh' : BioSharedState) : Prop :=
  (∀ a : BitVec 32, a ∉ dmem → isFlatBioAddr sh₀.filter a →
    bioReadByte cid sh' a = bioReadByte cid sh₀ a) ∧
  (∀ w : BitVec 10,
    (∀ k : Nat, k < 4 → (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem) →
    (sh'.imems.get cid).readWord w = (sh₀.imems.get cid).readWord w) ∧
  (∀ w : BitVec 30,
    (∀ k : Nat, k < 4 → (w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem) →
    sh'.extMem.readWord w = sh₀.extMem.readWord w)

/-- Deterministic multi-step standalone BIO core execution driven by an explicit per-step
environment list `envs : List BioCoreEnv` (matches `CoreRefines.bioCoreSteps`). -/
@[expose] def bioCoreRunEnvs (cid : CoreId) (core : BioCoreState) (shared : BioSharedState) :
    List BioCoreEnv → BioCoreState × BioSharedState
  | [] => (core, shared)
  | env :: rest =>
    let (core', shared', _) := stepCore cid core shared env
    bioCoreRunEnvs cid core' shared' rest

/-- Partial data-memory agreement between `BioSharedState` and `Mem 32`. -/
@[expose] def bioMemAgrees (cid : CoreId) (shared : BioSharedState) (dmem : Mem 32) : Prop :=
  ∀ (a : BitVec 32) (b : UInt8),
    dmem.get? a = some b → bioReadByte cid shared a = b.toBitVec

/-- Code-image agreement: instruction bytes at `[baseAddr, baseAddr + img.size)` lie in the
injective BIO address set and match `img` byte-for-byte. -/
@[expose] def bioCodeMatchesImage (cid : CoreId) (shared : BioSharedState)
    (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  baseAddr.toNat + img.size ≤ 2 ^ 32 ∧
  (∀ off : Nat, off < img.size →
    isFlatBioAddr shared.filter (baseAddr + BitVec.ofNat 32 off)) ∧
  (∀ off : Nat, off < img.size →
    bioReadByte cid shared (baseAddr + BitVec.ofNat 32 off) =
      (Kraken.RISCV.byteAt img off).toBitVec)

/-- Architectural coupling between a BIO core+shared state and a `Kraken.RISCV.MachineState 32`
for pure RV32E+C+Zmmul execution of `(img, baseAddr)` with von Neumann code immutability. -/
structure BioKrakenRel (cid : CoreId) (img : ByteArray) (baseAddr : BitVec 32)
    (core : BioCoreState) (shared : BioSharedState)
    (ks : Kraken.RISCV.MachineState 32) : Prop where
  notTrapped : core.trapped = false
  noPending  : core.pendingWb = none
  pcEven     : core.pc.getLsbD 0 = false
  pcEq       : ks.pc = Int64.ofBitVec (core.pc.zeroExtend 64)
  regsEq     : ∀ r : Reg, r.toNat < 16 → ks.data.regs.get r = core.regs.get r
  memEq      : bioMemAgrees cid shared ks.data.dmem
  memDom     : BioNoAliasDom shared.filter ks.data.dmem
  codeEq     : bioCodeMatchesImage cid shared img baseAddr
  codeDisj   : ∀ a : BitVec 32, a ∈ ks.data.dmem →
    ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)

/-- Multi-step standalone BIO core execution relation (counting `.stepped` transitions). -/
inductive BioCoreSteps (cid : CoreId) :
    Nat → BioCoreState → BioSharedState → BioCoreState → BioSharedState → Prop where
  | zero (core : BioCoreState) (shared : BioSharedState) :
      BioCoreSteps cid 0 core shared core shared
  | step {n : Nat} {core core₁ core₂ : BioCoreState}
      {shared shared₁ shared₂ : BioSharedState} (env : BioCoreEnv) :
      stepCore cid core shared env = (core₁, shared₁, .stepped) →
      BioCoreSteps cid n core₁ shared₁ core₂ shared₂ →
      BioCoreSteps cid (n + 1) core shared core₂ shared₂

/-- Static image certificate asserting that every even in-image fetch in `(img, baseAddr)`
decodable by `Kraken.RISCV` under `.rv32imc` also decodes under `bioDecode` and satisfies
Tier-3 `isPureRv32eBioInstr` (pure `x0..x15`, errata-free, BIO-supported opcode). -/
@[expose] def BioImagePureRv32e (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ (pc : BitVec 32), pc.getLsbD 0 = false →
    pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) →
    let off := pc.toNat - baseAddr.toNat
    off + 2 ≤ img.size →
    let lo16 := readU16LE img off
    if lo16.extractLsb' 0 2 == 3#2 then
      off + 4 ≤ img.size →
      (decode32 .RV32 (readU32LE img off)).isSome = true →
      match bioDecode lo16 (readU32LE img off) with
      | some d => isPureRv32eBioInstr d = true
      | none   => False
    else
      (decode16 .RV32 lo16).isSome = true →
      match bioDecode lo16 (0#16 ++ lo16) with
      | some d => isPureRv32eBioInstr d = true
      | none   => False

/-- 4-byte-aligned static image certificate for non-compressed (`Config.rv32im`, `ialign = 4`)
pure RV32E+Zmmul code images: checks ONLY 4-byte-aligned in-image fetches (`pc.toNat % 4 = 0`),
never constraining unreachable mid-instruction halfwords (`pc.toNat % 4 = 2`, R95 `P2-13`). -/
@[expose] def BioImagePureRv32e32 (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ (pc : BitVec 32), pc.toNat % 4 = 0 →
    pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) →
    let off := pc.toNat - baseAddr.toNat
    off + 4 ≤ img.size →
    (decode32 .RV32 (readU32LE img off)).isSome = true →
    match bioDecode (readU16LE img off) (readU32LE img off) with
    | some d => isPureRv32eBioInstr d = true
    | none   => False

/-! ## 2. BitVec, Alignment, and Byte-Fetch Helpers -/

private theorem extractLsb'_toNat {w : Nat} (x : BitVec w) (s len : Nat) :
    (x.extractLsb' s len).toNat = (x.toNat / 2 ^ s) % 2 ^ len := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem extractLsb'_0_2_toNat (x : BitVec 32) :
    (x.extractLsb' 0 2).toNat = x.toNat % 4 := by
  rw [extractLsb'_toNat]; simp

private theorem not_three_getLsbD (k : Nat) (hk : k < 32) :
    (~~~3#32).getLsbD k = decide (2 ≤ k) := by
  simp only [BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  by_cases h2 : 2 ≤ k
  · have hdiv : 3 / 2 ^ k = 0 := by
      apply Nat.div_eq_of_lt
      have : 4 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) h2; omega
      omega
    have h3 : (3#32).getLsbD k = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 3 % 2 ^ 32 = 3 from rfl, hdiv]
      rfl
    simp [h3, h2]
  · have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl <;> decide

private theorem and_not_three_getLsbD (a : BitVec 32) (k : Nat) (hk : k < 32) :
    (a &&& ~~~3#32).getLsbD k = (a.getLsbD k && decide (2 ≤ k)) := by
  rw [BitVec.getLsbD_and, not_three_getLsbD k hk]

private theorem and_not_one_eq_self {a : BitVec 32} (heven : a.getLsbD 0 = false) :
    a &&& ~~~1#32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h0 : i = 0
  · subst h0; rw [BitVec.getLsbD_and, heven]; rfl
  · have hdiv : 1 / 2 ^ i = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i); omega
      omega
    have h1 : (1#32).getLsbD i = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
        show 1 % 2 ^ 32 = 1 from rfl, hdiv]
      rfl
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, h1]
    simp [hi]

private theorem and_not_one_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases (~~~1#32).getLsbD i <;> rfl

private theorem even_of_mod_two_eq_zero (a : BitVec 32) (h : a.toNat % 2 = 0) :
    a.getLsbD 0 = false := by
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]; omega

private theorem mod_two_eq_zero_of_even {a : BitVec 32} (h : a.getLsbD 0 = false) :
    a.toNat % 2 = 0 := by
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h; omega

private theorem pc_add_sz_even {pc : BitVec 32} {sz : Nat}
    (heven : pc.getLsbD 0 = false) (hsz : sz = 2 ∨ sz = 4) :
    (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by
  apply even_of_mod_two_eq_zero
  have hpc := mod_two_eq_zero_of_even heven
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases hsz with rfl | rfl <;> omega

private theorem int64_toUInt64_toNat_of_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toUInt64.toNat = a.toNat := by
  have ha := a.isLt
  change (a.setWidth 64).toNat = a.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by omega)

private theorem int64_setWidth32_of_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem addr_add_one_same_word {a : BitVec 32} (heven : a.getLsbD 0 = false) :
    (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := by
  have hm := mod_two_eq_zero_of_even heven
  have ha := a.isLt
  have h1 : (a + 1#32).toNat = a.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [and_not_three_getLsbD _ k hk, and_not_three_getLsbD _ k hk]
  by_cases h2 : 2 ≤ k
  · simp only [h2, decide_true, Bool.and_true]
    have hdiv : (a.toNat + 1) / 2 ^ k = a.toNat / 2 ^ k := by
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [show (a.toNat + 1) / 2 = a.toNat / 2 by omega]
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, h1, hdiv]
  · simp [h2]

private theorem addr_add_k_same_word {a : BitVec 32} (hal : a.extractLsb' 0 2 = 0#2)
    {k : Nat} (hk : k < 4) :
    (a + BitVec.ofNat 32 k) &&& ~~~3#32 = a &&& ~~~3#32 := by
  have hm4 : a.toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat hal
    rw [extractLsb'_0_2_toNat] at h; exact h
  have ha := a.isLt
  have hak : (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [and_not_three_getLsbD _ i hi, and_not_three_getLsbD _ i hi]
  by_cases h2 : 2 ≤ i
  · simp only [h2, decide_true, Bool.and_true]
    have hdiv : (a.toNat + k) / 2 ^ i = a.toNat / 2 ^ i := by
      have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
        conv => lhs; rw [show i = 2 + (i - 2) by omega, Nat.pow_add]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [show (a.toNat + k) / 4 = a.toNat / 4 by omega]
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hak, hdiv]
  · simp [h2]

private theorem lane_even_eq (a : BitVec 32) (heven : a.getLsbD 0 = false) :
    (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
  have hm := mod_two_eq_zero_of_even heven
  rw [extractLsb'_0_2_toNat]
  have hb1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.one_and_eq_mod_two]
    cases h : (a.toNat / 2) % 2 == 0 with
    | true =>
      have h0 : (a.toNat / 2) % 2 = 0 := beq_iff_eq.mp h
      rw [h0]; rfl
    | false =>
      have hne : (a.toNat / 2) % 2 ≠ 0 := fun heq => by rw [heq] at h; cases h
      have h1 : (a.toNat / 2) % 2 = 1 := by omega
      rw [h1]; rfl
  rw [hb1]
  by_cases h1 : (a.toNat / 2) % 2 = 1
  · rw [decide_eq_true h1]; simp only [↓reduceIte]; omega
  · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem lane_even_plus1_eq (a : BitVec 32) (heven : a.getLsbD 0 = false) :
    ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
  have hm := mod_two_eq_zero_of_even heven
  have ha := a.isLt
  have ha1 : (a + 1#32).toNat = a.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl := lane_even_eq a heven
  rw [extractLsb'_0_2_toNat] at hl ⊢
  rw [ha1]
  cases hb : a.getLsbD 1 <;> rw [hb] at hl <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> omega

private theorem bv_append_toNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
  rw [BitVec.toNat_append]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < n
  · have hge : ¬(n ≤ i) := by omega
    have hmul : (a.toNat * 2 ^ n + b.toNat) / 2 ^ i % 2 = b.toNat / 2 ^ i % 2 := by
      have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have h2 : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
        conv => lhs; rw [show n - i = (n - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [hpow, show a.toNat * (2 ^ i * 2 ^ (n - i)) = (a.toNat * 2 ^ (n - i)) * 2 ^ i by ac_rfl,
          Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), h2,
          show a.toNat * (2 * 2 ^ (n - i - 1)) = (a.toNat * 2 ^ (n - i - 1)) * 2 by ac_rfl,
          Nat.add_mul_mod_self_right]
    simp only [hge, decide_false, Bool.false_and, Bool.false_or, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hmul]
  · have hle : n ≤ i := by omega
    have hb0 : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hle))
    have hdiv : (a.toNat * 2 ^ n + b.toNat) / 2 ^ i = a.toNat / 2 ^ (i - n) := by
      have hpow : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by rw [← Nat.pow_add, Nat.add_sub_of_le hle]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    rw [hb0]
    simp only [hle, decide_true, Bool.true_and, Bool.or_false, Nat.testBit,
      Nat.shiftRight_eq_div_pow, hdiv]

private theorem bv_append_bytes_16 (w : BitVec 32) (s : Nat) (_hs : s + 16 ≤ 32) :
    w.extractLsb' (s + 8) 8 ++ w.extractLsb' s 8 = w.extractLsb' s 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_append_toNat, extractLsb'_toNat, extractLsb'_toNat, extractLsb'_toNat]
  have h1 : 2 ^ (s + 8) = 2 ^ s * 256 := by rw [Nat.pow_add]
  have h2 : (2 ^ 8 : Nat) = 256 := rfl
  have h3 : (2 ^ 16 : Nat) = 65536 := rfl
  rw [h1, h2, h3, ← Nat.div_div_eq_div_mul]
  omega

private theorem bv_append_bytes_16_of16 (v : BitVec 16) :
    v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  rw [bv_append_toNat, extractLsb'_toNat, extractLsb'_toNat]
  simp only [Nat.pow_zero, Nat.div_one, show (2 ^ 8 : Nat) = 256 from rfl]
  omega

private theorem bv_append_bytes_32 (w : BitVec 32) :
    w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w := by
  apply BitVec.eq_of_toNat_eq; have hw := w.isLt
  simp only [bv_append_toNat, extractLsb'_toNat]
  rw [show (2 ^ 0 : Nat) = 1 from rfl, show (2 ^ 8 : Nat) = 256 from rfl,
      show (2 ^ 16 : Nat) = 65536 from rfl, show (2 ^ 24 : Nat) = 16777216 from rfl, Nat.div_one]
  omega

private theorem bv_append_assoc4 (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ b2) ++ (b1 ++ b0) = b3 ++ (b2 ++ (b1 ++ b0)) := by
  apply BitVec.eq_of_toNat_eq
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  simp only [bv_append_toNat]
  rw [show (2 ^ 8 : Nat) = 256 from rfl, show (2 ^ 16 : Nat) = 65536 from rfl,
      show (2 ^ 24 : Nat) = 16777216 from rfl]; omega

private theorem bioReadHalf_eq_bytes (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a =
      bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hsame := addr_add_one_same_word heven
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr; rw [hsame]
  unfold bioReadHalf bioReadByte
  rw [hw, lane_even_eq a heven, lane_even_plus1_eq a heven]
  cases a.getLsbD 1
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    exact (bv_append_bytes_16 _ 0 (by omega)).symm
  · dsimp only [↓reduceIte]
    exact (bv_append_bytes_16 _ 16 (by omega)).symm

private theorem bioFetchWord32_eq_bytes (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioFetchWord32 cid shared a =
      bioReadByte cid shared (a + 3#32) ++
        (bioReadByte cid shared (a + 2#32) ++
          (bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a)) := by
  have heven2 : (a + 2#32).getLsbD 0 = false := pc_add_sz_even heven (Or.inl rfl)
  unfold bioFetchWord32
  rw [bioReadHalf_eq_bytes cid shared a heven,
      bioReadHalf_eq_bytes cid shared (a + 2#32) heven2,
      show a + 2#32 + 1#32 = a + 3#32 by rw [BitVec.add_assoc]; rfl]
  exact bv_append_assoc4 _ _ _ _

private theorem bioReadWord32_eq_bytes (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (hal : a.extractLsb' 0 2 = 0#2) :
    bioReadWord32 cid shared a =
      bioReadByte cid shared (a + 3#32) ++
        (bioReadByte cid shared (a + 2#32) ++
          (bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a)) := by
  have hm4 : a.toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat hal
    rw [extractLsb'_0_2_toNat] at h; exact h
  have ha := a.isLt
  have hw : ∀ k, k < 4 → bioReadWord32 cid shared (a + BitVec.ofNat 32 k) =
      bioReadWord32 cid shared a := fun k hk => by
    unfold bioReadWord32 routeAddr; rw [addr_add_k_same_word hal hk]
  have hl : ∀ k, k < 4 → ((a + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k := fun k hk => by
    rw [extractLsb'_0_2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold bioReadByte
  rw [show a + 3#32 = a + BitVec.ofNat 32 3 from rfl,
      show a + 2#32 = a + BitVec.ofNat 32 2 from rfl,
      show a + 1#32 = a + BitVec.ofNat 32 1 from rfl,
      hw 3 (by omega), hw 2 (by omega), hw 1 (by omega),
      hl 3 (by omega), hl 2 (by omega), hl 1 (by omega),
      show (a.extractLsb' 0 2).toNat = 0 by rw [hal]; rfl]
  exact (bv_append_bytes_32 _).symm

/-! ## 3. Flat-Address Write Framing (`bioReadByte_bioWriteMasked`) -/

private theorem bv_pack4_extract (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 0 8 = b0 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 8 8 = b1 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 16 8 = b2 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 24 8 = b3 := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have h8 : (2 ^ 8 : Nat) = 256 := rfl
  have h16 : (2 ^ 16 : Nat) = 65536 := rfl
  have h24 : (2 ^ 24 : Nat) = 16777216 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq;
     simp only [extractLsb'_toNat, bv_append_toNat,
       Nat.pow_zero, Nat.div_one, h8, h16, h24]; omega)

private theorem mergeWordMask_extractByte (old wdata : BitVec 32) (wstrb : BitVec 4)
    (lane : Nat) (hl : lane < 4) :
    (mergeWordMask old wdata wstrb).extractLsb' (8 * lane) 8 =
      if wstrb.getLsbD lane then wdata.extractLsb' (8 * lane) 8
      else old.extractLsb' (8 * lane) 8 := by
  unfold mergeWordMask
  match lane, hl with
  | 0, _ => exact (bv_pack4_extract _ _ _ _).1
  | 1, _ => exact (bv_pack4_extract _ _ _ _).2.1
  | 2, _ => exact (bv_pack4_extract _ _ _ _).2.2.1
  | 3, _ => exact (bv_pack4_extract _ _ _ _).2.2.2

private theorem routeAddr_localRam_lt_0x1000 (cfg : FilterConfig) {a : BitVec 32}
    (hlt : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam (a.extractLsb' 2 10) := by
  unfold routeAddr
  have hal : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hdiv : a.toNat / 2 ^ (28 + i) = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ 12 ≤ 2 ^ (28 + i) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hbit : a.getLsbD (28 + i) = false := by
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hbit]
  have hidx : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
        and_not_three_getLsbD a (2 + i) (by omega)]
    simp [hi]
  dsimp only; rw [hal, hidx]; rfl

private theorem extractLsb'_2_10_ne_of_lt_0x1000 {a b : BitVec 32}
    (ha : a.toNat < 0x1000) (hb : b.toNat < 0x1000)
    (hne : a &&& ~~~3#32 ≠ b &&& ~~~3#32) :
    a.extractLsb' 2 10 ≠ b.extractLsb' 2 10 := by
  intro heq; apply hne
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [and_not_three_getLsbD a i hi, and_not_three_getLsbD b i hi]
  by_cases h2 : 2 ≤ i
  · by_cases h12 : i < 12
    · have hb' := congrArg (fun x => x.getLsbD (i - 2)) heq
      simp only [BitVec.getLsbD_extractLsb', show i - 2 < 10 by omega, decide_true,
        Bool.true_and, show 2 + (i - 2) = i by omega] at hb'
      simp [h2, hb']
    · have hdivA : a.toNat / 2 ^ i = 0 := by
        apply Nat.div_eq_of_lt
        have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hdivB : b.toNat / 2 ^ i = 0 := by
        apply Nat.div_eq_of_lt
        have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have ha0 : a.getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdivA]; rfl
      have hb0 : b.getLsbD i = false := by
        simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdivB]; rfl
      simp [ha0, hb0]
  · simp [h2]

private theorem extractLsb'_2_30_ne_of_word_ne {a b : BitVec 32}
    (hne : a &&& ~~~3#32 ≠ b &&& ~~~3#32) :
    (a &&& ~~~3#32).extractLsb' 2 30 ≠ (b &&& ~~~3#32).extractLsb' 2 30 := by
  intro heq; apply hne
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [and_not_three_getLsbD a i hi, and_not_three_getLsbD b i hi]
  by_cases h2 : 2 ≤ i
  · have hb' := congrArg (fun x => x.getLsbD (i - 2)) heq
    simp only [BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega, decide_true,
      Bool.true_and, show 2 + (i - 2) = i by omega,
      and_not_three_getLsbD a i hi, and_not_three_getLsbD b i hi, h2, Bool.and_true] at hb'
    simp [h2, hb']
  · simp [h2]

private theorem wordMem_readWord_writeMasked_same {n : Nat} (m : WordMem n) (idx : BitVec n)
    (wdata : BitVec 32) (wstrb : BitVec 4) :
    (m.writeMasked idx wdata wstrb).readWord idx =
      if wstrb == 0#4 then m.readWord idx else mergeWordMask (m.readWord idx) wdata wstrb := by
  unfold WordMem.writeMasked
  split
  · rfl
  · exact WordMem.readWord_writeWord_same m idx _

private theorem wordMem_readWord_writeMasked_ne {n : Nat} (m : WordMem n) {idx₁ idx₂ : BitVec n}
    (hne : idx₁ ≠ idx₂) (wdata : BitVec 32) (wstrb : BitVec 4) :
    (m.writeMasked idx₁ wdata wstrb).readWord idx₂ = m.readWord idx₂ := by
  unfold WordMem.writeMasked
  split
  · rfl
  · exact WordMem.readWord_writeWord_ne m hne _

private theorem bioReadByte_eq_extract (cid : CoreId) (shared : BioSharedState) (a : BitVec 32) :
    bioReadByte cid shared a =
      (bioReadWord32 cid shared a).extractLsb' (8 * (a.extractLsb' 0 2).toNat) 8 := by
  unfold bioReadByte
  have hlt := (a.extractLsb' 0 2).isLt
  match (a.extractLsb' 0 2).toNat, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Unified byte read-after-write theorem on flat BIO addresses (`isFlatBioAddr`):
writing `bioWriteMasked cid shared addr wdata wstrb` updates byte `a` iff `a` is in the
same 32-bit word as `addr` and `wstrb[a[1:0]] = 1`, and leaves every other flat byte untouched. -/
theorem bioReadByte_bioWriteMasked (cid : CoreId) (shared : BioSharedState)
    {addr a : BitVec 32} (hflatAddr : isFlatBioAddr shared.filter addr)
    (hflatA : isFlatBioAddr shared.filter a) (wdata : BitVec 32) (wstrb : BitVec 4) :
    bioReadByte cid (bioWriteMasked cid shared addr wdata wstrb) a =
      if a &&& ~~~3#32 = addr &&& ~~~3#32 then
        let lane := (a.extractLsb' 0 2).toNat
        if wstrb.getLsbD lane then wdata.extractLsb' (8 * lane) 8
        else bioReadByte cid shared a
      else
        bioReadByte cid shared a := by
  by_cases hsame : a &&& ~~~3#32 = addr &&& ~~~3#32
  · simp only [hsame, ↓reduceIte]
    have hrouteEq : routeAddr shared.filter a = routeAddr shared.filter addr := by
      unfold routeAddr; rw [hsame]
    have hw : bioReadWord32 cid (bioWriteMasked cid shared addr wdata wstrb) a =
        if wstrb == 0#4 then bioReadWord32 cid shared a
        else mergeWordMask (bioReadWord32 cid shared a) wdata wstrb := by
      rcases hflatAddr with hlt | hp | hm
      · have hr := routeAddr_localRam_lt_0x1000 shared.filter hlt
        unfold bioWriteMasked bioReadWord32
        rw [hr]; dsimp only
        rw [hrouteEq, hr]; dsimp only
        rw [Vec4.get_set_same, wordMem_readWord_writeMasked_same]
      · unfold bioWriteMasked bioReadWord32
        rw [hp]; dsimp only
        rw [hrouteEq, hp]; dsimp only
        rw [wordMem_readWord_writeMasked_same]
      · unfold bioWriteMasked bioReadWord32
        rw [hm]; dsimp only
        rw [hrouteEq, hm]; dsimp only
        rw [wordMem_readWord_writeMasked_same]
    rw [bioReadByte_eq_extract cid (bioWriteMasked cid shared addr wdata wstrb) a,
        bioReadByte_eq_extract cid shared a, hw]
    cases h0 : (wstrb == 0#4)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mergeWordMask_extractByte _ _ _ _ (a.extractLsb' 0 2).isLt
    · have hw0 : wstrb = 0#4 := beq_iff_eq.mp h0
      subst hw0
      simp only [↓reduceIte, BitVec.getLsbD_zero, Bool.false_eq_true]
  · simp only [hsame, ↓reduceIte]
    have hw : bioReadWord32 cid (bioWriteMasked cid shared addr wdata wstrb) a =
        bioReadWord32 cid shared a := by
      rcases hflatAddr with hlt1 | hp1 | hm1
      · have hr1 := routeAddr_localRam_lt_0x1000 shared.filter hlt1
        unfold bioWriteMasked bioReadWord32; rw [hr1]; dsimp only
        rcases hflatA with hlt2 | hp2 | hm2
        · have hr2 := routeAddr_localRam_lt_0x1000 shared.filter hlt2
          rw [hr2]; dsimp only
          rw [Vec4.get_set_same]
          exact wordMem_readWord_writeMasked_ne _
            (extractLsb'_2_10_ne_of_lt_0x1000 hlt1 hlt2 (Ne.symm hsame)) _ _
        · rw [hp2]
        · rw [hm2]
      · unfold bioWriteMasked bioReadWord32; rw [hp1]; dsimp only
        rcases hflatA with hlt2 | hp2 | hm2
        · rw [routeAddr_localRam_lt_0x1000 shared.filter hlt2]
        · rw [hp2]; dsimp only
          exact wordMem_readWord_writeMasked_ne _
            (extractLsb'_2_30_ne_of_word_ne (Ne.symm hsame)) _ _
        · rw [hm2]; dsimp only
          exact wordMem_readWord_writeMasked_ne _
            (extractLsb'_2_30_ne_of_word_ne (Ne.symm hsame)) _ _
      · unfold bioWriteMasked bioReadWord32; rw [hm1]; dsimp only
        rcases hflatA with hlt2 | hp2 | hm2
        · rw [routeAddr_localRam_lt_0x1000 shared.filter hlt2]
        · rw [hp2]; dsimp only
          exact wordMem_readWord_writeMasked_ne _
            (extractLsb'_2_30_ne_of_word_ne (Ne.symm hsame)) _ _
        · rw [hm2]; dsimp only
          exact wordMem_readWord_writeMasked_ne _
            (extractLsb'_2_30_ne_of_word_ne (Ne.symm hsame)) _ _
    unfold bioReadByte; rw [hw]

private theorem bioWriteMasked_preserves_nonMem (cid : CoreId) (shared : BioSharedState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) :
    let sh' := bioWriteMasked cid shared addr wdata wstrb
    sh'.fifos = shared.fifos ∧ sh'.gpio = shared.gpio ∧
    sh'.eventBits = shared.eventBits ∧ sh'.fifoEvents = shared.fifoEvents ∧
    sh'.filter = shared.filter ∧ sh'.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → sh'.imems.get c' = shared.imems.get c') := by
  unfold bioWriteMasked
  cases routeAddr shared.filter addr with
  | localRam _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩
  | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem bioOffDmemPreserved_refl (cid : CoreId) (dmem : Mem 32) (sh : BioSharedState) :
    bioOffDmemPreserved cid dmem sh sh :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem bioOffDmemPreserved_trans {cid : CoreId} {dmem₀ dmem₁ : Mem 32}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (hdom : ∀ a, a ∈ dmem₁ ↔ a ∈ dmem₀) (hflt : sh₁.filter = sh₀.filter)
    (h01 : bioOffDmemPreserved cid dmem₀ sh₀ sh₁)
    (h12 : bioOffDmemPreserved cid dmem₁ sh₁ sh₂) :
    bioOffDmemPreserved cid dmem₀ sh₀ sh₂ :=
  ⟨fun a hnd hfa => (h12.1 a (fun h => hnd ((hdom a).mp h)) (hflt ▸ hfa)).trans (h01.1 a hnd hfa),
   fun w hnd => (h12.2.1 w (fun k hk h => hnd k hk ((hdom _).mp h))).trans (h01.2.1 w hnd),
   fun w hnd => (h12.2.2 w (fun k hk h => hnd k hk ((hdom _).mp h))).trans (h01.2.2 w hnd)⟩

private theorem bioWriteMasked_preserves_words_outside
    {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32} {addr wdata : BitVec 32}
    {wstrb : BitVec 4} (haddr : addr ∈ dmem) (hflat : isFlatBioAddr shared.filter addr) :
    (∀ w : BitVec 10,
      (∀ k : Nat, k < 4 → (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem) →
      ((bioWriteMasked cid shared addr wdata wstrb).imems.get cid).readWord w =
        (shared.imems.get cid).readWord w) ∧
    (∀ w : BitVec 30,
      (∀ k : Nat, k < 4 → (w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem) →
      (bioWriteMasked cid shared addr wdata wstrb).extMem.readWord w =
        shared.extMem.readWord w) := by
  have hk : (addr.extractLsb' 0 2).toNat < 4 := (addr.extractLsb' 0 2).isLt
  have hrec30 : (((addr &&& ~~~3#32).extractLsb' 2 30) ++ 0#2) +
      BitVec.ofNat 32 (addr.extractLsb' 0 2).toNat = addr := by
    apply BitVec.eq_of_toNat_eq; have ha := addr.isLt
    have hw : (addr &&& ~~~3#32).toNat = (addr.toNat / 4) * 4 := by
      have hbv : addr &&& ~~~3#32 = (addr >>> 2) <<< 2 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [and_not_three_getLsbD addr i hi]; by_cases h2 : 2 ≤ i <;> simp [hi, h2]
      rw [hbv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
      simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.toNat_add, bv_append_toNat, extractLsb'_toNat, extractLsb'_0_2_toNat, hw]
    simp only [BitVec.toNat_ofNat]; omega
  rcases hflat with hlt | hp | hm
  · unfold bioWriteMasked; rw [routeAddr_localRam_lt_0x1000 shared.filter hlt]; dsimp only
    refine ⟨fun w hnd => ?_, fun _ _ => rfl⟩
    rw [Vec4.get_set_same]
    refine wordMem_readWord_writeMasked_ne _ (fun heq => ?_) _ _
    have hrec10 : (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 (addr.extractLsb' 0 2).toNat = addr := by
      subst heq; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_append_toNat, bv_append_toNat, extractLsb'_toNat,
          extractLsb'_0_2_toNat]
      simp only [BitVec.toNat_ofNat]; omega
    exact hnd (addr.extractLsb' 0 2).toNat hk (hrec10.symm ▸ haddr)
  · unfold bioWriteMasked; rw [hp]; dsimp only
    refine ⟨fun _ _ => rfl, fun w hnd => wordMem_readWord_writeMasked_ne _ (fun heq => ?_) _ _⟩
    exact hnd (addr.extractLsb' 0 2).toNat hk ((heq ▸ hrec30).symm ▸ haddr)
  · unfold bioWriteMasked; rw [hm]; dsimp only
    refine ⟨fun _ _ => rfl, fun w hnd => wordMem_readWord_writeMasked_ne _ (fun heq => ?_) _ _⟩
    exact hnd (addr.extractLsb' 0 2).toNat hk ((heq ▸ hrec30).symm ▸ haddr)

/-! ## 4. Byte-Width Agreement Between `Mem 32` and `BioIsa.Memory` -/

private theorem ofInt_ofBytes_1 (b0 : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b0]) = b0.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hb := b0.toBitVec.isLt
  change (BitVec.ofInt 8 ((0 : Int) * 256 + (b0.toBitVec.toNat : Int))).toNat = b0.toBitVec.toNat
  rw [BitVec.toNat_ofInt]
  omega

private theorem ofInt_ofBytes_2 (b0 b1 : UInt8) :
    BitVec.ofInt 16 (Int.ofBytes [b0, b1]) = b1.toBitVec ++ b0.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h0 := b0.toBitVec.isLt; have h1 := b1.toBitVec.isLt
  rw [bv_append_toNat]
  change (BitVec.ofInt 16 (((0 : Int) * 256 + b1.toBitVec.toNat) * 256 + b0.toBitVec.toNat)).toNat =
    b1.toBitVec.toNat * 2 ^ 8 + b0.toBitVec.toNat
  rw [BitVec.toNat_ofInt]
  have hpow : (2 ^ 8 : Nat) = 256 := rfl
  rw [hpow]; omega

private theorem ofInt_ofBytes_4 (b0 b1 b2 b3 : UInt8) :
    BitVec.ofInt 32 (Int.ofBytes [b0, b1, b2, b3]) =
      b3.toBitVec ++ (b2.toBitVec ++ (b1.toBitVec ++ b0.toBitVec)) := by
  apply BitVec.eq_of_toNat_eq
  have h0 := b0.toBitVec.isLt; have h1 := b1.toBitVec.isLt
  have h2 := b2.toBitVec.isLt; have h3 := b3.toBitVec.isLt
  simp only [bv_append_toNat]
  change (BitVec.ofInt 32 (((((0 : Int) * 256 + b3.toBitVec.toNat) * 256 + b2.toBitVec.toNat) *
    256 + b1.toBitVec.toNat) * 256 + b0.toBitVec.toNat)).toNat = _
  rw [BitVec.toNat_ofInt, show (2 ^ 8 : Nat) = 256 from rfl,
      show (2 ^ 16 : Nat) = 65536 from rfl, show (2 ^ 24 : Nat) = 16777216 from rfl]; omega

private theorem mem_loadInt_1_some {dmem : Mem 32} {addr : BitVec 32} {i : Int}
    (h : Mem.loadInt dmem addr 1 = some i) :
    ∃ b0, dmem.get? addr = some b0 ∧ i = Int.ofBytes [b0] := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
    BitVec.add_zero, Option.bind_eq_bind, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, rfl⟩
  cases hg0 : dmem.get? addr with
  | none => rw [hg0] at hbs; cases hbs
  | some b0 =>
    rw [hg0] at hbs; simp only [Option.bind_some, Option.pure_def, List.reverse_cons,
      List.reverse_nil, List.nil_append, Option.some.injEq] at hbs; subst hbs; exact ⟨b0, rfl, rfl⟩

private theorem mem_loadInt_2_some {dmem : Mem 32} {addr : BitVec 32} {i : Int}
    (h : Mem.loadInt dmem addr 2 = some i) :
    ∃ b0 b1, dmem.get? addr = some b0 ∧ dmem.get? (addr + 1#32) = some b1 ∧
      i = Int.ofBytes [b0, b1] := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
    BitVec.add_zero, Option.bind_eq_bind, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, rfl⟩
  cases hg0 : dmem.get? addr with
  | none => rw [hg0] at hbs; cases hbs
  | some b0 =>
    rw [hg0] at hbs; simp only [Option.bind_some] at hbs
    cases hg1 : dmem.get? (addr + 1#32) with
    | none => rw [hg1] at hbs; cases hbs
    | some b1 =>
      rw [hg1] at hbs; simp only [Option.bind_some, Option.pure_def, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq] at hbs
      subst hbs; exact ⟨b0, b1, rfl, rfl, rfl⟩

private theorem mem_loadInt_4_some {dmem : Mem 32} {addr : BitVec 32} {i : Int}
    (h : Mem.loadInt dmem addr 4 = some i) :
    ∃ b0 b1 b2 b3, dmem.get? addr = some b0 ∧ dmem.get? (addr + 1#32) = some b1 ∧
      dmem.get? (addr + 2#32) = some b2 ∧ dmem.get? (addr + 3#32) = some b3 ∧
      i = Int.ofBytes [b0, b1, b2, b3] := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def] at h
  simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
    BitVec.add_zero, Option.bind_eq_bind, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, rfl⟩
  cases hg0 : dmem.get? addr with
  | none => rw [hg0] at hbs; cases hbs
  | some b0 =>
    rw [hg0] at hbs; simp only [Option.bind_some] at hbs
    cases hg1 : dmem.get? (addr + 1#32) with
    | none => rw [hg1] at hbs; cases hbs
    | some b1 =>
      rw [hg1] at hbs; simp only [Option.bind_some] at hbs
      cases hg2 : dmem.get? (addr + 2#32) with
      | none => rw [hg2] at hbs; cases hbs
      | some b2 =>
        rw [hg2] at hbs; simp only [Option.bind_some] at hbs
        cases hg3 : dmem.get? (addr + 3#32) with
        | none => rw [hg3] at hbs; cases hbs
        | some b3 =>
          rw [hg3] at hbs; simp only [Option.bind_some, Option.pure_def, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq] at hbs
          subst hbs; exact ⟨b0, b1, b2, b3, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_of_get?_some {dmem : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : dmem.get? a = some b) : a ∈ dmem := by
  rw [Std.ExtHashMap.get?_eq_getElem?] at h
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)

private theorem toBytes_bitVec_eq_nat {w n : Nat} (hwn : w = 8 * n) (v : BitVec w) :
    Int.toBytes n v.toInt = Int.toBytes n (v.toNat : Int) := by
  rw [← Int.toBytes_emod n v.toInt, ← Int.toBytes_emod n (v.toNat : Int)]
  congr 1
  simp only [Int.take, ← hwn]
  have h1 : v.toInt % (2 : Int) ^ w = (v.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, Int.bmod_def]
    have hv : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
    have hp : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
    have hcast : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [hcast, Int.emod_eq_of_lt (by omega) hv]
    split
    · exact Int.emod_eq_of_lt (by omega) hv
    · have hsub : ((v.toNat : Int) - (2 : Int) ^ w) % (2 : Int) ^ w =
          (v.toNat : Int) % (2 : Int) ^ w := by
        have hrew : (v.toNat : Int) - (2 : Int) ^ w = (v.toNat : Int) + (-1) * (2 : Int) ^ w := by
          omega
        rw [hrew, Int.add_mul_emod_self_right]
      rw [hsub, Int.emod_eq_of_lt (by omega) hv]
  have h2 : (v.toNat : Int) % (2 : Int) ^ w = (v.toNat : Int) := by
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt)
  rw [h1, h2]

private theorem toBytes_getElem_toBitVec {w n k : Nat} (hwn : w = 8 * n)
    (v : BitVec w) (hk : k < n) :
    ((Int.toBytes n v.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)).toBitVec =
      v.extractLsb' (8 * k) 8 := by
  have hnat : ∀ (m : Nat) (x : Nat) (j : Nat) (hj : j < m),
      ((Int.toBytes m (x : Int))[j]'(by rw [Int.toBytes_length]; exact hj)).toBitVec =
        BitVec.ofNat 8 (x / 2 ^ (8 * j)) := by
    intro m
    induction m with
    | zero => intro _ _ hj; omega
    | succ m ih =>
      intro x j hj
      cases j with
      | zero =>
        apply BitVec.eq_of_toNat_eq
        change ((((x : Int) % 256).toNat.toUInt8).toBitVec).toNat = (BitVec.ofNat 8 (x / 1)).toNat
        have hmod : ((x : Int) % 256).toNat = x % 256 := by omega
        rw [hmod, BitVec.toNat_ofNat, Nat.div_one]
        change (x % 256) % 2 ^ 8 = x % 2 ^ 8
        rw [show (2 ^ 8 : Nat) = 256 from rfl, Nat.mod_mod]
      | succ j' =>
        have hdiv : (x : Int) / 256 = ((x / 256 : Nat) : Int) := rfl
        have hrec := ih (x / 256) j' (by omega)
        simp only [Int.toBytes, List.getElem_cons_succ, hdiv] at hrec ⊢
        rw [hrec]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        have hpow : 2 ^ (8 * (j' + 1)) = 256 * 2 ^ (8 * j') := by
          rw [show 8 * (j' + 1) = 8 + 8 * j' by omega, Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]
  have heq := toBytes_bitVec_eq_nat hwn v
  have hget : ((Int.toBytes n v.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)) =
      ((Int.toBytes n (v.toNat : Int))[k]'(by rw [Int.toBytes_length]; exact hk)) := by
    congr 1
  rw [hget, hnat n v.toNat k hk]
  apply BitVec.eq_of_toNat_eq
  rw [extractLsb'_toNat, BitVec.toNat_ofNat]

private theorem storeInt_domain_eq {dmem : Mem 32} {addr : BitVec 32}
    {n : Nat} {i : Int} (v : Int) (hload : Mem.loadInt dmem addr n = some i) :
    ∀ a : BitVec 32, a ∈ Mem.storeInt dmem addr n v ↔ a ∈ dmem := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at hload
  rcases hload with ⟨bs, hbs, _⟩
  intro a
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact h
    · have hmem : ∀ (xs : List Nat) (ys : List UInt8),
          (xs.map (fun k => dmem.get? (addr + BitVec.ofNat 32 k))).mapM id = some ys →
          ∀ k ∈ xs, ∃ b, dmem.get? (addr + BitVec.ofNat 32 k) = some b := by
        intro xs
        induction xs with
        | nil => intro _ _ _ hk; nomatch hk
        | cons x xs ih =>
          intro ys hm k hk
          simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at hm
          cases hg : dmem.get? (addr + BitVec.ofNat 32 x) with
          | none => rw [hg] at hm; cases hm
          | some b =>
            rw [hg] at hm
            simp only [Option.bind_some] at hm
            cases hrest : (xs.map (fun k => dmem.get? (addr + BitVec.ofNat 32 k))).mapM id with
            | none => rw [hrest] at hm; cases hm
            | some bs' =>
              rcases List.mem_cons.mp hk with rfl | hk'
              · exact ⟨b, hg⟩
              · exact ih bs' hrest k hk'
      obtain ⟨b, hb⟩ := hmem (List.range n) bs hbs j (List.mem_range.mpr hj)
      exact mem_of_get?_some hb
  · exact Or.inl

private theorem storeInt_get?_eq {dmem : Mem 32} {addr a : BitVec 32}
    {n : Nat} (hn : n ≤ 2 ^ 32) (v : Int) :
    (Mem.storeInt dmem addr n v).get? a =
      match (Int.toBytes n v)[(a - addr).toNat]? with
      | some b => some b
      | none   => dmem.get? a := by
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union,
      get?_At (Int.toBytes n v) addr a (by rw [Int.toBytes_length]; exact hn),
      Std.ExtHashMap.get?_eq_getElem?]
  cases (Int.toBytes n v)[(a - addr).toNat]? <;> rfl

private theorem store_sub_byte {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {i0 : Int}
    (v : Int) (hload : Mem.loadInt dmem addr n = some i0) {k : Nat} (hk : k < n) :
    addr + BitVec.ofNat 32 k ∈ dmem := by
  have hkmem : addr + BitVec.ofNat 32 k ∈ Mem.storeInt dmem addr n v := by
    rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
        Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length]
    exact Or.inr ⟨k, hk, rfl⟩
  exact (storeInt_domain_eq v hload _).mp hkmem

private theorem lane_ne_of_same_word_ne {a b : BitVec 32}
    (hne : a ≠ b) (hsw : a &&& ~~~3#32 = b &&& ~~~3#32) :
    (a.extractLsb' 0 2).toNat ≠ (b.extractLsb' 0 2).toNat := by
  intro hle; apply hne
  have hle' : a.extractLsb' 0 2 = b.extractLsb' 0 2 := BitVec.eq_of_toNat_eq hle
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h2 : 2 ≤ i
  · have hb := congrArg (fun x => x.getLsbD i) hsw
    simp only [and_not_three_getLsbD _ i hi, h2, decide_true, Bool.and_true] at hb
    exact hb
  · have hb := congrArg (fun x => x.getLsbD i) hle'
    simp only [BitVec.getLsbD_extractLsb', show i < 2 by omega, decide_true,
      Bool.true_and, Nat.zero_add] at hb
    exact hb

private theorem store_W8_preserves_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {shared : BioSharedState} {dmem : Mem 32} {addr : BitVec 32} {v : BitVec 8} {i0 : Int}
    (hload : Mem.loadInt dmem addr 1 = some i0)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hmemDom : BioNoAliasDom shared.filter dmem)
    (hcodeEq : bioCodeMatchesImage cid shared img baseAddr)
    (hcodeDisj : ∀ a : BitVec 32, a ∈ dmem →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) :
    let dmem' := Mem.storeInt dmem addr 1 v.toInt
    let shared' := bioWriteByte cid shared addr v
    bioMemAgrees cid shared' dmem' ∧ BioNoAliasDom shared'.filter dmem' ∧
    bioCodeMatchesImage cid shared' img baseAddr ∧
    (∀ a : BitVec 32, a ∈ dmem' →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) ∧
    shared'.fifos = shared.fifos ∧ shared'.gpio = shared.gpio ∧
    shared'.eventBits = shared.eventBits ∧ shared'.fifoEvents = shared.fifoEvents ∧
    shared'.filter = shared.filter ∧ shared'.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared.imems.get c') ∧
    (∀ a : BitVec 32, a ∈ dmem' ↔ a ∈ dmem) ∧
    bioOffDmemPreserved cid dmem shared shared' := by
  have hdom := storeInt_domain_eq v.toInt hload
  have haddrMem : addr ∈ dmem := by
    have h0 := store_sub_byte v.toInt hload (k := 0) (by omega); rwa [BitVec.add_zero] at h0
  have hflatAddr : isFlatBioAddr shared.filter addr := hmemDom addr haddrMem
  have hfr := bioWriteMasked_preserves_nonMem cid shared addr
    (v ++ (v ++ (v ++ v))) (1#4 <<< (addr.extractLsb' 0 2).toNat)
  have hbyte : ∀ a, isFlatBioAddr shared.filter a →
      bioReadByte cid (bioWriteByte cid shared addr v) a =
        if a = addr then v else bioReadByte cid shared a := fun a hfa => by
    unfold bioWriteByte
    rw [bioReadByte_bioWriteMasked cid shared hflatAddr hfa]
    by_cases heq : a = addr
    · subst heq; simp only [↓reduceIte]
      have hl := (a.extractLsb' 0 2).isLt
      have hv_ext := bv_pack4_extract v v v v
      match hln : (a.extractLsb' 0 2).toNat, hl with
      | 0, _ =>
        simp only [show (1#4 <<< 0).getLsbD 0 = true from rfl, ↓reduceIte]; exact hv_ext.1
      | 1, _ =>
        simp only [show (1#4 <<< 1).getLsbD 1 = true from rfl, ↓reduceIte]; exact hv_ext.2.1
      | 2, _ =>
        simp only [show (1#4 <<< 2).getLsbD 2 = true from rfl, ↓reduceIte]; exact hv_ext.2.2.1
      | 3, _ =>
        simp only [show (1#4 <<< 3).getLsbD 3 = true from rfl, ↓reduceIte]; exact hv_ext.2.2.2
    · simp only [heq, ↓reduceIte]
      by_cases hsw : a &&& ~~~3#32 = addr &&& ~~~3#32
      · simp only [hsw, ↓reduceIte]
        have hneLane := lane_ne_of_same_word_ne heq hsw
        have h1 := (addr.extractLsb' 0 2).isLt; have h2 := (a.extractLsb' 0 2).isLt
        have hbit : (1#4 <<< (addr.extractLsb' 0 2).toNat).getLsbD (a.extractLsb' 0 2).toNat =
            false := by
          match h1' : (addr.extractLsb' 0 2).toNat, h1, h2' : (a.extractLsb' 0 2).toNat, h2 with
          | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ =>
            rw [h1', h2'] at hneLane; exact absurd rfl hneLane
          | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
          | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
          | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
          | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl
        simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      · simp only [hsw, ↓reduceIte]
  have hwo := bioWriteMasked_preserves_words_outside (cid := cid) (wdata := v ++ (v ++ (v ++ v)))
    (wstrb := 1#4 <<< (addr.extractLsb' 0 2).toNat) haddrMem hflatAddr
  refine ⟨?_, ?_, ?_, ?_, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1,
    hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, hdom,
    ⟨fun a hnd hfa => by
      rw [hbyte a hfa]; simp [show a ≠ addr from fun h => hnd (h ▸ haddrMem)],
     hwo.1, hwo.2⟩⟩
  · intro a b hg
    have hfa := hmemDom a ((hdom a).mp (mem_of_get?_some hg))
    rw [hbyte a hfa]
    rw [storeInt_get?_eq (by decide : 1 ≤ 2 ^ 32)] at hg
    by_cases heq : a = addr
    · subst heq
      simp only [↓reduceIte, BitVec.sub_self, BitVec.toNat_zero] at hg ⊢
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)] at hg
      simp only [Option.some.injEq] at hg; subst hg
      have hv0 := (toBytes_getElem_toBitVec (n := 1) (k := 0) rfl v (by omega)).symm
      rw [show v.extractLsb' (8 * 0) 8 = v from BitVec.eq_of_toNat_eq (by
        rw [extractLsb'_toNat]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact Nat.mod_eq_of_lt v.isLt)] at hv0
      exact hv0
    · simp only [heq, ↓reduceIte]
      have hge : 1 ≤ (a - addr).toNat := by
        by_cases hz : (a - addr).toNat = 0
        · exfalso
          have hsub0 : a - addr = 0#32 := BitVec.eq_of_toNat_eq hz
          have : a = addr := by
            have := congrArg (· + addr) hsub0
            simpa [BitVec.sub_add_cancel] using this
          exact heq this
        · omega
      rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg
      exact hmemEq a b hg
  · intro a ha; unfold bioWriteByte; rw [hfr.2.2.2.2.1]; exact hmemDom a ((hdom a).mp ha)
  · refine ⟨hcodeEq.1, fun off hoff => by
        unfold bioWriteByte; rw [hfr.2.2.2.2.1]; exact hcodeEq.2.1 off hoff, ?_⟩
    intro off hoff
    rw [hbyte _ (hcodeEq.2.1 off hoff)]
    have hne : baseAddr + BitVec.ofNat 32 off ≠ addr := by
      intro heq; apply hcodeDisj addr haddrMem; rw [← heq]
      have hbo := hcodeEq.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [hne, ↓reduceIte]
    exact hcodeEq.2.2 off hoff
  · intro a ha; exact hcodeDisj a ((hdom a).mp ha)

private theorem store_W16_preserves_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {shared : BioSharedState} {dmem : Mem 32} {addr : BitVec 32} {v : BitVec 16} {i0 : Int}
    (hal : isAligned .W16 addr = true)
    (hload : Mem.loadInt dmem addr 2 = some i0)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hmemDom : BioNoAliasDom shared.filter dmem)
    (hcodeEq : bioCodeMatchesImage cid shared img baseAddr)
    (hcodeDisj : ∀ a : BitVec 32, a ∈ dmem →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) :
    let dmem' := Mem.storeInt dmem addr 2 v.toInt
    let shared' := bioWriteHalf cid shared addr v
    bioMemAgrees cid shared' dmem' ∧ BioNoAliasDom shared'.filter dmem' ∧
    bioCodeMatchesImage cid shared' img baseAddr ∧
    (∀ a : BitVec 32, a ∈ dmem' →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) ∧
    shared'.fifos = shared.fifos ∧ shared'.gpio = shared.gpio ∧
    shared'.eventBits = shared.eventBits ∧ shared'.fifoEvents = shared.fifoEvents ∧
    shared'.filter = shared.filter ∧ shared'.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared.imems.get c') ∧
    (∀ a : BitVec 32, a ∈ dmem' ↔ a ∈ dmem) ∧
    bioOffDmemPreserved cid dmem shared shared' := by
  have heven : addr.getLsbD 0 = false := by unfold isAligned at hal; simpa using hal
  have hdom := storeInt_domain_eq v.toInt hload
  have haddrMem : addr ∈ dmem := by
    have h0 := store_sub_byte v.toInt hload (k := 0) (by omega); rwa [BitVec.add_zero] at h0
  have hflatAddr : isFlatBioAddr shared.filter addr := hmemDom addr haddrMem
  have hfr := bioWriteMasked_preserves_nonMem cid shared addr (v ++ v)
    (if addr.getLsbD 1 then 0b1100#4 else 0b0011#4)
  have hsame1 := addr_add_one_same_word heven
  have hvv : (v ++ v).extractLsb' 0 8 = v.extractLsb' 0 8 ∧
      (v ++ v).extractLsb' 8 8 = v.extractLsb' 8 8 ∧
      (v ++ v).extractLsb' 16 8 = v.extractLsb' 0 8 ∧
      (v ++ v).extractLsb' 24 8 = v.extractLsb' 8 8 := by
    have hsplit : v ++ v =
        v.extractLsb' 8 8 ++ (v.extractLsb' 0 8 ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8)) := by
      conv => lhs; rw [← bv_append_bytes_16_of16 v]
      exact bv_append_assoc4 _ _ _ _
    rw [hsplit]
    exact bv_pack4_extract _ _ _ _
  have hbyte : ∀ a, isFlatBioAddr shared.filter a →
      bioReadByte cid (bioWriteHalf cid shared addr v) a =
        if a = addr then v.extractLsb' 0 8
        else if a = addr + 1#32 then v.extractLsb' 8 8
        else bioReadByte cid shared a := fun a hfa => by
    unfold bioWriteHalf
    rw [bioReadByte_bioWriteMasked cid shared hflatAddr hfa]
    by_cases h0 : a = addr
    · subst h0; simp only [↓reduceIte, lane_even_eq a heven]
      cases hb : a.getLsbD 1 <;> simp [hvv.1, hvv.2.2.1]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : a = addr + 1#32
      · subst h1; simp only [hsame1, ↓reduceIte, lane_even_plus1_eq addr heven]
        cases hb : addr.getLsbD 1 <;> simp [hvv.2.1, hvv.2.2.2]
      · simp only [h1, ↓reduceIte]
        by_cases hsw : a &&& ~~~3#32 = addr &&& ~~~3#32
        · simp only [hsw, ↓reduceIte]
          have hne0 := lane_ne_of_same_word_ne h0 hsw
          have hne1 := lane_ne_of_same_word_ne h1 (hsw.trans hsame1.symm)
          rw [lane_even_eq addr heven] at hne0
          rw [lane_even_plus1_eq addr heven] at hne1
          have hla := (a.extractLsb' 0 2).isLt
          cases hb : addr.getLsbD 1 <;>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hne0 hne1 ⊢
          · match hla' : (a.extractLsb' 0 2).toNat, hla with
            | 0, _ => rw [hla'] at hne0; exact absurd rfl hne0
            | 1, _ => rw [hla'] at hne1; exact absurd rfl hne1
            | 2, _ | 3, _ => rfl
          · match hla' : (a.extractLsb' 0 2).toNat, hla with
            | 2, _ => rw [hla'] at hne0; exact absurd rfl hne0
            | 3, _ => rw [hla'] at hne1; exact absurd rfl hne1
            | 0, _ | 1, _ => rfl
        · simp only [hsw, ↓reduceIte]
  have hwo := bioWriteMasked_preserves_words_outside (cid := cid) (wdata := v ++ v)
    (wstrb := if addr.getLsbD 1 then 0b1100#4 else 0b0011#4) haddrMem hflatAddr
  have haddr1 : addr + 1#32 ∈ dmem := store_sub_byte v.toInt hload (k := 1) (by omega)
  refine ⟨?_, ?_, ?_, ?_, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1,
    hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, hdom,
    ⟨fun a hnd hfa => by
      rw [hbyte a hfa]
      simp [show a ≠ addr from fun h => hnd (h ▸ haddrMem),
            show a ≠ addr + 1#32 from fun h => hnd (h ▸ haddr1)],
     hwo.1, hwo.2⟩⟩
  · intro a b hg
    have hfa := hmemDom a ((hdom a).mp (mem_of_get?_some hg))
    rw [hbyte a hfa]
    rw [storeInt_get?_eq (by decide : 2 ≤ 2 ^ 32)] at hg
    by_cases h0 : a = addr
    · subst h0
      simp only [↓reduceIte, BitVec.sub_self, BitVec.toNat_zero] at hg ⊢
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)] at hg
      simp only [Option.some.injEq] at hg; subst hg
      exact (toBytes_getElem_toBitVec (n := 2) (k := 0) rfl v (by omega)).symm
    · simp only [h0, ↓reduceIte]
      by_cases h1 : a = addr + 1#32
      · subst h1
        have hsub1 : (addr + 1#32 - addr).toNat = 1 := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]; rfl
        simp only [↓reduceIte, hsub1] at hg ⊢
        rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)] at hg
        simp only [Option.some.injEq] at hg; subst hg
        exact (toBytes_getElem_toBitVec (n := 2) (k := 1) rfl v (by omega)).symm
      · simp only [h1, ↓reduceIte]
        have hge : 2 ≤ (a - addr).toNat := by
          by_cases hlt : (a - addr).toNat < 2
          · exfalso
            have h01 : (a - addr).toNat = 0 ∨ (a - addr).toNat = 1 := by omega
            rcases h01 with hz | ho
            · have hsub0 : a - addr = 0#32 := BitVec.eq_of_toNat_eq hz
              have : a = addr := by
                have := congrArg (· + addr) hsub0; simpa [BitVec.sub_add_cancel] using this
              exact h0 this
            · have hsub1 : a - addr = 1#32 := BitVec.eq_of_toNat_eq ho
              have : a = addr + 1#32 := by
                have := congrArg (· + addr) hsub1
                rw [BitVec.sub_add_cancel, BitVec.add_comm] at this; exact this
              exact h1 this
          · omega
        rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg
        exact hmemEq a b hg
  · intro a ha; unfold bioWriteHalf; rw [hfr.2.2.2.2.1]; exact hmemDom a ((hdom a).mp ha)
  · refine ⟨hcodeEq.1, fun off hoff => by
        unfold bioWriteHalf; rw [hfr.2.2.2.2.1]; exact hcodeEq.2.1 off hoff, ?_⟩
    intro off hoff
    rw [hbyte _ (hcodeEq.2.1 off hoff)]
    have hne : ∀ k, k < 2 → baseAddr + BitVec.ofNat 32 off ≠ addr + BitVec.ofNat 32 k := by
      intro k hk heq
      apply hcodeDisj (addr + BitVec.ofNat 32 k) (store_sub_byte v.toInt hload hk)
      rw [← heq]; have hbo := hcodeEq.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hne0 : baseAddr + BitVec.ofNat 32 off ≠ addr := by simpa using hne 0 (by omega)
    have hne1 : baseAddr + BitVec.ofNat 32 off ≠ addr + 1#32 := hne 1 (by omega)
    simp only [hne0, hne1, ↓reduceIte]
    exact hcodeEq.2.2 off hoff
  · intro a ha; exact hcodeDisj a ((hdom a).mp ha)

private theorem store_W32_preserves_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {shared : BioSharedState} {dmem : Mem 32} {addr : BitVec 32} {v : BitVec 32} {i0 : Int}
    (hal : isAligned .W32 addr = true)
    (hload : Mem.loadInt dmem addr 4 = some i0)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hmemDom : BioNoAliasDom shared.filter dmem)
    (hcodeEq : bioCodeMatchesImage cid shared img baseAddr)
    (hcodeDisj : ∀ a : BitVec 32, a ∈ dmem →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) :
    let dmem' := Mem.storeInt dmem addr 4 v.toInt
    let shared' := bioWriteWord32 cid shared addr v
    bioMemAgrees cid shared' dmem' ∧ BioNoAliasDom shared'.filter dmem' ∧
    bioCodeMatchesImage cid shared' img baseAddr ∧
    (∀ a : BitVec 32, a ∈ dmem' →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) ∧
    shared'.fifos = shared.fifos ∧ shared'.gpio = shared.gpio ∧
    shared'.eventBits = shared.eventBits ∧ shared'.fifoEvents = shared.fifoEvents ∧
    shared'.filter = shared.filter ∧ shared'.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared.imems.get c') ∧
    (∀ a : BitVec 32, a ∈ dmem' ↔ a ∈ dmem) ∧
    bioOffDmemPreserved cid dmem shared shared' := by
  have hal2 : addr.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
  have hm4 : addr.toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat hal2; rw [extractLsb'_0_2_toNat] at h; exact h
  have hdom := storeInt_domain_eq v.toInt hload
  have haddrMem : addr ∈ dmem := by
    have h0 := store_sub_byte v.toInt hload (k := 0) (by omega); rwa [BitVec.add_zero] at h0
  have hflatAddr : isFlatBioAddr shared.filter addr := hmemDom addr haddrMem
  have hfr := bioWriteMasked_preserves_nonMem cid shared addr v 0b1111#4
  have hbyte : ∀ a, isFlatBioAddr shared.filter a →
      bioReadByte cid (bioWriteWord32 cid shared addr v) a =
        if (a - addr).toNat < 4 then v.extractLsb' (8 * (a - addr).toNat) 8
        else bioReadByte cid shared a := fun a hfa => by
    unfold bioWriteWord32
    rw [bioReadByte_bioWriteMasked cid shared hflatAddr hfa]
    by_cases hlt4 : (a - addr).toNat < 4
    · simp only [hlt4, ↓reduceIte]
      have haEq : a = addr + BitVec.ofNat 32 (a - addr).toNat := by
        have hs : BitVec.ofNat 32 (a - addr).toNat = a - addr :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hs, BitVec.add_comm, BitVec.sub_add_cancel]
      have hsw : a &&& ~~~3#32 = addr &&& ~~~3#32 := by
        rw [haEq]; exact addr_add_k_same_word hal2 hlt4
      have haddrLt := addr.isLt
      have hlane : (a.extractLsb' 0 2).toNat = (a - addr).toNat := by
        conv => lhs; rw [haEq]
        rw [extractLsb'_0_2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [hsw, ↓reduceIte, hlane]
      match (a - addr).toNat, hlt4 with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · simp only [hlt4, ↓reduceIte]
      have hnsw : a &&& ~~~3#32 ≠ addr &&& ~~~3#32 := by
        intro hsw; apply hlt4
        have haddrEq : addr &&& ~~~3#32 = addr := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          rw [and_not_three_getLsbD addr i hi]
          by_cases h2 : 2 ≤ i
          · simp [h2]
          · have hb : addr.getLsbD i = false := by
              have hi2 : i = 0 ∨ i = 1 := by omega
              rcases hi2 with rfl | rfl
              · have := congrArg (fun x => x.getLsbD 0) hal2
                simpa [BitVec.getLsbD_extractLsb'] using this
              · have := congrArg (fun x => x.getLsbD 1) hal2
                simpa [BitVec.getLsbD_extractLsb'] using this
            simp [hb, h2]
        have ha4 : a = (a &&& ~~~3#32) + BitVec.ofNat 32 (a.extractLsb' 0 2).toNat := by
          have hbv : (a &&& ~~~3#32) = (a >>> 2) <<< 2 := by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            rw [and_not_three_getLsbD a i hi]
            by_cases h2 : 2 ≤ i
            · simp [hi, h2]
            · simp [h2]
          apply BitVec.eq_of_toNat_eq
          have hlt := a.isLt
          rw [BitVec.toNat_add, hbv, extractLsb'_0_2_toNat, BitVec.toNat_ofNat,
              BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
          simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          omega
        have hdiff : a = addr + BitVec.ofNat 32 (a.extractLsb' 0 2).toNat := by
          conv => lhs; rw [ha4, hsw, haddrEq]
        rw [hdiff, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have hl := (a.extractLsb' 0 2).isLt; omega
      simp only [hnsw, ↓reduceIte]
  have hwo := bioWriteMasked_preserves_words_outside (cid := cid) (wdata := v)
    (wstrb := 0b1111#4) haddrMem hflatAddr
  refine ⟨?_, ?_, ?_, ?_, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1,
    hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2, hdom,
    ⟨fun a hnd hfa => by
      rw [hbyte a hfa]
      have hge4 : ¬((a - addr).toNat < 4) := fun hlt4 => by
        have haEq : a = addr + BitVec.ofNat 32 (a - addr).toNat := by
          have hs : BitVec.ofNat 32 (a - addr).toNat = a - addr :=
            BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
          rw [hs, BitVec.add_comm, BitVec.sub_add_cancel]
        exact hnd (haEq ▸ store_sub_byte v.toInt hload hlt4)
      simp only [hge4, ↓reduceIte],
     hwo.1, hwo.2⟩⟩
  · intro a b hg
    have hfa := hmemDom a ((hdom a).mp (mem_of_get?_some hg))
    rw [hbyte a hfa]
    rw [storeInt_get?_eq (by decide : 4 ≤ 2 ^ 32)] at hg
    by_cases hlt4 : (a - addr).toNat < 4
    · simp only [hlt4, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hlt4)] at hg
      simp only [Option.some.injEq] at hg; subst hg
      exact (toBytes_getElem_toBitVec rfl v hlt4).symm
    · simp only [hlt4, ↓reduceIte]
      rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg
      exact hmemEq a b hg
  · intro a ha; unfold bioWriteWord32; rw [hfr.2.2.2.2.1]; exact hmemDom a ((hdom a).mp ha)
  · refine ⟨hcodeEq.1, fun off hoff => by
        unfold bioWriteWord32; rw [hfr.2.2.2.2.1]; exact hcodeEq.2.1 off hoff, ?_⟩
    intro off hoff
    rw [hbyte _ (hcodeEq.2.1 off hoff)]
    have hge4 : ¬((baseAddr + BitVec.ofNat 32 off - addr).toNat < 4) := by
      intro hlt4
      let k := (baseAddr + BitVec.ofNat 32 off - addr).toNat
      have heq : baseAddr + BitVec.ofNat 32 off = addr + BitVec.ofNat 32 k := by
        have hs : BitVec.ofNat 32 k = baseAddr + BitVec.ofNat 32 off - addr :=
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _))
        rw [hs, BitVec.add_comm addr, BitVec.sub_add_cancel]
      apply hcodeDisj (addr + BitVec.ofNat 32 k) (store_sub_byte v.toInt hload hlt4)
      rw [← heq]; have hbo := hcodeEq.1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [hge4, ↓reduceIte]
    exact hcodeEq.2.2 off hoff
  · intro a ha; exact hcodeDisj a ((hdom a).mp ha)

/-! ## 5. Single-Step Simulation (`stepCore_simulates_byteStep1`) -/

private theorem opUsesOnlyRv32eRegs_arch_zero {op : Operation}
    (hpure : opUsesOnlyRv32eRegs op = true) :
    archFifoRdMask op = 0#4 ∧
    archEventRd op = false ∧
    (∀ cid core shared env, archEvalRegs cid core shared env op = core.regs.toRegFile) ∧
    (∀ r, opArchRd op = some r → r.toNat < 16) ∧
    (∀ r, (opSrcRegs op).1 = some r → r.toNat < 16) ∧
    (∀ r, (opSrcRegs op).2 = some r → r.toNat < 16) := by
  unfold opUsesOnlyRv32eRegs at hpure
  simp only [Bool.and_eq_true] at hpure
  have hrd : ∀ r, opArchRd op = some r → r.toNat < 16 := fun r hr => by
    have h := hpure.1.1; rw [hr] at h; simpa using h
  have hs1 : ∀ r, (opSrcRegs op).1 = some r → r.toNat < 16 := fun r hr => by
    have h := hpure.1.2; rw [hr] at h; simpa using h
  have hs2 : ∀ r, (opSrcRegs op).2 = some r → r.toNat < 16 := fun r hr => by
    have h := hpure.2; rw [hr] at h; simpa using h
  have hmask_lt : ∀ r : Reg, r.toNat < 16 → fifoMaskOfReg r = 0#4 := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hne30_lt : ∀ r : Reg, r.toNat < 16 → (some r == some .x30) = false := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  refine ⟨?_, ?_, ?_, hrd, hs1, hs2⟩
  · unfold archFifoRdMask
    rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
    have hs1' : ∀ r, s1 = some r → r.toNat < 16 := fun r hr => hs1 r (by rw [hsrc]; exact hr)
    have hs2' : ∀ r, s2 = some r → r.toNat < 16 := fun r hr => hs2 r (by rw [hsrc]; exact hr)
    cases s1 with
    | none =>
      cases s2 with
      | none => rfl
      | some r2 => simp [hmask_lt r2 (hs2' r2 rfl)]
    | some r1 =>
      cases s2 with
      | none => simp [hmask_lt r1 (hs1' r1 rfl)]
      | some r2 => simp [hmask_lt r1 (hs1' r1 rfl), hmask_lt r2 (hs2' r2 rfl)]
  · unfold archEventRd
    rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
    have hs1' : ∀ r, s1 = some r → r.toNat < 16 := fun r hr => hs1 r (by rw [hsrc]; exact hr)
    have hs2' : ∀ r, s2 = some r → r.toNat < 16 := fun r hr => hs2 r (by rw [hsrc]; exact hr)
    cases s1 with
    | none =>
      cases s2 with
      | none => rfl
      | some r2 => simp [hne30_lt r2 (hs2' r2 rfl)]
    | some r1 =>
      cases s2 with
      | none => simp [hne30_lt r1 (hs1' r1 rfl)]
      | some r2 => simp [hne30_lt r1 (hs1' r1 rfl), hne30_lt r2 (hs2' r2 rfl)]
  · intro cid core shared env
    unfold archEvalRegs
    rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
    have hs1' : ∀ r, s1 = some r → r.toNat < 16 := fun r hr => hs1 r (by rw [hsrc]; exact hr)
    have hs2' : ∀ r, s2 = some r → r.toNat < 16 := fun r hr => hs2 r (by rw [hsrc]; exact hr)
    cases s1 with
    | none =>
      cases s2 with
      | none => rfl
      | some r2 =>
        have hlt := hs2' r2 rfl
        simp [show ¬(r2.toNat ≥ 16) by omega]
    | some r1 =>
      have hlt1 := hs1' r1 rfl
      simp only [show ¬(r1.toNat ≥ 16) by omega, ↓reduceIte]
      cases s2 with
      | none => rfl
      | some r2 =>
        have hlt2 := hs2' r2 rfl
        simp [show ¬(r2.toNat ≥ 16) by omega]

private theorem checkWriteBlock_lt16 (shared : BioSharedState) (env : BioCoreEnv)
    {r : Reg} (hr : r.toNat < 16) : checkWriteBlock shared env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem applyDeviceWrite_lt16 (core : BioCoreState) (shared : BioSharedState)
    {r : Reg} (hr : r.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite core shared r v = ({ core with regs := core.regs.set r v }, shared) := by
  cases r
  · rfl
  all_goals first | rfl | exact absurd hr (by decide)

private theorem bioDecode_ignores_full32_when_rvc {lo16 : BitVec 16} {f1 f2 : BitVec 32}
    (hrvc : (lo16.extractLsb' 0 2 == 3#2) = false) :
    bioDecode lo16 f1 = bioDecode lo16 f2 := by
  unfold bioDecode; simp [hrvc]

private theorem load_agree_W8 {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32}
    {addr : BitVec 32} {i : Int} (hmemEq : bioMemAgrees cid shared dmem)
    (hload : Mem.loadInt dmem addr 1 = some i) :
    ((bioReadByte cid shared addr).zeroExtend 32).setWidth 8 = BitVec.ofInt 8 i := by
  obtain ⟨b0, hb0, rfl⟩ := mem_loadInt_1_some hload
  rw [hmemEq addr b0 hb0, ofInt_ofBytes_1]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.zeroExtend, hk]

private theorem load_agree_W16 {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32}
    {addr : BitVec 32} {i : Int} (hal : isAligned .W16 addr = true)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hload : Mem.loadInt dmem addr 2 = some i) :
    ((bioReadHalf cid shared addr).zeroExtend 32).setWidth 16 = BitVec.ofInt 16 i := by
  have heven : addr.getLsbD 0 = false := by unfold isAligned at hal; simpa using hal
  obtain ⟨b0, b1, hb0, hb1, rfl⟩ := mem_loadInt_2_some hload
  rw [bioReadHalf_eq_bytes cid shared addr heven, hmemEq addr b0 hb0,
      hmemEq (addr + 1#32) b1 hb1, ofInt_ofBytes_2]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.zeroExtend, hk]

private theorem load_agree_W32 {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32}
    {addr : BitVec 32} {i : Int} (hal : isAligned .W32 addr = true)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hload : Mem.loadInt dmem addr 4 = some i) :
    (bioReadWord32 cid shared addr).setWidth 32 = BitVec.ofInt 32 i := by
  have hal2 : addr.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl⟩ := mem_loadInt_4_some hload
  rw [bioReadWord32_eq_bytes cid shared addr hal2, hmemEq addr b0 hb0,
      hmemEq (addr + 1#32) b1 hb1, hmemEq (addr + 2#32) b2 hb2,
      hmemEq (addr + 3#32) b3 hb3, ofInt_ofBytes_4, BitVec.setWidth_eq]

private theorem mem_loadInt_empty_none (addr : BitVec 32) {n : Nat} (hn : 0 < n) :
    Mem.loadInt (∅ : Mem 32) addr n = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases n with
  | zero => omega
  | succ n' =>
    rw [List.range_succ_eq_map]
    simp [Std.ExtHashMap.get?_eq_getElem?]

private theorem evalBioEffects_require_read (cid : CoreId) (shared : BioSharedState)
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_read_access addr bytes ok) =
      evalBioEffects cid shared (ok ()) := by
  dsimp only [Kraken.require_access]; split <;> rfl

private theorem evalBioEffects_require_write (cid : CoreId) (shared : BioSharedState)
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    evalBioEffects cid shared (Kraken.require_access .require_write_access addr bytes ok) =
      evalBioEffects cid shared (ok ()) := by
  dsimp only [Kraken.require_access]; split <;> rfl

private theorem effectsReach_require_read {st' : Kraken.RISCV.MachineState 32}
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    effectsReach st' (Kraken.require_access .require_read_access addr bytes ok) ↔
      effectsReach st' (ok ()) := by
  dsimp only [Kraken.require_access]; split <;> rfl

private theorem effectsReach_require_write {st' : Kraken.RISCV.MachineState 32}
    (addr bytes : BitVec 32) (ok : Unit → Kraken.RISCV.Effects 32) :
    effectsReach st' (Kraken.require_access .require_write_access addr bytes ok) ↔
      effectsReach st' (ok ()) := by
  dsimp only [Kraken.require_access]; split <;> rfl

private theorem of_not_neg_bool {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem effectsReach_ite {st' : Kraken.RISCV.MachineState 32}
    {p : Prop} [Decidable p] {e₁ e₂ : Kraken.RISCV.Effects 32} :
    effectsReach st' (if p then e₁ else e₂) ↔
      if p then effectsReach st' e₁ else effectsReach st' e₂ := by
  split <;> rfl

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r
  · exact absurd rfl h
  all_goals rfl

/-- Helper: finalize a pure register-writing step (`rd < 16`, unchanged `shared`)
into `BioKrakenRel` + device frame. -/
private theorem finalize_reg_step
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks ks' : Kraken.RISCV.MachineState 32} (op : Operation)
    (rd : Reg) (v nextPc : BitVec 32)
    (hnf : isFenceOp op = false)
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hrd_lt : rd.toNat < 16) (hnp_even : nextPc.getLsbD 0 = false)
    (hks' : ks' = ⟨{ ks.data with regs := ks.data.regs.set rd v },
                    Int64.ofBitVec (nextPc.zeroExtend 64)⟩) :
    let rd? := if rd == .x0 then none else some rd
    let wbVal? := Option.map
      (fun r => if isFenceOp op then 0#32 else (core.regs.toRegFile.set rd v).get r) rd?
    let res : BioCoreState × BioSharedState × StepStatus :=
      match rd?, wbVal? with
      | some r, some wdata =>
        match checkWriteBlock shared env r with
        | none =>
          let (c1, sh1) := applyDeviceWrite core shared r wdata
          ({ c1 with pc := nextPc }, sh1, .stepped)
        | some reason =>
          if archHasSideEffectOrVolatileRead op then
            ({ core with pendingWb := some { rd := r, wdata := wdata, nextPc := nextPc } },
             shared, .blockedWriteback reason)
          else (core, shared, .blocked reason)
      | _, _ => ({ core with pc := nextPc }, shared, .stepped)
    res.2.2 = StepStatus.stepped ∧
    res.1.gpioMask = core.gpioMask ∧ res.1.eventMask = core.eventMask ∧
    res.2.1.fifos = shared.fifos ∧ res.2.1.gpio = shared.gpio ∧
    res.2.1.eventBits = shared.eventBits ∧ res.2.1.fifoEvents = shared.fifoEvents ∧
    res.2.1.filter = shared.filter ∧ res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    BioKrakenRel cid img baseAddr res.1 res.2.1 ks' := by
  dsimp only
  simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  have hrel' : BioKrakenRel cid img baseAddr
      { core with pc := nextPc, regs := core.regs.set rd v } shared ks' := by
    subst hks'
    refine ⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, ?_, hrel.memEq, hrel.memDom,
      hrel.codeEq, hrel.codeDisj⟩
    intro r hr
    by_cases heq : r = rd
    · subst heq
      by_cases h0 : r = .x0
      · subst h0; rfl
      · rw [RegFile.get_set_same _ h0, BioRegs.get_set_same _ h0 hr]
    · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq)]
      exact hrel.regsEq r hr
  have hdom : ∀ a, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem := by subst hks'; intro _; exact Iff.rfl
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, Option.map_none]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun _ _ => trivial, hdom, bioOffDmemPreserved_refl _ _ _, hrel'⟩
  · have hne : (rd == .x0) = false := reg_beq_x0_false h0
    have hwb : checkWriteBlock shared env rd = none := checkWriteBlock_lt16 shared env hrd_lt
    have hdw : ∀ w, applyDeviceWrite core shared rd w =
        ({ core with regs := core.regs.set rd w }, shared) :=
      applyDeviceWrite_lt16 core shared hrd_lt
    have hget : (core.regs.toRegFile.set rd v).get rd = v := RegFile.get_set_same _ h0 v
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.map_some, hget, hwb, hdw]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun _ _ => trivial, hdom, bioOffDmemPreserved_refl _ _ _, hrel'⟩

/-- Helper: finalize a non-register-writing step (branches, `FENCE`) with unchanged `shared`. -/
private theorem finalize_noreg_step
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks ks' : Kraken.RISCV.MachineState 32} (nextPc : BitVec 32)
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hnp_even : nextPc.getLsbD 0 = false)
    (hks' : ks' = ⟨ks.data, Int64.ofBitVec (nextPc.zeroExtend 64)⟩) :
    let res := ({ core with pc := nextPc }, shared, StepStatus.stepped)
    res.2.2 = .stepped ∧
    res.1.gpioMask = core.gpioMask ∧ res.1.eventMask = core.eventMask ∧
    res.2.1.fifos = shared.fifos ∧ res.2.1.gpio = shared.gpio ∧
    res.2.1.eventBits = shared.eventBits ∧ res.2.1.fifoEvents = shared.fifoEvents ∧
    res.2.1.filter = shared.filter ∧ res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    BioKrakenRel cid img baseAddr res.1 res.2.1 ks' := by
  subst hks'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => Iff.rfl,
    bioOffDmemPreserved_refl _ _ _,
    ⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, hrel.regsEq, hrel.memEq,
     hrel.memDom, hrel.codeEq, hrel.codeDisj⟩⟩

/-- Datapath simulation for pure RV32E+C+Zmmul instructions: relates `stepCoreCleanOp`
to `effectsReach ks' (execDecoded Config.rv32imc ks sz ins .done)`. -/
private theorem stepCoreCleanOp_simulates_execDecoded
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks ks' : Kraken.RISCV.MachineState 32} {sz : Nat} {ins : Instr}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hsz : sz = 2 ∨ sz = 4)
    (hsup : isBioSupportedOp ins.op = true)
    (hpure : opUsesOnlyRv32eRegs ins.op = true)
    (hr : effectsReach ks' (execDecoded Config.rv32imc ks sz ins .done)) :
    let res := stepCoreCleanOp cid core shared env ins.op sz
    res.2.2 = .stepped ∧
    res.1.gpioMask = core.gpioMask ∧ res.1.eventMask = core.eventMask ∧
    res.2.1.fifos = shared.fifos ∧ res.2.1.gpio = shared.gpio ∧
    res.2.1.eventBits = shared.eventBits ∧ res.2.1.fifoEvents = shared.fifoEvents ∧
    res.2.1.filter = shared.filter ∧ res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    BioKrakenRel cid img baseAddr res.1 res.2.1 ks' := by
  obtain ⟨hmask, hev, heval, hrd16, hs1_16, hs2_16⟩ := opUsesOnlyRv32eRegs_arch_zero hpure
  have hpc_even := hrel.pcEven
  have hpc_and : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self hpc_even
  have hnext_even : (core.pc + BitVec.ofNat 32 sz).getLsbD 0 = false :=
    pc_add_sz_even hpc_even hsz
  have hnext_and : (core.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = core.pc + BitVec.ofNat 32 sz :=
    and_not_one_eq_self hnext_even
  have hks_pc_sw : ks.pc.toBitVec.setWidth 32 = core.pc := by
    rw [hrel.pcEq]; exact int64_setWidth32_of_zeroExtend core.pc
  have hregs : ∀ r : Reg, r.toNat < 16 → core.regs.toRegFile.get r = ks.data.regs.get r := by
    intro r hlt; rw [BioRegs.toRegFile_get_lt16 core.regs hlt, hrel.regsEq r hlt]
  have hrb : checkArchReadBlock core shared ins.op = none := by
    unfold checkArchReadBlock; rw [hmask, hev]; rfl
  have hpop : popMaskedFifos shared 0#4 = shared := rfl
  unfold stepCoreCleanOp
  rw [hrb, hmask, hpop, heval cid core shared env, hpc_and]
  dsimp only
  unfold execDecoded at hr
  rw [hks_pc_sw] at hr
  unfold execBioDatapathOp
  rw [hnext_and, ← hrel.pcEq]
  dsimp only [Instr.interp, Directive.interp] at hr ⊢
  rcases ins with ⟨op⟩
  dsimp only at hsup hpure hrd16 hs1_16 hs2_16 hr ⊢
  have hrd_lt_of : ∀ (rd : Reg),
      (if rd == .x0 then none else some rd) = opArchRd op → rd.toNat < 16 := by
    intro rd heq
    by_cases h0 : rd = .x0
    · subst h0; decide
    · exact hrd16 rd (by rw [← heq, reg_beq_x0_false h0]; rfl)
  cases op with
  | LUI rd _ | AUIPC rd _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    rw [int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
  | JAL rd target =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits, Config.ialign, Config.rv32imc] at hr ⊢
    simp only [↓reduceIte] at hr
    rw [effectsReach_ite] at hr
    split at hr
    · rename_i hmod
      dsimp only [effectsReach] at hr
      have htgt_even := even_of_mod_two_eq_zero _ hmod
      have htgt_and := and_not_one_eq_self htgt_even
      simp only [htgt_and, int64_setWidth32_of_zeroExtend] at hr ⊢
      exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) htgt_even hr
    · exact hr.elim
  | JALR rd rs1 offset =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits, Config.ialign, Config.rv32imc] at hr ⊢
    rw [hregs rs1 (hs1_16 rs1 rfl)]
    simp only [↓reduceIte] at hr
    rw [effectsReach_ite] at hr
    split at hr
    · rename_i hmod
      dsimp only [effectsReach] at hr
      have htgt_even := even_of_mod_two_eq_zero _ hmod
      simp only [int64_setWidth32_of_zeroExtend, and_not_one_idem] at hr htgt_even ⊢
      exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) htgt_even hr
    · exact hr.elim
  | BEQ rs1 rs2 target | BNE rs1 rs2 target | BLT rs1 rs2 target
  | BGE rs1 rs2 target | BLTU rs1 rs2 target | BGEU rs1 rs2 target =>
    dsimp only [Operation.interp, opArchRd, bioDestReg, Config.bits, Xlen.bits,
      Config.ialign, Config.rv32imc, effectsReach, evalBioEffects] at hr ⊢
    simp only [hregs rs1 (hs1_16 rs1 rfl), hregs rs2 (hs2_16 rs2 rfl)]
    simp only [↓reduceIte] at hr
    rw [effectsReach_ite] at hr
    split at hr
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      rw [effectsReach_ite] at hr
      split at hr
      · rename_i hmod
        dsimp only [effectsReach, evalBioEffects] at hr ⊢
        have htgt_even := even_of_mod_two_eq_zero _ hmod
        have htgt_and := and_not_one_eq_self htgt_even
        rw [htgt_and, int64_setWidth32_of_zeroExtend, htgt_and]
        exact finalize_noreg_step _ hrel htgt_even hr
      · exact hr.elim
    · rename_i hcond
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      dsimp only [effectsReach, evalBioEffects] at hr ⊢
      rw [int64_setWidth32_of_zeroExtend, hnext_and]
      exact finalize_noreg_step _ hrel hnext_even hr
  | ADDI rd rs1 _ | SLTI rd rs1 _ | SLTIU rd rs1 _ | XORI rd rs1 _ | ORI rd rs1 _ | ANDI rd rs1 _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    rw [hregs rs1 (hs1_16 rs1 rfl), int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
  | SLLI rd rs1 shamt | SRLI rd rs1 shamt | SRAI rd rs1 shamt =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    by_cases hsh : shamt < 32
    · simp only [hsh, decide_true] at hr ⊢
      dsimp only [evalBioEffects, effectsReach] at hr ⊢
      rw [hregs rs1 (hs1_16 rs1 rfl), int64_setWidth32_of_zeroExtend, hnext_and]
      exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
    · simp only [hsh, decide_false] at hr; exact hr.elim
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2 =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    rw [hregs rs1 (hs1_16 rs1 rfl), hregs rs2 (hs2_16 rs2 rfl),
        int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
  | FENCE _ _ =>
    dsimp only [Operation.interp, evalBioEffects, effectsReach, opArchRd,
      Config.bits, Xlen.bits] at hr ⊢
    rw [int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_noreg_step _ hrel hnext_even hr
  | LB rd src | LBU rd src =>
    dsimp only [Operation.interp, MachineData.load, MemExpr.eval, MachineData.setReg,
      isAligned, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    rw [effectsReach_require_read] at hr
    rw [hregs src.base (hs1_16 src.base rfl), evalBioEffects_require_read]
    cases hld : Mem.loadInt ks.data.dmem _ 1 with
    | none => rw [hld] at hr; exact hr.elim
    | some iv =>
      rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
      dsimp only [evalBioEffects, effectsReach] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [load_agree_W8 hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
      exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
  | LH rd src | LHU rd src =>
    dsimp only [Operation.interp, MachineData.load, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        src.eval core.regs.toRegFile p = src.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hregs src.base (hs1_16 src.base rfl)]
    simp only [hme]
    rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna
      have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_read] at hr; rw [evalBioEffects_require_read]
      cases hld : Mem.loadInt ks.data.dmem _ 2 with
      | none => rw [hld] at hr; exact hr.elim
      | some iv =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (16 == 8) = false from rfl, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        rw [load_agree_W16 hal hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
        exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
  | LW rd src =>
    dsimp only [Operation.interp, MachineData.load, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        src.eval core.regs.toRegFile p = src.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hregs src.base (hs1_16 src.base rfl)]
    simp only [hme]
    rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna
      have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_read] at hr; rw [evalBioEffects_require_read]
      cases hld : Mem.loadInt ks.data.dmem _ 4 with
      | none => rw [hld] at hr; exact hr.elim
      | some iv =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [load_agree_W32 hal hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
        exact finalize_reg_step _ rd _ _ rfl hrel (hrd_lt_of rd rfl) hnext_even hr
  | SB rs2 dst =>
    dsimp only [Operation.interp, MachineData.store, MemExpr.eval, isAligned,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    rw [effectsReach_require_write] at hr
    rw [hregs dst.base (hs1_16 dst.base rfl), hregs rs2 (hs2_16 rs2 rfl),
        evalBioEffects_require_write]
    cases hld : Mem.loadInt ks.data.dmem _ 1 with
    | none => rw [hld] at hr; exact hr.elim
    | some _ =>
      rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
      dsimp only [evalBioEffects, effectsReach] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.setWidth_eq]
      rw [int64_setWidth32_of_zeroExtend, hnext_and]
      have hst := store_W8_preserves_rel hld hrel.memEq hrel.memDom hrel.codeEq hrel.codeDisj
        (v := (ks.data.regs.get rs2).setWidth 8)
      subst hr
      exact ⟨trivial, trivial, trivial, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1,
        hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1,
        hst.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2,
        ⟨hrel.notTrapped, hrel.noPending, hnext_even, rfl, hrel.regsEq,
         hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩⟩
  | SH rs2 dst =>
    dsimp only [Operation.interp, MachineData.store,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        dst.eval core.regs.toRegFile p = dst.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hregs dst.base (hs1_16 dst.base rfl)]
    simp only [hme, hregs rs2 (hs2_16 rs2 rfl)]
    rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna
      have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_write] at hr; rw [evalBioEffects_require_write]
      cases hld : Mem.loadInt ks.data.dmem _ 2 with
      | none => rw [hld] at hr; exact hr.elim
      | some _ =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (16 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, BitVec.setWidth_eq]
        rw [int64_setWidth32_of_zeroExtend, hnext_and]
        have hst := store_W16_preserves_rel hal hld hrel.memEq hrel.memDom hrel.codeEq
          hrel.codeDisj (v := (ks.data.regs.get rs2).setWidth 16)
        subst hr
        exact ⟨trivial, trivial, trivial, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1,
          hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1,
          hst.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2,
          ⟨hrel.notTrapped, hrel.noPending, hnext_even, rfl, hrel.regsEq,
           hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩⟩
  | SW rs2 dst =>
    dsimp only [Operation.interp, MachineData.store,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        dst.eval core.regs.toRegFile p = dst.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hregs dst.base (hs1_16 dst.base rfl)]
    simp only [hme, hregs rs2 (hs2_16 rs2 rfl)]
    rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna
      have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_write] at hr; rw [evalBioEffects_require_write]
      cases hld : Mem.loadInt ks.data.dmem _ 4 with
      | none => rw [hld] at hr; exact hr.elim
      | some _ =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_eq]
        rw [int64_setWidth32_of_zeroExtend, hnext_and]
        have hst := store_W32_preserves_rel hal hld hrel.memEq hrel.memDom hrel.codeEq
          hrel.codeDisj (v := ks.data.regs.get rs2)
        subst hr
        exact ⟨trivial, trivial, trivial, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1,
          hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1,
          hst.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2,
          ⟨hrel.notTrapped, hrel.noPending, hnext_even, rfl, hrel.regsEq,
           hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩⟩
  | _ =>
    dsimp only [isBioSupportedOp] at hsup
    cases hsup

private theorem bioFetchHalf_eq_readU16LE {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32}
    (heven : pc.getLsbD 0 = false) (hcode : bioCodeMatchesImage cid shared img baseAddr)
    (hle : baseAddr.toNat ≤ pc.toNat) (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size) :
    bioFetchHalf cid shared pc = readU16LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hpc : ∀ k, k < 2 → baseAddr + BitVec.ofNat 32 (off + k) = pc + BitVec.ofNat 32 k :=
    fun k hk => BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hpc0 : baseAddr + BitVec.ofNat 32 off = pc := by simpa using hpc 0 (by omega)
  unfold bioFetchHalf readU16LE
  conv => lhs; rw [bioReadHalf_eq_bytes cid shared pc heven, ← hpc 1 (by omega), ← hpc0,
    hcode.2.2 off (by omega), hcode.2.2 (off + 1) (by omega)]

private theorem bioFetchWord32_eq_readU32LE {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32}
    (heven : pc.getLsbD 0 = false) (hcode : bioCodeMatchesImage cid shared img baseAddr)
    (hle : baseAddr.toNat ≤ pc.toNat) (h4 : pc.toNat - baseAddr.toNat + 4 ≤ img.size) :
    bioFetchWord32 cid shared pc = readU32LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hpc : ∀ k, k < 4 → baseAddr + BitVec.ofNat 32 (off + k) = pc + BitVec.ofNat 32 k :=
    fun k hk => BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hpc0 : baseAddr + BitVec.ofNat 32 off = pc := by simpa using hpc 0 (by omega)
  unfold readU32LE
  conv => lhs; rw [bioFetchWord32_eq_bytes cid shared pc heven, ← hpc 3 (by omega),
    ← hpc 2 (by omega), ← hpc 1 (by omega), ← hpc0,
    hcode.2.2 off (by omega), hcode.2.2 (off + 1) (by omega),
    hcode.2.2 (off + 2) (by omega), hcode.2.2 (off + 3) (by omega)]

/-- **Environment Irrelevance (`stepCore_env_irrelevant_of_pureRv32e`):**
Pure RV32E+C+Zmmul instructions (`isPureRv32eBioInstr d = true`, touching only `x0..x15` and
never reading `x20`/`x31` or writing `x20`) produce the exact same `(core', shared', status)`
under ANY two external environments `env₁ env₂ : BioCoreEnv`. -/
theorem stepCore_env_irrelevant_of_pureRv32e (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env₁ env₂ : BioCoreEnv) {d : DecodedBioInstr}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
                      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eBioInstr d = true) :
    stepCore cid core shared env₁ = stepCore cid core shared env₂ := by
  have hwf : bioWellFormedInstr d = true := ((Bool.and_eq_true _ _).mp hpure).1
  have hpureOp : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  rw [stepCore_eq_clean_of_wellFormed cid core shared env₁ hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid core shared env₂ hnt hnp hdec hwf]
  obtain ⟨_, _, heval, hrd16, _, _⟩ := opUsesOnlyRv32eRegs_arch_zero hpureOp
  unfold stepCoreCleanOp; dsimp only
  rw [heval cid core shared env₁, heval cid core shared env₂]
  cases checkArchReadBlock core shared d.instr.op with
  | some _ => rfl
  | none =>
    cases execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
        core.regs.toRegFile (core.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some v =>
      rcases v with ⟨nextPc, wbVal?, shM⟩
      cases hrd : opArchRd d.instr.op with
      | none => rfl
      | some r =>
        cases wbVal? with
        | none => rfl
        | some wdata =>
          dsimp only
          rw [checkWriteBlock_lt16 shM env₁ (hrd16 r hrd),
              checkWriteBlock_lt16 shM env₂ (hrd16 r hrd)]

/-- Strengthened 1-step `Kraken.RISCV.stepB` simulation exporting `dmem` domain invariance and
off-`dmem` memory preservation (`bioOffDmemPreserved`) in addition to all device frames. -/
theorem stepCore_simulates_byteStep1_full
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eBioInstr d = true
            | none   => False) :
    let res := stepCore cid core shared env
    res.2.2 = .stepped ∧
    res.1.gpioMask = core.gpioMask ∧ res.1.eventMask = core.eventMask ∧
    res.2.1.fifos = shared.fifos ∧ res.2.1.gpio = shared.gpio ∧
    res.2.1.eventBits = shared.eventBits ∧ res.2.1.fifoEvents = shared.fifoEvents ∧
    res.2.1.filter = shared.filter ∧ res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    ∃ ks', (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
      BioKrakenRel cid img baseAddr res.1 res.2.1 ks' ∧ Q ks' := by
  obtain ⟨ks', hr, hQ⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, hsz, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_of_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by
    have := hin.2.1; rw [hpcNat] at this; exact this
  have hpc_and : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self hrel.pcEven
  cases hdec : bioDecode (bioFetchHalf cid shared core.pc)
                         (bioFetchWord32 cid shared core.pc) with
  | none => rw [hdec] at hbio; exact hbio.elim
  | some d =>
    rw [hdec] at hbio
    have hwf : bioWellFormedInstr d = true := ((Bool.and_eq_true _ _).mp hbio).1
    have hpureOp : opUsesOnlyRv32eRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hbio).2
    have hmatch : d.size = sz ∧ d.instr = ins := by
      unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i hal h2
          have hlo := bioFetchHalf_eq_readU16LE hrel.pcEven hrel.codeEq hle h2
          by_cases h32 :
              ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hfd; split at hfd
            · rename_i h4
              rw [show Config.rv32imc.hasExt32 = false from rfl] at hfd
              have hw32 := bioFetchWord32_eq_readU32LE hrel.pcEven hrel.codeEq hle h4
              unfold bioDecode at hdec; rw [hlo, hw32, ite_eq_left h32] at hdec
              cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
              | none => rw [hd32] at hfd; cases hfd
              | some ins0 =>
                rw [hd32] at hfd hdec; dsimp only at hfd hdec
                simp only [Option.some.injEq, Prod.mk.injEq] at hfd
                rcases hfd with ⟨rfl, rfl⟩
                cases hsup0 : isBioSupportedOp ins0.op
                · rw [hsup0] at hdec; cases hdec
                · rw [hsup0] at hdec; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hdec; subst hdec; exact ⟨rfl, rfl⟩
            · cases hfd
          · rw [ite_eq_right h32] at hfd; dsimp only [Config.rv32imc] at hfd
            unfold bioDecode at hdec; rw [hlo, ite_eq_right h32] at hdec
            cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd16] at hfd; cases hfd
            | some ins0 =>
              rw [hd16] at hfd hdec; dsimp only at hfd hdec
              simp only [Option.some.injEq, Prod.mk.injEq] at hfd
              rcases hfd with ⟨rfl, rfl⟩
              cases hsup0 : isBioSupportedOp ins0.op
              · rw [hsup0] at hdec; cases hdec
              · rw [hsup0] at hdec; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hdec; subst hdec; exact ⟨rfl, rfl⟩
        · cases hfd
      · cases hfd
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    have hdec_and : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
                              (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d := by
      rw [hpc_and]; exact hdec
    have hclean := stepCore_eq_clean_of_wellFormed cid core shared env
      hrel.notTrapped hrel.noPending hdec_and hwf
    rw [hmatch.1, hmatch.2] at hclean; rw [hmatch.2] at hsup hpureOp
    have hsim := stepCoreCleanOp_simulates_execDecoded (env := env) hrel hsz hsup hpureOp hexec
    dsimp only at hsim ⊢; rw [hclean]
    exact ⟨hsim.1, hsim.2.1, hsim.2.2.1, hsim.2.2.2.1, hsim.2.2.2.2.1, hsim.2.2.2.2.2.1,
      hsim.2.2.2.2.2.2.1, hsim.2.2.2.2.2.2.2.1, hsim.2.2.2.2.2.2.2.2.1,
      hsim.2.2.2.2.2.2.2.2.2.1, hsim.2.2.2.2.2.2.2.2.2.2.2.1,
      ⟨ks', hsim.2.2.2.2.2.2.2.2.2.2.1, hsim.2.2.2.2.2.2.2.2.2.2.2.2, hQ⟩⟩

/-- **1-Step `Kraken.RISCV.stepB` Embedding (`stepCore_simulates_byteStep1`):**
Backwards-compatible projection of `stepCore_simulates_byteStep1_full`. -/
theorem stepCore_simulates_byteStep1
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eBioInstr d = true
            | none   => False) :
    let res := stepCore cid core shared env
    res.2.2 = .stepped ∧
    res.1.gpioMask = core.gpioMask ∧ res.1.eventMask = core.eventMask ∧
    res.2.1.fifos = shared.fifos ∧ res.2.1.gpio = shared.gpio ∧
    res.2.1.eventBits = shared.eventBits ∧ res.2.1.fifoEvents = shared.fifoEvents ∧
    res.2.1.filter = shared.filter ∧ res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') ∧
    ∃ ks', BioKrakenRel cid img baseAddr res.1 res.2.1 ks' ∧ Q ks' := by
  have h := stepCore_simulates_byteStep1_full (env := env) hrel hin hstep hbio
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, ks', _, hrel', hQ⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨ks', hrel', hQ⟩⟩

/-! ## 6. Multi-Step `Eventually` Lift (`bioCore_runs_of_kraken_eventually`) -/

private theorem bioImagePureRv32e_implies_hbio
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hpure : BioImagePureRv32e img baseAddr) :
    match bioDecode (bioFetchHalf cid shared core.pc)
                    (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eBioInstr d = true
    | none   => False := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_of_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by
    have := hin.2.1; rw [hpcNat] at this; exact this
  have hin' : pcInImage baseAddr img.size (Int64.ofBitVec (core.pc.zeroExtend 64)) := by
    rwa [← hrel.pcEq]
  unfold fetchDecode at hfd
  simp only [hin, ↓reduceIte, hpcNat] at hfd
  split at hfd
  · split at hfd
    · rename_i hal h2
      have himg := hpure core.pc hrel.pcEven hin' h2
      have hlo := bioFetchHalf_eq_readU16LE hrel.pcEven hrel.codeEq hle h2
      by_cases h32 :
          ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hfd himg
        split at hfd
        · rename_i h4
          have hw32 := bioFetchWord32_eq_readU32LE hrel.pcEven hrel.codeEq hle h4
          cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd32] at hfd; cases hfd
          | some ins0 =>
            have his : (decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat))).isSome =
                true := by rw [hd32]; rfl
            rw [hlo, hw32]
            exact himg h4 his
        · cases hfd
      · rw [ite_eq_right h32] at hfd himg
        dsimp only [Config.rv32imc] at hfd
        cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
        | none => rw [hd16] at hfd; cases hfd
        | some ins0 =>
          have his : (decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat))).isSome =
              true := by rw [hd16]; rfl
          have hrvc : ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) =
              false := Bool.eq_false_iff.mpr h32
          rw [hlo, bioDecode_ignores_full32_when_rvc hrvc]
          exact himg his
    · cases hfd
  · cases hfd

private theorem bioCore_runs_of_kraken_aux
    {stepFn : Kraken.RISCV.MachineState 32 → (Kraken.RISCV.MachineState 32 → Prop) → Prop}
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hstepC : ∀ ks Q, pcInImage baseAddr img.size ks.pc → stepFn ks Q →
      byteStep1 Config.rv32imc img baseAddr ks Q)
    (hout : ∀ ks Q, ¬pcInImage baseAddr img.size ks.pc → stepFn ks Q → Q ks)
    (hcert : ∀ core sh ks Q, BioKrakenRel cid img baseAddr core sh ks →
      pcInImage baseAddr img.size ks.pc → stepFn ks Q →
      match bioDecode (bioFetchHalf cid sh core.pc) (bioFetchWord32 cid sh core.pc) with
      | some d => isPureRv32eBioInstr d = true | none => False)
    (hev : Eventually stepFn (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  induction hev generalizing core₀ shared₀ with
  | done ks hp =>
    exact ⟨0, core₀, shared₀, ks,
      (fun envs hlen => by cases envs with | nil => rfl | cons _ _ => cases hlen),
      .zero core₀ shared₀, hrel₀, hp.1, hp.2, fun _ => Iff.rfl, bioOffDmemPreserved_refl _ _ _,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | step ks midP hstep _ ih =>
    by_cases hin : pcInImage baseAddr img.size ks.pc
    · have hbio := hcert core₀ shared₀ ks midP hrel₀ hin hstep
      have hsim := stepCore_simulates_byteStep1_full (env := {}) hrel₀ hin (hstepC _ _ hin hstep)
        hbio
      rcases hstep_res : stepCore cid core₀ shared₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim; rw [hstep_res] at hsim
      rcases hsim with ⟨hst1, hgm, hem, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff,
        ks1, hdom1, hrel1, hmid1⟩
      subst hst1
      have hirr : ∀ env, stepCore cid core₀ shared₀ env = (c1, sh1, .stepped) := fun env => by
        rw [← hstep_res]
        cases hdec : bioDecode (bioFetchHalf cid shared₀ core₀.pc)
            (bioFetchWord32 cid shared₀ core₀.pc) with
        | none => rw [hdec] at hbio; exact hbio.elim
        | some d =>
          rw [hdec] at hbio
          exact stepCore_env_irrelevant_of_pureRv32e cid core₀ shared₀ env {}
            hrel₀.notTrapped hrel₀.noPending (by rw [and_not_one_eq_self hrel₀.pcEven]; exact hdec)
            hbio
      obtain ⟨n, core', shared', ks', hrun, hsteps, hrel', hpc', hP', hdom', hoff',
        hgm', hem', hfif', hgp', hevb', hfev', hflt', hirq', him'⟩ := ih ks1 hmid1 hrel1
      refine ⟨n + 1, core', shared', ks', fun envs hlen => ?_, .step {} hstep_res hsteps, hrel',
        hpc', hP', fun a => (hdom' a).trans (hdom1 a),
        bioOffDmemPreserved_trans hdom1 hflt hoff hoff',
        hgm'.trans hgm, hem'.trans hem, hfif'.trans hfif, hgp'.trans hgp,
        hevb'.trans hevb, hfev'.trans hfev, hflt'.trans hflt, hirq'.trans hirq,
        fun c' hne => (him' c' hne).trans (him c' hne)⟩
      cases envs with
      | nil => cases hlen
      | cons e rest => simp only [bioCoreRunEnvs, hirr e]; exact hrun rest (Nat.succ.inj hlen)
    · exact ih ks (hout ks midP hin hstep) hrel₀

/-- **Arbitrary-Environment `Eventually` Lift (`bioCore_runs_of_kraken_eventually_anyEnv`):**
Lifts any terminating `Eventually (byteStep1 Config.rv32imc img baseAddr)` proof to
`bioCoreRunEnvs` for **ANY** per-step environment trace `envs` of length `n`, while framing
all BIO device state AND off-`dmem` bytes/words in both core `cid`'s own `imem` and `extMem`. -/
theorem bioCore_runs_of_kraken_eventually_anyEnv
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hpure : BioImagePureRv32e img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') :=
  bioCore_runs_of_kraken_aux hrel₀ (fun _ _ _ h => h)
    (fun _ _ hin h => by
      unfold byteStep1 stepB at h; simp only [hin, ↓reduceIte, Kraken.Effects.All] at h; exact h)
    (fun _ _ _ _ hr hin hs => bioImagePureRv32e_implies_hbio hr hin hs hpure) hev

/-- **Multi-Step `Eventually` Lift (`bioCore_runs_of_kraken_eventually`):**
Backwards-compatible projection of `bioCore_runs_of_kraken_eventually_anyEnv`. -/
theorem bioCore_runs_of_kraken_eventually
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hpure : BioImagePureRv32e img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  obtain ⟨n, c', sh', ks', _, hst, hrel', hpc', hP', _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    bioCore_runs_of_kraken_eventually_anyEnv hrel₀ hpure hev
  exact ⟨n, c', sh', ks', hst, hrel', hpc', hP', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem rv32im_sub_rv32imc : Config.rv32im.SubConfig Config.rv32imc :=
  ⟨rfl, fun _ => rfl, (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

private theorem bioImagePureRv32e32_implies_hbio
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRel cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32im img baseAddr ks Q)
    (hpure32 : BioImagePureRv32e32 img baseAddr) :
    match bioDecode (bioFetchHalf cid shared core.pc)
                    (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eBioInstr d = true
    | none   => False := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_of_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by
    have := hin.2.1; rw [hpcNat] at this; exact this
  have hin' : pcInImage baseAddr img.size (Int64.ofBitVec (core.pc.zeroExtend 64)) := by
    rwa [← hrel.pcEq]
  unfold fetchDecode at hfd; dsimp only [Config.ialign, Config.rv32im] at hfd
  simp only [hin, Bool.false_eq_true, ↓reduceIte, hpcNat] at hfd
  split at hfd
  · rename_i hal4; split at hfd
    · rename_i h2; split at hfd
      · split at hfd
        · rename_i h4
          cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd32] at hfd; cases hfd
          | some _ =>
            rw [bioFetchHalf_eq_readU16LE hrel.pcEven hrel.codeEq hle h2,
                bioFetchWord32_eq_readU32LE hrel.pcEven hrel.codeEq hle h4]
            exact hpure32 core.pc hal4 hin' h4 (by rw [hd32]; rfl)
        · cases hfd
      · cases hfd
    · cases hfd
  · cases hfd

/-- **4-Byte-Aligned Arbitrary-Env `RV32IM` Lift
(`bioCore_runs_of_kraken_rv32im_eventually_anyEnv`):**
Lifts any `Eventually (byteStep1 Config.rv32im img baseAddr)` proof under `BioImagePureRv32e32`
for ANY `envs : List BioCoreEnv` of length `n`, including `bioOffDmemPreserved`. -/
theorem bioCore_runs_of_kraken_rv32im_eventually_anyEnv
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hpure32 : BioImagePureRv32e32 img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32im img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') :=
  bioCore_runs_of_kraken_aux hrel₀
    (fun _ _ _ h => byteStep1_mono_config rv32im_sub_rv32imc h)
    (fun _ _ hin h => by
      unfold byteStep1 stepB at h; simp only [hin, ↓reduceIte, Kraken.Effects.All] at h; exact h)
    (fun _ _ _ _ hr hin hs => bioImagePureRv32e32_implies_hbio hr hin hs hpure32) hev

/-- **4-Byte-Aligned `RV32IM` `Eventually` Lift (`bioCore_runs_of_kraken_rv32im_eventually`):**
Backwards-compatible projection of `bioCore_runs_of_kraken_rv32im_eventually_anyEnv`. -/
theorem bioCore_runs_of_kraken_rv32im_eventually
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRel cid img baseAddr core₀ shared₀ ks₀)
    (hpure32 : BioImagePureRv32e32 img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32im img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRel cid img baseAddr core' shared' ks' ∧
      ks'.pc = ra ∧ P ks' ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  obtain ⟨n, c', sh', ks', _, hst, hrel', hpc', hP', _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    bioCore_runs_of_kraken_rv32im_eventually_anyEnv hrel₀ hpure32 hev
  exact ⟨n, c', sh', ks', hst, hrel', hpc', hP', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## 7. Concrete Symbolic Non-Vacuity Witness (`MUL` + `ADDI` + `SW` in Local RAM) -/

/-- 3-instruction pure RV32E+Zmmul compute routine:
- `0x00`: `mul  a2, a0, a1`
- `0x04`: `addi a2, a2, 7`
- `0x08`: `sw   a2, 0(a3)` -/
@[expose] def bioBridgeDemoWords : List (BitVec 32) :=
  [ encR 1#7 (Reg.toBitVec5 .a1) (Reg.toBitVec5 .a0) 0#3 (Reg.toBitVec5 .a2) opReg
  , encI 7#12 (Reg.toBitVec5 .a2) 0#3 (Reg.toBitVec5 .a2) opImm
  , encS 0#12 (Reg.toBitVec5 .a2) (Reg.toBitVec5 .a3) 2#3 opStore ]

/-- Byte image of `bioBridgeDemoWords` (12 bytes at `baseAddr = 0#32`). -/
@[expose] def bioBridgeDemoImg : ByteArray :=
  bioWordsToBytes bioBridgeDemoWords

private theorem bioBridgeDemoImg_size : bioBridgeDemoImg.size = 12 := rfl

private theorem bioBridgeDemoImg_pure : BioImagePureRv32e bioBridgeDemoImg 0#32 := by
  intro pc heven hin; dsimp only; intro _
  have hlt : pc.toNat < 12 := by
    have := hin.2.2; rw [int64_toUInt64_toNat_of_zeroExtend pc, bioBridgeDemoImg_size] at this
    simpa using this
  have hmod := mod_two_eq_zero_of_even heven
  have hcases : pc.toNat = 0 ∨ pc.toNat = 2 ∨ pc.toNat = 4 ∨
      pc.toNat = 6 ∨ pc.toNat = 8 ∨ pc.toNat = 10 := by omega
  rcases hcases with h | h | h | h | h | h <;>
    (rw [h, show ∀ n, n - (0#32).toNat = n from Nat.sub_zero];
     first | (rw [ite_eq_left (by decide)]; intro _ _; rfl)
           | (rw [ite_eq_right (by decide)]; intro _; rfl))

/-- **Non-Vacuity Witness (`bio_mul_add_sw_witness`):**
For ANY symbolic inputs `a b : BitVec 32`, ANY core `cid`, ANY initial FIFOs, GPIO, events,
filter, and other cores' RAMs, lifting the `Kraken.RISCV.Eventually (byteStep1 .rv32imc ...)`
proof of `mul a2, a0, a1; addi a2, a2, 7; sw a2, 0(a3)` (with `a3 = 0x100#32`) into
`BioMachine` yields a finite `BioCoreSteps` execution computing `a * b + 7#32` into both `a2`
and local RAM word `0x100#32` while preserving ALL BIO device state! -/
theorem bio_mul_add_sw_witness (cid : CoreId) (a b : BitVec 32)
    (core₀ : BioCoreState) (shared₀ : BioSharedState)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0#32)
    (ha0 : core₀.regs.X10 = a) (ha1 : core₀.regs.X11 = b) (ha3 : core₀.regs.X13 = 0x100#32)
    (hcode : bioCodeMatchesImage cid shared₀ bioBridgeDemoImg 0#32) :
    ∃ n core' shared',
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      core'.pc = 12#32 ∧
      core'.regs.get .a2 = a * b + 7#32 ∧
      bioReadWord32 cid shared' 0x100#32 = a * b + 7#32 ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  let initWord := bioReadWord32 cid shared₀ 0x100#32
  let dmem₀ : Mem 32 := (Int.toBytes 4 initWord.toInt).At 0x100#32
  let ks₀ : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := core₀.regs.toRegFile, dmem := dmem₀, csrs := {} }, Int64.ofNat 0⟩
  have hrel₀ : BioKrakenRel cid bioBridgeDemoImg 0#32 core₀ shared₀ ks₀ := by
    refine ⟨hnt, hnp, by rw [hpc]; rfl, by rw [hpc]; rfl,
      fun _ hr => BioRegs.toRegFile_get_lt16 core₀.regs hr, ?_, ?_, hcode, ?_⟩
    · intro addr byte hg
      rw [Std.ExtHashMap.get?_eq_getElem?,
          get?_At _ 0x100#32 addr (by rw [Int.toBytes_length]; decide)] at hg
      have hlt4 : (addr - 0x100#32).toNat < 4 := by
        by_cases hlt : (addr - 0x100#32).toNat < 4
        · exact hlt
        · rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg; cases hg
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hlt4)] at hg
      simp only [Option.some.injEq] at hg; subst hg
      rw [toBytes_getElem_toBitVec (n := 4) rfl initWord hlt4]
      have haEq : addr = 0x100#32 + BitVec.ofNat 32 (addr - 0x100#32).toNat := by
        rw [show BitVec.ofNat 32 (addr - 0x100#32).toNat = addr - 0x100#32 from
          BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt (BitVec.isLt _)), BitVec.add_comm,
          BitVec.sub_add_cancel]
      have hw : bioReadWord32 cid shared₀ addr = initWord := by
        unfold bioReadWord32 routeAddr; rw [haEq, addr_add_k_same_word rfl hlt4]; rfl
      have hlane : (addr.extractLsb' 0 2).toNat = (addr - 0x100#32).toNat := by
        conv => lhs; rw [haEq]
        simp only [extractLsb'_0_2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [bioReadByte_eq_extract cid shared₀ addr, hw, hlane]
    · intro addr ha; rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
      left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · intro addr ha; rw [mem_At_iff, Int.toBytes_length] at ha; rcases ha with ⟨j, hj, rfl⟩
      rw [bioBridgeDemoImg_size]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdec0 : decode32 .RV32 (readU32LE bioBridgeDemoImg 0) =
      some ⟨.MUL .a2 .a0 .a1⟩ := by decide
  have hdec4 : decode32 .RV32 (readU32LE bioBridgeDemoImg 4) =
      some ⟨.ADDI .a2 .a2 (.int64 7)⟩ := by decide
  have hdec8 : decode32 .RV32 (readU32LE bioBridgeDemoImg 8) =
      some ⟨.SW .a2 { base := .a3, offset := .int64 0 }⟩ := by decide
  let resVal : BitVec 32 := a * b + 7#32
  have hload0 : Mem.loadInt dmem₀ 0x100#32 4 =
      some (Int.ofBytes (Int.toBytes 4 initWord.toInt)) := by
    rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
    have hg : ∀ k, k < 4 → dmem₀.get? (0x100#32 + BitVec.ofNat 32 k) =
        (Int.toBytes 4 initWord.toInt)[k]? := fun k hk =>
      get?_At_idx _ 0x100#32 k (by omega) (by rw [Int.toBytes_length]; decide)
    have hl0 := hg 0 (by omega); have hl1 := hg 1 (by omega)
    have hl2 := hg 2 (by omega); have hl3 := hg 3 (by omega)
    rw [BitVec.add_zero] at hl0
    have hlen : (Int.toBytes 4 initWord.toInt).length = 4 := Int.toBytes_length 4 _
    rcases hbs : Int.toBytes 4 initWord.toInt with
      _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;>
      first | (rw [hbs] at hlen; cases hlen) | skip
    rw [hbs] at hl0 hl1 hl2 hl3
    simp only [List.range, List.range.loop, List.map, List.mapM, List.mapM.loop, id_eq,
      BitVec.add_zero, hl0, hl1, hl2, hl3, List.getElem?_cons_zero, List.getElem?_cons_succ]; rfl
  let ks1 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks₀.data with regs := ks₀.data.regs.set .a2 (a * b) }, Int64.ofNat 4⟩
  let ks2 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks1.data with regs := ks1.data.regs.set .a2 resVal }, Int64.ofNat 8⟩
  let ks3 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks2.data with dmem := Mem.storeInt dmem₀ 0x100#32 4 resVal.toInt }, Int64.ofNat 12⟩
  have hstep0 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks₀ (· = ks1) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 0) by decide)
      rfl (show (Int64.ofNat 0).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide) hdec0 ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All]
    have hga0 : ks₀.data.regs.get .a0 = a := by
      dsimp only [ks₀]; rw [BioRegs.toRegFile_get_lt16 _ (by decide)]; exact ha0
    have hga1 : ks₀.data.regs.get .a1 = b := by
      dsimp only [ks₀]; rw [BioRegs.toRegFile_get_lt16 _ (by decide)]; exact ha1
    rw [hga0, hga1]; rfl
  have hstep1 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks1 (· = ks2) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 4).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide) hdec4 ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All]
    rw [RegFile.get_set_same _ (by decide) (a * b)]; rfl
  have hstep2 : byteStep1 Config.rv32imc bioBridgeDemoImg 0#32 ks2 (· = ks3) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 12 (Int64.ofNat 8) by decide)
      (show (Int64.ofNat 8).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 8).toUInt64.toNat - (0#32).toNat + 4 ≤ 12 by decide) hdec8 ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.store,
      MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]
    have hga3 : ks2.data.regs.get .a3 = 0x100#32 := by
      dsimp only [ks2, ks1, ks₀]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          BioRegs.toRegFile_get_lt16 _ (by decide)]; exact ha3
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        ({ base := Reg.a3, offset := ConstExpr.int64 0 } : MemExpr).eval ks2.data.regs p =
          0x100#32 := by
      intro _ _; unfold MemExpr.eval; dsimp only [ConstExpr.interp!]; rw [hga3]
      exact BitVec.add_zero 0x100#32
    have hga2 : ks2.data.regs.get .a2 = resVal :=
      RegFile.get_set_same (r := .a2) _ (by decide) resVal
    simp only [hme, hga2, isAligned,
      show ((0x100#32 : BitVec 32).extractLsb' 0 2 == 0#2) = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All,
      Kraken.Effects.All_require_write_access]
    change Kraken.Effects.All _
      (match Mem.loadInt dmem₀ 0x100#32 4 with | some _ => _ | none => _)
    rw [hload0]; dsimp only [Kraken.Effects.All]; rfl
  have hev : Eventually (byteStep1 Config.rv32imc bioBridgeDemoImg 0#32)
      (fun ks => ks.pc = Int64.ofNat 12 ∧ ks = ks3) ks₀ :=
    .step ks₀ _ hstep0 fun _ h1 => by
      subst h1; exact .step ks1 _ hstep1 fun _ h2 => by
        subst h2; exact .step ks2 _ hstep2 fun _ h3 => by subst h3; exact .done ks3 ⟨rfl, rfl⟩
  obtain ⟨n, core', shared', ks', hsteps, hrel', _, rfl,
    hgm, hem, hfif, hgp, hevb, hfev, hflt, hirq, him⟩ :=
    bioCore_runs_of_kraken_eventually hrel₀ bioBridgeDemoImg_pure hev
  have hpc' : core'.pc = 12#32 := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [int64_setWidth32_of_zeroExtend] at h; exact h.symm
  have ha2' : core'.regs.get .a2 = resVal := by
    have h := hrel'.regsEq .a2 (by decide)
    rw [RegFile.get_set_same (r := .a2) _ (by decide) resVal] at h; exact h.symm
  have hmem' : bioReadWord32 cid shared' 0x100#32 = resVal := by
    rw [bioReadWord32_eq_bytes cid shared' 0x100#32 rfl]
    have hget : ∀ k, k < 4 →
        bioReadByte cid shared' (0x100#32 + BitVec.ofNat 32 k) = resVal.extractLsb' (8 * k) 8 :=
      fun k hk => by
        have hg : ks3.data.dmem.get? (0x100#32 + BitVec.ofNat 32 k) =
            some ((Int.toBytes 4 resVal.toInt)[k]'(by rw [Int.toBytes_length]; exact hk)) := by
          dsimp only [ks3]; rw [storeInt_get?_eq (by decide : 4 ≤ 2 ^ 32)]
          rw [show (0x100#32 + BitVec.ofNat 32 k - 0x100#32).toNat = k by
                rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega,
              List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hk)]
        rw [hrel'.memEq _ _ hg]; exact toBytes_getElem_toBitVec (n := 4) rfl resVal hk
    have hb0 := hget 0 (by omega); rw [BitVec.add_zero] at hb0
    rw [hb0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]
    exact bv_append_bytes_32 resVal
  exact ⟨n, core', shared', hsteps, hpc', ha2', hmem', hgm, hem, hfif, hgp, hevb, hfev,
    hflt, hirq, him⟩

/-! ## 8. Axiom Hygiene Guards (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bioReadByte_bioWriteMasked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioReadByte_bioWriteMasked

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_env_irrelevant_of_pureRv32e'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_env_irrelevant_of_pureRv32e

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bioCore_runs_of_kraken_eventually_anyEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioCore_runs_of_kraken_eventually_anyEnv

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bioCore_runs_of_kraken_rv32im_eventually_anyEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioCore_runs_of_kraken_rv32im_eventually_anyEnv

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bio_mul_add_sw_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bio_mul_add_sw_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
