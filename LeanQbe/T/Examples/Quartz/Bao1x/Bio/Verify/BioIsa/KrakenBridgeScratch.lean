/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridge
import Kraken.RISCV.Regs
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# `x26`/`x27` Scratch-GPR Extension for `BioIsa.KrakenBridge` (`BioIsa.KrakenBridgeScratch`)

Extends `BioIsa.KrakenBridge` so pure compute subroutines on Baochip-1x BIO cores may also
use **`x26` (`core.gpioMask`)** and **`x27` (`core.eventMask`)** as full 32-bit R/W scratch
general-purpose registers alongside `x0..x15` (`BioIsa/Step.lean:63-64,115-118` models both
as exact 32-bit R/W per-core registers with zero `shared` side effects and zero blocking).

Provides:
- Register/instruction predicates `isRv32eScratchReg`, `opUsesOnlyRv32eScratchRegs`,
  `isPureRv32eScratchBioInstr`, and hierarchy proofs (`isPureRv32eBioInstr_implies_scratch`,
  `isPureRv32eScratchBioInstr_implies_wellFormed`, `isPureRv32eScratchBioInstr_implies_refinable`).
- Architectural coupling `BioKrakenRelScratch` extending `BioKrakenRel` with `x26Eq` and `x27Eq`.
- Image predicates `BioImagePureRv32eScratch` / `BioImagePureRv32e32Scratch` and kernel-decidable
  image checkers `checkBioImagePureRv32eScratch` / `checkBioImagePureRv32e32Scratch`.
- Environment irrelevance `stepCore_env_irrelevant_of_pureRv32eScratch`, 1-step simulation
  `stepCore_simulates_byteStep1_scratch`, and multi-step `Eventually` lifters
  (`bioCore_runs_of_kraken_scratch_eventually_anyEnv`, `bioCore_runs_of_kraken_scratch_eventually`,
  and `.rv32im` variants) framing `fifos`, `gpio`, `eventBits`, `fifoEvents`, `filter`, `irqCfg`,
  other cores' `imems`, and `bioOffDmemPreserved`.
- Concrete symbolic RV32IMC non-vacuity witness `bio_scratch_x26_x27_witness` executing
  `c.mv x26, a0; c.mv x27, a1; add a2, x26, x27`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

open Kraken.RISCV
open LeanQbe.T.FC.Wnf (toBytes_getElem_toBitVec)

/-! ## 1. Scratch-GPR Predicates, Hierarchy, and `BioKrakenRelScratch` -/

/-- True iff `r` is an architectural RV32E GPR (`x0..x15`) or one of the two full 32-bit R/W
per-core BIO scratch registers (`x26 = gpioMask`, `x27 = eventMask`). -/
@[expose] def isRv32eScratchReg (r : Reg) : Bool :=
  r.toNat < 16 || r == .x26 || r == .x27

/-- True iff every architectural source and destination register of `op` lies in
`{x0..x15, x26, x27}`. -/
@[expose] def opUsesOnlyRv32eScratchRegs (op : Operation) : Bool :=
  let (s1, s2) := opSrcRegs op
  (match opArchRd op with | none => true | some r => isRv32eScratchReg r) &&
  (match s1 with | none => true | some r => isRv32eScratchReg r) &&
  (match s2 with | none => true | some r => isRv32eScratchReg r)

/-- Errata-free BIO instruction touching strictly `{x0..x15, x26, x27}` (no blocking FIFOs,
no GPIO output/direction strobes `x21..x25`, no event strobes/waits `x28..x30`, no `x20`/`x31`). -/
@[expose] def isPureRv32eScratchBioInstr (d : DecodedBioInstr) : Bool :=
  bioWellFormedInstr d && opUsesOnlyRv32eScratchRegs d.instr.op

theorem isRv32eScratchReg_of_lt16 {r : Reg} (h : r.toNat < 16) :
    isRv32eScratchReg r = true := by
  simp [isRv32eScratchReg, h]

theorem isPureRv32eBioInstr_implies_scratch {d : DecodedBioInstr}
    (h : isPureRv32eBioInstr d = true) : isPureRv32eScratchBioInstr d = true := by
  unfold isPureRv32eBioInstr opUsesOnlyRv32eRegs at h
  unfold isPureRv32eScratchBioInstr opUsesOnlyRv32eScratchRegs
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ⟨?_, ?_⟩, ?_⟩
  · cases hrd : opArchRd d.instr.op <;> simp_all [isRv32eScratchReg]
  · cases hs1 : (opSrcRegs d.instr.op).1 <;> simp_all [isRv32eScratchReg]
  · cases hs2 : (opSrcRegs d.instr.op).2 <;> simp_all [isRv32eScratchReg]

theorem isPureRv32eScratchBioInstr_implies_wellFormed {d : DecodedBioInstr}
    (h : isPureRv32eScratchBioInstr d = true) : bioWellFormedInstr d = true :=
  ((Bool.and_eq_true _ _).mp h).1

theorem isPureRv32eScratchBioInstr_implies_refinable {d : DecodedBioInstr}
    (h : isPureRv32eScratchBioInstr d = true) : bioRefinableInstr d = true :=
  bioWellFormedInstr_implies_refinable (isPureRv32eScratchBioInstr_implies_wellFormed h)

/-- Embed `BioCoreState`'s `x0..x15` plus scratch registers `x26` (`gpioMask`) and `x27`
(`eventMask`) into a `Kraken.RISCV.RegFile 32`. -/
@[expose] def BioCoreState.toScratchRegFile (core : BioCoreState) : RegFile 32 :=
  (core.regs.toRegFile.set .x26 core.gpioMask).set .x27 core.eventMask

theorem BioCoreState.toScratchRegFile_get_lt16 (core : BioCoreState) {r : Reg}
    (hr : r.toNat < 16) : core.toScratchRegFile.get r = core.regs.get r := by
  have hne26 : r ≠ .x26 := fun h => by subst h; exact absurd hr (by decide)
  have hne27 : r ≠ .x27 := fun h => by subst h; exact absurd hr (by decide)
  rw [BioCoreState.toScratchRegFile, RegFile.get_set_of_ne _ hne27.symm,
      RegFile.get_set_of_ne _ hne26.symm, BioRegs.toRegFile_get_lt16 _ hr]

theorem BioCoreState.toScratchRegFile_get_x26 (core : BioCoreState) :
    core.toScratchRegFile.get .x26 = core.gpioMask := by
  rw [BioCoreState.toScratchRegFile, RegFile.get_set_of_ne _ (by decide),
      RegFile.get_set_same _ (by decide)]

theorem BioCoreState.toScratchRegFile_get_x27 (core : BioCoreState) :
    core.toScratchRegFile.get .x27 = core.eventMask := by
  rw [BioCoreState.toScratchRegFile, RegFile.get_set_same _ (by decide)]

/-- Architectural coupling between a BIO core+shared state and a `Kraken.RISCV.MachineState 32`
for pure RV32E+C+Zmmul+`{x26, x27}` compute execution of `(img, baseAddr)`. Extends `BioKrakenRel`
by tracking `x26` (`core.gpioMask`) and `x27` (`core.eventMask`) as live 32-bit GPRs. -/
structure BioKrakenRelScratch (cid : CoreId) (img : ByteArray) (baseAddr : BitVec 32)
    (core : BioCoreState) (shared : BioSharedState)
    (ks : Kraken.RISCV.MachineState 32) : Prop
    extends BioKrakenRel cid img baseAddr core shared ks where
  x26Eq : ks.data.regs.get .x26 = core.gpioMask
  x27Eq : ks.data.regs.get .x27 = core.eventMask

/-- Static image certificate asserting that every even in-image fetch in `(img, baseAddr)`
decodable by `Kraken.RISCV` under `.rv32imc` also decodes under `bioDecode` and satisfies
`isPureRv32eScratchBioInstr` (errata-free BIO-supported ops touching only `{x0..x15, x26, x27}`). -/
@[expose] def BioImagePureRv32eScratch (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ (pc : BitVec 32), pc.getLsbD 0 = false →
    pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) →
    let off := pc.toNat - baseAddr.toNat
    off + 2 ≤ img.size →
    let lo16 := readU16LE img off
    if lo16.extractLsb' 0 2 == 3#2 then
      off + 4 ≤ img.size →
      (decode32 .RV32 (readU32LE img off)).isSome = true →
      match bioDecode lo16 (readU32LE img off) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none   => False
    else
      (decode16 .RV32 lo16).isSome = true →
      match bioDecode lo16 (0#16 ++ lo16) with
      | some d => isPureRv32eScratchBioInstr d = true
      | none   => False

/-- 4-byte-aligned static image certificate for non-compressed (`Config.rv32im`, `ialign = 4`)
pure RV32E+Zmmul+`{x26, x27}` code images. -/
@[expose] def BioImagePureRv32e32Scratch (img : ByteArray) (baseAddr : BitVec 32) : Prop :=
  ∀ (pc : BitVec 32), pc.toNat % 4 = 0 →
    pcInImage baseAddr img.size (Int64.ofBitVec (pc.zeroExtend 64)) →
    let off := pc.toNat - baseAddr.toNat
    off + 4 ≤ img.size →
    (decode32 .RV32 (readU32LE img off)).isSome = true →
    match bioDecode (readU16LE img off) (readU32LE img off) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False

theorem bioImagePureRv32e_implies_scratch {img : ByteArray} {baseAddr : BitVec 32}
    (h : BioImagePureRv32e img baseAddr) : BioImagePureRv32eScratch img baseAddr := by
  intro pc heven hin; dsimp only; intro h2
  have hp := h pc heven hin h2; dsimp only at hp ⊢
  by_cases h32 :
      ((readU16LE img (pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hp ⊢
    intro h4 hd; have hp' := hp h4 hd
    cases hdec : bioDecode (readU16LE img (pc.toNat - baseAddr.toNat))
        (readU32LE img (pc.toNat - baseAddr.toNat)) <;>
      rw [hdec] at hp' <;> first | exact hp' | exact isPureRv32eBioInstr_implies_scratch hp'
  · rw [ite_eq_right h32] at hp ⊢
    intro hd; have hp' := hp hd
    cases hdec : bioDecode (readU16LE img (pc.toNat - baseAddr.toNat))
        (0#16 ++ readU16LE img (pc.toNat - baseAddr.toNat)) <;>
      rw [hdec] at hp' <;> first | exact hp' | exact isPureRv32eBioInstr_implies_scratch hp'

theorem bioImagePureRv32e32_implies_scratch {img : ByteArray} {baseAddr : BitVec 32}
    (h : BioImagePureRv32e32 img baseAddr) : BioImagePureRv32e32Scratch img baseAddr := by
  intro pc hal hin; dsimp only; intro h4 hd
  have hp := h pc hal hin h4 hd
  cases hdec : bioDecode (readU16LE img (pc.toNat - baseAddr.toNat))
      (readU32LE img (pc.toNat - baseAddr.toNat)) <;>
    rw [hdec] at hp <;> first | exact hp | exact isPureRv32eBioInstr_implies_scratch hp

/-- Static word-list validator for `isPureRv32eScratchBioInstr`. -/
@[expose] def checkBioPureRv32eScratchWords (words : List (BitVec 32)) : Bool :=
  checkBioWordsWith isPureRv32eScratchBioInstr words

/-- Static halfword-stream validator for `isPureRv32eScratchBioInstr`. -/
@[expose] def checkBioPureRv32eScratchHalfwords (hws : List (BitVec 16)) : Bool :=
  checkBioHalfwordsWith isPureRv32eScratchBioInstr hws

/-- Single-offset decidable check for `BioImagePureRv32eScratch`. -/
@[expose] def checkBioImageOffsetScratch (img : ByteArray) (off : Nat) : Bool :=
  if off + 2 ≤ img.size then
    let lo16 := readU16LE img off
    if lo16.extractLsb' 0 2 == 3#2 then
      if off + 4 ≤ img.size then
        if (decode32 .RV32 (readU32LE img off)).isSome then
          match bioDecode lo16 (readU32LE img off) with
          | some d => isPureRv32eScratchBioInstr d
          | none   => false
        else true
      else true
    else
      if (decode16 .RV32 lo16).isSome then
        match bioDecode lo16 (0#16 ++ lo16) with
        | some d => isPureRv32eScratchBioInstr d
        | none   => false
      else true
  else true

/-- Kernel-decidable checker for `BioImagePureRv32eScratch` across all even offsets `< img.size`. -/
@[expose] def checkBioImagePureRv32eScratchAux (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => checkBioImageOffsetScratch img (2 * k) && checkBioImagePureRv32eScratchAux img k

/-- Kernel-decidable checker for `BioImagePureRv32eScratch`. -/
@[expose] def checkBioImagePureRv32eScratch (img : ByteArray) : Bool :=
  checkBioImagePureRv32eScratchAux img ((img.size + 1) / 2)

/-- Single-offset decidable check for 4-byte-aligned `BioImagePureRv32e32Scratch`. -/
@[expose] def checkBioImageOffset32Scratch (img : ByteArray) (off : Nat) : Bool :=
  if off + 4 ≤ img.size then
    if (decode32 .RV32 (readU32LE img off)).isSome then
      match bioDecode (readU16LE img off) (readU32LE img off) with
      | some d => isPureRv32eScratchBioInstr d
      | none   => false
    else true
  else true

/-- Kernel-decidable checker for `BioImagePureRv32e32Scratch` across 4-byte-aligned offsets. -/
@[expose] def checkBioImagePureRv32e32ScratchAux (img : ByteArray) : Nat → Bool
  | 0 => true
  | k + 1 => checkBioImageOffset32Scratch img (4 * k) && checkBioImagePureRv32e32ScratchAux img k

/-- Kernel-decidable checker for `BioImagePureRv32e32Scratch`. -/
@[expose] def checkBioImagePureRv32e32Scratch (img : ByteArray) : Bool :=
  checkBioImagePureRv32e32ScratchAux img ((img.size + 3) / 4)

/-! ## 2. BitVec, Alignment, Fetch, and Shared-State Framing Helpers -/

private theorem and_not_one_eq_self {a : BitVec 32} (heven : a.getLsbD 0 = false) :
    a &&& ~~~1#32 = a := by wnf_omega

private theorem and_not_one_idem (x : BitVec 32) :
    (x &&& ~~~1#32) &&& ~~~1#32 = x &&& ~~~1#32 := by wnf_omega

private theorem even_of_mod_two_eq_zero (a : BitVec 32) (h : a.toNat % 2 = 0) :
    a.getLsbD 0 = false := by wnf_omega

private theorem mod_two_eq_zero_of_even {a : BitVec 32} (h : a.getLsbD 0 = false) :
    a.toNat % 2 = 0 := by wnf_omega

private theorem pc_add_sz_even {pc : BitVec 32} {sz : Nat}
    (heven : pc.getLsbD 0 = false) (hsz : sz = 2 ∨ sz = 4) :
    (pc + BitVec.ofNat 32 sz).getLsbD 0 = false := by wnf_bv

private theorem int64_toUInt64_toNat_of_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toUInt64.toNat = a.toNat := by wnf_omega

private theorem int64_setWidth32_of_zeroExtend (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by wnf_omega

private theorem addr_add_one_same_word {a : BitVec 32} (heven : a.getLsbD 0 = false) :
    (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 := by wnf_omega

private theorem addr_add_k_same_word {a : BitVec 32} (hal : a.extractLsb' 0 2 = 0#2)
    {k : Nat} (hk : k < 4) :
    (a + BitVec.ofNat 32 k) &&& ~~~3#32 = a &&& ~~~3#32 := by wnf_omega

private theorem lane_even_eq (a : BitVec 32) (heven : a.getLsbD 0 = false) :
    (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
  simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.one_and_eq_mod_two]
  split <;> wnf_omega

private theorem lane_even_plus1_eq (a : BitVec 32) (heven : a.getLsbD 0 = false) :
    ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
  have hl := lane_even_eq a heven
  cases h1 : a.getLsbD 1 <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> wnf_omega

private theorem bv_append_bytes_32 (w : BitVec 32) :
    w.extractLsb' 24 8 ++ (w.extractLsb' 16 8 ++ (w.extractLsb' 8 8 ++ w.extractLsb' 0 8)) = w := by
  wnf_omega

private theorem bioReadHalf_eq_bytes (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf cid shared a =
      bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a := by
  have hw : bioReadWord32 cid shared (a + 1#32) = bioReadWord32 cid shared a := by
    unfold bioReadWord32 routeAddr; rw [addr_add_one_same_word heven]
  unfold bioReadHalf bioReadByte
  rw [hw, lane_even_eq a heven, lane_even_plus1_eq a heven]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem bioFetchWord32_eq_bytes (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioFetchWord32 cid shared a =
      bioReadByte cid shared (a + 3#32) ++
        (bioReadByte cid shared (a + 2#32) ++
          (bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a)) := by
  unfold bioFetchWord32
  rw [bioReadHalf_eq_bytes cid shared a heven,
      bioReadHalf_eq_bytes cid shared (a + 2#32) (pc_add_sz_even heven (Or.inl rfl)),
      show a + 2#32 + 1#32 = a + 3#32 by wnf_omega]
  wnf_omega

private theorem bioReadWord32_eq_bytes (cid : CoreId) (shared : BioSharedState) (a : BitVec 32)
    (hal : a.extractLsb' 0 2 = 0#2) :
    bioReadWord32 cid shared a =
      bioReadByte cid shared (a + 3#32) ++
        (bioReadByte cid shared (a + 2#32) ++
          (bioReadByte cid shared (a + 1#32) ++ bioReadByte cid shared a)) := by
  have hw : ∀ k < 4, bioReadWord32 cid shared (a + BitVec.ofNat 32 k) =
      bioReadWord32 cid shared a := fun k hk => by
    unfold bioReadWord32 routeAddr; rw [addr_add_k_same_word hal hk]
  have hl : ∀ k < 4, ((a + BitVec.ofNat 32 k).extractLsb' 0 2).toNat = k := fun k hk => by
    wnf_omega
  unfold bioReadByte
  rw [show a + 3#32 = a + BitVec.ofNat 32 3 from rfl,
      show a + 2#32 = a + BitVec.ofNat 32 2 from rfl,
      show a + 1#32 = a + BitVec.ofNat 32 1 from rfl,
      hw 3 (by omega), hw 2 (by omega), hw 1 (by omega),
      hl 3 (by omega), hl 2 (by omega), hl 1 (by omega),
      show (a.extractLsb' 0 2).toNat = 0 by rw [hal]; rfl]
  exact (bv_append_bytes_32 _).symm

private theorem checkBioImagePureRv32eScratchAux_sound {img : ByteArray} :
    ∀ {n k : Nat}, k < n → checkBioImagePureRv32eScratchAux img n = true →
      checkBioImageOffsetScratch img (2 * k) = true
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, hchk => by
    unfold checkBioImagePureRv32eScratchAux at hchk
    simp only [Bool.and_eq_true] at hchk
    exact if h : k = n then h ▸ hchk.1 else checkBioImagePureRv32eScratchAux_sound (by omega) hchk.2

/-- Soundness of the kernel-decidable checker `checkBioImagePureRv32eScratch`. -/
theorem bioImagePureRv32eScratch_of_check {img : ByteArray} {baseAddr : BitVec 32}
    (hbase : baseAddr.getLsbD 0 = false)
    (hchk : checkBioImagePureRv32eScratch img = true) :
    BioImagePureRv32eScratch img baseAddr := by
  intro pc heven hin; dsimp only; intro h2
  have hle : baseAddr.toNat ≤ pc.toNat := by
    have := hin.2.1; rwa [int64_toUInt64_toNat_of_zeroExtend] at this
  have hpcMod := mod_two_eq_zero_of_even heven
  have hbMod := mod_two_eq_zero_of_even hbase
  let off := pc.toNat - baseAddr.toNat
  have hok : checkBioImageOffsetScratch img off = true := by
    rw [show off = 2 * (off / 2) by omega]
    exact checkBioImagePureRv32eScratchAux_sound (by omega) hchk
  unfold checkBioImageOffsetScratch at hok
  rw [ite_eq_left h2] at hok; dsimp only at hok ⊢
  by_cases h32 : ((readU16LE img off).extractLsb' 0 2 == 3#2) = true
  · rw [ite_eq_left h32] at hok ⊢
    intro h4 hd; rw [ite_eq_left h4, ite_eq_left hd] at hok
    cases hdec : bioDecode (readU16LE img off) (readU32LE img off) <;>
      rw [hdec] at hok <;> first | cases hok | exact hok
  · rw [ite_eq_right h32] at hok ⊢
    intro hd; rw [ite_eq_left hd] at hok
    cases hdec : bioDecode (readU16LE img off) (0#16 ++ readU16LE img off) <;>
      rw [hdec] at hok <;> first | cases hok | exact hok

private theorem checkBioImagePureRv32e32ScratchAux_sound {img : ByteArray} :
    ∀ {n k : Nat}, k < n → checkBioImagePureRv32e32ScratchAux img n = true →
      checkBioImageOffset32Scratch img (4 * k) = true
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, hchk => by
    unfold checkBioImagePureRv32e32ScratchAux at hchk
    simp only [Bool.and_eq_true] at hchk
    exact if h : k = n then h ▸ hchk.1
      else checkBioImagePureRv32e32ScratchAux_sound (by omega) hchk.2

/-- Soundness of the kernel-decidable 4-byte-aligned checker `checkBioImagePureRv32e32Scratch`. -/
theorem bioImagePureRv32e32Scratch_of_check {img : ByteArray} {baseAddr : BitVec 32}
    (hbase : baseAddr.toNat % 4 = 0)
    (hchk : checkBioImagePureRv32e32Scratch img = true) :
    BioImagePureRv32e32Scratch img baseAddr := by
  intro pc hal hin; dsimp only; intro h4 hd
  have hle : baseAddr.toNat ≤ pc.toNat := by
    have := hin.2.1; rwa [int64_toUInt64_toNat_of_zeroExtend] at this
  let off := pc.toNat - baseAddr.toNat
  have hok : checkBioImageOffset32Scratch img off = true := by
    rw [show off = 4 * (off / 4) by omega]
    exact checkBioImagePureRv32e32ScratchAux_sound (by omega) hchk
  unfold checkBioImageOffset32Scratch at hok
  rw [ite_eq_left h4, ite_eq_left hd] at hok
  cases hdec : bioDecode (readU16LE img off) (readU32LE img off) <;>
    rw [hdec] at hok <;> first | cases hok | exact hok

/-- Compact internal bundle of the 7 shared-state invariants framed by scratch-GPR execution. -/
private abbrev SharedFrame (cid : CoreId) (sh sh' : BioSharedState) : Prop :=
  sh'.fifos = sh.fifos ∧ sh'.gpio = sh.gpio ∧ sh'.eventBits = sh.eventBits ∧
  sh'.fifoEvents = sh.fifoEvents ∧ sh'.filter = sh.filter ∧ sh'.irqCfg = sh.irqCfg ∧
  ∀ c' : CoreId, c' ≠ cid → sh'.imems.get c' = sh.imems.get c'

private theorem SharedFrame.refl (cid : CoreId) (sh : BioSharedState) :
    SharedFrame cid sh sh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem SharedFrame.trans {cid : CoreId} {sh₀ sh₁ sh₂ : BioSharedState}
    (h01 : SharedFrame cid sh₀ sh₁) (h12 : SharedFrame cid sh₁ sh₂) :
    SharedFrame cid sh₀ sh₂ :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
   h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
   h12.2.2.2.2.2.1.trans h01.2.2.2.2.2.1,
   fun c' hne => (h12.2.2.2.2.2.2 c' hne).trans (h01.2.2.2.2.2.2 c' hne)⟩

private theorem routeAddr_localRam_lt_0x1000 (cfg : FilterConfig) {a : BitVec 32}
    (hlt : a.toNat < 0x1000) :
    routeAddr cfg a = .localRam (a.extractLsb' 2 10) := by
  unfold routeAddr
  have hal : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
  have hidx : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by wnf_omega
  dsimp only; rw [hal, hidx]; rfl

private theorem wordMem_readWord_writeMasked_ne {n : Nat} (m : WordMem n) {idx₁ idx₂ : BitVec n}
    (hne : idx₁ ≠ idx₂) (wdata : BitVec 32) (wstrb : BitVec 4) :
    (m.writeMasked idx₁ wdata wstrb).readWord idx₂ = m.readWord idx₂ := by
  unfold WordMem.writeMasked; split <;> first | rfl | exact WordMem.readWord_writeWord_ne m hne _

private theorem bioWriteMasked_preserves_nonMem (cid : CoreId) (shared : BioSharedState)
    (addr wdata : BitVec 32) (wstrb : BitVec 4) :
    SharedFrame cid shared (bioWriteMasked cid shared addr wdata wstrb) := by
  unfold bioWriteMasked
  cases routeAddr shared.filter addr with
  | localRam _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun c' hne => Vec4.get_set_of_ne _ hne.symm _⟩
  | bdmaPeri _ _ | bdmaMem _ _ | bdmaUnmapped => exact SharedFrame.refl cid shared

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
      (∀ k < 4, (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem) →
      ((bioWriteMasked cid shared addr wdata wstrb).imems.get cid).readWord w =
        (shared.imems.get cid).readWord w) ∧
    (∀ w : BitVec 30,
      (∀ k < 4, (w ++ 0#2) + BitVec.ofNat 32 k ∉ dmem) →
      (bioWriteMasked cid shared addr wdata wstrb).extMem.readWord w =
        shared.extMem.readWord w) := by
  have hk := (addr.extractLsb' 0 2).isLt
  have hrec30 : (((addr &&& ~~~3#32).extractLsb' 2 30) ++ 0#2) +
      BitVec.ofNat 32 (addr.extractLsb' 0 2).toNat = addr := by wnf_omega
  rcases hflat with hlt | hp | hm
  · unfold bioWriteMasked; rw [routeAddr_localRam_lt_0x1000 shared.filter hlt]; dsimp only
    refine ⟨fun w hnd => ?_, fun _ _ => rfl⟩
    rw [Vec4.get_set_same]
    refine wordMem_readWord_writeMasked_ne _ (fun heq => ?_) _ _
    have hrec10 : (0#20 ++ w ++ 0#2) + BitVec.ofNat 32 (addr.extractLsb' 0 2).toNat = addr := by
      subst heq; wnf_omega
    exact hnd _ hk (hrec10.symm ▸ haddr)
  · unfold bioWriteMasked; rw [hp]; dsimp only
    refine ⟨fun _ _ => rfl, fun w hnd => wordMem_readWord_writeMasked_ne _ (fun heq => ?_) _ _⟩
    exact hnd _ hk ((heq ▸ hrec30).symm ▸ haddr)
  · unfold bioWriteMasked; rw [hm]; dsimp only
    refine ⟨fun _ _ => rfl, fun w hnd => wordMem_readWord_writeMasked_ne _ (fun heq => ?_) _ _⟩
    exact hnd _ hk ((heq ▸ hrec30).symm ▸ haddr)

/-! ## 3. Unified Byte-Width Load & Store Agreement -/

private theorem mem_of_get?_some {dmem : Mem 32} {a : BitVec 32} {b : UInt8}
    (h : dmem.get? a = some b) : a ∈ dmem := by
  rw [Std.ExtHashMap.get?_eq_getElem?] at h
  exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h]; rfl)

private theorem mapM_id_some_getElem {α : Type} :
    ∀ {xs : List (Option α)} {ys : List α}, xs.mapM id = some ys →
      ys.length = xs.length ∧ ∀ (k : Nat) (hk : k < xs.length), xs[k] = ys[k]?
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | none :: _, _, h => by simp at h
  | some a :: xs, ys, h => by
    simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, Option.bind_some] at h
    cases hr : xs.mapM id with
    | none => rw [hr] at h; cases h
    | some ys' =>
      rw [hr] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      have ⟨hlen, hget⟩ := mapM_id_some_getElem hr
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      cases k with
      | zero => rfl
      | succ k' => exact hget k' (Nat.lt_of_succ_lt_succ hk)

private theorem mem_loadInt_some {dmem : Mem 32} {addr : BitVec 32} {n : Nat} {i : Int}
    (h : Mem.loadInt dmem addr n = some i) :
    ∃ bs : List UInt8, bs.length = n ∧ i = Int.ofBytes bs ∧
      ∀ k < n, dmem.get? (addr + BitVec.ofNat 32 k) = bs[k]? := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def, Option.map_eq_some_iff] at h
  rcases h with ⟨bs, hbs, rfl⟩
  have ⟨hlen, hget⟩ := mapM_id_some_getElem hbs
  simp only [List.length_map, List.length_range] at hlen
  refine ⟨bs, hlen, rfl, fun k hk => ?_⟩
  have hg := hget k (by simp [hk])
  simpa [List.getElem_map, List.getElem_range] using hg

private theorem storeInt_domain_eq {dmem : Mem 32} {addr : BitVec 32}
    {n : Nat} {i : Int} (v : Int) (hload : Mem.loadInt dmem addr n = some i) :
    ∀ a : BitVec 32, a ∈ Mem.storeInt dmem addr n v ↔ a ∈ dmem := by
  obtain ⟨bs, hlen, _, hget⟩ := mem_loadInt_some hload
  intro a
  rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeBytes_def,
      Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, mem_At_iff, Int.toBytes_length]
  refine ⟨?_, .inl⟩
  rintro (h | ⟨j, hj, rfl⟩)
  · exact h
  · have hg := hget j hj
    rw [List.getElem?_eq_getElem (by omega)] at hg
    exact mem_of_get?_some hg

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
    (hload : Mem.loadInt dmem addr n = some i0) {k : Nat} (hk : k < n) :
    addr + BitVec.ofNat 32 k ∈ dmem := by
  obtain ⟨bs, hlen, _, hget⟩ := mem_loadInt_some hload
  have hg := hget k hk
  rw [List.getElem?_eq_getElem (by omega)] at hg
  exact mem_of_get?_some hg

/-- Generic `n`-byte store preservation lemma unifying `SB` (`n = 1`), `SH` (`n = 2`), and
`SW` (`n = 4`). -/
private theorem store_masked_preserves_rel {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {shared : BioSharedState} {dmem : Mem 32} {addr wdata : BitVec 32} {wstrb : BitVec 4}
    {n m : Nat} (hm : m = 8 * n) (hn0 : 0 < n) (hn32 : n ≤ 2 ^ 32)
    {v : BitVec m} {i0 : Int}
    (hload : Mem.loadInt dmem addr n = some i0)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hmemDom : BioNoAliasDom shared.filter dmem)
    (hcodeEq : bioCodeMatchesImage cid shared img baseAddr)
    (hcodeDisj : ∀ a : BitVec 32, a ∈ dmem →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size))
    (hbyte : ∀ a, isFlatBioAddr shared.filter a →
      bioReadByte cid (bioWriteMasked cid shared addr wdata wstrb) a =
        if (a - addr).toNat < n then v.extractLsb' (8 * (a - addr).toNat) 8
        else bioReadByte cid shared a) :
    let dmem' := Mem.storeInt dmem addr n v.toInt
    let shared' := bioWriteMasked cid shared addr wdata wstrb
    bioMemAgrees cid shared' dmem' ∧ BioNoAliasDom shared'.filter dmem' ∧
    bioCodeMatchesImage cid shared' img baseAddr ∧
    (∀ a : BitVec 32, a ∈ dmem' →
      ¬(baseAddr.toNat ≤ a.toNat ∧ a.toNat < baseAddr.toNat + img.size)) ∧
    SharedFrame cid shared shared' ∧
    (∀ a : BitVec 32, a ∈ dmem' ↔ a ∈ dmem) ∧
    bioOffDmemPreserved cid dmem shared shared' := by
  have hdom := storeInt_domain_eq v.toInt hload
  have haddrMem : addr ∈ dmem := by
    have h0 := store_sub_byte hload (k := 0) hn0; rwa [BitVec.add_zero] at h0
  have hflatAddr : isFlatBioAddr shared.filter addr := hmemDom addr haddrMem
  have hfr := bioWriteMasked_preserves_nonMem cid shared addr wdata wstrb
  have hwo := bioWriteMasked_preserves_words_outside (cid := cid) (wdata := wdata)
    (wstrb := wstrb) haddrMem hflatAddr
  refine ⟨?_, ?_, ?_, fun a ha => hcodeDisj a ((hdom a).mp ha), hfr, hdom,
    ⟨fun a hnd hfa => by
      rw [hbyte a hfa]
      have hge : ¬((a - addr).toNat < n) := fun hlt =>
        hnd ((show a = addr + BitVec.ofNat 32 (a - addr).toNat by wnf_omega) ▸
          store_sub_byte hload hlt)
      simp only [hge, ↓reduceIte],
     hwo.1, hwo.2⟩⟩
  · intro a b hg
    have hfa := hmemDom a ((hdom a).mp (mem_of_get?_some hg))
    rw [hbyte a hfa]; rw [storeInt_get?_eq hn32] at hg
    by_cases hlt : (a - addr).toNat < n
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hlt)] at hg
      cases hg; exact (toBytes_getElem_toBitVec hm v hlt).symm
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega)] at hg
      exact hmemEq a b hg
  · intro a ha; rw [hfr.2.2.2.2.1]; exact hmemDom a ((hdom a).mp ha)
  · refine ⟨hcodeEq.1, fun off hoff => by rw [hfr.2.2.2.2.1]; exact hcodeEq.2.1 off hoff, ?_⟩
    intro off hoff
    rw [hbyte _ (hcodeEq.2.1 off hoff)]
    have hge : ¬((baseAddr + BitVec.ofNat 32 off - addr).toNat < n) := by
      intro hlt
      let k := (baseAddr + BitVec.ofNat 32 off - addr).toNat
      have heq : baseAddr + BitVec.ofNat 32 off = addr + BitVec.ofNat 32 k := by wnf_omega
      apply hcodeDisj (addr + BitVec.ofNat 32 k) (store_sub_byte hload hlt)
      rw [← heq]; have hbo := hcodeEq.1; wnf_omega
    simp only [hge, ↓reduceIte]; exact hcodeEq.2.2 off hoff

private theorem lane_ne_of_same_word_ne {a b : BitVec 32}
    (hne : a ≠ b) (hsw : a &&& ~~~3#32 = b &&& ~~~3#32) :
    (a.extractLsb' 0 2).toNat ≠ (b.extractLsb' 0 2).toNat :=
  fun hle => hne (by wnf_omega)

private theorem bv_pack4_extract (b3 b2 b1 b0 : BitVec 8) :
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 0 8 = b0 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 8 8 = b1 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 16 8 = b2 ∧
    (b3 ++ (b2 ++ (b1 ++ b0))).extractLsb' 24 8 = b3 := by wnf_bv

private theorem bioWriteByte_readByte {cid : CoreId} {shared : BioSharedState}
    {addr a : BitVec 32} (v : BitVec 8)
    (hflatAddr : isFlatBioAddr shared.filter addr)
    (hflatA : isFlatBioAddr shared.filter a) :
    bioReadByte cid (bioWriteByte cid shared addr v) a =
      if (a - addr).toNat < 1 then v.extractLsb' (8 * (a - addr).toNat) 8
      else bioReadByte cid shared a := by
  unfold bioWriteByte
  rw [bioReadByte_bioWriteMasked cid shared hflatAddr hflatA]
  by_cases hlt1 : (a - addr).toNat < 1
  · have heq : a = addr := by wnf_omega
    subst heq; have hsub0 : (a - a).toNat = 0 := by simp
    simp only [hsub0, ↓reduceIte, show v.extractLsb' (8 * 0) 8 = v by wnf_omega]
    have hv := bv_pack4_extract v v v v
    match (a.extractLsb' 0 2).toNat, (a.extractLsb' 0 2).isLt with
    | 0, _ => exact hv.1 | 1, _ => exact hv.2.1 | 2, _ => exact hv.2.2.1 | 3, _ => exact hv.2.2.2
  · have hne : a ≠ addr := fun h => hlt1 (by subst h; simp)
    simp only [hlt1, ↓reduceIte]
    by_cases hsw : a &&& ~~~3#32 = addr &&& ~~~3#32
    · simp only [hsw, ↓reduceIte]
      have hneLane := lane_ne_of_same_word_ne hne hsw
      have hbit : (1#4 <<< (addr.extractLsb' 0 2).toNat).getLsbD (a.extractLsb' 0 2).toNat =
          false := by
        match h1 : (addr.extractLsb' 0 2).toNat, (addr.extractLsb' 0 2).isLt,
              h2 : (a.extractLsb' 0 2).toNat, (a.extractLsb' 0 2).isLt with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ =>
          rw [h1, h2] at hneLane; exact absurd rfl hneLane
        | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
        | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ => rfl
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
    · simp only [hsw, ↓reduceIte]

private theorem bioWriteHalf_readByte {cid : CoreId} {shared : BioSharedState}
    {addr a : BitVec 32} (v : BitVec 16) (hal : isAligned .W16 addr = true)
    (hflatAddr : isFlatBioAddr shared.filter addr)
    (hflatA : isFlatBioAddr shared.filter a) :
    bioReadByte cid (bioWriteHalf cid shared addr v) a =
      if (a - addr).toNat < 2 then v.extractLsb' (8 * (a - addr).toNat) 8
      else bioReadByte cid shared a := by
  have heven : addr.getLsbD 0 = false := by unfold isAligned at hal; simpa using hal
  have hsame1 := addr_add_one_same_word heven
  have hvv : (v ++ v).extractLsb' 0 8 = v.extractLsb' 0 8 ∧
      (v ++ v).extractLsb' 8 8 = v.extractLsb' 8 8 ∧
      (v ++ v).extractLsb' 16 8 = v.extractLsb' 0 8 ∧
      (v ++ v).extractLsb' 24 8 = v.extractLsb' 8 8 := by wnf_bv
  unfold bioWriteHalf
  rw [bioReadByte_bioWriteMasked cid shared hflatAddr hflatA]
  by_cases h0 : a = addr
  · subst h0; have hsub0 : (a - a).toNat = 0 := by simp
    simp only [hsub0, show (0 : Nat) < 2 by omega, ↓reduceIte, lane_even_eq a heven]
    cases a.getLsbD 1 <;> simp [hvv.1, hvv.2.2.1]
  · by_cases h1 : a = addr + 1#32
    · subst h1; have hsub1 : (addr + 1#32 - addr).toNat = 1 := by wnf_omega
      simp only [hsame1, hsub1, show (1 : Nat) < 2 by omega, ↓reduceIte,
        lane_even_plus1_eq addr heven]
      cases addr.getLsbD 1 <;> simp [hvv.2.1, hvv.2.2.2]
    · have hge2 : ¬((a - addr).toNat < 2) := fun hlt => by
        rcases (by omega : (a - addr).toNat = 0 ∨ (a - addr).toNat = 1) with h | h
        · exact h0 (by wnf_omega)
        · exact h1 (by wnf_omega)
      simp only [hge2, ↓reduceIte]
      by_cases hsw : a &&& ~~~3#32 = addr &&& ~~~3#32
      · simp only [hsw, ↓reduceIte]
        have hne0 := lane_ne_of_same_word_ne h0 hsw
        have hne1 := lane_ne_of_same_word_ne h1 (hsw.trans hsame1.symm)
        rw [lane_even_eq addr heven] at hne0; rw [lane_even_plus1_eq addr heven] at hne1
        cases hb : addr.getLsbD 1 <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hne0 hne1 ⊢
        · match hl : (a.extractLsb' 0 2).toNat, (a.extractLsb' 0 2).isLt with
          | 0, _ => exact absurd hl hne0 | 1, _ => exact absurd hl hne1 | 2, _ | 3, _ => rfl
        · match hl : (a.extractLsb' 0 2).toNat, (a.extractLsb' 0 2).isLt with
          | 2, _ => exact absurd hl hne0 | 3, _ => exact absurd hl hne1 | 0, _ | 1, _ => rfl
      · simp only [hsw, ↓reduceIte]

private theorem bioWriteWord32_readByte {cid : CoreId} {shared : BioSharedState}
    {addr a : BitVec 32} (v : BitVec 32) (hal : isAligned .W32 addr = true)
    (hflatAddr : isFlatBioAddr shared.filter addr)
    (hflatA : isFlatBioAddr shared.filter a) :
    bioReadByte cid (bioWriteWord32 cid shared addr v) a =
      if (a - addr).toNat < 4 then v.extractLsb' (8 * (a - addr).toNat) 8
      else bioReadByte cid shared a := by
  have hal2 : addr.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
  unfold bioWriteWord32
  rw [bioReadByte_bioWriteMasked cid shared hflatAddr hflatA]
  by_cases hlt4 : (a - addr).toNat < 4
  · simp only [hlt4, ↓reduceIte]
    have haEq : a = addr + BitVec.ofNat 32 (a - addr).toNat := by wnf_omega
    have hsw : a &&& ~~~3#32 = addr &&& ~~~3#32 := haEq ▸ addr_add_k_same_word hal2 hlt4
    have hlane : (a.extractLsb' 0 2).toNat = (a - addr).toNat := by
      conv => lhs; rw [haEq]
      wnf_omega
    simp only [hsw, ↓reduceIte, hlane]
    match (a - addr).toNat, hlt4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · have hnsw : a &&& ~~~3#32 ≠ addr &&& ~~~3#32 := fun h => absurd (by clear hlt4; wnf_omega) hlt4
    simp only [hlt4, hnsw, ↓reduceIte]

private theorem load_agree_W8 {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32}
    {addr : BitVec 32} {i : Int} (hmemEq : bioMemAgrees cid shared dmem)
    (hload : Mem.loadInt dmem addr 1 = some i) :
    ((bioReadByte cid shared addr).zeroExtend 32).setWidth 8 = BitVec.ofInt 8 i := by
  obtain ⟨bs, hlen, rfl, hget⟩ := mem_loadInt_some hload
  rcases bs with _ | ⟨b0, _ | _⟩ <;> try cases hlen
  have hb0 : dmem.get? addr = some b0 := by simpa using hget 0 (by omega)
  rw [hmemEq addr b0 hb0]
  change _ = BitVec.ofInt 8 ((0 : Int) * 256 + b0.toBitVec.toNat); wnf_omega

private theorem load_agree_W16 {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32}
    {addr : BitVec 32} {i : Int} (hal : isAligned .W16 addr = true)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hload : Mem.loadInt dmem addr 2 = some i) :
    ((bioReadHalf cid shared addr).zeroExtend 32).setWidth 16 = BitVec.ofInt 16 i := by
  have heven : addr.getLsbD 0 = false := by unfold isAligned at hal; simpa using hal
  obtain ⟨bs, hlen, rfl, hget⟩ := mem_loadInt_some hload
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> try cases hlen
  have hb0 : dmem.get? addr = some b0 := by simpa using hget 0 (by omega)
  rw [bioReadHalf_eq_bytes cid shared addr heven, hmemEq addr b0 hb0,
      hmemEq (addr + 1#32) b1 (hget 1 (by omega))]
  change _ = BitVec.ofInt 16 (((0 : Int) * 256 + b1.toBitVec.toNat) * 256 + b0.toBitVec.toNat)
  wnf_omega

private theorem load_agree_W32 {cid : CoreId} {shared : BioSharedState} {dmem : Mem 32}
    {addr : BitVec 32} {i : Int} (hal : isAligned .W32 addr = true)
    (hmemEq : bioMemAgrees cid shared dmem)
    (hload : Mem.loadInt dmem addr 4 = some i) :
    (bioReadWord32 cid shared addr).setWidth 32 = BitVec.ofInt 32 i := by
  have hal2 : addr.extractLsb' 0 2 = 0#2 := by unfold isAligned at hal; exact beq_iff_eq.mp hal
  obtain ⟨bs, hlen, rfl, hget⟩ := mem_loadInt_some hload
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try cases hlen
  have hb0 : dmem.get? addr = some b0 := by simpa using hget 0 (by omega)
  rw [bioReadWord32_eq_bytes cid shared addr hal2, hmemEq addr b0 hb0,
      hmemEq (addr + 1#32) b1 (hget 1 (by omega)), hmemEq (addr + 2#32) b2 (hget 2 (by omega)),
      hmemEq (addr + 3#32) b3 (hget 3 (by omega)), BitVec.setWidth_eq]
  change _ = BitVec.ofInt 32 (((((0 : Int) * 256 + b3.toBitVec.toNat) * 256 + b2.toBitVec.toNat) *
    256 + b1.toBitVec.toNat) * 256 + b0.toBitVec.toNat)
  wnf_omega

private theorem mem_loadInt_empty_none (addr : BitVec 32) {n : Nat} (hn : 0 < n) :
    Mem.loadInt (∅ : Mem 32) addr n = none := by
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadBytes_def]
  cases n with
  | zero => omega
  | succ _ => rw [List.range_succ_eq_map]; simp [Std.ExtHashMap.get?_eq_getElem?]

/-! ## 4. Scratch-Register Semantics & Environment Irrelevance -/

private theorem readBioReg_env_irrel_scratch (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env₁ env₂ : BioCoreEnv) {r : Reg}
    (hr : isRv32eScratchReg r = true) :
    readBioReg cid core shared env₁ r = readBioReg cid core shared env₂ r := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem readBioReg_eq_ks_of_scratch {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {ks : Kraken.RISCV.MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (env : BioCoreEnv) {r : Reg} (hr : isRv32eScratchReg r = true) :
    readBioReg cid core shared env r = ks.data.regs.get r := by
  cases r with
  | x0 => rfl
  | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 =>
    dsimp only [readBioReg]; exact (hrel.regsEq _ (by decide)).symm
  | x26 => exact hrel.x26Eq.symm
  | x27 => exact hrel.x27Eq.symm
  | _ => exact absurd hr (by decide)

private theorem checkWriteBlock_scratch (shared : BioSharedState) (env : BioCoreEnv)
    {r : Reg} (hr : isRv32eScratchReg r = true) : checkWriteBlock shared env r = none := by
  cases r <;> first | rfl | exact absurd hr (by decide)

private theorem opUsesOnlyRv32eScratchRegs_arch_zero {op : Operation}
    (hpure : opUsesOnlyRv32eScratchRegs op = true) :
    archFifoRdMask op = 0#4 ∧
    archEventRd op = false ∧
    (∀ cid core shared env₁ env₂,
      archEvalRegs cid core shared env₁ op = archEvalRegs cid core shared env₂ op) ∧
    (∀ r, opArchRd op = some r → isRv32eScratchReg r = true) ∧
    (∀ r, (opSrcRegs op).1 = some r → isRv32eScratchReg r = true) ∧
    (∀ r, (opSrcRegs op).2 = some r → isRv32eScratchReg r = true) := by
  unfold opUsesOnlyRv32eScratchRegs at hpure
  simp only [Bool.and_eq_true] at hpure
  have hrd : ∀ r, opArchRd op = some r → isRv32eScratchReg r = true := fun r hr => by
    have h := hpure.1.1; rwa [hr] at h
  have hs1 : ∀ r, (opSrcRegs op).1 = some r → isRv32eScratchReg r = true := fun r hr => by
    have h := hpure.1.2; rwa [hr] at h
  have hs2 : ∀ r, (opSrcRegs op).2 = some r → isRv32eScratchReg r = true := fun r hr => by
    have h := hpure.2; rwa [hr] at h
  have hmask : ∀ r : Reg, isRv32eScratchReg r = true → fifoMaskOfReg r = 0#4 := fun r hr => by
    cases r <;> first | rfl | exact absurd hr (by decide)
  have hne30 : ∀ r : Reg, isRv32eScratchReg r = true → (some r == some .x30) = false :=
    fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)
  refine ⟨?_, ?_, ?_, hrd, hs1, hs2⟩
  · unfold archFifoRdMask; rcases h : opSrcRegs op with ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> simp_all
  · unfold archEventRd; rcases h : opSrcRegs op with ⟨s1, s2⟩
    cases s1 <;> cases s2 <;> simp_all
  · intro cid core shared env₁ env₂
    unfold archEvalRegs; rcases h : opSrcRegs op with ⟨s1, s2⟩
    cases s1 with
    | none =>
      cases s2 with
      | none => rfl
      | some r2 =>
        dsimp only; rw [readBioReg_env_irrel_scratch _ _ _ env₁ env₂ (hs2 r2 (by rw [h]))]
    | some r1 =>
      dsimp only; rw [readBioReg_env_irrel_scratch _ _ _ env₁ env₂ (hs1 r1 (by rw [h]))]
      cases s2 with
      | none => rfl
      | some r2 =>
        dsimp only; rw [readBioReg_env_irrel_scratch _ _ _ env₁ env₂ (hs2 r2 (by rw [h]))]

private theorem archEvalRegs_get_src1 {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : Kraken.RISCV.MachineState 32} {op : Operation} {r : Reg}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hpure : opUsesOnlyRv32eScratchRegs op = true)
    (hs1 : (opSrcRegs op).1 = some r) :
    (archEvalRegs cid core shared env op).get r = ks.data.regs.get r := by
  have hr_sc := (opUsesOnlyRv32eScratchRegs_arch_zero hpure).2.2.2.2.1 r hs1
  unfold archEvalRegs; rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
  rw [hsrc] at hs1; cases hs1
  have hr1 : (if r.toNat ≥ 16 then
      core.regs.toRegFile.set r (readBioReg cid core shared env r)
      else core.regs.toRegFile).get r = ks.data.regs.get r := by
    by_cases hge : r.toNat ≥ 16
    · have hne0 : r ≠ .x0 := fun h => by subst h; exact absurd hge (by decide)
      simp only [hge, ↓reduceIte, RegFile.get_set_same _ hne0]
      exact readBioReg_eq_ks_of_scratch hrel env hr_sc
    · have hlt : r.toNat < 16 := by omega
      simp only [hge, ↓reduceIte, BioRegs.toRegFile_get_lt16 _ hlt, hrel.regsEq r hlt]
  cases s2 with
  | none => exact hr1
  | some r2 =>
    by_cases hge2 : r2.toNat ≥ 16
    · simp only [hge2, ↓reduceIte]
      by_cases heq : r = r2
      · subst heq
        have hne0 : r ≠ .x0 := fun h => by subst h; exact absurd hge2 (by decide)
        rw [RegFile.get_set_same _ hne0]; exact readBioReg_eq_ks_of_scratch hrel env hr_sc
      · rw [RegFile.get_set_of_ne _ (Ne.symm heq)]; exact hr1
    · simp only [hge2, ↓reduceIte]; exact hr1

private theorem archEvalRegs_get_src2 {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : Kraken.RISCV.MachineState 32} {op : Operation} {r : Reg}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hpure : opUsesOnlyRv32eScratchRegs op = true)
    (hs2 : (opSrcRegs op).2 = some r) :
    (archEvalRegs cid core shared env op).get r = ks.data.regs.get r := by
  have hr_sc := (opUsesOnlyRv32eScratchRegs_arch_zero hpure).2.2.2.2.2 r hs2
  unfold archEvalRegs; rcases hsrc : opSrcRegs op with ⟨s1, s2⟩
  rw [hsrc] at hs2; cases hs2
  by_cases hge : r.toNat ≥ 16
  · have hne0 : r ≠ .x0 := fun h => by subst h; exact absurd hge (by decide)
    simp only [hge, ↓reduceIte, RegFile.get_set_same _ hne0]
    exact readBioReg_eq_ks_of_scratch hrel env hr_sc
  · have hlt : r.toNat < 16 := by omega
    simp only [hge, ↓reduceIte]
    cases s1 with
    | none => rw [BioRegs.toRegFile_get_lt16 _ hlt, hrel.regsEq r hlt]
    | some r1 =>
      by_cases hge1 : r1.toNat ≥ 16
      · simp only [hge1, ↓reduceIte,
          RegFile.get_set_of_ne _ (show r1 ≠ r from fun h => by subst h; omega),
          BioRegs.toRegFile_get_lt16 _ hlt, hrel.regsEq r hlt]
      · simp only [hge1, ↓reduceIte, BioRegs.toRegFile_get_lt16 _ hlt, hrel.regsEq r hlt]

/-- **Environment Irrelevance (`stepCore_env_irrelevant_of_pureRv32eScratch`):**
Pure RV32E+C+Zmmul+`{x26, x27}` instructions (`isPureRv32eScratchBioInstr d = true`) produce
the exact same `(core', shared', status)` under ANY two external environments `env₁ env₂`. -/
theorem stepCore_env_irrelevant_of_pureRv32eScratch (cid : CoreId) (core : BioCoreState)
    (shared : BioSharedState) (env₁ env₂ : BioCoreEnv) {d : DecodedBioInstr}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid shared (core.pc &&& ~~~1#32))
                      (bioFetchWord32 cid shared (core.pc &&& ~~~1#32)) = some d)
    (hpure : isPureRv32eScratchBioInstr d = true) :
    stepCore cid core shared env₁ = stepCore cid core shared env₂ := by
  have ⟨hwf, hpureOp⟩ := (Bool.and_eq_true _ _).mp hpure
  rw [stepCore_eq_clean_of_wellFormed cid core shared env₁ hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed cid core shared env₂ hnt hnp hdec hwf]
  obtain ⟨_, _, heval, hrd_sc, _, _⟩ := opUsesOnlyRv32eScratchRegs_arch_zero hpureOp
  unfold stepCoreCleanOp; dsimp only; rw [heval cid core shared env₁ env₂]
  cases checkArchReadBlock core shared d.instr.op with
  | some _ => rfl
  | none =>
    cases execBioDatapathOp cid (popMaskedFifos shared (archFifoRdMask d.instr.op))
        (archEvalRegs cid core shared env₂ d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some v =>
      rcases v with ⟨_, wbVal?, shM⟩
      cases hrd : opArchRd d.instr.op with
      | none => rfl
      | some r =>
        cases wbVal? with
        | none => rfl
        | some _ =>
          dsimp only
          rw [checkWriteBlock_scratch shM env₁ (hrd_sc r hrd),
              checkWriteBlock_scratch shM env₂ (hrd_sc r hrd)]

/-! ## 5. Single-Step Simulation (`stepCore_simulates_byteStep1_scratch`) -/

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
  cases b <;> first | exact absurd rfl h | rfl

private theorem effectsReach_ite {st' : Kraken.RISCV.MachineState 32}
    {p : Prop} [Decidable p] {e₁ e₂ : Kraken.RISCV.Effects 32} :
    effectsReach st' (if p then e₁ else e₂) ↔
      if p then effectsReach st' e₁ else effectsReach st' e₂ := by
  split <;> rfl

private theorem reg_beq_x0_false {r : Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r; exact absurd rfl h; all_goals rfl

private theorem applyDeviceWrite_lt16 (core : BioCoreState) (shared : BioSharedState)
    {r : Reg} (hr : r.toNat < 16) (v : BitVec 32) :
    applyDeviceWrite core shared r v = ({ core with regs := core.regs.set r v }, shared) := by
  cases r; rfl; all_goals first | rfl | exact absurd hr (by decide)

private theorem isRv32eScratchReg_cases {r : Reg} (hr : isRv32eScratchReg r = true) :
    r.toNat < 16 ∨ r = .x26 ∨ r = .x27 := by
  cases r <;> first
    | exact Or.inl (by decide) | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl) | exact absurd hr (by decide)

/-- Helper: applying `applyDeviceWrite` to a scratch destination register preserves `shared` and
updates `BioKrakenRelScratch` identically to `RegFile.set`. -/
private theorem applyDeviceWrite_scratch_rel
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {rd : Reg} (v nextPc : BitVec 32)
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hrd_sc : isRv32eScratchReg rd = true) (hnp_even : nextPc.getLsbD 0 = false) :
    (applyDeviceWrite core shared rd v).2 = shared ∧
    BioKrakenRelScratch cid img baseAddr
      { (applyDeviceWrite core shared rd v).1 with pc := nextPc } shared
      ⟨{ ks.data with regs := ks.data.regs.set rd v }, Int64.ofBitVec (nextPc.zeroExtend 64)⟩ := by
  rcases isRv32eScratchReg_cases hrd_sc with hlt16 | rfl | rfl
  · rw [applyDeviceWrite_lt16 core shared hlt16 v]
    have hne26 : rd ≠ .x26 := fun h => by subst h; exact absurd hlt16 (by decide)
    have hne27 : rd ≠ .x27 := fun h => by subst h; exact absurd hlt16 (by decide)
    refine ⟨rfl, ⟨⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, ?_, hrel.memEq, hrel.memDom,
      hrel.codeEq, hrel.codeDisj⟩, by rw [RegFile.get_set_of_ne _ hne26]; exact hrel.x26Eq,
      by rw [RegFile.get_set_of_ne _ hne27]; exact hrel.x27Eq⟩⟩
    intro r hr
    by_cases heq : r = rd
    · subst heq
      by_cases h0 : r = .x0
      · subst h0; rfl
      · rw [RegFile.get_set_same _ h0, BioRegs.get_set_same _ h0 hr]
    · rw [RegFile.get_set_of_ne _ (Ne.symm heq), BioRegs.get_set_of_ne _ (Ne.symm heq)]
      exact hrel.regsEq r hr
  · refine ⟨rfl, ⟨⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, fun r hr => ?_,
      hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩,
      by rw [RegFile.get_set_same _ (by decide)]; rfl,
      by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x27Eq⟩⟩
    rw [RegFile.get_set_of_ne _ (fun h => by subst h; exact absurd hr (by decide))]
    exact hrel.regsEq r hr
  · refine ⟨rfl, ⟨⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, fun r hr => ?_,
      hrel.memEq, hrel.memDom, hrel.codeEq, hrel.codeDisj⟩,
      by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrel.x26Eq,
      by rw [RegFile.get_set_same _ (by decide)]; rfl⟩⟩
    rw [RegFile.get_set_of_ne _ (fun h => by subst h; exact absurd hr (by decide))]
    exact hrel.regsEq r hr

/-- Helper: finalize a pure register-writing step (`isRv32eScratchReg rd`, unchanged `shared`). -/
private theorem finalize_reg_step_scratch
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {evalRegs : RegFile 32} {ks ks' : Kraken.RISCV.MachineState 32} (op : Operation)
    (rd : Reg) (v nextPc : BitVec 32)
    (hnf : isFenceOp op = false)
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hrd_sc : isRv32eScratchReg rd = true) (hnp_even : nextPc.getLsbD 0 = false)
    (hks' : ks' = ⟨{ ks.data with regs := ks.data.regs.set rd v },
                    Int64.ofBitVec (nextPc.zeroExtend 64)⟩) :
    let rd? := if rd == .x0 then none else some rd
    let wbVal? := Option.map
      (fun r => if isFenceOp op then 0#32 else (evalRegs.set rd v).get r) rd?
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
    res.2.2 = StepStatus.stepped ∧ SharedFrame cid shared res.2.1 ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    BioKrakenRelScratch cid img baseAddr res.1 res.2.1 ks' := by
  subst hks'
  have ⟨hsh, hdw⟩ := applyDeviceWrite_scratch_rel v nextPc hrel hrd_sc hnp_even
  dsimp only
  simp only [hnf, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : rd = .x0
  · subst h0
    simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, Option.map_none]
    exact ⟨trivial, SharedFrame.refl _ _, fun _ => trivial, bioOffDmemPreserved_refl _ _ _, hdw⟩
  · have hne : (rd == .x0) = false := reg_beq_x0_false h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      RegFile.get_set_same _ h0 v, checkWriteBlock_scratch shared env hrd_sc]
    rw [hsh]
    exact ⟨trivial, SharedFrame.refl _ _, fun _ => trivial, bioOffDmemPreserved_refl _ _ _, hdw⟩

/-- Helper: finalize a non-register-writing step (branches, `FENCE`) with unchanged `shared`. -/
private theorem finalize_noreg_step_scratch
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks ks' : Kraken.RISCV.MachineState 32} (nextPc : BitVec 32)
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hnp_even : nextPc.getLsbD 0 = false)
    (hks' : ks' = ⟨ks.data, Int64.ofBitVec (nextPc.zeroExtend 64)⟩) :
    let res := ({ core with pc := nextPc }, shared, StepStatus.stepped)
    res.2.2 = .stepped ∧ SharedFrame cid shared res.2.1 ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    BioKrakenRelScratch cid img baseAddr res.1 res.2.1 ks' := by
  subst hks'
  exact ⟨rfl, SharedFrame.refl _ _, fun _ => Iff.rfl, bioOffDmemPreserved_refl _ _ _,
    ⟨⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, hrel.regsEq, hrel.memEq,
      hrel.memDom, hrel.codeEq, hrel.codeDisj⟩, hrel.x26Eq, hrel.x27Eq⟩⟩

/-- Helper: finalize a memory store step (`SB`, `SH`, `SW`) into `BioKrakenRelScratch`. -/
private theorem finalize_store_step_scratch
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks ks' : Kraken.RISCV.MachineState 32} {addr wdata nextPc : BitVec 32} {wstrb : BitVec 4}
    {n m : Nat} (hm : m = 8 * n) (hn0 : 0 < n) (hn32 : n ≤ 2 ^ 32)
    {v : BitVec m} {i0 : Int}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hnp_even : nextPc.getLsbD 0 = false)
    (hload : Mem.loadInt ks.data.dmem addr n = some i0)
    (hbyte : ∀ a, isFlatBioAddr shared.filter a →
      bioReadByte cid (bioWriteMasked cid shared addr wdata wstrb) a =
        if (a - addr).toNat < n then v.extractLsb' (8 * (a - addr).toNat) 8
        else bioReadByte cid shared a)
    (hks' : ks' = ⟨{ ks.data with dmem := Mem.storeInt ks.data.dmem addr n v.toInt },
                    Int64.ofBitVec (nextPc.zeroExtend 64)⟩) :
    let sh' := bioWriteMasked cid shared addr wdata wstrb
    SharedFrame cid shared sh' ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared sh' ∧
    BioKrakenRelScratch cid img baseAddr { core with pc := nextPc } sh' ks' := by
  subst hks'
  have ⟨hmEq, hmDom, hcEq, hcDisj, hfr, hdom, hoff⟩ :=
    store_masked_preserves_rel hm hn0 hn32 hload hrel.memEq hrel.memDom hrel.codeEq
      hrel.codeDisj hbyte
  exact ⟨hfr, hdom, hoff,
    ⟨⟨hrel.notTrapped, hrel.noPending, hnp_even, rfl, hrel.regsEq, hmEq, hmDom, hcEq, hcDisj⟩,
     hrel.x26Eq, hrel.x27Eq⟩⟩

/-- Datapath simulation for pure RV32E+C+Zmmul+`{x26, x27}` instructions: relates
`stepCoreCleanOp` to `effectsReach ks' (execDecoded Config.rv32imc ks sz ins .done)`. -/
private theorem stepCoreCleanOp_simulates_execDecoded_scratch
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks ks' : Kraken.RISCV.MachineState 32} {sz : Nat} {ins : Instr}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hsz : sz = 2 ∨ sz = 4)
    (hsup : isBioSupportedOp ins.op = true)
    (hpure : opUsesOnlyRv32eScratchRegs ins.op = true)
    (hr : effectsReach ks' (execDecoded Config.rv32imc ks sz ins .done)) :
    let res := stepCoreCleanOp cid core shared env ins.op sz
    res.2.2 = .stepped ∧ SharedFrame cid shared res.2.1 ∧
    (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    BioKrakenRelScratch cid img baseAddr res.1 res.2.1 ks' := by
  obtain ⟨hmask, hev, _, hrd_sc, _, _⟩ := opUsesOnlyRv32eScratchRegs_arch_zero hpure
  have hpc_and : core.pc &&& ~~~1#32 = core.pc := and_not_one_eq_self hrel.pcEven
  have hnext_even : (core.pc + BitVec.ofNat 32 sz).getLsbD 0 = false :=
    pc_add_sz_even hrel.pcEven hsz
  have hnext_and : (core.pc + BitVec.ofNat 32 sz) &&& ~~~1#32 = core.pc + BitVec.ofNat 32 sz :=
    and_not_one_eq_self hnext_even
  have hks_pc_sw : ks.pc.toBitVec.setWidth 32 = core.pc := by
    rw [hrel.pcEq]; exact int64_setWidth32_of_zeroExtend core.pc
  have hrb : checkArchReadBlock core shared ins.op = none := by
    unfold checkArchReadBlock; rw [hmask, hev]; rfl
  unfold stepCoreCleanOp; rw [hrb, hmask, show popMaskedFifos shared 0#4 = shared from rfl, hpc_and]
  dsimp only; unfold execDecoded at hr; rw [hks_pc_sw] at hr
  unfold execBioDatapathOp; rw [hnext_and, ← hrel.pcEq]
  dsimp only [Instr.interp, Directive.interp] at hr ⊢
  rcases ins with ⟨op⟩
  dsimp only at hsup hpure hrd_sc hr ⊢
  have hs1_eq : ∀ r, (opSrcRegs op).1 = some r →
      (archEvalRegs cid core shared env op).get r = ks.data.regs.get r :=
    fun _ hs => archEvalRegs_get_src1 hrel hpure hs
  have hs2_eq : ∀ r, (opSrcRegs op).2 = some r →
      (archEvalRegs cid core shared env op).get r = ks.data.regs.get r :=
    fun _ hs => archEvalRegs_get_src2 hrel hpure hs
  have hrd_sc_of : ∀ (rd : Reg),
      (if rd == .x0 then none else some rd) = opArchRd op → isRv32eScratchReg rd = true := by
    intro rd heq
    by_cases h0 : rd = .x0
    · subst h0; decide
    · exact hrd_sc rd (by rw [← heq, reg_beq_x0_false h0]; rfl)
  cases op with
  | LUI rd _ | AUIPC rd _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    rw [int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | JAL rd target =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits, Config.ialign, Config.rv32imc] at hr ⊢
    simp only [↓reduceIte] at hr; rw [effectsReach_ite] at hr
    split at hr
    · rename_i hmod; dsimp only [effectsReach] at hr
      have htgt_even := even_of_mod_two_eq_zero _ hmod
      simp only [and_not_one_eq_self htgt_even, int64_setWidth32_of_zeroExtend] at hr ⊢
      exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) htgt_even hr
    · exact hr.elim
  | JALR rd rs1 offset =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits, Config.ialign, Config.rv32imc] at hr ⊢
    rw [hs1_eq rs1 rfl]; simp only [↓reduceIte] at hr; rw [effectsReach_ite] at hr
    split at hr
    · rename_i hmod; dsimp only [effectsReach] at hr
      have htgt_even := even_of_mod_two_eq_zero _ hmod
      simp only [int64_setWidth32_of_zeroExtend, and_not_one_idem] at hr htgt_even ⊢
      exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) htgt_even hr
    · exact hr.elim
  | BEQ rs1 rs2 target | BNE rs1 rs2 target | BLT rs1 rs2 target
  | BGE rs1 rs2 target | BLTU rs1 rs2 target | BGEU rs1 rs2 target =>
    dsimp only [Operation.interp, opArchRd, bioDestReg, Config.bits, Xlen.bits,
      Config.ialign, Config.rv32imc, effectsReach, evalBioEffects] at hr ⊢
    simp only [hs1_eq rs1 rfl, hs2_eq rs2 rfl]; simp only [↓reduceIte] at hr
    rw [effectsReach_ite] at hr
    split at hr
    · rename_i hcond; simp only [hcond, ↓reduceIte]; rw [effectsReach_ite] at hr
      split at hr
      · rename_i hmod; dsimp only [effectsReach, evalBioEffects] at hr ⊢
        have htgt_even := even_of_mod_two_eq_zero _ hmod
        rw [and_not_one_eq_self htgt_even, int64_setWidth32_of_zeroExtend,
            and_not_one_eq_self htgt_even]
        exact finalize_noreg_step_scratch _ hrel htgt_even hr
      · exact hr.elim
    · rename_i hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      dsimp only [effectsReach, evalBioEffects] at hr ⊢
      rw [int64_setWidth32_of_zeroExtend, hnext_and]
      exact finalize_noreg_step_scratch _ hrel hnext_even hr
  | ADDI rd rs1 _ | SLTI rd rs1 _ | SLTIU rd rs1 _ | XORI rd rs1 _ | ORI rd rs1 _ | ANDI rd rs1 _ =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    rw [hs1_eq rs1 rfl, int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | SLLI rd rs1 shamt | SRLI rd rs1 shamt | SRAI rd rs1 shamt =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    by_cases hsh : shamt < 32
    · simp only [hsh, decide_true] at hr ⊢; dsimp only [evalBioEffects, effectsReach] at hr ⊢
      rw [hs1_eq rs1 rfl, int64_setWidth32_of_zeroExtend, hnext_and]
      exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
    · simp only [hsh, decide_false] at hr; exact hr.elim
  | ADD rd rs1 rs2 | SUB rd rs1 rs2 | SLL rd rs1 rs2 | SLT rd rs1 rs2 | SLTU rd rs1 rs2
  | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2 | OR rd rs1 rs2 | AND rd rs1 rs2
  | MUL rd rs1 rs2 | MULH rd rs1 rs2 | MULHSU rd rs1 rs2 | MULHU rd rs1 rs2 =>
    dsimp only [Operation.interp, MachineData.setReg, evalBioEffects, effectsReach,
      opArchRd, bioDestReg, Config.bits, Xlen.bits] at hr ⊢
    rw [hs1_eq rs1 rfl, hs2_eq rs2 rfl, int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | FENCE _ _ =>
    dsimp only [Operation.interp, evalBioEffects, effectsReach, opArchRd,
      Config.bits, Xlen.bits] at hr ⊢
    rw [int64_setWidth32_of_zeroExtend, hnext_and]
    exact finalize_noreg_step_scratch _ hrel hnext_even hr
  | LB rd src | LBU rd src =>
    dsimp only [Operation.interp, MachineData.load, MemExpr.eval, MachineData.setReg,
      isAligned, MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    rw [effectsReach_require_read] at hr
    rw [hs1_eq src.base rfl, evalBioEffects_require_read]
    cases hld : Mem.loadInt ks.data.dmem _ 1 with
    | none => rw [hld] at hr; exact hr.elim
    | some _ =>
      rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
      dsimp only [evalBioEffects, effectsReach] at hr ⊢; simp only [beq_self_eq_true, ↓reduceIte]
      rw [load_agree_W8 hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
      exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | LH rd src =>
    dsimp only [Operation.interp, MachineData.load, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        src.eval (archEvalRegs cid core shared env (.LH rd src)) p = src.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hs1_eq src.base rfl]
    simp only [hme]; rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna; have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_read] at hr; rw [evalBioEffects_require_read]
      cases hld : Mem.loadInt ks.data.dmem _ 2 with
      | none => rw [hld] at hr; exact hr.elim
      | some _ =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (16 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte]
        rw [load_agree_W16 hal hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
        exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | LHU rd src =>
    dsimp only [Operation.interp, MachineData.load, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        src.eval (archEvalRegs cid core shared env (.LHU rd src)) p = src.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hs1_eq src.base rfl]
    simp only [hme]; rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna; have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_read] at hr; rw [evalBioEffects_require_read]
      cases hld : Mem.loadInt ks.data.dmem _ 2 with
      | none => rw [hld] at hr; exact hr.elim
      | some _ =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (16 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte]
        rw [load_agree_W16 hal hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
        exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | LW rd src =>
    dsimp only [Operation.interp, MachineData.load, MachineData.setReg,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        src.eval (archEvalRegs cid core shared env (.LW rd src)) p = src.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hs1_eq src.base rfl]
    simp only [hme]; rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna; have hal := of_not_neg_bool hna
      simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [effectsReach_require_read] at hr; rw [evalBioEffects_require_read]
      cases hld : Mem.loadInt ks.data.dmem _ 4 with
      | none => rw [hld] at hr; exact hr.elim
      | some _ =>
        rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
        dsimp only [evalBioEffects, effectsReach] at hr ⊢
        simp only [show (32 == 8) = false from rfl, show (32 == 16) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [load_agree_W32 hal hrel.memEq hld, int64_setWidth32_of_zeroExtend, hnext_and]
        exact finalize_reg_step_scratch _ rd _ _ rfl hrel (hrd_sc_of rd rfl) hnext_even hr
  | SB rs2 dst =>
    dsimp only [Operation.interp, MachineData.store, MemExpr.eval, isAligned,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    rw [effectsReach_require_write] at hr
    rw [hs1_eq dst.base rfl, hs2_eq rs2 rfl, evalBioEffects_require_write]
    cases hld : Mem.loadInt ks.data.dmem _ 1 with
    | none => rw [hld] at hr; exact hr.elim
    | some _ =>
      rw [hld] at hr; rw [mem_loadInt_empty_none _ (by omega)]
      dsimp only [evalBioEffects, effectsReach] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.setWidth_eq]
      rw [int64_setWidth32_of_zeroExtend, hnext_and]
      have ha := store_sub_byte hld (k := 0) (by omega)
      rw [BitVec.add_zero] at ha
      exact ⟨trivial, finalize_store_step_scratch (n := 1) (m := 8) rfl (by omega) (by decide)
        hrel hnext_even hld (fun a hfa => bioWriteByte_readByte _ (hrel.memDom _ ha) hfa) hr⟩
  | SH rs2 dst =>
    dsimp only [Operation.interp, MachineData.store,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        dst.eval (archEvalRegs cid core shared env (.SH rs2 dst)) p = dst.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hs1_eq dst.base rfl]
    simp only [hme, hs2_eq rs2 rfl]; rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna; have hal := of_not_neg_bool hna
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
        have ha := store_sub_byte hld (k := 0) (by omega)
        rw [BitVec.add_zero] at ha
        exact ⟨trivial, finalize_store_step_scratch (n := 2) (m := 16) rfl (by omega) (by decide)
          hrel hnext_even hld (fun a hfa => bioWriteHalf_readByte _ hal (hrel.memDom _ ha) hfa) hr⟩
  | SW rs2 dst =>
    dsimp only [Operation.interp, MachineData.store,
      MemWidth.bytes, MemWidth.bits, opArchRd, bioDestReg,
      Config.bits, Xlen.bits, effectsReach, evalBioEffects] at hr ⊢
    have hme : ∀ [Kraken.Labels] (p : Std.Rco Int64),
        dst.eval (archEvalRegs cid core shared env (.SW rs2 dst)) p = dst.eval ks.data.regs p := by
      intro _ _; unfold MemExpr.eval; rw [hs1_eq dst.base rfl]
    simp only [hme, hs2_eq rs2 rfl]; rw [effectsReach_ite] at hr
    split at hr
    · exact hr.elim
    · rename_i hna; have hal := of_not_neg_bool hna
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
        have ha := store_sub_byte hld (k := 0) (by omega)
        rw [BitVec.add_zero] at ha
        exact ⟨trivial, finalize_store_step_scratch (n := 4) (m := 32) rfl (by omega) (by decide)
          hrel hnext_even hld
          (fun a hfa => bioWriteWord32_readByte _ hal (hrel.memDom _ ha) hfa) hr⟩
  | _ => cases hsup

private theorem bioFetchHalf_eq_readU16LE {cid : CoreId} {shared : BioSharedState}
    {img : ByteArray} {baseAddr pc : BitVec 32}
    (heven : pc.getLsbD 0 = false) (hcode : bioCodeMatchesImage cid shared img baseAddr)
    (hle : baseAddr.toNat ≤ pc.toNat) (h2 : pc.toNat - baseAddr.toNat + 2 ≤ img.size) :
    bioFetchHalf cid shared pc = readU16LE img (pc.toNat - baseAddr.toNat) := by
  have hbo := hcode.1; let off := pc.toNat - baseAddr.toNat
  have hpc : ∀ k < 2, baseAddr + BitVec.ofNat 32 (off + k) = pc + BitVec.ofNat 32 k :=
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
  have hpc : ∀ k < 4, baseAddr + BitVec.ofNat 32 (off + k) = pc + BitVec.ofNat 32 k :=
    fun k hk => BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hpc0 : baseAddr + BitVec.ofNat 32 off = pc := by simpa using hpc 0 (by omega)
  unfold readU32LE
  conv => lhs; rw [bioFetchWord32_eq_bytes cid shared pc heven, ← hpc 3 (by omega),
    ← hpc 2 (by omega), ← hpc 1 (by omega), ← hpc0,
    hcode.2.2 off (by omega), hcode.2.2 (off + 1) (by omega),
    hcode.2.2 (off + 2) (by omega), hcode.2.2 (off + 3) (by omega)]

private theorem bioDecode_ignores_full32_when_rvc {lo16 : BitVec 16} {f1 f2 : BitVec 32}
    (hrvc : (lo16.extractLsb' 0 2 == 3#2) = false) :
    bioDecode lo16 f1 = bioDecode lo16 f2 := by
  unfold bioDecode; simp [hrvc]

/-- **1-Step Scratch-GPR `Kraken.RISCV.stepB` Embedding (`stepCore_simulates_byteStep1_scratch`):**
Simulates one `byteStep1 Config.rv32imc` transition via `stepCore` for errata-free instructions
using `{x0..x15, x26, x27}`, preserving all shared BIO device state (`fifos`, `gpio`, `eventBits`,
`fifoEvents`, `filter`, `irqCfg`, other cores' `imems`), `bioOffDmemPreserved`, `dmem` domain
invariance, and `BioKrakenRelScratch` (tracking `x26 = gpioMask` and `x27 = eventMask`). -/
theorem stepCore_simulates_byteStep1_scratch
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState} {env : BioCoreEnv}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hbio : match bioDecode (bioFetchHalf cid shared core.pc)
                            (bioFetchWord32 cid shared core.pc) with
            | some d => isPureRv32eScratchBioInstr d = true
            | none   => False) :
    let res := stepCore cid core shared env
    res.2.2 = .stepped ∧
    res.2.1.fifos = shared.fifos ∧ res.2.1.gpio = shared.gpio ∧
    res.2.1.eventBits = shared.eventBits ∧ res.2.1.fifoEvents = shared.fifoEvents ∧
    res.2.1.filter = shared.filter ∧ res.2.1.irqCfg = shared.irqCfg ∧
    (∀ c' : CoreId, c' ≠ cid → res.2.1.imems.get c' = shared.imems.get c') ∧
    bioOffDmemPreserved cid ks.data.dmem shared res.2.1 ∧
    ∃ ks', (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks.data.dmem) ∧
      BioKrakenRelScratch cid img baseAddr res.1 res.2.1 ks' ∧ Q ks' := by
  obtain ⟨ks', hr, hQ⟩ := byteStepRel_exists hstep
  obtain ⟨sz, ins, hfd, hsz, hexec⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_of_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  cases hdec : bioDecode (bioFetchHalf cid shared core.pc)
                         (bioFetchWord32 cid shared core.pc) with
  | none => rw [hdec] at hbio; exact hbio.elim
  | some d =>
    rw [hdec] at hbio
    have ⟨hwf, hpureOp⟩ := (Bool.and_eq_true _ _).mp hbio
    have hmatch : d.size = sz ∧ d.instr = ins := by
      unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
      split at hfd
      · split at hfd
        · rename_i _ h2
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
                simp only [Option.some.injEq, Prod.mk.injEq] at hfd; rcases hfd with ⟨rfl, rfl⟩
                cases hsup0 : isBioSupportedOp ins0.op <;> rw [hsup0] at hdec
                · cases hdec
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hdec; subst hdec; exact ⟨rfl, rfl⟩
            · cases hfd
          · rw [ite_eq_right h32] at hfd; dsimp only [Config.rv32imc] at hfd
            unfold bioDecode at hdec; rw [hlo, ite_eq_right h32] at hdec
            cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
            | none => rw [hd16] at hfd; cases hfd
            | some ins0 =>
              rw [hd16] at hfd hdec; dsimp only at hfd hdec
              simp only [Option.some.injEq, Prod.mk.injEq] at hfd; rcases hfd with ⟨rfl, rfl⟩
              cases hsup0 : isBioSupportedOp ins0.op <;> rw [hsup0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hdec; subst hdec; exact ⟨rfl, rfl⟩
        · cases hfd
      · cases hfd
    have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
    have hclean := stepCore_eq_clean_of_wellFormed cid core shared env
      hrel.notTrapped hrel.noPending (by rwa [and_not_one_eq_self hrel.pcEven]) hwf
    rw [hmatch.1, hmatch.2] at hclean; rw [hmatch.2] at hsup hpureOp
    have ⟨hst, hfr, hdom, hoff, hrel'⟩ :=
      stepCoreCleanOp_simulates_execDecoded_scratch (env := env) hrel hsz hsup hpureOp hexec
    dsimp only; rw [hclean]
    exact ⟨hst, hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
      hfr.2.2.2.2.2.2, hoff, ⟨ks', hdom, hrel', hQ⟩⟩

/-! ## 6. Multi-Step `Eventually` Lifters (`bioCore_runs_of_kraken_scratch_eventually*`) -/

private theorem bioImagePureRv32eScratch_implies_hbio
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32imc img baseAddr ks Q)
    (hpure : BioImagePureRv32eScratch img baseAddr) :
    match bioDecode (bioFetchHalf cid shared core.pc)
                    (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨_, _, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_of_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
  have hin' : pcInImage baseAddr img.size (Int64.ofBitVec (core.pc.zeroExtend 64)) := by
    rwa [← hrel.pcEq]
  unfold fetchDecode at hfd; simp only [hin, ↓reduceIte, hpcNat] at hfd
  split at hfd
  · split at hfd
    · rename_i _ h2
      have himg := hpure core.pc hrel.pcEven hin' h2
      have hlo := bioFetchHalf_eq_readU16LE hrel.pcEven hrel.codeEq hle h2
      by_cases h32 :
          ((readU16LE img (core.pc.toNat - baseAddr.toNat)).extractLsb' 0 2 == 3#2) = true
      · rw [ite_eq_left h32] at hfd himg; split at hfd
        · rename_i h4
          have hw32 := bioFetchWord32_eq_readU32LE hrel.pcEven hrel.codeEq hle h4
          cases hd32 : decode32 .RV32 (readU32LE img (core.pc.toNat - baseAddr.toNat)) with
          | none => rw [hd32] at hfd; cases hfd
          | some _ => rw [hlo, hw32]; exact himg h4 (by rw [hd32]; rfl)
        · cases hfd
      · rw [ite_eq_right h32] at hfd himg; dsimp only [Config.rv32imc] at hfd
        cases hd16 : decode16 .RV32 (readU16LE img (core.pc.toNat - baseAddr.toNat)) with
        | none => rw [hd16] at hfd; cases hfd
        | some _ =>
          rw [hlo, bioDecode_ignores_full32_when_rvc (Bool.eq_false_iff.mpr h32)]
          exact himg (by rw [hd16]; rfl)
    · cases hfd
  · cases hfd

private theorem bioCore_runs_of_kraken_scratch_aux
    {stepFn : Kraken.RISCV.MachineState 32 → (Kraken.RISCV.MachineState 32 → Prop) → Prop}
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hstepC : ∀ ks Q, pcInImage baseAddr img.size ks.pc → stepFn ks Q →
      byteStep1 Config.rv32imc img baseAddr ks Q)
    (hout : ∀ ks Q, ¬pcInImage baseAddr img.size ks.pc → stepFn ks Q → Q ks)
    (hcert : ∀ core sh ks Q, BioKrakenRelScratch cid img baseAddr core sh ks →
      pcInImage baseAddr img.size ks.pc → stepFn ks Q →
      match bioDecode (bioFetchHalf cid sh core.pc) (bioFetchWord32 cid sh core.pc) with
      | some d => isPureRv32eScratchBioInstr d = true | none => False)
    (hev : Eventually stepFn (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      SharedFrame cid shared₀ shared' := by
  induction hev generalizing core₀ shared₀ with
  | done ks hp =>
    exact ⟨0, core₀, shared₀, ks,
      (fun envs hlen => by cases envs with | nil => rfl | cons _ _ => cases hlen),
      .zero core₀ shared₀, hrel₀, hp.1, hp.2, fun _ => Iff.rfl, bioOffDmemPreserved_refl _ _ _,
      SharedFrame.refl _ _⟩
  | step ks midP hstep _ ih =>
    by_cases hin : pcInImage baseAddr img.size ks.pc
    · have hbio := hcert core₀ shared₀ ks midP hrel₀ hin hstep
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin
        (hstepC _ _ hin hstep) hbio
      rcases hstep_res : stepCore cid core₀ shared₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim; rw [hstep_res] at hsim
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, him, hoff,
        ks1, hdom1, hrel1, hmid1⟩
      have hfr1 : SharedFrame cid shared₀ sh1 := ⟨hfif, hgp, hevb, hfev, hflt, hirq, him⟩
      have hirr : ∀ env, stepCore cid core₀ shared₀ env = (c1, sh1, .stepped) := fun env => by
        rw [← hstep_res]
        cases hdec : bioDecode (bioFetchHalf cid shared₀ core₀.pc)
            (bioFetchWord32 cid shared₀ core₀.pc) with
        | none => rw [hdec] at hbio; exact hbio.elim
        | some d =>
          rw [hdec] at hbio
          exact stepCore_env_irrelevant_of_pureRv32eScratch cid core₀ shared₀ env {}
            hrel₀.notTrapped hrel₀.noPending (by rwa [and_not_one_eq_self hrel₀.pcEven]) hbio
      obtain ⟨n, core', shared', ks', hrun, hsteps, hrel', hpc', hP', hdom', hoff', hfr'⟩ :=
        ih ks1 hmid1 hrel1
      refine ⟨n + 1, core', shared', ks', fun envs hlen => ?_, .step {} hstep_res hsteps, hrel',
        hpc', hP', fun a => (hdom' a).trans (hdom1 a),
        bioOffDmemPreserved_trans hdom1 hflt hoff hoff', hfr1.trans hfr'⟩
      cases envs with
      | nil => cases hlen
      | cons e rest => simp only [bioCoreRunEnvs, hirr e]; exact hrun rest (Nat.succ.inj hlen)
    · exact ih ks (hout ks midP hin hstep) hrel₀

/-- **Arbitrary-Environment Scratch-GPR `Eventually` Lift
(`bioCore_runs_of_kraken_scratch_eventually_anyEnv`):**
Lifts any terminating `Eventually (byteStep1 Config.rv32imc img baseAddr)` proof over
`BioImagePureRv32eScratch` to `bioCoreRunEnvs` for **ANY** per-step environment trace `envs`
of length `n`, framing all shared BIO device state and `bioOffDmemPreserved` while tracking
`x0..x15`, `x26` (`gpioMask`), and `x27` (`eventMask`) via `BioKrakenRelScratch`. -/
theorem bioCore_runs_of_kraken_scratch_eventually_anyEnv
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') :=
  bioCore_runs_of_kraken_scratch_aux hrel₀ (fun _ _ _ h => h)
    (fun _ _ hin h => by
      unfold byteStep1 stepB at h; simp only [hin, ↓reduceIte, Kraken.Effects.All] at h; exact h)
    (fun _ _ _ _ hr hin hs => bioImagePureRv32eScratch_implies_hbio hr hin hs hpure) hev

/-- **Multi-Step Scratch-GPR `Eventually` Lift (`bioCore_runs_of_kraken_scratch_eventually`):**
Clean projection of `bioCore_runs_of_kraken_scratch_eventually_anyEnv`. -/
theorem bioCore_runs_of_kraken_scratch_eventually
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hpure : BioImagePureRv32eScratch img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32imc img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  obtain ⟨n, c', sh', ks', _, hst, hrel', hpc', hP', _, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
    bioCore_runs_of_kraken_scratch_eventually_anyEnv hrel₀ hpure hev
  exact ⟨n, c', sh', ks', hst, hrel', hpc', hP', h1, h2, h3, h4, h5, h6, h7⟩

private theorem rv32im_sub_rv32imc : Config.rv32im.SubConfig Config.rv32imc :=
  ⟨rfl, fun _ => rfl, (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

private theorem bioImagePureRv32e32Scratch_implies_hbio
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {shared : BioSharedState}
    {ks : Kraken.RISCV.MachineState 32} {Q : Kraken.RISCV.MachineState 32 → Prop}
    (hrel : BioKrakenRelScratch cid img baseAddr core shared ks)
    (hin : pcInImage baseAddr img.size ks.pc)
    (hstep : byteStep1 Config.rv32im img baseAddr ks Q)
    (hpure32 : BioImagePureRv32e32Scratch img baseAddr) :
    match bioDecode (bioFetchHalf cid shared core.pc)
                    (bioFetchWord32 cid shared core.pc) with
    | some d => isPureRv32eScratchBioInstr d = true
    | none   => False := by
  obtain ⟨ks', hr, _⟩ := byteStepRel_exists hstep
  obtain ⟨_, _, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by
    rw [hrel.pcEq]; exact int64_toUInt64_toNat_of_zeroExtend core.pc
  have hle : baseAddr.toNat ≤ core.pc.toNat := by have := hin.2.1; rwa [hpcNat] at this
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

/-- **4-Byte-Aligned Arbitrary-Env Scratch-GPR `RV32IM` Lift
(`bioCore_runs_of_kraken_rv32im_scratch_eventually_anyEnv`):**
Lifts any `Eventually (byteStep1 Config.rv32im img baseAddr)` proof under
`BioImagePureRv32e32Scratch` for ANY `envs : List BioCoreEnv` of length `n`. -/
theorem bioCore_runs_of_kraken_rv32im_scratch_eventually_anyEnv
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hpure32 : BioImagePureRv32e32Scratch img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32im img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      (∀ a : BitVec 32, a ∈ ks'.data.dmem ↔ a ∈ ks₀.data.dmem) ∧
      bioOffDmemPreserved cid ks₀.data.dmem shared₀ shared' ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') :=
  bioCore_runs_of_kraken_scratch_aux hrel₀
    (fun _ _ _ h => byteStep1_mono_config rv32im_sub_rv32imc h)
    (fun _ _ hin h => by
      unfold byteStep1 stepB at h; simp only [hin, ↓reduceIte, Kraken.Effects.All] at h; exact h)
    (fun _ _ _ _ hr hin hs => bioImagePureRv32e32Scratch_implies_hbio hr hin hs hpure32) hev

/-- **4-Byte-Aligned Scratch-GPR `RV32IM` `Eventually` Lift
(`bioCore_runs_of_kraken_rv32im_scratch_eventually`):**
Clean projection of `bioCore_runs_of_kraken_rv32im_scratch_eventually_anyEnv`. -/
theorem bioCore_runs_of_kraken_rv32im_scratch_eventually
    {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32} {ra : Int64}
    {core₀ : BioCoreState} {shared₀ : BioSharedState}
    {ks₀ : Kraken.RISCV.MachineState 32} {P : Kraken.RISCV.MachineState 32 → Prop}
    (hrel₀ : BioKrakenRelScratch cid img baseAddr core₀ shared₀ ks₀)
    (hpure32 : BioImagePureRv32e32Scratch img baseAddr)
    (hev : Eventually (byteStep1 Config.rv32im img baseAddr)
             (fun ks => ks.pc = ra ∧ P ks) ks₀) :
    ∃ n core' shared' ks',
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      BioKrakenRelScratch cid img baseAddr core' shared' ks' ∧ ks'.pc = ra ∧ P ks' ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  obtain ⟨n, c', sh', ks', _, hst, hrel', hpc', hP', _, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
    bioCore_runs_of_kraken_rv32im_scratch_eventually_anyEnv hrel₀ hpure32 hev
  exact ⟨n, c', sh', ks', hst, hrel', hpc', hP', h1, h2, h3, h4, h5, h6, h7⟩

/-! ## 7. Concrete Symbolic Non-Vacuity Witness (`mv x26, a0; mv x27, a1; add a2, x26, x27`) -/

/-- 3-instruction mixed RV32IMC scratch-GPR routine:
- `0x00`: `c.mv x26, a0` (`ADD x26, x0, a0`, 16-bit RV32C writing `core.gpioMask`)
- `0x02`: `c.mv x27, a1` (`ADD x27, x0, a1`, 16-bit RV32C writing `core.eventMask`)
- `0x04`: `add  a2, x26, x27` (32-bit RV32I reading both `x26` and `x27`) -/
@[expose] def bioScratchDemoHalfwords : List (BitVec 16) :=
  [ cMv .x26 .a0
  , cMv .x27 .a1 ] ++
  wordToHalfwords (encR 0#7 (Reg.toBitVec5 .x27) (Reg.toBitVec5 .x26) 0#3 (Reg.toBitVec5 .a2) opReg)

/-- Byte image of `bioScratchDemoHalfwords` (8 bytes at `baseAddr = 0#32`). -/
@[expose] def bioScratchDemoImg : ByteArray :=
  bioHalfwordsToBytes bioScratchDemoHalfwords

private theorem bioScratchDemoImg_pure : BioImagePureRv32eScratch bioScratchDemoImg 0#32 :=
  bioImagePureRv32eScratch_of_check rfl (by decide)

/-- **Non-Vacuity Witness (`bio_scratch_x26_x27_witness`):**
For ANY symbolic inputs `a b : BitVec 32`, ANY core `cid`, ANY initial `core₀` at `pc = 0` with
`a0 = a`, `a1 = b`, and ANY `shared₀` carrying `bioScratchDemoImg` at `0x0`, lifting the
`Kraken.RISCV.Eventually (byteStep1 Config.rv32imc ...)` execution of
`c.mv x26, a0; c.mv x27, a1; add a2, x26, x27` via `stepCore_simulates_byteStep1_scratch`
(through `bioCore_runs_of_kraken_scratch_eventually_anyEnv`) produces a finite `BioCoreSteps`
and arbitrary-environment `bioCoreRunEnvs` execution updating `gpioMask := a`, `eventMask := b`,
and `a2 := a + b` while preserving ALL shared BIO device state. -/
theorem bio_scratch_x26_x27_witness (cid : CoreId) (a b : BitVec 32)
    (core₀ : BioCoreState) (shared₀ : BioSharedState)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0#32)
    (ha0 : core₀.regs.X10 = a) (ha1 : core₀.regs.X11 = b)
    (hcode : bioCodeMatchesImage cid shared₀ bioScratchDemoImg 0#32) :
    ∃ n core' shared',
      (∀ envs : List BioCoreEnv, envs.length = n →
        bioCoreRunEnvs cid core₀ shared₀ envs = (core', shared')) ∧
      BioCoreSteps cid n core₀ shared₀ core' shared' ∧
      core'.pc = 8#32 ∧
      core'.gpioMask = a ∧
      core'.eventMask = b ∧
      core'.regs.get .a2 = a + b ∧
      shared'.fifos = shared₀.fifos ∧ shared'.gpio = shared₀.gpio ∧
      shared'.eventBits = shared₀.eventBits ∧ shared'.fifoEvents = shared₀.fifoEvents ∧
      shared'.filter = shared₀.filter ∧ shared'.irqCfg = shared₀.irqCfg ∧
      (∀ c' : CoreId, c' ≠ cid → shared'.imems.get c' = shared₀.imems.get c') := by
  let ks₀ : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 0⟩
  have hrel₀ : BioKrakenRelScratch cid bioScratchDemoImg 0#32 core₀ shared₀ ks₀ :=
    ⟨⟨hnt, hnp, by rw [hpc]; rfl, by rw [hpc]; rfl,
      fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      fun _ _ hg => by dsimp only [ks₀] at hg; simp [Std.ExtHashMap.get?_eq_getElem?] at hg,
      fun _ ha => by dsimp only [ks₀] at ha; simp at ha,
      hcode,
      fun _ ha => by dsimp only [ks₀] at ha; simp at ha⟩,
      core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  let ks1 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks₀.data with regs := ks₀.data.regs.set .x26 a }, Int64.ofNat 2⟩
  let ks2 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks1.data with regs := ks1.data.regs.set .x27 b }, Int64.ofNat 4⟩
  let ks3 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks2.data with regs := ks2.data.regs.set .a2 (a + b) }, Int64.ofNat 8⟩
  have hstep0 : byteStep1 Config.rv32imc bioScratchDemoImg 0#32 ks₀ (· = ks1) := by
    refine byteStep1_of_fetch16 rfl (show pcInImage 0#32 8 (Int64.ofNat 0) by decide)
      rfl (show (Int64.ofNat 0).toUInt64.toNat - (0#32).toNat + 2 ≤ 8 by decide)
      (show decode16 .RV32 (readU16LE bioScratchDemoImg 0) = some ⟨.ADD .x26 .x0 .a0⟩ by decide) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All, ks₀]
    have hga0 : core₀.toScratchRegFile.get .a0 = a := by
      rw [core₀.toScratchRegFile_get_lt16 (by decide)]; exact ha0
    rw [hga0, show core₀.toScratchRegFile.get .x0 = 0#32 from rfl, BitVec.zero_add]; rfl
  have hstep1 : byteStep1 Config.rv32imc bioScratchDemoImg 0#32 ks1 (· = ks2) := by
    refine byteStep1_of_fetch16 rfl (show pcInImage 0#32 8 (Int64.ofNat 2) by decide)
      (show (Int64.ofNat 2).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 2).toUInt64.toNat - (0#32).toNat + 2 ≤ 8 by decide)
      (show decode16 .RV32 (readU16LE bioScratchDemoImg 2) = some ⟨.ADD .x27 .x0 .a1⟩ by decide) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All, ks1, ks₀]
    have hga1 : (core₀.toScratchRegFile.set .x26 a).get .a1 = b := by
      rw [RegFile.get_set_of_ne _ (by decide), core₀.toScratchRegFile_get_lt16 (by decide)]
      exact ha1
    rw [hga1, show (core₀.toScratchRegFile.set .x26 a).get .x0 = 0#32 from rfl, BitVec.zero_add]
    rfl
  have hstep2 : byteStep1 Config.rv32imc bioScratchDemoImg 0#32 ks2 (· = ks3) := by
    refine byteStep1_of_fetch32 (show pcInImage 0#32 8 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (show (Int64.ofNat 4).toUInt64.toNat - (0#32).toNat + 4 ≤ 8 by decide)
      (show decode32 .RV32 (readU32LE bioScratchDemoImg 4) = some ⟨.ADD .a2 .x26 .x27⟩ by decide) ?_
    unfold execDecoded
    dsimp only [Instr.interp, Directive.interp, Operation.interp, MachineData.setReg,
      Kraken.Effects.All, ks2, ks1]
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide),
        RegFile.get_set_same _ (by decide)]; rfl
  have hev : Eventually (byteStep1 Config.rv32imc bioScratchDemoImg 0#32)
      (fun ks => ks.pc = Int64.ofNat 8 ∧ ks = ks3) ks₀ :=
    .step ks₀ _ hstep0 fun _ h1 => by
      subst h1; exact .step ks1 _ hstep1 fun _ h2 => by
        subst h2; exact .step ks2 _ hstep2 fun _ h3 => by subst h3; exact .done ks3 ⟨rfl, rfl⟩
  obtain ⟨n, core', shared', ks', hrun, hsteps, hrel', _, rfl, _, _,
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩ :=
    bioCore_runs_of_kraken_scratch_eventually_anyEnv hrel₀ bioScratchDemoImg_pure hev
  have hpc' : core'.pc = 8#32 := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [int64_setWidth32_of_zeroExtend] at h; exact h.symm
  have hx26' : core'.gpioMask = a := by
    have h := hrel'.x26Eq; dsimp only [ks3, ks2, ks1] at h
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)] at h; exact h.symm
  have hx27' : core'.eventMask = b := by
    have h := hrel'.x27Eq; dsimp only [ks3, ks2] at h
    rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)] at h; exact h.symm
  have ha2' : core'.regs.get .a2 = a + b := by
    have h := hrel'.regsEq .a2 (by decide); dsimp only [ks3] at h
    rw [RegFile.get_set_same _ (by decide)] at h; exact h.symm
  exact ⟨n, core', shared', hrun, hsteps, hpc', hx26', hx27', ha2',
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩

/-! ## 8. Axiom Hygiene Guards (`<= std3`) -/

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_env_irrelevant_of_pureRv32eScratch'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_env_irrelevant_of_pureRv32eScratch

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.stepCore_simulates_byteStep1_scratch'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepCore_simulates_byteStep1_scratch

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bioCore_runs_of_kraken_scratch_eventually_anyEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioCore_runs_of_kraken_scratch_eventually_anyEnv

/--
info:
'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bioCore_runs_of_kraken_rv32im_scratch_eventually_anyEnv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bioCore_runs_of_kraken_rv32im_scratch_eventually_anyEnv

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.bio_scratch_x26_x27_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bio_scratch_x26_x27_witness

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
