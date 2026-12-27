/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.FieldBasic
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.Ladder
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.SafeGcdDriver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreSliceBridge
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.StepEngine
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio.PicoPrecond
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.SafeGcdConvergence

/-!
# X25519 1-Core End-to-End Verification (`x25519_tput_1core_sg`)

Chains `_start → main → Ladder → SafeGcdDriver → push8_x18 → cycle_count → halt (0x089c)` on
`x25519_tput_1core_sg` (`3,856 B` `.text`, `0x0000..0x0F0F`, `240 B` stack) **unconditionally**
(plugging `SafeGcdConvergence.safeGcd590Assumptions_proved` with ZERO `SafeGcd590Assumptions`
or `StepPrecondStream` hypotheses):
1. Pure `BioIsa.stepCore` end-to-end refinement to `X25519.x25519Spec k u`.
2. Secret-independent timing-only constant-time theorem (`x25519_1core_constant_time`).
3. `BioSystemSteps` lift using **ONLY** `.coreStep 0 clk` (ZERO `.host _` events).
4. `Safely` safety + `LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination.
5. Unconditional Quartz `1,202`-FF `qPicoRv32` streaming RTL lift (`hPre` fully discharged!).
6. Concrete non-vacuity witness (`x25519_1core_init_exists`).

Zero `Kraken.RISCV.*` / `Kraken.Effects` / `BioKrakenRel*` types in any public theorem signature.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio

open LeanQbe.T.Native (littleEndian decodeBytesAux)
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32 (PicoRv32State)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Little-Endian 32-Byte ↔ 8-Word Conversion & Encoding Bijection -/

/-- Pack a little-endian byte list into 32-bit words (4 bytes per word). -/
def words8OfBytes : List UInt8 → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => bytesToWordLE b0 b1 b2 b3 :: words8OfBytes rest
  | _ => []

private theorem wordToBytesLE_bytesToWordLE (b0 b1 b2 b3 : UInt8) :
    wordToBytesLE (bytesToWordLE b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have := b0.toNat_lt
  have := b1.toNat_lt
  have := b2.toNat_lt
  have := b3.toNat_lt
  simp only [wordToBytesLE, bytesToWordLE, littleEndian, List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow]
    try omega)

private theorem words8OfBytes_len_roundtrip (n : Nat) :
    ∀ {bs : List UInt8}, bs.length = 4 * n →
      (words8OfBytes bs).length = n ∧ words32ToBytes (words8OfBytes bs) = bs := by
  induction n with
  | zero =>
    intro bs h
    cases bs with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at h
  | succ k ih =>
    intro bs h
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp at h
    · simp at h
      omega
    · simp at h
      omega
    · simp at h
      omega
    · obtain ⟨hl, hr⟩ := ih (bs := rest) (by simp at h; omega)
      exact ⟨congrArg Nat.succ hl, by
        rw [words8OfBytes, words32ToBytes, wordToBytesLE_bytesToWordLE, hr]; rfl⟩

theorem words8OfBytes_length {bs : List UInt8} (h : bs.length = 32) :
    (words8OfBytes bs).length = 8 :=
  (words8OfBytes_len_roundtrip 8 h).1

theorem limbs32Val_words8OfBytes {bs : List UInt8} (h : bs.length = 32) :
    limbs32Val (words8OfBytes bs) = littleEndian bs := by
  rw [← littleEndian_words32ToBytes, (words8OfBytes_len_roundtrip 8 h).2]

private theorem decodeBytesAux_length (x n : Nat) : (decodeBytesAux x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [decodeBytesAux, ih]

private theorem littleEndian_decodeBytesAux (n x : Nat) (hx : x < 2 ^ (8 * n)) :
    littleEndian (decodeBytesAux x n) = x := by
  induction n generalizing x with
  | zero =>
    simp [decodeBytesAux, littleEndian]
    omega
  | succ k ih =>
    simp only [decodeBytesAux, littleEndian]
    have hlt : x / 256 < 2 ^ (8 * k) := by
      have : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
        rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add]
      omega
    rw [ih (x / 256) hlt]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
      omega
    omega

private theorem limbs32Val_inj : ∀ {xs ys : List (BitVec 32)},
    xs.length = ys.length → limbs32Val xs = limbs32Val ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [limbs32Val] at heq
    have := x.isLt
    have := y.isLt
    rw [BitVec.eq_of_toNat_eq (show x.toNat = y.toNat by omega),
      limbs32Val_inj (Nat.succ.inj hlen) (by omega)]

theorem words8_eq_encodeUCoordinate {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < p25519) (hval : limbs32Val ws = x) :
    ws = words8OfBytes (encodeUCoordinate x) := by
  have heLen : (encodeUCoordinate x).length = 32 := decodeBytesAux_length _ 32
  have heVal : limbs32Val (words8OfBytes (encodeUCoordinate x)) = x := by
    rw [limbs32Val_words8OfBytes heLen, encodeUCoordinate, Nat.mod_eq_of_lt hx,
      littleEndian_decodeBytesAux 32 x (by unfold p25519 at hx; omega)]
  exact limbs32Val_inj (hlen.trans (words8OfBytes_length heLen).symm) (hval.trans heVal.symm)

/-! ## 2. Exact Constant-Time PC Traces & Epilogue (`0x088e..0x089c`) -/

def epilogueAfterClkPCs : List (BitVec 32) :=
  [0x088e#32, 0x0890#32, 0x0892#32, 0x0894#32, 0x0896#32, 0x0898#32] ++ push8X18PCs ++
  [0x089a#32]

def x25519PreHaltPCs : List (BitVec 32) :=
  startProloguePart1PCs ++ [0x0702#32] ++ ladderPart2PCs ++ safeGcdDriverPCs ++
  [0x088c#32] ++ epilogueAfterClkPCs

def x25519TotalPCs : List (BitVec 32) :=
  x25519PreHaltPCs ++ [0x089c#32]

def x25519PreHaltSteps : Nat := x25519PreHaltPCs.length
def x25519TotalSteps : Nat := x25519TotalPCs.length

private theorem list_len_app6 {α : Type} (a : List α) (e1 : α) (b c : List α) (e2 : α)
    (d : List α) :
    (a ++ [e1] ++ b ++ c ++ [e2] ++ d).length =
      a.length + 1 + b.length + c.length + 1 + d.length := by
  simp only [List.length_append, List.length_singleton]

private theorem x25519PreHaltSteps_eq :
    x25519PreHaltSteps = startProloguePart1PCs.length + 1 + ladderPart2PCs.length +
      safeGcdDriverPCs.length + 1 + epilogueAfterClkPCs.length :=
  (rfl : x25519PreHaltSteps = x25519PreHaltPCs.length).trans <|
    (congrArg List.length (rfl : x25519PreHaltPCs = startProloguePart1PCs ++ [0x0702#32] ++
      ladderPart2PCs ++ safeGcdDriverPCs ++ [0x088c#32] ++ epilogueAfterClkPCs)).trans
      (list_len_app6 _ _ _ _ _ _)

private theorem x25519TotalSteps_eq : x25519TotalSteps = x25519PreHaltSteps + 1 :=
  (rfl : x25519TotalSteps = x25519TotalPCs.length).trans <|
    (congrArg List.length (rfl : x25519TotalPCs = x25519PreHaltPCs ++ [0x089c#32])).trans <|
      (List.length_append (as := x25519PreHaltPCs) (bs := [0x089c#32])).trans <|
        (congrArg (x25519PreHaltPCs.length + ·) List.length_singleton).trans
          (congrArg (· + 1) (rfl : x25519PreHaltPCs.length = x25519PreHaltSteps))

private noncomputable def epi1aOps : List (Nat × MiniOp × Nat) :=
  [(0x088e, .fifoPop .x14 0, 2)]
private noncomputable def epi1bOps : List (Nat × MiniOp × Nat) :=
  [(0x0890, .bin .sub .x13 .x13 .x14, 2), (0x0892, .imm .slli .x13 .x13 2, 2),
   (0x0894, .imm .srli .x13 .x13 2, 2), (0x0896, .bin .add .x10 .x0 .x2, 2)]
private noncomputable def epi2Ops : List (Nat × MiniOp × Nat) :=
  [(0x089a, .fifoPush 3 .x13, 2)]

private theorem epi1a_dec : decodeSLBlock 0x088e 1 = some epi1aOps := by decide
private theorem epi1b_dec : decodeSLBlock 0x0890 4 = some epi1bOps := by decide
private theorem epi2_dec : decodeSLBlock 0x089a 1 = some epi2Ops := by decide

private theorem stepCore_readClk_at (addr : Nat) (rd : Kraken.RISCV.Reg) (nextPc : BitVec 32)
    {c : BioCoreState} {sh : BioSharedState}
    (hchk : (match x25519DecodeAt addr with
      | some d => bioWellFormedInstr d && (d.size == 2) &&
          (match d.instr.op with | .ADD r .x0 .x31 => decide (r = rd) | _ => false)
      | none => false) = true)
    (hnext : BitVec.ofNat 32 addr + 2#32 = nextPc) (hrd : isWritableSReg rd = true)
    (heven : addr % 2 = 0) (hbound : addr + 2 < 3856)
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = BitVec.ofNat 32 addr) :
    ∀ env : BioCoreEnv, stepCore 0 c sh env =
      ({ setSReg c rd (0#2 ++ env.clkCount) with pc := nextPc }, sh, .stepped) := by
  cases hd : x25519DecodeAt addr with
  | none =>
    rw [hd] at hchk
    cases hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hwf, hsz⟩, hopm⟩
    cases hop : d.instr.op with
    | ADD r rs1 rs2 =>
      rw [hop] at hopm
      cases rs1 <;> try cases hopm
      cases rs2 <;> try cases hopm
      have hr := of_decide_eq_true hopm
      subst hr
      intro env
      simpa [hsz, hnext] using
        stepCore_readClkId (rd := r) hload hnt hnp hpc heven hbound hd hwf hop hrd env
    | _ =>
      rw [hop] at hopm
      cases hopm

private theorem epilogue_after_clk_spec {startCyc : BitVec 32} {c : BioCoreState}
    {sh : BioSharedState}
    (hload : x25519Loaded sh) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpc : c.pc = 0x088e#32) (hsp : c.regs.X2 = 0x0fc0#32)
    (hf0 : (sh.fifos.get 0).entries = [startCyc]) (hf1 : (sh.fifos.get 1).entries = [])
    (hf2 : (sh.fifos.get 2).entries = []) (hf3 : (sh.fifos.get 3).entries = []) :
    ∃ c' sh',
      BioExecPCs epilogueAfterClkPCs c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = readWords (sh.imems.get 0) 0x0fc0#32 8 ∧
      (sh'.fifos.get 3).entries.length = 1 ∧
      c'.trapped = false ∧ c'.pendingWb = none ∧ c'.pc = 0x089c#32 := by
  obtain ⟨c1a, sh1a, hev1a, hex1a, hld1a, hfr1a, hnt1a, hnp1a⟩ :=
    bioExecPCs_sl_exec 1 0x088e epi1aOps epi1a_dec hload hnt hnp hpc
      (by dsimp [epi1aOps, SLBlockPre, MiniPre, BioFifo.readable]; rw [hf0]; exact ⟨rfl, trivial⟩)
  have h1a : c1a.pc = 0x0890#32 ∧ c1a.regs.X2 = 0x0fc0#32 ∧ sh1a.imems = sh.imems ∧
      (sh1a.fifos.get 0).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh1a.fifos.get fid = sh.fifos.get fid) := by
    rcases Prod.mk.inj hev1a with ⟨rfl, rfl⟩
    rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc hsp
    subst hpc hsp
    sl_dsimp [epi1aOps]
    exact ⟨by decide, rfl, rfl, by simp [Vec4.get_set_same, hf0],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨e1apc, e1asp, e1aim, e1af0, e1afo⟩ := h1a
  obtain ⟨c1b0, sh1b0, hev1b, hex1b, hld1b, hfr1b, hnt1b, hnp1b⟩ :=
    bioExecPCs_sl_exec 4 0x0890 epi1bOps epi1b_dec hld1a hnt1a hnp1a e1apc
      ⟨trivial, trivial, trivial, trivial, trivial⟩
  have h1b : c1b0.pc = 0x0898#32 ∧ c1b0.regs.X10 = 0x0fc0#32 ∧ sh1b0 = sh1a := by
    rcases Prod.mk.inj hev1b with ⟨rfl, rfl⟩
    rcases c1a with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at e1apc e1asp
    subst e1apc e1asp
    sl_dsimp [epi1bOps]
    exact ⟨by decide, by decide, rfl⟩
  obtain ⟨e1pc, e1a0, rfl⟩ := h1b
  have hexJ :=
    bioExecPCs_jal0 (c := c1b0) (sh :=
      sh1b0) 0x0898 .x1 1302 2 0x089a#32 0x0dae#32 hld1b hnt1b hnp1b e1pc
  let c1b : BioCoreState := { setSReg c1b0 .x1 0x089a#32 with pc := 0x0dae#32 }
  have hf2_1b : (sh1b0.fifos.get 2).entries = [] := by rw [e1afo 2 (by decide), hf2]
  obtain ⟨c2, sh2, hex2, hld2, hfr2, _, hfo2, hf22, hnt2, hnp2, hpc2, _, _, _, _⟩ :=
    push8_x18_spec (c := c1b) (sh := sh1b0) (src := 0x0fc0#32) hld1b hnt1b hnp1b rfl
      (by rcases c1b0 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _,
        _⟩; exact e1a0)
      (by decide) (by decide) (by rw [hf2_1b]; decide)
  have hpc2' : c2.pc = 0x089a#32 := by
    rw [hpc2]
    dsimp only [c1b, setSReg, BioRegs.set]
    decide
  have hf3_2 : (sh2.fifos.get 3).entries = [] := by rw [hfo2 3 (by decide), e1afo 3 (by decide),
    hf3]
  obtain ⟨c3, sh3, hev2, hex3, hld3, hfr3, hnt3, hnp3⟩ :=
    bioExecPCs_sl_exec 1 0x089a epi2Ops epi2_dec hld2 hnt2 hnp2 hpc2'
      (by dsimp [epi2Ops, SLBlockPre, MiniPre, BioFifo.writable,
        bioFifoDepth]; rw [hf3_2]; exact ⟨by decide, trivial⟩)
  have evalE2 : c3.pc = 0x089c#32 ∧ (sh3.fifos.get 3).entries = [c2.regs.X13] ∧
      (∀ fid : FifoId, fid ≠ 3 → sh3.fifos.get fid = sh2.fifos.get fid) := by
    rcases Prod.mk.inj hev2 with ⟨rfl, rfl⟩
    rcases c2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc2'
    subst hpc2'
    sl_dsimp [epi2Ops]
    exact ⟨by decide,
      by simp [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf3_2],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  have hexAll : BioExecPCs epilogueAfterClkPCs c sh c3 sh3 := by
    simpa only [epilogueAfterClkPCs, epi1aOps, epi1bOps, epi2Ops, List.map, List.cons_append,
      List.nil_append,
        List.append_assoc] using (((hex1a.trans hex1b).trans hexJ).trans hex2).trans hex3
  exact ⟨c3, sh3, hexAll, hld3, hfr1a.trans (hfr1b.trans (hfr2.trans hfr3)),
    by rw [evalE2.2.2 0 (by decide), hfo2 0 (by decide), e1af0],
    by rw [evalE2.2.2 1 (by decide), hfo2 1 (by decide), e1afo 1 (by decide), hf1],
    by rw [evalE2.2.2 2 (by decide), hf22, hf2_1b, List.nil_append, e1aim],
    congrArg List.length evalE2.2.1, hnt3, hnp3, evalE2.1⟩

/-! ## 3. Full End-to-End `BioIsa.stepCore` Refinement & Timing-Only Constant Time -/

/-- Initial architectural state predicate for Core 0 executing `x25519_tput_1core_sg` on
32-byte little-endian inputs `(k, u)`. -/
def X25519Init (k u : List UInt8) (c : BioCoreState) (sh : BioSharedState) : Prop :=
  k.length = 32 ∧ u.length = 32 ∧
  x25519Loaded sh ∧
  c.pc = 0#32 ∧ c.trapped = false ∧ c.pendingWb = none ∧
  c.gpioMask = bioGpioMaskReset ∧ c.eventMask = 0#32 ∧
  (sh.fifos.get 0).entries = words8OfBytes k ∧
  (sh.fifos.get 1).entries = words8OfBytes u ∧
  (sh.fifos.get 2).entries = [] ∧
  (sh.fifos.get 3).entries = [] ∧
  sh.eventBits = 0#24 ∧ sh.fifoEvents = {}

private theorem bioCoreRunEnvs_append' (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es1 es2 : List BioCoreEnv) :
    let (c1, sh1) := bioCoreRunEnvs cid c sh es1
    bioCoreRunEnvs cid c sh (es1 ++ es2) = bioCoreRunEnvs cid c1 sh1 es2 := by
  induction es1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreRunEnvs]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact ih c' sh'

private theorem bioCorePcTrace_append' (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es1 es2 : List BioCoreEnv) :
    let (c1, sh1) := bioCoreRunEnvs cid c sh es1
    bioCorePcTrace cid c sh (es1 ++ es2) =
      bioCorePcTrace cid c sh es1 ++ bioCorePcTrace cid c1 sh1 es2 := by
  induction es1 generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCorePcTrace, bioCoreRunEnvs]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact congrArg (c.pc :: ·) (ih c' sh')

private theorem bioCoreAllStepped_append' (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (es1 es2 : List BioCoreEnv) :
    let (c1, sh1) := bioCoreRunEnvs cid c sh es1
    bioCoreAllStepped cid c sh (es1 ++ es2) =
      (bioCoreAllStepped cid c sh es1 && bioCoreAllStepped cid c1 sh1 es2) := by
  induction es1 generalizing c sh with
  | nil => simp [bioCoreAllStepped, bioCoreRunEnvs]
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreAllStepped, bioCoreRunEnvs]
    rcases stepCore cid c sh e with ⟨c', sh', st⟩
    cases st <;> simp [ih c' sh']

private def RunOk (pcs : List (BitVec 32)) (c : BioCoreState) (sh : BioSharedState)
    (es : List BioCoreEnv) (c' : BioCoreState) (sh' : BioSharedState) : Prop :=
  bioCoreRunEnvs 0 c sh es = (c', sh') ∧
  bioCorePcTrace 0 c sh es = pcs ∧
  bioCoreAllStepped 0 c sh es = true ∧
  (x25519Loaded sh → ∀ k ≤ es.length, x25519Loaded (bioCoreRunEnvs 0 c sh (es.take k)).2)

private theorem RunOk.append {p1 p2 : List (BitVec 32)} {c0 c1 c2 : BioCoreState}
    {s0 s1 s2 : BioSharedState} {e1 e2 : List BioCoreEnv}
    (h1 : RunOk p1 c0 s0 e1 c1 s1) (h2 : RunOk p2 c1 s1 e2 c2 s2) :
    RunOk (p1 ++ p2) c0 s0 (e1 ++ e2) c2 s2 := by
  have hr := bioCoreRunEnvs_append' 0 c0 s0 e1 e2
  have hp := bioCorePcTrace_append' 0 c0 s0 e1 e2
  have ha := bioCoreAllStepped_append' 0 c0 s0 e1 e2
  rw [h1.1] at hr hp ha
  refine ⟨hr.trans h2.1, hp.trans (by rw [h1.2.1, h2.2.1]), by rw [ha, h1.2.2.1, h2.2.2.1]; rfl,
    fun hld0 k hk => ?_⟩
  by_cases hle : k ≤ e1.length
  · rw [List.take_append_of_le_length hle]; exact h1.2.2.2 hld0 k hle
  · have hld1 : x25519Loaded s1 := by
      have h := h1.2.2.2 hld0 e1.length (Nat.le_refl _)
      rwa [List.take_length, h1.1] at h
    rw [List.take_append, List.take_of_length_le (by omega)]
    have hA := bioCoreRunEnvs_append' 0 c0 s0 e1 (e2.take (k - e1.length))
    rw [h1.1] at hA; rw [hA]
    exact h2.2.2.2 hld1 (k - e1.length) (by simp at hk; omega)

private theorem RunOk.step1 {c0 c1 : BioCoreState} {s0 : BioSharedState}
    {e : BioCoreEnv} {pc0 : BitVec 32} (hpc : c0.pc = pc0)
    (hs : stepCore 0 c0 s0 e = (c1, s0, .stepped)) :
    RunOk [pc0] c0 s0 [e] c1 s0 :=
  ⟨by simp [bioCoreRunEnvs, hs], by simp [bioCorePcTrace, hpc], by simp [bioCoreAllStepped, hs],
   fun hld0 k hk => by
     cases k with
     | zero => exact hld0
     | succ m =>
       have hm : m = 0 := by simp at hk; omega
       subst hm; simpa [bioCoreRunEnvs, hs] using hld0⟩

private theorem split_envs_prehalt {α : Type} (xs : List α) {a b c d : Nat}
    (hlen : xs.length = a + 1 + b + c + 1 + d) :
    ∃ (xs1 : List α) (e1 : α) (xs2 xs3 : List α) (e2 : α) (xs4 : List α),
      xs = xs1 ++ [e1] ++ xs2 ++ xs3 ++ [e2] ++ xs4 ∧
      xs1.length = a ∧ xs2.length = b ∧ xs3.length = c ∧ xs4.length = d := by
  have split1 : ∀ (l : List α) (m n : Nat), l.length = m + n →
      ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = m ∧ l2.length = n := fun l m n hl =>
    ⟨l.take m, l.drop m, (List.take_append_drop m l).symm,
      by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩
  have splitSingle : ∀ (l : List α), l.length = 1 → ∃ x, l = [x] := fun l hl => by
    rcases l with _ | ⟨x, _ | ⟨_, _⟩⟩
    · cases hl
    · exact ⟨x, rfl⟩
    · simp at hl
  obtain ⟨xs1, r1, h1, hl1, hr1⟩ := split1 xs a (1 + b + c + 1 + d) (by omega)
  obtain ⟨u1, r2, h2, hu1, hr2⟩ := split1 r1 1 (b + c + 1 + d) (by omega)
  obtain ⟨e1, rfl⟩ := splitSingle u1 hu1
  obtain ⟨xs2, r3, h3, hl2, hr3⟩ := split1 r2 b (c + 1 + d) (by omega)
  obtain ⟨xs3, r4, h4, hl3, hr4⟩ := split1 r3 c (1 + d) (by omega)
  obtain ⟨u2, xs4, h5, hu2, hl4⟩ := split1 r4 1 d (by omega)
  obtain ⟨e2, rfl⟩ := splitSingle u2 hu2
  exact ⟨xs1, e1, xs2, xs3, e2, xs4, by rw [h1, h2, h3, h4, h5]; simp [List.append_assoc],
    hl1, hl2, hl3, hl4⟩

private theorem x25519_1core_prehalt_exec
    {k u : List UInt8} {c : BioCoreState} {sh : BioSharedState}
    (hinit : X25519Init k u c sh)
    (preEnvs : List BioCoreEnv) (hlen : preEnvs.length = x25519PreHaltSteps) :
    ∃ c4 sh4,
      bioCoreRunEnvs 0 c sh preEnvs = (c4, sh4) ∧
      bioCorePcTrace 0 c sh preEnvs = x25519PreHaltPCs ∧
      bioCoreAllStepped 0 c sh preEnvs = true ∧
      x25519Loaded sh4 ∧ BioNonFifoFrame sh sh4 ∧
      c4.trapped = false ∧ c4.pendingWb = none ∧ c4.pc = 0x089c#32 ∧
      (sh4.fifos.get 0).entries = [] ∧ (sh4.fifos.get 1).entries = [] ∧
      (sh4.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
      (sh4.fifos.get 3).entries.length = 1 ∧
      (∀ m ≤ preEnvs.length, x25519Loaded (bioCoreRunEnvs 0 c sh (preEnvs.take m)).2) := by
  have hsg : SafeGcd590Assumptions := safeGcd590Assumptions_proved
  rcases hinit with ⟨hkLen, huLen, hld, hpc, hnt, hnp, _, _, hf0, hf1, hf2, hf3, _, _⟩
  obtain ⟨es1, eClk1, es2, es3, eClk2, es4, heSplit, hl1, hl2, hl3, hl4⟩ :=
    split_envs_prehalt preEnvs (by rw [hlen, x25519PreHaltSteps_eq])
  obtain ⟨c1, sh1, hex1, hld1, hfr1, h1f0, h1f1, h1f2, h1f3, hnt1, hnp1, hpc1, hsp1,
      hx2_1, hz2_1, hx3_1, hz3_1⟩ :=
    start_prologue_part1_spec hld hnt hnp hpc (words8OfBytes_length hkLen)
      (words8OfBytes_length huLen) hf0 hf1 hf2 hf3
  have hstepClk1 := stepCore_readClk_at 0x0702 .x10 0x0704#32 (by decide) (by decide)
    (by decide) (by decide) (by decide) hld1 hnt1 hnp1 hpc1 eClk1
  let c1b : BioCoreState := { setSReg c1 .x10 (0#2 ++ eClk1.clkCount) with pc := 0x0704#32 }
  obtain ⟨c2, sh2, x2Words, hex2, hld2, hfr2, h2f0, h2f1, hx2Len, h2f2, h2f3,
      hnt2, hnp2, hpc2, hsp2, hx2V, hz2V, hz2Lt⟩ :=
    ladder_part2_spec (c := c1b) hld1 hnt1 hnp1 rfl
      (by rcases c1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩; exact hsp1)
      rfl (words8OfBytes_length huLen) h1f0 h1f1 h1f2 h1f3 hx2_1 hz2_1 hx3_1 hz3_1
  obtain ⟨c3, sh3, hex3, hld3, hfr3, h3f0, h3f1, h3f2, h3f3, hnt3, hnp3, hpc3, hsp3, hres3⟩ :=
    safeGcd_driver_spec hsg hld2 hnt2 hnp2 hpc2 hsp2 hz2Lt hx2Len h2f1 h2f2
  have hstepClk2 := stepCore_readClk_at 0x088c .x13 0x088e#32 (by decide) (by decide)
    (by decide) (by decide) (by decide) hld3 hnt3 hnp3 hpc3 eClk2
  let c3b : BioCoreState := { setSReg c3 .x13 (0#2 ++ eClk2.clkCount) with pc := 0x088e#32 }
  obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4⟩ :=
    epilogue_after_clk_spec (c := c3b) hld3 hnt3 hnp3 rfl
      (by rcases c3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩; exact hsp3)
      (by rw [h3f0, h2f0]) h3f1 h3f2 (by rw [h3f3, h2f3])
  have hokPre :
      RunOk x25519PreHaltPCs c sh (es1 ++ [eClk1] ++ es2 ++ es3 ++ [eClk2] ++ es4) c4 sh4 :=
    (((((RunOk.append (hex1 es1 hl1) (RunOk.step1 hpc1 hstepClk1)).append (hex2 es2 hl2)).append
      (hex3 es3 hl3)).append (RunOk.step1 hpc3 hstepClk2)).append (hex4 es4 hl4))
  have houtEq : (sh4.fifos.get 2).entries = words8OfBytes (x25519Spec k u) := by
    rw [← x25519_1core_refines_spec hsg k u, x25519Bio1Core, h4f2]
    dsimp only
    rw [limbs32Val_words8OfBytes hkLen, limbs32Val_words8OfBytes huLen] at hx2V hz2V
    generalize ladderLoop (clampScalarNat (littleEndian k)) (decodeUNat (littleEndian u))
      255 ⟨1, 0, decodeUNat (littleEndian u), 1, 0⟩ = stF at hx2V hz2V ⊢
    have hfeEq : limbs32Val (readWords (sh3.imems.get 0) 0x0fc0#32 8) =
        feMul (cswapNat stF.swap stF.x2 stF.x3).1
          (safeGcdInv590 (cswapNat stF.swap stF.z2 stF.z3).1) := by
      have hmod : ∀ z, safeGcdInv590 (z % p25519) = safeGcdInv590 z := fun z => by
        unfold safeGcdInv590
        generalize safeGcdSteps590 = k
        unfold safeGcdInvGen
        rw [Nat.mod_mod]
      rw [hres3, hz2V, hmod, feMul, feMul, Nat.mul_mod, hx2V, ← Nat.mul_mod]
    exact words8_eq_encodeUCoordinate (readWords_length _ _ _)
      (by rw [feMul]; exact Nat.mod_lt _ (by unfold p25519; omega)) hfeEq
  rw [← heSplit] at hokPre
  exact ⟨c4, sh4, hokPre.1, hokPre.2.1, hokPre.2.2.1, hld4,
    hfr1.trans (hfr2.trans (hfr3.trans hfr4)), hnt4, hnp4, hpc4, h4f0, h4f1, houtEq, h4f3,
    hokPre.2.2.2 hld⟩

/-- **Unconditional Core-0 End-to-End Correctness of `x25519_tput_1core_sg` (`BioIsa.stepCore`):**
Plugs `SafeGcdConvergence.safeGcd590Assumptions_proved` internally (zero unproved hypotheses). -/
theorem x25519_1core_end_to_end
    {k u : List UInt8} {c : BioCoreState} {sh : BioSharedState}
    (hinit : X25519Init k u c sh)
    (envs : List BioCoreEnv) (hlen : envs.length = x25519TotalSteps) :
    let (c', sh') := bioCoreRunEnvs 0 c sh envs
    bioCoreAllStepped 0 c sh (envs.take x25519PreHaltSteps) = true ∧
    bioCorePcTrace 0 c sh envs = x25519TotalPCs ∧
    x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
    c'.trapped = true ∧
    (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
    (sh'.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
    (sh'.fifos.get 3).entries.length = 1 := by
  have hEndAux : ∀ (N : Nat) (preEnvs : List BioCoreEnv) (eHalt : BioCoreEnv),
      preEnvs = envs.take N → envs = preEnvs ++ [eHalt] → preEnvs.length = x25519PreHaltSteps →
      let (c', sh') := bioCoreRunEnvs 0 c sh envs
      bioCoreAllStepped 0 c sh (envs.take N) = true ∧
      bioCorePcTrace 0 c sh envs = x25519TotalPCs ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧
      c'.trapped = true ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
      (sh'.fifos.get 3).entries.length = 1 := by
    intro N preEnvs eHalt hPreEq hsp hpreLen
    obtain ⟨c4, sh4, hrun4, hpc4T, hall4, hld4, hfr4, hnt4, hnp4, hpc4, h4f0, h4f1, houtEq,
        h4f3, _⟩ := x25519_1core_prehalt_exec hinit preEnvs hpreLen
    have hstepHalt := stepCore_haltTrap hld4 hnt4 hnp4 hpc4 eHalt
    have hrunTot : bioCoreRunEnvs 0 c sh envs = ({ c4 with trapped := true }, sh4) := by
      have h := bioCoreRunEnvs_append' 0 c sh preEnvs [eHalt]
      rw [hrun4] at h; rw [hsp, h]; simp only [bioCoreRunEnvs, hstepHalt]
    have hpcAll : bioCorePcTrace 0 c sh envs = x25519TotalPCs := by
      have h := bioCorePcTrace_append' 0 c sh preEnvs [eHalt]
      rw [hrun4] at h; rw [hsp, h, hpc4T]; simp only [bioCorePcTrace, hpc4, x25519TotalPCs]
    rw [hrunTot, ← hPreEq]
    exact ⟨hall4, hpcAll, hld4, hfr4, rfl, h4f0, h4f1, houtEq, h4f3⟩
  have hSplitLast : ∀ {α : Type} (xs : List α) (n : Nat), xs.length = n + 1 →
      ∃ pre e, pre = xs.take n ∧ xs = pre ++ [e] ∧ pre.length = n := by
    intro α xs n hlen'
    have hdLen : (xs.drop n).length = 1 := by rw [List.length_drop]; omega
    rcases hd : xs.drop n with _ | ⟨e, _ | _⟩
    · simp [hd] at hdLen
    · refine ⟨xs.take n, e, rfl, ?_, by rw [List.length_take]; omega⟩
      have h := (List.take_append_drop n xs).symm
      rwa [hd] at h
    · simp [hd] at hdLen
  obtain ⟨preEnvs, eHalt, hPreEq, hsp, hpreLen⟩ :=
    hSplitLast envs x25519PreHaltSteps (by rw [hlen, x25519TotalSteps_eq])
  exact hEndAux x25519PreHaltSteps preEnvs eHalt hPreEq hsp hpreLen

/-- **Unconditional Timing-Only Constant-Time Theorem (`x25519_1core_constant_time`):** -/
theorem x25519_1core_constant_time
    {k₁ u₁ k₂ u₂ : List UInt8} {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    (h₁ : X25519Init k₁ u₁ c₁ sh₁) (h₂ : X25519Init k₂ u₂ c₂ sh₂)
    (envs : List BioCoreEnv) (hlen : envs.length = x25519TotalSteps) :
    bioCorePcTrace 0 c₁ sh₁ envs = bioCorePcTrace 0 c₂ sh₂ envs ∧
    bioCoreAllStepped 0 c₁ sh₁ (envs.take x25519PreHaltSteps) = true ∧
    bioCoreAllStepped 0 c₂ sh₂ (envs.take x25519PreHaltSteps) = true := by
  have r₁ := x25519_1core_end_to_end h₁ envs hlen
  have r₂ := x25519_1core_end_to_end h₂ envs hlen
  exact ⟨r₁.2.1.trans r₂.2.1.symm, r₁.1, r₂.1⟩

/-! ## 4. `BioSystemSteps` Lift (`.coreStep 0 clk` ONLY), `Safely`, & `LiveRank` Fair Termination -/

private theorem bioCoreRunEnvs_to_bioSystemSteps (sys : BioSystem)
    (hen : sys.coreEnabled.get 0 = true) (clks : List (BitVec 30)) :
    let envs : List BioCoreEnv := clks.map fun clk => { quantum := false, clkCount := clk }
    let (c', sh') := bioCoreRunEnvs 0 (sys.cores.get 0) sys.shared envs
    BioSystemSteps (clks.map fun clk => BioEvent.coreStep 0 clk) sys
      { sys with cores := sys.cores.set 0 c', shared := sh' } := by
  induction clks generalizing sys with
  | nil =>
    simp only [List.map_nil, bioCoreRunEnvs]
    have hsEq :
        { sys with cores := sys.cores.set 0 (sys.cores.get 0), shared := sys.shared } = sys := by
      rcases sys with ⟨⟨_, _, _, _⟩, _, _, _⟩
      rfl
    rw [hsEq]
    exact .nil sys
  | cons clk rest ih =>
    simp only [List.map_cons, bioCoreRunEnvs]
    rcases hst : stepCore 0 (sys.cores.get 0) sys.shared { quantum := false, clkCount := clk } with
      ⟨c1, sh1, st⟩
    let s1 : BioSystem := { sys with cores := sys.cores.set 0 c1, shared := sh1 }
    have htail := ih s1 hen
    dsimp only [s1] at htail
    rw [Vec4.get_set_same] at htail
    rcases hrun : bioCoreRunEnvs 0 c1 sh1
        (rest.map fun clk => { quantum := false, clkCount := clk }) with ⟨c', sh'⟩
    rw [hrun] at htail
    have hsEq : { s1 with cores := s1.cores.set 0 c', shared := sh' } =
        { sys with cores := sys.cores.set 0 c', shared := sh' } := by
      dsimp only [s1]
      cases sys with
      | mk cs _ _ _ =>
        cases cs
        rfl
    rw [← hsEq]
    exact .cons (by simp [stepSystem, hen, hst]) htail

/-- **Unconditional Full-System `BioSystemSteps` Theorem (`.coreStep 0 clk` ONLY — ZERO `.host _`
events!):** -/
theorem x25519_1core_bioSystemSteps
    {k u : List UInt8} (sys : BioSystem)
    (hen : sys.coreEnabled.get 0 = true)
    (hinit : X25519Init k u (sys.cores.get 0) sys.shared)
    (clks : List (BitVec 30)) (hlen : clks.length = x25519TotalSteps) :
    ∃ c' sh',
      BioSystemSteps (clks.map fun clk => BioEvent.coreStep 0 clk) sys
        { sys with cores := sys.cores.set 0 c', shared := sh' } ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sys.shared sh' ∧
      c'.trapped = true ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  let envs : List BioCoreEnv := clks.map fun clk => { quantum := false, clkCount := clk }
  have hrun := x25519_1core_end_to_end hinit envs (by simp [envs, hlen])
  have hsys := bioCoreRunEnvs_to_bioSystemSteps sys hen clks
  rcases hres : bioCoreRunEnvs 0 (sys.cores.get 0) sys.shared envs with ⟨c', sh'⟩
  dsimp only at hrun hsys
  rw [hres] at hrun hsys
  exact ⟨c', sh', hsys, hrun.2.2.1, hrun.2.2.2.1, hrun.2.2.2.2.1,
    hrun.2.2.2.2.2.1, hrun.2.2.2.2.2.2.1, hrun.2.2.2.2.2.2.2.1, hrun.2.2.2.2.2.2.2.2⟩

private theorem bioSystemSteps_append {es1 es2 : List BioEvent} {s0 s1 s2 : BioSystem}
    (h1 : BioSystemSteps es1 s0 s1) (h2 : BioSystemSteps es2 s1 s2) :
    BioSystemSteps (es1 ++ es2) s0 s2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

private theorem bioSystemSteps_det {es : List BioEvent} {a b₁ b₂ : BioSystem}
    (h1 : BioSystemSteps es a b₁) (h2 : BioSystemSteps es a b₂) : b₁ = b₂ := by
  induction h1 generalizing b₂ with
  | nil _ =>
    cases h2
    rfl
  | cons hs₁ _ ih =>
    cases h2 with
    | cons hs₂ ht₂ =>
      rw [hs₁] at hs₂
      subst hs₂
      exact ih ht₂

/-- Reachable step-indexed Core-0 state along `x25519_tput_1core_sg`. -/
def X25519SysInv (k u : List UInt8) (sys₀ : BioSystem) (s : BioSystem) : Prop :=
  ∃ (clks : List (BitVec 30)),
    clks.length ≤ x25519TotalSteps ∧
    BioSystemSteps (clks.map fun clk => BioEvent.coreStep 0 clk) sys₀ s ∧
    s.coreEnabled = sys₀.coreEnabled ∧
    (clks.length < x25519TotalSteps → (s.cores.get 0).trapped = false) ∧
    (clks.length = x25519TotalSteps →
      x25519Loaded s.shared ∧ (s.cores.get 0).trapped = true ∧
      (s.shared.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
      (s.shared.fifos.get 3).entries.length = 1)

private theorem applyDeviceWrite_trapped (core : BioCoreState) (shared : BioSharedState)
    (rd : Kraken.RISCV.Reg) (wdata : BitVec 32) :
    (applyDeviceWrite core shared rd wdata).1.trapped = core.trapped := by
  cases rd <;> rfl

private theorem stepCore_trapped_false_of_stepped {cid : CoreId} {ck c1 : BioCoreState}
    {shk sh1 : BioSharedState} {e : BioCoreEnv}
    (hst : stepCore cid ck shk e = (c1, sh1, .stepped)) : c1.trapped = false := by
  unfold stepCore at hst
  by_cases ht : ck.trapped = true
  · simp [ht] at hst
  · have hnt : ck.trapped = false := Bool.eq_false_iff.mpr ht
    simp only [hnt, Bool.false_eq_true, ↓reduceIte] at hst
    cases hpw : ck.pendingWb with
    | some wb =>
      simp only [hpw] at hst
      cases hcb : checkWriteBlock shk e wb.rd with
      | some r => simp [hcb] at hst
      | none =>
        simp only [hcb] at hst
        cases hst
        exact (applyDeviceWrite_trapped ..).trans hnt
    | none =>
      simp only [hpw] at hst
      split at hst
      · cases hst
      · split at hst
        · cases hst
        · split at hst
          · cases hst
          · split at hst
            · split at hst
              · cases hst
                exact (applyDeviceWrite_trapped ..).trans hnt
              · split at hst <;> cases hst
            · cases hst
              rfl

private theorem applyDeviceWrite_pendingWb (core : BioCoreState) (shared : BioSharedState)
    (rd : Kraken.RISCV.Reg) (wdata : BitVec 32) :
    (applyDeviceWrite core shared rd wdata).1.pendingWb = core.pendingWb := by
  cases rd <;> rfl

private theorem stepCore_pendingWb_none_of_stepped {cid : CoreId} {ck c1 : BioCoreState}
    {shk sh1 : BioSharedState} {e : BioCoreEnv}
    (hpw0 : ck.pendingWb = none)
    (hst : stepCore cid ck shk e = (c1, sh1, .stepped)) : c1.pendingWb = none := by
  unfold stepCore at hst
  by_cases ht : ck.trapped = true
  · simp [ht] at hst
  · have hnt : ck.trapped = false := Bool.eq_false_iff.mpr ht
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hpw0] at hst
    split at hst
    · cases hst
    · split at hst
      · cases hst
      · split at hst
        · cases hst
        · split at hst
          · split at hst
            · cases hst
              exact (applyDeviceWrite_pendingWb ..).trans hpw0
            · split at hst <;> cases hst
          · cases hst
            rfl

private theorem x25519_pre_halt_clean {k u : List UInt8} {c : BioCoreState}
    {sh : BioSharedState} (hinit : X25519Init k u c sh)
    (envs : List BioCoreEnv) (hlt : envs.length < x25519TotalSteps) :
    (bioCoreRunEnvs 0 c sh envs).1.trapped = false ∧
    (bioCoreRunEnvs 0 c sh envs).1.pendingWb = none := by
  have htotEq : x25519TotalSteps = x25519PreHaltSteps + 1 := x25519TotalSteps_eq
  let env0 : BioCoreEnv := {}
  have hfull := x25519_1core_end_to_end hinit
    (envs ++ List.replicate (x25519TotalSteps - envs.length) env0) (by simp; omega)
  have hall := hfull.1
  rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate,
    show min (x25519PreHaltSteps - envs.length) (x25519TotalSteps - envs.length) =
      x25519PreHaltSteps - envs.length by omega, bioCoreAllStepped_append'] at hall
  have htr : ∀ (es : List BioCoreEnv) (ck : BioCoreState) (shk : BioSharedState),
      ck.trapped = false → ck.pendingWb = none → bioCoreAllStepped 0 ck shk es = true →
      (bioCoreRunEnvs 0 ck shk es).1.trapped = false ∧
      (bioCoreRunEnvs 0 ck shk es).1.pendingWb = none := by
    intro es
    induction es with
    | nil =>
      intro ck _ hnt hnp _
      exact ⟨hnt, hnp⟩
    | cons e rest ih =>
      intro ck shk _ hnp ha
      simp only [bioCoreAllStepped, bioCoreRunEnvs] at ha ⊢
      rcases hst : stepCore 0 ck shk e with ⟨c1, sh1, st⟩
      rw [hst] at ha
      cases st <;> try cases ha
      exact ih c1 sh1 (stepCore_trapped_false_of_stepped hst)
        (stepCore_pendingWb_none_of_stepped hnp hst) ha
  exact htr envs c sh hinit.2.2.2.2.1 hinit.2.2.2.2.2.1 (Bool.and_eq_true _ _ |>.mp hall).1

/-- **Unconditional `Safely` Safety Theorem for `x25519_tput_1core_sg` on `BioSystem`:** -/
theorem x25519_1core_safely
    {k u : List UInt8} (sys₀ : BioSystem)
    (hen : sys₀.coreEnabled.get 0 = true)
    (hinit : X25519Init k u (sys₀.cores.get 0) sys₀.shared) :
    Safely (fun s R => ∀ clk : BitVec 30, R (stepSystem s (.coreStep 0 clk)).1)
      (fun s => x25519Loaded s.shared ∧ (s.cores.get 0).trapped = true ∧
        (s.shared.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
        (s.shared.fifos.get 3).entries.length = 1) sys₀ := by
  refine ⟨X25519SysInv k u sys₀,
    ⟨[], Nat.zero_le _, .nil _, rfl, fun _ => hinit.2.2.2.2.1,
      fun h => by rw [List.length_nil, x25519TotalSteps_eq] at h; omega⟩, ?_⟩
  intro s ⟨clks, hle, hsteps, hce, _, hpost⟩
  by_cases hdone : clks.length = x25519TotalSteps
  · exact .inl (hpost hdone)
  · right
    refine ⟨fun s' => ∃ clk, s' = (stepSystem s (.coreStep 0 clk)).1, fun clk => ⟨clk, rfl⟩, ?_⟩
    rintro s' ⟨clk, rfl⟩
    have hsteps' : BioSystemSteps ((clks ++ [clk]).map fun c => BioEvent.coreStep 0 c) sys₀
        (stepSystem s (.coreStep 0 clk)).1 := by
      rw [List.map_append, List.map_singleton]
      exact bioSystemSteps_append hsteps (.cons rfl (.nil _))
    refine ⟨clks ++ [clk], by simp; omega, hsteps', by simp [stepSystem, hce, hen], ?_, ?_⟩
    · intro hlt
      rw [bioSystemSteps_det hsteps' (bioCoreRunEnvs_to_bioSystemSteps sys₀ hen (clks ++ [clk])),
        Vec4.get_set_same]
      exact (x25519_pre_halt_clean hinit
        ((clks ++ [clk]).map fun c => { quantum := false, clkCount := c }) (by simpa using hlt)).1
    · intro heqLen
      obtain ⟨c', sh', hsys', hld', _, htr', _, _, hf2', hf3'⟩ :=
        x25519_1core_bioSystemSteps sys₀ hen hinit (clks ++ [clk]) heqLen
      rw [bioSystemSteps_det hsteps' hsys', Vec4.get_set_same]
      exact ⟨hld', htr', hf2', hf3'⟩

/-- **Unconditional `LiveRank` Fair Termination Theorem (`x25519_1core_fair_terminates`):** -/
theorem x25519_1core_fair_terminates
    {k u : List UInt8} (sys₀ : BioSystem)
    (hen : sys₀.coreEnabled.get 0 = true)
    (hinit : X25519Init k u (sys₀.cores.get 0) sys₀.shared)
    (tr : Nat → List (BitVec 30) × BioSystem)
    (hinv : ∀ i, (tr i).1.length ≤ x25519TotalSteps ∧
      BioSystemSteps ((tr i).1.map fun c => BioEvent.coreStep 0 c) sys₀ (tr i).2)
    (hmono : ∀ i, (tr (i + 1)).1.length = (tr i).1.length ∨
      (tr (i + 1)).1.length = (tr i).1.length + 1)
    (hfair : Kraken.WeakFairOn
      (fun i => (tr i).1.length < x25519TotalSteps)
      (fun i => (tr (i + 1)).1.length = (tr i).1.length + 1)) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => x25519Loaded (tr i).2.shared ∧ ((tr i).2.cores.get 0).trapped = true ∧
        ((tr i).2.shared.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
        ((tr i).2.shared.fifos.get 3).entries.length = 1) := by
  have hterm : Kraken.LeadsTo (fun _ => True) (fun i => (tr i).1.length = x25519TotalSteps) := by
    refine Kraken.leadsTo_rank (fun i => x25519TotalSteps - (tr i).1.length) fun n => ?_
    by_cases hn0 : n = 0
    · intro i ⟨_, hr⟩
      have := (hinv i).1
      exact ⟨i, Nat.le_refl i, Or.inl (by omega)⟩
    · refine Kraken.leadsTo_wf1 hfair ?_ ?_ ?_
      · intro i ⟨_, hr⟩
        rcases hmono i with _ | _
        · exact Or.inr ⟨trivial, by omega⟩
        · have := (hinv (i + 1)).1
          exact Or.inl (Or.inr ⟨trivial, by omega⟩)
      · intro i ⟨_, hr⟩
        have := (hinv i).1
        omega
      · intro i ⟨_, hr⟩ _
        have := (hinv (i + 1)).1
        exact Or.inr ⟨trivial, by omega⟩
  refine hterm.mono (fun _ h => h) fun i hlen => ?_
  obtain ⟨c', sh', hsys', hld', _, htr', _, _, hf2', hf3'⟩ :=
    x25519_1core_bioSystemSteps sys₀ hen hinit (tr i).1 hlen
  rw [bioSystemSteps_det (hinv i).2 hsys', Vec4.get_set_same]
  exact ⟨hld', htr', hf2', hf3'⟩

/-! ## 5. Unconditional Quartz `1,202`-FF `qPicoRv32` Streaming RTL Lift & Non-Vacuity -/

/-- Reachable `(BioCoreState, BioSharedState)` invariant along Core 0's execution of
`x25519_tput_1core_sg` from `(c₀, sh₀)`. -/
def X25519CoreReach (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ es : List BioCoreEnv, bioCoreRunEnvs 0 c₀ sh₀ es = (c, sh)

private def x25519LeafPCs : List (BitVec 32) :=
  startProloguePart1PCs ++ [0x0702#32] ++ ladderInitPart2PCs ++ ladderIterPCs 33 ++
  ladderFinishPCs ++ sgInitPCs ++ sgIterFullPCs ++ sgIterLastPCs ++ sgDonePCs ++
  [0x088c#32] ++ epilogueAfterClkPCs ++ [0x089c#32]

private def bitsToMask : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToMask rest

private theorem bitsToMask_testBit (bs : List Bool) (i : Nat) :
    (bitsToMask bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [bitsToMask, List.getD]
  | cons b rest ih =>
    cases i with
    | zero =>
      cases b <;> simp [bitsToMask, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    | succ k =>
      cases b
      · simp only [bitsToMask, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_succ,
          List.getD_cons_succ]
        rw [show 2 * bitsToMask rest / 2 = bitsToMask rest by omega]
        exact ih k
      · simp only [bitsToMask, ↓reduceIte, Nat.testBit_succ, List.getD_cons_succ]
        rw [show (1 + 2 * bitsToMask rest) / 2 = bitsToMask rest by omega]
        exact ih k

private theorem x25519LeafPCs_valid :
    let mask := bitsToMask x25519ValidPcBits
    x25519LeafPCs.all
      (fun pc => pc.toNat % 2 == 0 && (mask / 2 ^ (pc.toNat / 2)) % 2 == 1) = true := by
  decide +kernel

private theorem valid_of_mem_leaf {pc : BitVec 32} (hm : pc ∈ x25519LeafPCs) :
    isX25519ValidPc pc = true := by
  have h := List.all_eq_true.mp x25519LeafPCs_valid pc hm
  have htb : ((bitsToMask x25519ValidPcBits / 2 ^ (pc.toNat / 2)) % 2 == 1) =
      (bitsToMask x25519ValidPcBits).testBit (pc.toNat / 2) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : (bitsToMask x25519ValidPcBits / 2 ^ (pc.toNat / 2)) % 2 = 1 <;> simp [he]
  rw [htb, bitsToMask_testBit] at h
  exact h

private theorem all_of_app {α : Type} {P : α → Prop} {a b : List α}
    (h : ∀ x ∈ a ++ b, P x) : (∀ x ∈ a, P x) ∧ (∀ x ∈ b, P x) :=
  ⟨fun x hx => h x (List.mem_append_left b hx), fun x hx => h x (List.mem_append_right a hx)⟩

private theorem ladderIterPCs_sub_33 (cnt : Nat) (x : BitVec 32)
    (hx : x ∈ ladderIterPCs cnt) : x ∈ ladderIterPCs 33 := by
  unfold ladderIterPCs at hx ⊢
  dsimp only at hx ⊢
  have hpop : ∀ y, y ∈ (if (cnt - 1) % 32 != 0 then [0x0724#32]
      else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
      else [0x0724#32, 0x0726#32, 0x0728#32]) →
      y ∈ [0x0724#32, 0x0726#32, 0x0728#32] := by
    intro y hy
    split at hy
    · simp at hy ⊢; exact Or.inl hy
    · split at hy
      · simp at hy ⊢; exact hy.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact hy
  have h33 : (if (33 - 1) % 32 != 0 then [0x0724#32]
      else if 33 - 1 == 0 then [0x0724#32, 0x0726#32]
      else [0x0724#32, 0x0726#32, 0x0728#32]) = [0x0724#32, 0x0726#32, 0x0728#32] := rfl
  rw [h33]
  revert hx
  generalize (if (cnt - 1) % 32 != 0 then [0x0724#32]
      else if cnt - 1 == 0 then [0x0724#32, 0x0726#32]
      else [0x0724#32, 0x0726#32, 0x0728#32]) = pb at hpop ⊢
  generalize ([0x0724#32, 0x0726#32, 0x0728#32] : List (BitVec 32)) = pb33 at hpop ⊢
  simp only [List.append_assoc]
  intro hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_right _ (List.mem_append_left _ (hpop x h))
    · exact List.mem_append_right _ (List.mem_append_right _ h)

private theorem x25519TotalPCs_valid :
    ∀ pc ∈ x25519TotalPCs, isX25519ValidPc pc = true := by
  have hAll : ∀ pc ∈ x25519LeafPCs, isX25519ValidPc pc = true := fun _ hm => valid_of_mem_leaf hm
  unfold x25519LeafPCs at hAll
  obtain ⟨hAll, h89c⟩ := all_of_app hAll
  obtain ⟨hAll, hEpi⟩ := all_of_app hAll
  obtain ⟨hAll, h88c⟩ := all_of_app hAll
  obtain ⟨hAll, hSgDone⟩ := all_of_app hAll
  obtain ⟨hAll, hSgLast⟩ := all_of_app hAll
  obtain ⟨hAll, hSgFull⟩ := all_of_app hAll
  obtain ⟨hAll, hSgInit⟩ := all_of_app hAll
  obtain ⟨hAll, hLadFin⟩ := all_of_app hAll
  obtain ⟨hAll, hLad33⟩ := all_of_app hAll
  obtain ⟨hAll, hLadInit⟩ := all_of_app hAll
  obtain ⟨hStart, h702⟩ := all_of_app hAll
  have hLadLoop : ∀ n x, x ∈ ladderLoopPCs n → isX25519ValidPc x = true := by
    intro n x hx
    induction n with
    | zero => cases hx
    | succ k ih =>
      rcases List.mem_append.mp hx with h1 | h2
      · exact hLad33 x (ladderIterPCs_sub_33 (k + 1) x h1)
      · exact ih h2
  have hSgLoop : ∀ n x, x ∈ sgLoopFullPCs n → isX25519ValidPc x = true := by
    intro n x hx
    induction n with
    | zero => cases hx
    | succ k ih =>
      rcases List.mem_append.mp hx with h1 | h2
      · exact hSgFull x h1
      · exact ih h2
  have hLad2 : ∀ x ∈ ladderPart2PCs, isX25519ValidPc x = true := by
    intro x hx
    unfold ladderPart2PCs ladderPart2PCsN at hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with ha | hb
      · exact hLadInit x ha
      · exact hLadLoop 255 x hb
    · exact hLadFin x h2
  have hSgDrv : ∀ x ∈ safeGcdDriverPCs, isX25519ValidPc x = true := by
    intro x hx
    unfold safeGcdDriverPCs at hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · rcases List.mem_append.mp h1a with ha | hb
        · exact hSgInit x ha
        · exact hSgLoop 19 x hb
      · exact hSgLast x h1b
    · exact hSgDone x h2
  intro pc hpc
  unfold x25519TotalPCs x25519PreHaltPCs at hpc
  simp only [List.mem_append] at hpc
  rcases hpc with (((((h | h) | h) | h) | h) | h) | h
  · exact hStart pc h
  · exact h702 pc h
  · exact hLad2 pc h
  · exact hSgDrv pc h
  · exact h88c pc h
  · exact hEpi pc h
  · exact h89c pc h

/-- **Unconditional Quartz `1,202`-FF `qPicoRv32` Streaming End-to-End Lift:**
Zero `SafeGcd590Assumptions` hypothesis AND zero `hPre` (`StepPrecondStream`) hypothesis —
every instruction-level refinement precondition (including `0x0F0E: ret` without stack prefetch)
is discharged unconditionally! -/
theorem x25519_1core_qPicoRv32_end_to_end
    {k u : List UInt8} (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 0 q₀ c₀ sh₀)
    (hinit : X25519Init k u c₀ sh₀) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State)
      (c' : BioCoreState) (sh' : BioSharedState),
      K ≥ x25519TotalSteps ∧
      stepEnvs.length = x25519TotalSteps ∧
      StreamSampleAligned envs t0 K stepEnvs ∧
      runPicoCoreStream 0 q₀ sh₀ envs readys t0 K = (q', sh') ∧
      CoreBoundaryRel 0 q' c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh₀ sh' ∧
      c'.trapped = true ∧
      (sh'.fifos.get 0).entries = [] ∧ (sh'.fifos.get 1).entries = [] ∧
      (sh'.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
      (sh'.fifos.get 3).entries.length = 1 := by
  let Inv : BioCoreState → BioSharedState → Prop := fun c sh =>
    ∃ es : List BioCoreEnv, es.length ≤ x25519TotalSteps ∧ bioCoreRunEnvs 0 c₀ sh₀ es = (c, sh)
  have hInvOkAux : ∀ (N M : Nat), M = N + 1 →
      (∀ preEnvs : List BioCoreEnv, preEnvs.length = N →
        ∃ c4 sh4,
          bioCoreRunEnvs 0 c₀ sh₀ preEnvs = (c4, sh4) ∧
          bioCorePcTrace 0 c₀ sh₀ preEnvs = x25519PreHaltPCs ∧
          bioCoreAllStepped 0 c₀ sh₀ preEnvs = true ∧
          x25519Loaded sh4 ∧ c4.trapped = false ∧ c4.pendingWb = none ∧ c4.pc = 0x089c#32 ∧
          (∀ m ≤ preEnvs.length, x25519Loaded (bioCoreRunEnvs 0 c₀ sh₀ (preEnvs.take m)).2)) →
      (∀ es : List BioCoreEnv, es.length = M → (bioCoreRunEnvs 0 c₀ sh₀ es).1.trapped = true) →
      (∀ es : List BioCoreEnv, es.length < M →
        (bioCoreRunEnvs 0 c₀ sh₀ es).1.trapped = false ∧
        (bioCoreRunEnvs 0 c₀ sh₀ es).1.pendingWb = none) →
      ∀ (c : BioCoreState) (sh : BioSharedState) (es : List BioCoreEnv),
        es.length ≤ M → bioCoreRunEnvs 0 c₀ sh₀ es = (c, sh) →
        c.trapped = true ∨
        (c.trapped = false ∧ c.pendingWb = none ∧ x25519Loaded sh ∧
          isX25519ValidPc c.pc = true ∧
          (∀ e : BioCoreEnv, x25519Loaded (stepCore 0 c sh e).2.1 ∧
            (c.pc ≠ 0x089C#32 → (stepCore 0 c sh e).2.2 = .stepped))) := by
    intro N M hMN hPreEx hEndTrap hPreClean c sh es hle hrun
    by_cases heq : es.length = M
    · left
      have htr := hEndTrap es heq
      rw [hrun] at htr; exact htr
    · right
      by_cases hpre : es.length = N
      · obtain ⟨c4, sh4, hrun4, _, _, hld4, hnt4, hnp4, hpc4, _⟩ := hPreEx es hpre
        rw [hrun] at hrun4
        rcases Prod.mk.inj hrun4 with ⟨rfl, rfl⟩
        have hv89c : isX25519ValidPc c.pc = true := by
          rw [hpc4]
          exact x25519TotalPCs_valid 0x089C#32 (by
            unfold x25519TotalPCs; exact List.mem_append_right _ (List.mem_cons_self ..))
        refine ⟨hnt4, hnp4, hld4, hv89c, fun e => ?_⟩
        have hst := stepCore_haltTrap hld4 hnt4 hnp4 hpc4 e
        rw [hst]
        exact ⟨hld4, fun hne => absurd hpc4 hne⟩
      · have hltPre : es.length < N := by omega
        have hclean := hPreClean es (by omega)
        rw [hrun] at hclean
        have hpadLen : ∀ e : BioCoreEnv,
            (es ++ e :: List.replicate (N - es.length - 1) ({} : BioCoreEnv)).length = N :=
          fun _ => by rw [List.length_append, List.length_cons, List.length_replicate]; omega
        obtain ⟨_, _, _, hpc0, _, _, _, _, _, hldAll0⟩ :=
          hPreEx (es ++ ({} : BioCoreEnv) :: List.replicate (N - es.length - 1) {}) (hpadLen {})
        have hPcAt : c.pc ∈ x25519TotalPCs := by
          have hap := bioCorePcTrace_append' 0 c₀ sh₀ es
            (({} : BioCoreEnv) :: List.replicate (N - es.length - 1) {})
          rw [hrun] at hap
          rw [hap] at hpc0
          have hmemPre : c.pc ∈ x25519PreHaltPCs := by
            rw [← hpc0]
            exact List.mem_append_right _
              (by dsimp only [bioCorePcTrace]; exact List.mem_cons_self ..)
          unfold x25519TotalPCs
          exact List.mem_append_left _ hmemPre
        have hLoadSh : x25519Loaded sh := by
          have hl := hldAll0 es.length (by rw [hpadLen {}]; omega)
          rw [List.take_left, hrun] at hl
          exact hl
        refine ⟨hclean.1, hclean.2, hLoadSh, x25519TotalPCs_valid c.pc hPcAt, fun e => ?_⟩
        obtain ⟨_, _, _, _, hallE, _, _, _, _, hldAllE⟩ :=
          hPreEx (es ++ e :: List.replicate (N - es.length - 1) {}) (hpadLen e)
        have htk1 : (es ++ e :: List.replicate (N - es.length - 1) ({} : BioCoreEnv)).take
            (es.length + 1) = es ++ [e] := by
          rw [List.take_append, List.take_of_length_le (Nat.le_succ _),
            show es.length + 1 - es.length = 1 by omega]
          rfl
        have hLoad1 : x25519Loaded (stepCore 0 c sh e).2.1 := by
          have hl := hldAllE (es.length + 1) (by rw [hpadLen e]; omega)
          rw [htk1] at hl
          have hap := bioCoreRunEnvs_append' 0 c₀ sh₀ es [e]
          rw [hrun] at hap
          rw [hap] at hl
          dsimp only [bioCoreRunEnvs] at hl
          rcases hst : stepCore 0 c sh e with ⟨c1, sh1, st1⟩
          rw [hst] at hl
          exact hl
        refine ⟨hLoad1, fun _ => ?_⟩
        have hAppSt := bioCoreAllStepped_append' 0 c₀ sh₀ es
          (e :: List.replicate (N - es.length - 1) {})
        rw [hrun] at hAppSt
        rw [hAppSt, Bool.and_eq_true] at hallE
        have h2 := hallE.2
        dsimp only [bioCoreAllStepped] at h2
        rcases hst : stepCore 0 c sh e with ⟨c1, sh1, st⟩
        rw [hst] at h2
        cases st <;> try cases h2
        rfl
  have hInvOk : ∀ c sh, Inv c sh →
      c.trapped = true ∨
      (c.trapped = false ∧ c.pendingWb = none ∧ x25519Loaded sh ∧
        isX25519ValidPc c.pc = true ∧
        (∀ e : BioCoreEnv, x25519Loaded (stepCore 0 c sh e).2.1 ∧
          (c.pc ≠ 0x089C#32 → (stepCore 0 c sh e).2.2 = .stepped))) := by
    rintro c sh ⟨es, hle, hrun⟩
    exact hInvOkAux x25519PreHaltSteps x25519TotalSteps x25519TotalSteps_eq
      (fun preEnvs hpre => by
        obtain ⟨c4, sh4, a, b, c', d, _, e, f, g, _, _, _, _, h⟩ :=
          x25519_1core_prehalt_exec hinit preEnvs hpre
        exact ⟨c4, sh4, a, b, c', d, e, f, g, h⟩)
      (fun es' hes' => by
        have h := x25519_1core_end_to_end hinit es' hes'
        rcases hres : bioCoreRunEnvs 0 c₀ sh₀ es' with ⟨c', sh'⟩
        rw [hres] at h; exact h.2.2.2.2.1)
      (fun es' hlt' => x25519_pre_halt_clean hinit es' hlt')
      c sh es hle hrun
  have hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c1, sh1, _) := stepCore 0 c sh stepEnv
      Inv c1 sh1 := by
    rintro c sh tRd tWb ⟨es, hle, hes⟩
    let stepEnv : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    by_cases hlt : es.length < x25519TotalSteps
    · refine ⟨es ++ [stepEnv], by simp; omega, ?_⟩
      have h := bioCoreRunEnvs_append' 0 c₀ sh₀ es [stepEnv]
      rw [hes] at h; rw [h]; rfl
    · have heq : es.length = x25519TotalSteps := by omega
      have htr : c.trapped = true := by
        have he2e := x25519_1core_end_to_end hinit es heq
        rw [hes] at he2e; exact he2e.2.2.2.2.1
      dsimp only
      have hIdem : stepCore 0 c sh stepEnv = (c, sh, .blocked .trapped) := by
        unfold stepCore; simp [htr]
      rw [hIdem]
      exact ⟨es, hle, hes⟩
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_x25519_stream q₀ c₀ sh₀ envs readys t0 x25519TotalSteps
      hlive hrel Inv ⟨[], Nat.zero_le _, rfl⟩ hInvOk hInvNext
  rw [bioCoreSteps_eq_bioCoreRunEnvs] at hrun hrel'
  have he2e := x25519_1core_end_to_end hinit stepEnvs hlen
  rcases hres : bioCoreRunEnvs 0 c₀ sh₀ stepEnvs with ⟨c', sh'⟩
  rw [hres] at hrun hrel' he2e
  exact ⟨K, stepEnvs, q', c', sh', hK, hlen, halign, hrun, hrel',
    he2e.2.2.1, he2e.2.2.2.1, he2e.2.2.2.2.1, he2e.2.2.2.2.2.1, he2e.2.2.2.2.2.2.1,
    he2e.2.2.2.2.2.2.2.1, he2e.2.2.2.2.2.2.2.2⟩

/-- **Concrete Non-Vacuity Witness (`x25519_1core_init_exists`, ZERO Kraken TCB):**
Constructively proves that the preconditions of `x25519_1core_end_to_end`,
`x25519_1core_constant_time`, `x25519_1core_bioSystemSteps`, `x25519_1core_safely`,
`x25519_1core_fair_terminates`, and `x25519_1core_qPicoRv32_end_to_end` are simultaneously
satisfiable (including `CoreBoundaryRel` for fabricated `1,202`-FF `qPicoRv32`). -/
theorem x25519_1core_init_exists :
    ∃ (q₀ : PicoRv32State) (sys₀ : BioSystem) (k u : List UInt8),
      sys₀.coreEnabled.get 0 = true ∧
      X25519Init k u (sys₀.cores.get 0) sys₀.shared ∧
      CoreBoundaryRel 0 q₀ (sys₀.cores.get 0) sys₀.shared := by
  let k : List UInt8 := List.replicate 32 0
  let u : List UInt8 := List.replicate 32 0
  have hImEx : ∃ im0 : Imem, x25519ImemLoaded im0 :=
    ⟨x25519LoadImem {}, x25519ImemLoaded_load {}⟩
  obtain ⟨im0, hIm0⟩ := hImEx
  let f0 : BioFifo := { entries := words8OfBytes k }
  let f1 : BioFifo := { entries := words8OfBytes u }
  let sh₀ : BioSharedState :=
    { ({} : BioSharedState) with
      imems := Vec4.mk im0 {} {} {}
      fifos := Vec4.mk f0 f1 {} {} }
  let preCore : BioCoreState := { regs := { ({} : BioRegs) with X2 := 0#32 } }
  let cRst : BioCoreState := BioCoreState.reset preCore
  let sys₀ : BioSystem :=
    { cores := Vec4.mk cRst cRst cRst cRst
    , coreEnabled := Vec4.mk true false false false
    , quantumEpoch := Vec4.replicate 0
    , shared := sh₀ }
  have hLoad : x25519Loaded sh₀ := hIm0
  have hInit : X25519Init k u (sys₀.cores.get 0) sys₀.shared :=
    ⟨rfl, rfl, hLoad, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRegs0 : absBioRegs witnessQ0.cpuregs.regs = preCore.regs := by
    have hZero : ∀ n i : Nat, (zeroQVec32 n).getD 0#32 i = 0#32 := by
      intro n; induction n with
      | zero => intro i; rfl
      | succ m ih =>
        intro i
        cases i with
        | zero => rfl
        | succ j => exact ih j
    dsimp only [witnessQ0, preCore, absBioRegs,
      LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRegsBio.readReg]
    simp only [hZero]
  obtain ⟨q₀, _, hRel₀⟩ :=
    qPicoRv32_reset_establishes_rel 0 witnessQ0 preCore sh₀ {} witnessRstInp
      hRegs0 ⟨by decide, by decide⟩ rfl (noQuantaRdAt_0000 hLoad)
  exact ⟨q₀, sys₀, k, u, rfl, hInit, hRel₀⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
