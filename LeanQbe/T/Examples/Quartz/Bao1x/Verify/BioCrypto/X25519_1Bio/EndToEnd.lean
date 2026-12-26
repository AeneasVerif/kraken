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

/-!
# X25519 1-Core End-to-End Verification (`x25519_tput_1core_sg`)

Chains `_start → main → Ladder → SafeGcdDriver → push8_x18 → cycle_count → halt (0x0000)` on
the exact linked binary `x25519_tput_1core_sg` (`3,856 B` `.text`, `0x0000..0x0F0F`, `240 B` stack):

1. Pure `BioIsa.stepCore` end-to-end refinement to `X25519.x25519Spec k u` (arbitrary
   per-step `BioCoreEnv`s, ZERO pre-halt traps, IMEM preserved,
   `FIFO2 = words8OfBytes (x25519Spec k u)`, `FIFO3.length = 1`, `trapped = true`).
2. Secret-independent timing-only constant-time theorem (`x25519_1core_constant_time`, uniform
   fixed PC trace `x25519TotalPCs` and step count `x25519TotalSteps`).
3. `BioIsa.System.BioSystemSteps` lift using **ONLY** `.coreStep 0 clk` (ZERO `.host _` events).
4. `Safely` safety + `LiveRank` (`WeakFairOn` → `LeadsTo`) fair termination.
5. Quartz `1,202`-FF `qPicoRv32` streaming RTL lift
   (`CoreRefines.qPicoRv32_refines_bioCoreSteps_stream`).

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
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [wordToBytesLE, bytesToWordLE, littleEndian, List.map, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.eq_of_toBitVec_eq
     apply BitVec.eq_of_toNat_eq
     simp [Nat.shiftRight_eq_div_pow]
     try omega)

private theorem words8OfBytes_length_aux (n : Nat) {bs : List UInt8} (h : bs.length = 4 * n) :
    (words8OfBytes bs).length = n := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | succ k ih =>
    rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩
    · simp at h
    · simp at h
      omega
    · simp at h
      omega
    · simp at h
      omega
    · refine congrArg Nat.succ (ih ?_)
      simp at h
      omega

theorem words8OfBytes_length {bs : List UInt8} (h : bs.length = 32) :
    (words8OfBytes bs).length = 8 :=
  words8OfBytes_length_aux 8 h

private theorem words32ToBytes_words8OfBytes_aux (n : Nat) {bs : List UInt8}
    (h : bs.length = 4 * n) : words32ToBytes (words8OfBytes bs) = bs := by
  induction n generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at h
  | succ k ih =>
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp at h
    · simp at h
      omega
    · simp at h
      omega
    · simp at h
      omega
    · have hrest : rest.length = 4 * k := by
        simp at h
        omega
      rw [words8OfBytes, words32ToBytes, wordToBytesLE_bytesToWordLE, ih hrest]
      rfl

theorem limbs32Val_words8OfBytes {bs : List UInt8} (h : bs.length = 32) :
    limbs32Val (words8OfBytes bs) = littleEndian bs := by
  calc limbs32Val (words8OfBytes bs)
      = littleEndian (words32ToBytes (words8OfBytes bs)) := (littleEndian_words32ToBytes _).symm
    _ = littleEndian bs := by rw [words32ToBytes_words8OfBytes_aux 8 h]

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
    have hx := x.isLt
    have hy := y.isLt
    have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
    have htl : limbs32Val xs = limbs32Val ys := by omega
    rw [hxy, limbs32Val_inj (Nat.succ.inj hlen) htl]

theorem words8_eq_encodeUCoordinate {ws : List (BitVec 32)} {x : Nat}
    (hlen : ws.length = 8) (hx : x < p25519) (hval : limbs32Val ws = x) :
    ws = words8OfBytes (encodeUCoordinate x) := by
  have heLen : (encodeUCoordinate x).length = 32 := decodeBytesAux_length _ 32
  have heVal : limbs32Val (words8OfBytes (encodeUCoordinate x)) = x := by
    have hlt256 : x < 2 ^ (8 * 32) := by
      unfold p25519 at hx
      omega
    rw [limbs32Val_words8OfBytes heLen, encodeUCoordinate, Nat.mod_eq_of_lt hx,
      littleEndian_decodeBytesAux 32 x hlt256]
  exact limbs32Val_inj (hlen.trans (words8OfBytes_length heLen).symm) (hval.trans heVal.symm)

private theorem p25519_pos : 0 < p25519 := by decide

private theorem safeGcdInv590_mod (z : Nat) : safeGcdInv590 (z % p25519) = safeGcdInv590 z := by
  unfold safeGcdInv590 safeGcdInvGen
  rw [Nat.mod_mod]

private theorem feMul_lt_p25519 (a b : Nat) : feMul a b < p25519 :=
  Nat.mod_lt _ p25519_pos

private theorem x25519_combine_output {x2Words outWords : List (BitVec 32)} {z2Nat : Nat}
    {stF : LadderState} (houtLen : outWords.length = 8)
    (hres : limbs32Val outWords = feMul (limbs32Val x2Words) (safeGcdInv590 z2Nat))
    (hx2 : limbs32Val x2Words % p25519 = (cswapNat stF.swap stF.x2 stF.x3).1 % p25519)
    (hz2 : z2Nat = (cswapNat stF.swap stF.z2 stF.z3).1 % p25519) :
    outWords = words8OfBytes (encodeUCoordinate
      (feMul (cswapNat stF.swap stF.x2 stF.x3).1
        (safeGcdInv590 (cswapNat stF.swap stF.z2 stF.z3).1))) := by
  have hfeEq : limbs32Val outWords =
      feMul (cswapNat stF.swap stF.x2 stF.x3).1
        (safeGcdInv590 (cswapNat stF.swap stF.z2 stF.z3).1) := by
    rw [hres, hz2, safeGcdInv590_mod, feMul, feMul, Nat.mul_mod, hx2, ← Nat.mul_mod]
  exact words8_eq_encodeUCoordinate houtLen (feMul_lt_p25519 _ _) hfeEq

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

private theorem list_len_app_singleton {α : Type} (a : List α) (x : α) :
    (a ++ [x]).length = a.length + 1 := by
  simp only [List.length_append, List.length_singleton]

private theorem x25519PreHaltPCs_def :
    x25519PreHaltPCs = startProloguePart1PCs ++ [0x0702#32] ++ ladderPart2PCs ++
      safeGcdDriverPCs ++ [0x088c#32] ++ epilogueAfterClkPCs := rfl

private theorem x25519TotalPCs_def :
    x25519TotalPCs = x25519PreHaltPCs ++ [0x089c#32] := rfl

private theorem x25519PreHaltSteps_def : x25519PreHaltSteps = x25519PreHaltPCs.length := rfl
private theorem x25519TotalSteps_def : x25519TotalSteps = x25519TotalPCs.length := rfl

private theorem x25519PreHaltSteps_eq :
    x25519PreHaltSteps = startProloguePart1PCs.length + 1 + ladderPart2PCs.length +
      safeGcdDriverPCs.length + 1 + epilogueAfterClkPCs.length :=
  x25519PreHaltSteps_def.trans <|
    (congrArg List.length x25519PreHaltPCs_def).trans (list_len_app6 _ _ _ _ _ _)

private theorem x25519TotalSteps_eq : x25519TotalSteps = x25519PreHaltSteps + 1 :=
  x25519TotalSteps_def.trans <|
    (congrArg List.length x25519TotalPCs_def).trans <|
      (list_len_app_singleton _ _).trans (congrArg (· + 1) x25519PreHaltSteps_def.symm)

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
      have hr : r = rd := of_decide_eq_true hopm
      subst hr
      intro env
      have h := stepCore_readClkId (rd := r) hload hnt hnp hpc heven hbound hd hwf hop hrd env
      simpa [hsz, hnext] using h
    | _ =>
      rw [hop] at hopm
      cases hopm

private theorem slBlock_exec (n pc0 : Nat) (ops : List (Nat × MiniOp × Nat))
    (c : BioCoreState) (sh : BioSharedState)
    (hdec : decodeSLBlock pc0 n = some ops) (hld : x25519Loaded sh)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = BitVec.ofNat 32 pc0)
    (hpre : SLBlockPre ops c sh) :
    ∃ c' sh', (c', sh') = evalSLBlock ops c sh ∧
      BioExecPCs (ops.map fun t => BitVec.ofNat 32 t.1) c sh c' sh' ∧
      x25519Loaded sh' ∧ BioNonFifoFrame sh sh' ∧ c'.trapped = false ∧ c'.pendingWb = none := by
  obtain ⟨a, b, d, e, f⟩ := bioExecPCs_of_slBlock n pc0 ops c sh hdec hld hnt hnp hpc hpre
  exact ⟨_, _, rfl, a, b, d, e, f⟩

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
  have hpre1a : SLBlockPre epi1aOps c sh := by
    dsimp only [epi1aOps, SLBlockPre, MiniPre]
    refine ⟨?_, trivial⟩
    simp only [BioFifo.readable, hf0]
    rfl
  obtain ⟨c1a, sh1a, hev1a, hex1a, hld1a, hfr1a, hnt1a, hnp1a⟩ :=
    slBlock_exec 1 0x088e epi1aOps c sh epi1a_dec hload hnt hnp hpc hpre1a
  have h1a : c1a.pc = 0x0890#32 ∧ c1a.regs.X2 = 0x0fc0#32 ∧ sh1a.imems = sh.imems ∧
      (sh1a.fifos.get 0).entries = [] ∧
      (∀ fid : FifoId, fid ≠ 0 → sh1a.fifos.get fid = sh.fifos.get fid) := by
    rcases Prod.mk.inj hev1a with ⟨rfl, rfl⟩
    rcases c with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc hsp
    subst hpc hsp
    dsimp only [epi1aOps, evalSLBlock, execMini, setSReg, BioRegs.set]
    exact ⟨by decide, rfl, rfl, by simp only [Vec4.get_set_same, hf0],
      fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
  obtain ⟨e1apc, e1asp, e1aim, e1af0, e1afo⟩ := h1a
  have hpre1b : SLBlockPre epi1bOps c1a sh1a := by
    dsimp only [epi1bOps, SLBlockPre, MiniPre]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨c1b0, sh1b0, hev1b, hex1b, hld1b, hfr1b, hnt1b, hnp1b⟩ :=
    slBlock_exec 4 0x0890 epi1bOps c1a sh1a epi1b_dec hld1a hnt1a hnp1a e1apc hpre1b
  have h1b : c1b0.pc = 0x0898#32 ∧ c1b0.regs.X10 = 0x0fc0#32 ∧ sh1b0 = sh1a := by
    rcases Prod.mk.inj hev1b with ⟨rfl, rfl⟩
    rcases c1a with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at e1apc e1asp
    subst e1apc e1asp
    dsimp only [epi1bOps, evalSLBlock, execMini, setSReg, getSReg, evalBinOp, evalImmOp,
      BioRegs.set, BioRegs.get]
    exact ⟨by decide, by decide, rfl⟩
  obtain ⟨e1pc, e1a0, rfl⟩ := h1b
  have hexJ := bioExecPCs_jal_tgt (c := c1b0) (sh := sh1b0) 0x0898 .x1 1302 2 0x089a#32 0x0dae#32
    (by decide) rfl rfl hld1b hnt1b hnp1b e1pc
  let c1b : BioCoreState := { setSReg c1b0 .x1 0x089a#32 with pc := 0x0dae#32 }
  have hnt1b' : c1b.trapped = false := hnt1b
  have hnp1b' : c1b.pendingWb = none := hnp1b
  have ha01b : c1b.regs.X10 = 0x0fc0#32 := by
    rcases c1b0 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    exact e1a0
  have hf2_1b : (sh1b0.fifos.get 2).entries = [] := by rw [e1afo 2 (by decide), hf2]
  have hf2Cap : (sh1b0.fifos.get 2).entries.length + 8 ≤ bioFifoDepth := by
    rw [hf2_1b]
    decide
  obtain ⟨c2, sh2, hex2, hld2, hfr2, _, hfo2, hf22, hnt2, hnp2, hpc2, _, _, _, _⟩ :=
    push8_x18_spec (c := c1b) (sh := sh1b0) (src := 0x0fc0#32) hld1b hnt1b' hnp1b' rfl ha01b
      (by decide) (by decide) hf2Cap
  have hpc2' : c2.pc = 0x089a#32 := by
    rw [hpc2]
    dsimp only [c1b, setSReg, BioRegs.set]
    decide
  have hf3_2 : (sh2.fifos.get 3).entries = [] := by
    rw [hfo2 3 (by decide), e1afo 3 (by decide), hf3]
  have hpre2 : SLBlockPre epi2Ops c2 sh2 := by
    dsimp only [epi2Ops, SLBlockPre, MiniPre]
    refine ⟨?_, trivial⟩
    simp only [BioFifo.writable, bioFifoDepth, hf3_2]
    decide
  obtain ⟨c3, sh3, hev2, hex3, hld3, hfr3, hnt3, hnp3⟩ :=
    slBlock_exec 1 0x089a epi2Ops c2 sh2 epi2_dec hld2 hnt2 hnp2 hpc2' hpre2
  have evalE2 : c3.pc = 0x089c#32 ∧ (sh3.fifos.get 3).entries = [c2.regs.X13] ∧
      (∀ fid : FifoId, fid ≠ 3 → sh3.fifos.get fid = sh2.fifos.get fid) := by
    rcases Prod.mk.inj hev2 with ⟨rfl, rfl⟩
    rcases c2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    dsimp only at hpc2'
    subst hpc2'
    dsimp only [epi2Ops, evalSLBlock, execMini, getSReg, BioRegs.get]
    refine ⟨by decide, ?_, fun fid hne => by rw [Vec4.get_set_of_ne _ (Ne.symm hne)]⟩
    simp only [BioFifo.push, BioFifo.writable, bioFifoDepth, Vec4.get_set_same, hf3_2]
    rfl
  obtain ⟨e2pc, e2f3, e2fo⟩ := evalE2
  have hexAll := (((hex1a.trans hex1b).trans hexJ).trans hex2).trans hex3
  have hpcList : (List.map (fun t => BitVec.ofNat 32 t.1) epi1aOps ++
      List.map (fun t => BitVec.ofNat 32 t.1) epi1bOps ++ [0x0898#32] ++ push8X18PCs ++
      List.map (fun t => BitVec.ofNat 32 t.1) epi2Ops) = epilogueAfterClkPCs := by
    simp only [epilogueAfterClkPCs, epi1aOps, epi1bOps, epi2Ops, List.map, List.cons_append,
      List.nil_append]
  rw [hpcList] at hexAll
  refine ⟨c3, sh3, hexAll, hld3, hfr1a.trans (hfr1b.trans (hfr2.trans hfr3)),
    by rw [e2fo 0 (by decide), hfo2 0 (by decide), e1af0],
    by rw [e2fo 1 (by decide), hfo2 1 (by decide), e1afo 1 (by decide), hf1],
    by rw [e2fo 2 (by decide), hf22, hf2_1b, List.nil_append, e1aim],
    congrArg List.length e2f3, hnt3, hnp3, e2pc⟩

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
  bioCoreAllStepped 0 c sh es = true

private theorem RunOk.append {p1 p2 : List (BitVec 32)} {c0 c1 c2 : BioCoreState}
    {s0 s1 s2 : BioSharedState} {e1 e2 : List BioCoreEnv}
    (h1 : RunOk p1 c0 s0 e1 c1 s1) (h2 : RunOk p2 c1 s1 e2 c2 s2) :
    RunOk (p1 ++ p2) c0 s0 (e1 ++ e2) c2 s2 := by
  have hr := bioCoreRunEnvs_append' 0 c0 s0 e1 e2
  have hp := bioCorePcTrace_append' 0 c0 s0 e1 e2
  have ha := bioCoreAllStepped_append' 0 c0 s0 e1 e2
  rw [h1.1] at hr hp ha
  refine ⟨hr.trans h2.1, hp.trans (by rw [h1.2.1, h2.2.1]), ?_⟩
  rw [ha, h1.2.2, h2.2.2]
  rfl

private theorem RunOk.step1 {c0 c1 : BioCoreState} {s0 s1 : BioSharedState}
    {e : BioCoreEnv} {pc0 : BitVec 32} (hpc : c0.pc = pc0)
    (hs : stepCore 0 c0 s0 e = (c1, s1, .stepped)) :
    RunOk [pc0] c0 s0 [e] c1 s1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bioCoreRunEnvs, hs]
  · simp only [bioCorePcTrace, hpc]
  · simp only [bioCoreAllStepped, hs]

private theorem split_envs_5 {α : Type} (xs : List α) {a b c d : Nat}
    (hlen : xs.length = a + 1 + b + c + 1 + d + 1) :
    ∃ (xs1 : List α) (e1 : α) (xs2 xs3 : List α) (e2 : α) (xs4 : List α) (e3 : α),
      xs = xs1 ++ [e1] ++ xs2 ++ xs3 ++ [e2] ++ xs4 ++ [e3] ∧
      xs1.length = a ∧ xs2.length = b ∧ xs3.length = c ∧ xs4.length = d := by
  have split1 : ∀ (l : List α) (m n : Nat), l.length = m + n →
      ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = m ∧ l2.length = n := by
    intro l m n hl
    refine ⟨l.take m, l.drop m, (List.take_append_drop m l).symm, ?_, ?_⟩
    · rw [List.length_take]
      omega
    · rw [List.length_drop]
      omega
  have splitSingle : ∀ (l : List α), l.length = 1 → ∃ x, l = [x] := by
    intro l hl
    rcases l with _ | ⟨x, _ | ⟨_, _⟩⟩
    · cases hl
    · exact ⟨x, rfl⟩
    · simp at hl
  obtain ⟨xs1, r1, h1, hl1, hr1⟩ := split1 xs a (1 + b + c + 1 + d + 1) (by omega)
  obtain ⟨u1, r2, h2, hu1, hr2⟩ := split1 r1 1 (b + c + 1 + d + 1) (by omega)
  obtain ⟨e1, rfl⟩ := splitSingle u1 hu1
  obtain ⟨xs2, r3, h3, hl2, hr3⟩ := split1 r2 b (c + 1 + d + 1) (by omega)
  obtain ⟨xs3, r4, h4, hl3, hr4⟩ := split1 r3 c (1 + d + 1) (by omega)
  obtain ⟨u2, r5, h5, hu2, hr5⟩ := split1 r4 1 (d + 1) (by omega)
  obtain ⟨e2, rfl⟩ := splitSingle u2 hu2
  obtain ⟨xs4, u3, h6, hl4, hu3⟩ := split1 r5 d 1 (by omega)
  obtain ⟨e3, rfl⟩ := splitSingle u3 hu3
  refine ⟨xs1, e1, xs2, xs3, e2, xs4, e3, ?_, hl1, hl2, hl3, hl4⟩
  rw [h1, h2, h3, h4, h5, h6]
  simp [List.append_assoc]

/-- **Core-0 End-to-End Correctness of `x25519_tput_1core_sg` (`BioIsa.stepCore`):**
For ANY 32-byte `(k, u)`, ANY initial state satisfying `X25519Init k u c sh`, and ANY
per-step environment list `envs` of length `x25519TotalSteps`:
- Every pre-halt instruction retires cleanly (`.stepped`, ZERO pre-halt traps/stalls),
- The PC trace equals the fixed secret-independent `x25519TotalPCs`,
- The final `.half 0x0000` sets `trapped = true`,
- IMEM and all non-FIFO architectural state (`BioNonFifoFrame`) are preserved,
- `FIFO2` contains the exact 8 little-endian words of `X25519.x25519Spec k u`,
- `FIFO3` contains the 1-word cycle count (`length = 1`). -/
theorem x25519_1core_end_to_end (hsg : SafeGcd590Assumptions)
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
  rcases hinit with ⟨hkLen, huLen, hld, hpc, hnt, hnp, _, _, hf0, hf1, hf2, hf3, _, _⟩
  have hlenEq : envs.length = startProloguePart1PCs.length + 1 + ladderPart2PCs.length +
      safeGcdDriverPCs.length + 1 + epilogueAfterClkPCs.length + 1 := by
    rw [hlen, x25519TotalSteps_eq, x25519PreHaltSteps_eq]
  obtain ⟨es1, eClk1, es2, es3, eClk2, es4, eHalt, heSplit, hl1, hl2, hl3, hl4⟩ :=
    split_envs_5 envs hlenEq
  -- Phase 1: _start + main prologue part 1 (0x0000 -> 0x0702)
  obtain ⟨c1, sh1, hex1, hld1, hfr1, h1f0, h1f1, h1f2, h1f3, hnt1, hnp1, hpc1, hsp1,
      hx2_1, hz2_1, hx3_1, hz3_1⟩ :=
    start_prologue_part1_spec hld hnt hnp hpc (words8OfBytes_length hkLen)
      (words8OfBytes_length huLen) hf0 hf1 hf2 hf3
  -- Phase 2: 0x0702 (mv a0, x31)
  have hstepClk1 := stepCore_readClk_at 0x0702 .x10 0x0704#32 (by decide) (by decide)
    (by decide) (by decide) (by decide) hld1 hnt1 hnp1 hpc1 eClk1
  let startCyc : BitVec 32 := 0#2 ++ eClk1.clkCount
  let c1b : BioCoreState := { setSReg c1 .x10 startCyc with pc := 0x0704#32 }
  have hsp1b : c1b.regs.X2 = 0x0f40#32 := by
    rcases c1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    exact hsp1
  -- Phase 3: Ladder part 2 (0x0704 -> 0x07ca)
  obtain ⟨c2, sh2, x2Words, hex2, hld2, hfr2, h2f0, h2f1, hx2Len, h2f2, h2f3,
      hnt2, hnp2, hpc2, hsp2, hx2V, hz2V, hz2Lt⟩ :=
    ladder_part2_spec (c := c1b) hld1 hnt1 hnp1 rfl hsp1b rfl (words8OfBytes_length huLen)
      h1f0 h1f1 h1f2 h1f3 hx2_1 hz2_1 hx3_1 hz3_1
  -- Phase 4: SafeGCD driver (0x07ca -> 0x088c)
  obtain ⟨c3, sh3, hex3, hld3, hfr3, h3f0, h3f1, h3f2, h3f3, hnt3, hnp3, hpc3, hsp3, hres3⟩ :=
    safeGcd_driver_spec hsg hld2 hnt2 hnp2 hpc2 hsp2 hz2Lt hx2Len h2f1 h2f2
  -- Phase 5: 0x088c (mv a3, x31)
  have hstepClk2 := stepCore_readClk_at 0x088c .x13 0x088e#32 (by decide) (by decide)
    (by decide) (by decide) (by decide) hld3 hnt3 hnp3 hpc3 eClk2
  let c3b : BioCoreState := { setSReg c3 .x13 (0#2 ++ eClk2.clkCount) with pc := 0x088e#32 }
  have hsp3b : c3b.regs.X2 = 0x0fc0#32 := by
    rcases c3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩
    exact hsp3
  -- Phase 6: Epilogue (0x088e -> 0x089c)
  obtain ⟨c4, sh4, hex4, hld4, hfr4, h4f0, h4f1, h4f2, h4f3, hnt4, hnp4, hpc4⟩ :=
    epilogue_after_clk_spec (c := c3b) hld3 hnt3 hnp3 rfl hsp3b (by rw [h3f0, h2f0]) h3f1 h3f2
      (by rw [h3f3, h2f3])
  -- Phase 7: Halt trap (0x089c) + stitch all 7 phases
  have hstepHalt := stepCore_haltTrap hld4 hnt4 hnp4 hpc4 eHalt
  let preEnvs := es1 ++ [eClk1] ++ es2 ++ es3 ++ [eClk2] ++ es4
  have hpreLen : preEnvs.length = x25519PreHaltSteps := by
    rw [x25519PreHaltSteps_eq, list_len_app6 es1 eClk1 es2 es3 eClk2 es4, hl1, hl2, hl3, hl4]
  have htakePre : envs.take x25519PreHaltSteps = preEnvs := by
    rw [heSplit, ← hpreLen, List.take_left]
  have hokPre : RunOk x25519PreHaltPCs c sh preEnvs c4 sh4 :=
    (((((RunOk.append (hex1 es1 hl1) (RunOk.step1 hpc1 hstepClk1)).append (hex2 es2 hl2)).append
      (hex3 es3 hl3)).append (RunOk.step1 hpc3 hstepClk2)).append (hex4 es4 hl4))
  have hrunTot : bioCoreRunEnvs 0 c sh envs = ({ c4 with trapped := true }, sh4) := by
    have h := bioCoreRunEnvs_append' 0 c sh preEnvs [eHalt]
    rw [hokPre.1] at h
    rw [heSplit, h]
    simp only [bioCoreRunEnvs, hstepHalt]
  have hpcAll : bioCorePcTrace 0 c sh envs = x25519TotalPCs := by
    have h := bioCorePcTrace_append' 0 c sh preEnvs [eHalt]
    rw [hokPre.1] at h
    rw [heSplit, h, hokPre.2.1]
    simp only [bioCorePcTrace, hpc4, x25519TotalPCs]
  have houtEq : (sh4.fifos.get 2).entries = words8OfBytes (x25519Spec k u) := by
    have hspec := x25519_1core_refines_spec hsg k u
    rw [← hspec, x25519Bio1Core, h4f2]
    rw [limbs32Val_words8OfBytes hkLen, limbs32Val_words8OfBytes huLen] at hx2V hz2V
    exact x25519_combine_output (readWords_length _ _ _) hres3 hx2V hz2V
  rw [hrunTot, htakePre]
  exact ⟨hokPre.2.2, hpcAll, hld4, hfr1.trans (hfr2.trans (hfr3.trans hfr4)), rfl,
    h4f0, h4f1, houtEq, h4f3⟩

/-- **Timing-Only Constant-Time Theorem (`x25519_1core_constant_time`):**
For ANY two 32-byte input pairs `(k₁, u₁)` and `(k₂, u₂)` and ANY per-step environment list
`envs` of length `x25519TotalSteps`, Core 0 executes the **identical** PC trace `x25519TotalPCs`
and retires every pre-halt step cleanly. -/
theorem x25519_1core_constant_time (hsg : SafeGcd590Assumptions)
    {k₁ u₁ k₂ u₂ : List UInt8} {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    (h₁ : X25519Init k₁ u₁ c₁ sh₁) (h₂ : X25519Init k₂ u₂ c₂ sh₂)
    (envs : List BioCoreEnv) (hlen : envs.length = x25519TotalSteps) :
    bioCorePcTrace 0 c₁ sh₁ envs = bioCorePcTrace 0 c₂ sh₂ envs ∧
    bioCoreAllStepped 0 c₁ sh₁ (envs.take x25519PreHaltSteps) = true ∧
    bioCoreAllStepped 0 c₂ sh₂ (envs.take x25519PreHaltSteps) = true := by
  have r₁ := x25519_1core_end_to_end hsg h₁ envs hlen
  have r₂ := x25519_1core_end_to_end hsg h₂ envs hlen
  exact ⟨r₁.2.1.trans r₂.2.1.symm, r₁.1, r₂.1⟩

/-! ## 4. `BioSystemSteps` Lift (`.coreStep 0 clk` ONLY), `Safely`, & `LiveRank` Fair Termination -/

/-- Lift `bioCoreRunEnvs 0` directly to `BioSystemSteps` using **ONLY** `.coreStep 0 clk`
(zero `.host _` events), preserving Cores 1..3, `coreEnabled`, and `quantumEpoch`. -/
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
      cases sys with
      | mk cs ce qe sh =>
        cases cs
        rfl
    rw [hsEq]
    exact .nil sys
  | cons clk rest ih =>
    simp only [List.map_cons, bioCoreRunEnvs]
    rcases hst : stepCore 0 (sys.cores.get 0) sys.shared { quantum := false, clkCount := clk } with
      ⟨c1, sh1, st⟩
    let s1 : BioSystem := { sys with cores := sys.cores.set 0 c1, shared := sh1 }
    have hstep1 : (stepSystem sys (.coreStep 0 clk)).1 = s1 := by
      simp [stepSystem, hen, hst, s1]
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
      | mk cs ce qe sh =>
        cases cs
        rfl
    rw [← hsEq]
    exact .cons hstep1 htail

/-- **Full-System `BioSystemSteps` Theorem (`.coreStep 0 clk` ONLY — ZERO `.host _` events!):** -/
theorem x25519_1core_bioSystemSteps (hsg : SafeGcd590Assumptions)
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
  have hrun := x25519_1core_end_to_end hsg hinit envs (by simp [envs, hlen])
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
        exact (applyDeviceWrite_trapped ck shk wb.rd wb.wdata).trans hnt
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
                exact (applyDeviceWrite_trapped ck _ _ _).trans hnt
              · split at hst <;> cases hst
            · cases hst
              rfl

private theorem x25519_pre_halt_untrapped {k u : List UInt8} {c : BioCoreState}
    {sh : BioSharedState} (hsg : SafeGcd590Assumptions) (hinit : X25519Init k u c sh)
    (envs : List BioCoreEnv) (hlt : envs.length < x25519TotalSteps) :
    (bioCoreRunEnvs 0 c sh envs).1.trapped = false := by
  have htotEq : x25519TotalSteps = x25519PreHaltSteps + 1 := x25519TotalSteps_eq
  let env0 : BioCoreEnv := {}
  let pad : List BioCoreEnv := List.replicate (x25519TotalSteps - envs.length) env0
  have hfullLen : (envs ++ pad).length = x25519TotalSteps := by
    simp only [pad, List.length_append, List.length_replicate]
    omega
  have hfull := x25519_1core_end_to_end hsg hinit (envs ++ pad) hfullLen
  have hpre : (envs ++ pad).take x25519PreHaltSteps =
      envs ++ List.replicate (x25519PreHaltSteps - envs.length) env0 := by
    rw [List.take_append, List.take_of_length_le (by omega)]
    simp only [pad, List.take_replicate,
      show min (x25519PreHaltSteps - envs.length) (x25519TotalSteps - envs.length) =
        x25519PreHaltSteps - envs.length by omega]
  have hall := hfull.1
  rw [hpre] at hall
  have htr : ∀ (es : List BioCoreEnv) (ck : BioCoreState) (shk : BioSharedState),
      ck.trapped = false → bioCoreAllStepped 0 ck shk es = true →
      (bioCoreRunEnvs 0 ck shk es).1.trapped = false := by
    intro es
    induction es with
    | nil =>
      intro ck _ hnt _
      exact hnt
    | cons e rest ih =>
      intro ck shk _ ha
      simp only [bioCoreAllStepped, bioCoreRunEnvs] at ha ⊢
      rcases hst : stepCore 0 ck shk e with ⟨c1, sh1, st⟩
      rw [hst] at ha
      cases st <;> try cases ha
      exact ih c1 sh1 (stepCore_trapped_false_of_stepped hst) ha
  have hallEnvs : bioCoreAllStepped 0 c sh envs = true := by
    have h := bioCoreAllStepped_append' 0 c sh envs
      (List.replicate (x25519PreHaltSteps - envs.length) env0)
    rw [h] at hall
    exact (Bool.and_eq_true _ _ |>.mp hall).1
  exact htr envs c sh hinit.2.2.2.2.1 hallEnvs

/-- **`Safely` Safety Theorem for `x25519_tput_1core_sg` on `BioSystem`:**
Starting from `sys₀` with Core 0 enabled and `X25519Init k u`, Core 0 safely steps under
`.coreStep 0 clk` transitions, never trapping early, and upon halting yields exact
`words8OfBytes (x25519Spec k u)` in FIFO2 and 1-word cycle count in FIFO3. -/
theorem x25519_1core_safely (hsg : SafeGcd590Assumptions)
    {k u : List UInt8} (sys₀ : BioSystem)
    (hen : sys₀.coreEnabled.get 0 = true)
    (hinit : X25519Init k u (sys₀.cores.get 0) sys₀.shared) :
    Safely (fun s R => ∀ clk : BitVec 30, R (stepSystem s (.coreStep 0 clk)).1)
      (fun s => x25519Loaded s.shared ∧ (s.cores.get 0).trapped = true ∧
        (s.shared.fifos.get 2).entries = words8OfBytes (x25519Spec k u) ∧
        (s.shared.fifos.get 3).entries.length = 1) sys₀ := by
  refine ⟨X25519SysInv k u sys₀, ?_, ?_⟩
  · refine ⟨[], Nat.zero_le _, .nil _, rfl, fun _ => hinit.2.2.2.2.1, fun h => ?_⟩
    rw [List.length_nil, x25519TotalSteps_eq] at h
    omega
  · intro s ⟨clks, hle, hsteps, hce, hpre, hpost⟩
    by_cases hdone : clks.length = x25519TotalSteps
    · exact .inl (hpost hdone)
    · right
      refine ⟨fun s' => ∃ clk, s' = (stepSystem s (.coreStep 0 clk)).1, fun clk => ⟨clk, rfl⟩, ?_⟩
      rintro s' ⟨clk, rfl⟩
      have hsteps' : BioSystemSteps ((clks ++ [clk]).map fun c => BioEvent.coreStep 0 c) sys₀
          (stepSystem s (.coreStep 0 clk)).1 := by
        rw [List.map_append, List.map_singleton]
        exact bioSystemSteps_append hsteps (.cons rfl (.nil _))
      have hce' : (stepSystem s (.coreStep 0 clk)).1.coreEnabled = sys₀.coreEnabled := by
        simp [stepSystem, hce, hen]
      have hle' : (clks ++ [clk]).length ≤ x25519TotalSteps := by
        simp only [List.length_append, List.length_singleton]
        omega
      refine ⟨clks ++ [clk], hle', hsteps', hce', ?_, ?_⟩
      · intro hlt
        have hcan := bioCoreRunEnvs_to_bioSystemSteps sys₀ hen (clks ++ [clk])
        have heq := bioSystemSteps_det hsteps' hcan
        rw [heq, Vec4.get_set_same]
        exact x25519_pre_halt_untrapped hsg hinit
          ((clks ++ [clk]).map fun c => { quantum := false, clkCount := c }) (by simpa using hlt)
      · intro heqLen
        obtain ⟨c', sh', hsys', hld', _, htr', _, _, hf2', hf3'⟩ :=
          x25519_1core_bioSystemSteps hsg sys₀ hen hinit (clks ++ [clk]) heqLen
        have heq := bioSystemSteps_det hsteps' hsys'
        rw [heq, Vec4.get_set_same]
        exact ⟨hld', htr', hf2', hf3'⟩

/-- **`LiveRank` Fair Termination Theorem (`x25519_1core_fair_terminates`):**
Any discrete trace of `(stepCount, BioSystem)` advancing by `.coreStep 0 clk` (or stuttering)
under `WeakFairOn` fairness `LeadsTo` halted Core 0 with exact `words8OfBytes (x25519Spec k u)`
in FIFO2 and 1-word cycle count in FIFO3. -/
theorem x25519_1core_fair_terminates (hsg : SafeGcd590Assumptions)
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
      have hle := (hinv i).1
      exact ⟨i, Nat.le_refl i, Or.inl (by omega)⟩
    · refine Kraken.leadsTo_wf1 hfair ?_ ?_ ?_
      · intro i ⟨_, hr⟩
        rcases hmono i with heq | hinc
        · exact Or.inr ⟨trivial, by omega⟩
        · have hle := (hinv (i + 1)).1
          exact Or.inl (Or.inr ⟨trivial, by omega⟩)
      · intro i ⟨_, hr⟩
        have := (hinv i).1
        omega
      · intro i ⟨_, hr⟩ hinc
        have hle := (hinv (i + 1)).1
        exact Or.inr ⟨trivial, by omega⟩
  refine hterm.mono (fun _ h => h) fun i hlen => ?_
  obtain ⟨c', sh', hsys', hld', _, htr', _, _, hf2', hf3'⟩ :=
    x25519_1core_bioSystemSteps hsg sys₀ hen hinit (tr i).1 hlen
  have heq := bioSystemSteps_det (hinv i).2 hsys'
  rw [heq, Vec4.get_set_same]
  exact ⟨hld', htr', hf2', hf3'⟩

/-! ## 5. Quartz `1,202`-FF `qPicoRv32` Streaming RTL Lift -/

/-- Reachable `(BioCoreState, BioSharedState)` invariant along Core 0's execution of
`x25519_tput_1core_sg` from `(c₀, sh₀)`. -/
def X25519CoreReach (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (c : BioCoreState) (sh : BioSharedState) : Prop :=
  ∃ es : List BioCoreEnv, bioCoreRunEnvs 0 c₀ sh₀ es = (c, sh)

/-- **Quartz `1,202`-FF `qPicoRv32` Streaming End-to-End Lift:**
Under arbitrary `BusLive readys` wait-state streams, arbitrary per-cycle `envs : Nat → BioCoreEnv`,
initial `CoreBoundaryRel 0 q₀ c₀ sh₀`, `X25519Init k u c₀ sh₀`, and `StepPrecondStream` along
reachable states, the fabricated `1,202`-FF `qPicoRv32` RTL executes `x25519_tput_1core_sg` to
halt (`trapped = true`) with exact `words8OfBytes (X25519.x25519Spec k u)` in FIFO2, 1-word cycle
count in FIFO3, and IMEM preserved. -/
theorem x25519_1core_qPicoRv32_end_to_end (hsg : SafeGcd590Assumptions)
    {k u : List UInt8} (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hrel : CoreBoundaryRel 0 q₀ c₀ sh₀)
    (hinit : X25519Init k u c₀ sh₀)
    (hPre : ∀ c sh t, X25519CoreReach c₀ sh₀ c sh → StepPrecondStream 0 c sh (envs t)) :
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
  have hInvNext : ∀ c sh tRd tWb, X25519CoreReach c₀ sh₀ c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c1, sh1, _) := stepCore 0 c sh stepEnv
      X25519CoreReach c₀ sh₀ c1 sh1 := by
    rintro c sh tRd tWb ⟨es, hes⟩
    let stepEnv : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    refine ⟨es ++ [stepEnv], ?_⟩
    have h := bioCoreRunEnvs_append' 0 c₀ sh₀ es [stepEnv]
    rw [hes] at h
    rw [h]
    rfl
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream 0 q₀ c₀ sh₀ envs readys t0 x25519TotalSteps
      hlive hrel (X25519CoreReach c₀ sh₀) ⟨[], rfl⟩ hPre hInvNext
  rw [bioCoreSteps_eq_bioCoreRunEnvs] at hrun hrel'
  have he2e := x25519_1core_end_to_end hsg hinit stepEnvs hlen
  rcases hres : bioCoreRunEnvs 0 c₀ sh₀ stepEnvs with ⟨c', sh'⟩
  rw [hres] at hrun hrel' he2e
  exact ⟨K, stepEnvs, q', c', sh', hK, hlen, halign, hrun, hrel',
    he2e.2.2.1, he2e.2.2.2.1, he2e.2.2.2.2.1, he2e.2.2.2.2.2.1, he2e.2.2.2.2.2.2.1,
    he2e.2.2.2.2.2.2.2.1, he2e.2.2.2.2.2.2.2.2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
