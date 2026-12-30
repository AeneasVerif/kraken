/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.StaticCerts
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.MultiBioX25519
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridgeScratch
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopCoreGpioBridge
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Shared Assembly, `KrakenBridgeScratch`, `qPicoRv32`, and `BioSystem` Helpers
(`X25519Multi.Common`)

Shared infrastructure for Stage 5a per-core and multi-core `BioSystem` verification of
`x25519_3bio` (3 binaries) and `x25519_4bio` (4 binaries).

**TCB & Firewall Discipline:**
- Uses `KrakenBridgeScratch` (`stepCore_simulates_byteStep1_scratch` /
  `bioCore_runs_of_kraken_scratch_eventually_anyEnv`) strictly *internally*;
  top-level theorems exported in `Core3PerCore`, `Core3System`, `Core4PerCore`, and `Core4System`
  mention **ZERO `Kraken.RISCV` types**!
- Never places `Operation.interp`, `OpCode.wp`, or `ArrVals` inside `simp`/`simp only`/`simp_all`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

/-! ## 1. Linked-Binary IMEM Loading & Slice Extraction (Pure `BioIsa`) -/

@[expose] public section

/-- 32-bit word stream of a linked `BioCryptoImage` (packed little-endian from `.text`). -/
def bioImageWords (img : BioCryptoImage) : List (BitVec 32) :=
  bioHalfwordsToWords img.textHalfwords

/-- Load a linked `BioCryptoImage` into a core's 4 KiB private `Imem` starting at word `0`. -/
def loadBioImageImem (img : BioCryptoImage) (init : Imem := {}) : Imem :=
  init.loadWords 0#10 (bioImageWords img)

/-- Predicate: `im` holds every linked instruction word of `img` at `0 .. len - 1`. -/
def bioImageLoaded (img : BioCryptoImage) (im : Imem) : Prop :=
  ∀ (i : Nat) (h : i < (bioImageWords img).length),
    im.readWord (BitVec.ofNat 10 i) = (bioImageWords img)[i]

/-- Extract the halfword slice `[startOff, endOff)` (even byte offsets) of `img`. -/
def bioSliceHalfwords (img : BioCryptoImage) (startOff endOff : Nat) : List (BitVec 16) :=
  (img.textHalfwords.drop (startOff / 2)).take ((endOff - startOff) / 2)

/-- Extract the raw byte slice `[startOff, endOff)` of `img`. -/
def bioSliceBytes (img : BioCryptoImage) (startOff endOff : Nat) : ByteArray :=
  bioHalfwordsToBytes (bioSliceHalfwords img startOff endOff)

/-- Chunk-aware O(chunks) halfword lookup (recursion depth ≤ 64, never flattens `.text`!). -/
def chunksGetHw : List (List (BitVec 16)) → Nat → Option (BitVec 16)
  | [], _ => none
  | c :: rest, k => if k < c.length then c[k]? else chunksGetHw rest (k - c.length)

def regionGetHw : BioTextRegion → Nat → Option (BitVec 16)
  | .exec cs, k => chunksGetHw cs k
  | .haltTrap n, k => if k < n then some 0x0000#16 else none
  | .inlinePool ws, k =>
    match ws[k / 2]? with
    | none => none
    | some w => some (if k % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16)

def regionsGetHw : List BioTextRegion → Nat → Option (BitVec 16)
  | [], _ => none
  | r :: rest, k =>
    let n := r.hwLen
    if k < n then regionGetHw r k else regionsGetHw rest (k - n)

/-- Chunk-aware halfword lookup for a `BioCryptoImage` at halfword index `k`. -/
def bioImageGetHw (img : BioCryptoImage) (k : Nat) : Option (BitVec 16) :=
  regionsGetHw img.textRegions k

/-- Chunk-aware 32-bit word lookup for a `BioCryptoImage` at word index `w` (depth ≤ 64!). -/
def bioImageGetWord (img : BioCryptoImage) (w : Nat) : Option (BitVec 32) :=
  match bioImageGetHw img (2 * w), bioImageGetHw img (2 * w + 1) with
  | some lo, some hi => some (hi ++ lo)
  | some lo, none    => some (0x0001#16 ++ lo)
  | none, _          => none

/-- Chunk-aware slice extraction `[startOff, endOff)` (even byte offsets, depth ≤ 64!). -/
def bioImageSliceHws (img : BioCryptoImage) (startOff endOff : Nat) : List (BitVec 16) :=
  let rec go (k count : Nat) (acc : List (BitVec 16)) : List (BitVec 16) :=
    match count with
    | 0 => acc.reverse
    | n + 1 =>
      match bioImageGetHw img k with
      | some hw => go (k + 1) n (hw :: acc)
      | none    => acc.reverse
  go (startOff / 2) ((endOff - startOff) / 2) []

/-- Chunk-aware tail-recursive pure-scratch check on `[startOff, endOff)`. -/
def checkBioSlicePureScratch (img : BioCryptoImage) (startOff endOff : Nat) : Bool :=
  let rec go (pc rem : Nat) : Bool :=
    match rem with
    | 0 => true
    | n + 1 =>
      match bioImageGetHw img (pc / 2) with
      | none => false
      | some lo =>
        if lo.extractLsb' 0 2 == 3#2 then
          match n, bioImageGetHw img (pc / 2 + 1) with
          | 0, _ | _, none => false
          | m + 1, some hi =>
            match bioDecode lo (hi ++ lo) with
            | some d => if isPureRv32eScratchBioInstr d then go (pc + 4) m else false
            | none   => false
        else
          match bioDecode lo (0#16 ++ lo) with
          | some d => if isPureRv32eScratchBioInstr d then go (pc + 2) n else false
          | none   => false
  go startOff ((endOff - startOff) / 2)

/-- Chunk-aware exhaustive check that `x30` (`bioEventRd`) is read ONLY at byte offsets in
`allowed` across every `.exec` chunk of `img` (recursion depth ≤ 64!). -/
def checkChunkEventWaitsAt (allowed : List Nat) (basePc : Nat) : List (BitVec 16) → Bool
  | [] => true
  | [lo] =>
    if lo.extractLsb' 0 2 == 3#2 then true
    else match bioDecode lo (0#16 ++ lo) with
      | some d => (!bioEventRd d) || (basePc ∈ allowed)
      | none   => true
  | lo :: hi :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      match bioDecode lo (hi ++ lo) with
      | some d => ((!bioEventRd d) || (basePc ∈ allowed)) &&
                  checkChunkEventWaitsAt allowed (basePc + 4) rest
      | none   => checkChunkEventWaitsAt allowed (basePc + 2) (hi :: rest)
    else
      match bioDecode lo (0#16 ++ lo) with
      | some d => ((!bioEventRd d) || (basePc ∈ allowed)) &&
                  checkChunkEventWaitsAt allowed (basePc + 2) (hi :: rest)
      | none   => checkChunkEventWaitsAt allowed (basePc + 2) (hi :: rest)

def checkOnlyEventWaitsAt (img : BioCryptoImage) (allowed : List Nat) : Bool :=
  let rec goChunks (pc : Nat) : List (List (BitVec 16)) → Bool
    | [] => true
    | c :: rest =>
      if checkChunkEventWaitsAt allowed pc c then goChunks (pc + c.length * 2) rest else false
  let rec goRegs (pc : Nat) : List BioTextRegion → Bool
    | [] => true
    | .exec cs :: rest =>
      if goChunks pc cs then goRegs (pc + (BioTextRegion.exec cs).hwLen * 2) rest else false
    | r :: rest => goRegs (pc + r.hwLen * 2) rest
  goRegs 0 img.textRegions

/-- 8-word little-endian encoding of a 32-byte X25519 scalar or u-coordinate. -/
def words8OfBytes (bs : List UInt8) : List (BitVec 32) :=
  List.ofFn fun (i : Fin 8) =>
    let k := 4 * i.val
    bytesToWordLE (bs.getD k 0) (bs.getD (k + 1) 0) (bs.getD (k + 2) 0) (bs.getD (k + 3) 0)

/-- RFC 7748 scalar clamping on word 0 (`w0 &= -8`). -/
def clampWord0 (w0 : BitVec 32) : BitVec 32 := w0 &&& BitVec.ofInt 32 (-8)

/-- RFC 7748 scalar clamping on word 7 (`(w7 & 0x7FFF_FFFF) | 0x4000_0000`). -/
def clampWord7 (w7 : BitVec 32) : BitVec 32 :=
  ((w7 <<< 1) >>> 1) ||| 0x40000000#32

/-- RFC 7748 u-coordinate bit-255 clearing on word 7 (`w7 & 0x7FFF_FFFF`). -/
def clearTopBit (w7 : BitVec 32) : BitVec 32 :=
  (w7 <<< 1) >>> 1

/-- Uniform-PC / fixed-step-count constant-time execution trace of a single BIO core over
`n` steps (`BioIsa.stepCore`): at every step `t < n`, the core's PC equals the secret-independent
schedule `pcs t` and retires with `.stepped`. -/
def UniformPcCoreRun (cid : CoreId) (n : Nat) (pcs : Fin n → BitVec 32)
    (envs : Fin n → BioCoreEnv) (c0 : BioCoreState) (sh0 : BioSharedState) : Prop :=
  ∃ cs : Fin (n + 1) → BioCoreState, ∃ shs : Fin (n + 1) → BioSharedState,
    cs 0 = c0 ∧ shs 0 = sh0 ∧
    ∀ t : Fin n,
      (cs t.castSucc).pc = pcs t ∧
      stepCore cid (cs t.castSucc) (shs t.castSucc) (envs t) =
        (cs t.succ, shs t.succ, .stepped)

/-- Shared-state frame preserved by every pure RV32E+C+Zmmul+`{x26,x27}` compute block. -/
def PureComputeSharedFrame (cid : CoreId) (sh₀ sh' : BioSharedState) : Prop :=
  sh'.fifos = sh₀.fifos ∧ sh'.gpio = sh₀.gpio ∧ sh'.eventBits = sh₀.eventBits ∧
  sh'.fifoEvents = sh₀.fifoEvents ∧ sh'.filter = sh₀.filter ∧ sh'.irqCfg = sh₀.irqCfg ∧
  ∀ c' : CoreId, c' ≠ cid → sh'.imems.get c' = sh₀.imems.get c'

end

/-! ## 2. O(1) `loadWords` & Fetch/Decode Infrastructure -/

private theorem loadWords_go_readWord {n : Nat} (base : BitVec n) :
    ∀ (idx : Nat) (m : WordMem n) (ws : List (BitVec 32)),
      idx + ws.length ≤ 2 ^ n →
      ∀ (k : Nat) (hk : k < ws.length),
        (WordMem.loadWords.go base idx m ws).readWord (base + BitVec.ofNat n (idx + k)) = ws[k]
  | _, _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | idx, m, w :: ws, hbound, 0, _ => by
    unfold WordMem.loadWords.go
    have hne : ∀ (j : Nat) (m' : WordMem n) (ys : List (BitVec 32)),
        idx < j → j + ys.length ≤ 2 ^ n →
        (WordMem.loadWords.go base j m' ys).readWord (base + BitVec.ofNat n idx) =
          m'.readWord (base + BitVec.ofNat n idx) := by
      intro j m' ys
      induction ys generalizing j m' with
      | nil =>
        intros
        rfl
      | cons y ys ih =>
        intro hlt hbd
        unfold WordMem.loadWords.go
        rw [ih (j + 1) _ (by omega) (by
            simp at hbd
            omega)]
        refine WordMem.readWord_writeWord_ne m' (fun heq => ?_) y
        have hsub : BitVec.ofNat n j = BitVec.ofNat n idx := by
          have := congrArg (fun x => x - base) heq
          simpa [BitVec.add_comm base] using this
        have hnat := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by
            simp at hbd
            omega),
            Nat.mod_eq_of_lt (by
                simp at hbd
                omega)] at hnat
        omega
    simpa [Nat.add_zero] using
      (hne (idx + 1) (m.writeWord (base + BitVec.ofNat n idx) w) ws (by omega)
        (by
            simp at hbound
            omega)).trans (WordMem.readWord_writeWord_same m _ w)
  | idx, m, w :: ws, hbound, k + 1, hk => by
    unfold WordMem.loadWords.go
    have hstep := loadWords_go_readWord base (idx + 1)
      (m.writeWord (base + BitVec.ofNat n idx) w) ws (by
          simp at hbound
          omega) k
      (Nat.lt_of_succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hstep

public theorem bioImageLoaded_loadBioImageImem (img : BioCryptoImage) (init : Imem := {})
    (hlen : (bioImageWords img).length ≤ 1024) :
    bioImageLoaded img (loadBioImageImem img init) := by
  intro i hi
  have h := loadWords_go_readWord (n := 10) 0#10 0 init (bioImageWords img)
    (by simpa using hlen) i hi
  simpa [loadBioImageImem, WordMem.loadWords] using h

public theorem bioReadWord32_local_lt (cid : CoreId) (sh : BioSharedState)
    (a : BitVec 32) (widx : BitVec 10) (w : BitVec 32)
    (hlt : a.toNat < 0x1000) (hidx : a.extractLsb' 2 10 = widx)
    (hw : (sh.imems.get cid).readWord widx = w) :
    bioReadWord32 cid sh a = w := by
  have hal : (a &&& ~~~3#32).extractLsb' 28 4 = 0#4 := by wnf_omega
  have h2 : (a &&& ~~~3#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [hal, h2, hidx]
  exact hw

public theorem bioFetchHalf_of_word0 (cid : CoreId) (sh : BioSharedState)
    (pc : BitVec 32) (widx : BitVec 10) (w : BitVec 32)
    (hlt : pc.toNat < 0x1000) (hal0 : pc.getLsbD 1 = false)
    (hidx : pc.extractLsb' 2 10 = widx) (hw : (sh.imems.get cid).readWord widx = w) :
    bioFetchHalf cid sh pc = w.extractLsb' 0 16 := by
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_local_lt cid sh pc widx w hlt hidx hw, hal0]
  rfl

public theorem bioFetchHalf_of_word2 (cid : CoreId) (sh : BioSharedState)
    (pc : BitVec 32) (widx : BitVec 10) (w : BitVec 32)
    (hlt : pc.toNat < 0x1000) (hal1 : pc.getLsbD 1 = true)
    (hidx : pc.extractLsb' 2 10 = widx) (hw : (sh.imems.get cid).readWord widx = w) :
    bioFetchHalf cid sh pc = w.extractLsb' 16 16 := by
  unfold bioFetchHalf bioReadHalf
  rw [bioReadWord32_local_lt cid sh pc widx w hlt hidx hw, hal1]
  rfl

public theorem bioFetchWord32_of_aligned_word (cid : CoreId) (sh : BioSharedState)
    (pc : BitVec 32) (widx : BitVec 10) (w : BitVec 32)
    (hlt : pc.toNat < 0xFFE) (hal0 : pc.getLsbD 1 = false) (heven : pc.getLsbD 0 = false)
    (hidx : pc.extractLsb' 2 10 = widx) (hw : (sh.imems.get cid).readWord widx = w) :
    bioFetchWord32 cid sh pc = w := by
  have h0 : pc.toNat % 2 = 0 := by
    simpa [BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two] using heven
  have h1 : (pc.toNat / 2) % 2 = 0 := by
    simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.one_and_eq_mod_two] using hal0
  have hlt2 : (pc + 2#32).toNat < 0x1000 := by wnf_omega
  have hpc2_idx : (pc + 2#32).extractLsb' 2 10 = widx := by
    subst hidx
    wnf_omega
  have hpc2_b1 : (pc + 2#32).getLsbD 1 = true := by
    have hadd : (pc + 2#32).toNat = pc.toNat + 2 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      Nat.one_and_eq_mod_two, hadd, bne_iff_ne]
    omega
  have hr0 : bioReadHalf cid sh pc = w.extractLsb' 0 16 :=
    bioFetchHalf_of_word0 cid sh pc widx w (by omega) hal0 hidx hw
  have hr1 : bioReadHalf cid sh (pc + 2#32) = w.extractLsb' 16 16 :=
    bioFetchHalf_of_word2 cid sh (pc + 2#32) widx w hlt2 hpc2_b1 hpc2_idx hw
  unfold bioFetchWord32
  dsimp only
  rw [hr0, hr1]
  wnf_omega

public theorem bioFetchWord32_of_split_words (cid : CoreId) (sh : BioSharedState)
    (pc : BitVec 32) (w0Idx w1Idx : BitVec 10) (w0 w1 : BitVec 32)
    (hlt0 : pc.toNat < 0x1000) (hlt1 : (pc + 2#32).toNat < 0x1000)
    (hal1 : pc.getLsbD 1 = true) (hal2 : (pc + 2#32).getLsbD 1 = false)
    (hidx0 : pc.extractLsb' 2 10 = w0Idx) (hidx1 : (pc + 2#32).extractLsb' 2 10 = w1Idx)
    (hw0 : (sh.imems.get cid).readWord w0Idx = w0)
    (hw1 : (sh.imems.get cid).readWord w1Idx = w1) :
    bioFetchWord32 cid sh pc = w1.extractLsb' 0 16 ++ w0.extractLsb' 16 16 := by
  have hr0 : bioReadHalf cid sh pc = w0.extractLsb' 16 16 :=
    bioFetchHalf_of_word2 cid sh pc w0Idx w0 hlt0 hal1 hidx0 hw0
  have hr1 : bioReadHalf cid sh (pc + 2#32) = w1.extractLsb' 0 16 :=
    bioFetchHalf_of_word0 cid sh (pc + 2#32) w1Idx w1 hlt1 hal2 hidx1 hw1
  unfold bioFetchWord32
  dsimp only
  rw [hr0, hr1]

/-! ## 3. Bomb-Free `stepCoreCleanOp` Lemmas for 16-bit RV32C `c.mv` (`.ADD rd .x0 rs`) & Park/Trap
-/

private theorem pc_roundtrip32 (pc32 : BitVec 32) (sz : Nat) :
    (Int64.ofBitVec (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32
      &&& ~~~1#32 = (pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

private theorem execBioDatapathOp_add_x0 (cid : CoreId) (sh : BioSharedState)
    (evalRegs : Kraken.RISCV.RegFile 32) (pc32 : BitVec 32) (rd rs : Kraken.RISCV.Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (h0 : evalRegs.get .x0 = 0#32) :
    execBioDatapathOp cid sh evalRegs pc32 (.ADD rd .x0 rs) sz (some rd) =
      some (((pc32 + BitVec.ofNat 32 sz) &&& ~~~1#32), some (evalRegs.get rs), sh) := by
  unfold execBioDatapathOp
  dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects]
  simp only [show isFenceOp (.ADD rd .x0 rs) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, h0, BitVec.zero_add, Kraken.RISCV.RegFile.get_set_same _ hrd0,
    pc_roundtrip32]

private theorem add_x0_lt16_props (core : BioCoreState) (sh : BioSharedState)
    (rd rs : Kraken.RISCV.Reg) (hrs : rs.toNat < 16) :
    checkArchReadBlock core sh (.ADD rd .x0 rs) = none ∧
    archFifoRdMask (.ADD rd .x0 rs) = 0#4 ∧
    archHasSideEffectOrVolatileRead (.ADD rd .x0 rs) = false ∧
    ∀ cid env, archEvalRegs cid core sh env (.ADD rd .x0 rs) = core.regs.toRegFile := by
  have hm : fifoMaskOfReg rs = 0#4 := by cases rs <;> first | rfl | exact absurd hrs (by decide)
  have he : (some rs == some .x30) = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have hv : isVolatileOrSideEffectReg rs = false := by
    cases rs <;> first | rfl | exact absurd hrs (by decide)
  have ham : archFifoRdMask (.ADD rd .x0 rs) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  refine ⟨?_, ham, ?_, ?_⟩
  · unfold checkArchReadBlock
    rw [ham]
    have hev : archEventRd (.ADD rd .x0 rs) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      rw [he]
      rfl
    rw [hev]
    rfl
  · unfold archHasSideEffectOrVolatileRead
    dsimp only [opSrcRegs]
    rw [ham, hv]
    rfl
  · intro cid env
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    simp only [show ¬(Kraken.RISCV.Reg.toNat .x0 ≥ 16) by decide,
      show ¬(rs.toNat ≥ 16) by omega, ↓reduceIte]

private theorem reg_bne_x0 {r : Kraken.RISCV.Reg} (h : r ≠ .x0) : (r == .x0) = false := by
  cases r with | x0 => exact absurd rfl h | _ => rfl

/-- Clean step for 16-bit `c.mv x(16+fid), rs` (`rs < 16`) pushing `core.regs.get rs` to FIFO `fid`.
-/
public theorem stepCoreCleanOp_cmv_pushFifo_ok (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rs : Kraken.RISCV.Reg) (sz : Nat)
    (hrs : rs.toNat < 16) (hw : (sh.fifos.get fid).writable = true) :
    let rd : Kraken.RISCV.Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let f' := (sh.fifos.get fid).push (core.regs.get rs)
    stepCoreCleanOp cid core sh env (.ADD rd .x0 rs) sz =
      ({ core with pc := nextPc }, { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  have go : ∀ (fid : FifoId) (rd : Kraken.RISCV.Reg) (hrd0 : rd ≠ .x0)
      (hcw : checkWriteBlock sh env rd = none)
      (hwr : applyDeviceWrite core sh rd (core.regs.get rs) =
        (core, { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (core.regs.get rs)) })),
      stepCoreCleanOp cid core sh env (.ADD rd .x0 rs) sz =
        ({ core with pc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32 },
         { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push (core.regs.get rs)) },
         .stepped) := by
    intro fid rd hrd0 hcw hwr
    have ⟨hrb, ham, _, hev⟩ := add_x0_lt16_props core sh rd rs hrs
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hev,
      show opArchRd (.ADD rd .x0 rs) = some rd by
        unfold opArchRd bioDestReg
        dsimp only
        rw [reg_bne_x0 hrd0]
        rfl,
      execBioDatapathOp_add_x0 _ _ _ _ _ _ _ hrd0 rfl]
    dsimp only
    rw [BioRegs.toRegFile_get_lt16 _ hrs, hcw]
    dsimp only
    rw [hwr]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact go 0 .x16 (by decide) (by
      unfold checkWriteBlock
      dsimp only
      rw [hw]
      rfl) rfl
  | 1, _ =>
    exact go 1 .x17 (by decide) (by
      unfold checkWriteBlock
      dsimp only
      rw [hw]
      rfl) rfl
  | 2, _ =>
    exact go 2 .x18 (by decide) (by
      unfold checkWriteBlock
      dsimp only
      rw [hw]
      rfl) rfl
  | 3, _ =>
    exact go 3 .x19 (by decide) (by
      unfold checkWriteBlock
      dsimp only
      rw [hw]
      rfl) rfl

/-- Clean step for 16-bit `c.mv rd, x(16+fid)` (`rd ∈ x1..x15`) popping FIFO `fid`. -/
public theorem stepCoreCleanOp_cmv_popFifo_ok (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (fid : FifoId) (rd : Kraken.RISCV.Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hr : (sh.fifos.get fid).readable = true) :
    let rs : Kraken.RISCV.Reg := match fid.val with | 0 => .x16 | 1 => .x17 | 2 => .x18 | _ => .x19
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (v, f') := (sh.fifos.get fid).pop
    stepCoreCleanOp cid core sh env (.ADD rd .x0 rs) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd v },
       { sh with fifos := sh.fifos.set fid f' }, .stepped) := by
  have hcw : ∀ sh', checkWriteBlock sh' env rd = none := fun _ => by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ sh' v, applyDeviceWrite core sh' rd v =
      ({ core with regs := core.regs.set rd v }, sh') := fun _ _ => by
    cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hpopPeek : ∀ f : BioFifo, f.pop.1 = f.peek := fun f => by
    cases f with | mk es _ => cases es <;> rfl
  have go : ∀ (fid : FifoId) (rs : Kraken.RISCV.Reg) (hrs0 : rs ≠ .x0) (hrs16 : rs.toNat ≥ 16)
      (hrb : checkArchReadBlock core sh (.ADD rd .x0 rs) = none)
      (hpop : popMaskedFifos sh (archFifoRdMask (.ADD rd .x0 rs)) =
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 })
      (hread : readBioReg cid core sh env rs = (sh.fifos.get fid).peek),
      stepCoreCleanOp cid core sh env (.ADD rd .x0 rs) sz =
        ({ core with pc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32,
                     regs := core.regs.set rd (sh.fifos.get fid).pop.1 },
         { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := by
    intro fid rs hrs0 hrs16 hrb hpop hread
    unfold stepCoreCleanOp
    dsimp only
    have hget0 : (archEvalRegs cid core sh env (.ADD rd .x0 rs)).get .x0 = 0#32 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬(Kraken.RISCV.Reg.toNat .x0 ≥ 16)), ite_eq_left hrs16,
        Kraken.RISCV.RegFile.get_set_of_ne _ hrs0]
      rfl
    have hgetR : (archEvalRegs cid core sh env (.ADD rd .x0 rs)).get rs =
        (sh.fifos.get fid).pop.1 := by
      unfold archEvalRegs
      dsimp only [opSrcRegs]
      rw [ite_eq_right (by decide : ¬(Kraken.RISCV.Reg.toNat .x0 ≥ 16)), ite_eq_left hrs16,
        Kraken.RISCV.RegFile.get_set_same _ hrs0, hread, hpopPeek]
    rw [hrb, hpop, show opArchRd (.ADD rd .x0 rs) = some rd by
        unfold opArchRd bioDestReg
        dsimp only
        rw [reg_bne_x0 hrd0]
        rfl,
      execBioDatapathOp_add_x0 _ _ _ _ _ _ _ hrd0 hget0]
    dsimp only
    rw [hgetR, hcw]
    dsimp only
    rw [hwr]
  rcases fid with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact go 0 .x16 (by decide) (by decide)
      (by unfold checkArchReadBlock
          rw [show archFifoRdMask (.ADD rd .x0 .x16) = 0b0001#4 from rfl,
              show archEventRd (.ADD rd .x0 .x16) = false from rfl]
          unfold firstEmptyFifo
          rw [hr]
          rfl)
      (by
          rw [show archFifoRdMask (.ADD rd .x0 .x16) = 0b0001#4 from rfl]
          rfl) rfl
  | 1, _ =>
    exact go 1 .x17 (by decide) (by decide)
      (by unfold checkArchReadBlock
          rw [show archFifoRdMask (.ADD rd .x0 .x17) = 0b0010#4 from rfl,
              show archEventRd (.ADD rd .x0 .x17) = false from rfl]
          unfold firstEmptyFifo
          rw [hr]
          rfl)
      (by
          rw [show archFifoRdMask (.ADD rd .x0 .x17) = 0b0010#4 from rfl]
          rfl) rfl
  | 2, _ =>
    exact go 2 .x18 (by decide) (by decide)
      (by unfold checkArchReadBlock
          rw [show archFifoRdMask (.ADD rd .x0 .x18) = 0b0100#4 from rfl,
              show archEventRd (.ADD rd .x0 .x18) = false from rfl]
          unfold firstEmptyFifo
          rw [hr]
          rfl)
      (by
          rw [show archFifoRdMask (.ADD rd .x0 .x18) = 0b0100#4 from rfl]
          rfl) rfl
  | 3, _ =>
    exact go 3 .x19 (by decide) (by decide)
      (by unfold checkArchReadBlock
          rw [show archFifoRdMask (.ADD rd .x0 .x19) = 0b1000#4 from rfl,
              show archEventRd (.ADD rd .x0 .x19) = false from rfl]
          unfold firstEmptyFifo
          rw [hr]
          rfl)
      (by
          rw [show archFifoRdMask (.ADD rd .x0 .x19) = 0b1000#4 from rfl]
          rfl) rfl

/-- Clean step for 16-bit `c.mv rd, x30` blocking on `.event`. -/
public theorem stepCoreCleanOp_cmv_eventWait_block (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Kraken.RISCV.Reg) (sz : Nat)
    (hm : core.eventMask ≠ 0#32) (he : (core.eventMask &&& sh.aggregatedEvents) = 0#32) :
    stepCoreCleanOp cid core sh env (.ADD rd .x0 .x30) sz = (core, sh, .blocked .event) := by
  have hmb : (core.eventMask != 0#32) = true := bne_iff_ne.mpr hm
  have heb : ((core.eventMask &&& sh.aggregatedEvents) == 0#32) = true := beq_iff_eq.mpr he
  have hrb : checkArchReadBlock core sh (.ADD rd .x0 .x30) = some .event := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl]
    dsimp only
    rw [show archEventRd (.ADD rd .x0 .x30) = true from rfl, hmb, heb]
    rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb]

/-- Clean step for 16-bit `c.mv rd, x30` waking when event mask matches. -/
public theorem stepCoreCleanOp_cmv_eventWait_ok (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Kraken.RISCV.Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16)
    (hready : core.eventMask = 0#32 ∨ (core.eventMask &&& sh.aggregatedEvents) ≠ 0#32) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core sh env (.ADD rd .x0 .x30) sz =
      ({ core with pc := nextPc, regs := core.regs.set rd sh.aggregatedEvents }, sh, .stepped) := by
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v, applyDeviceWrite core sh rd v = ({ core with regs := core.regs.set rd v }, sh) :=
    fun _ => by cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have hrb : checkArchReadBlock core sh (.ADD rd .x0 .x30) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl]
    dsimp only
    rw [show archEventRd (.ADD rd .x0 .x30) = true from rfl]
    rcases hready with h0 | hnz
    · rw [h0]
      rfl
    · rw [beq_false_of_ne hnz, Bool.and_false]
      rfl
  have hget0 : (archEvalRegs cid core sh env (.ADD rd .x0 .x30)).get .x0 = 0#32 := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    rw [ite_eq_right (by decide : ¬(Kraken.RISCV.Reg.toNat .x0 ≥ 16)),
      ite_eq_left (by decide : Kraken.RISCV.Reg.toNat .x30 ≥ 16),
      Kraken.RISCV.RegFile.get_set_of_ne _ (by decide)]
    rfl
  have hget30 : (archEvalRegs cid core sh env (.ADD rd .x0 .x30)).get .x30 =
    sh.aggregatedEvents := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    rw [ite_eq_right (by decide : ¬(Kraken.RISCV.Reg.toNat .x0 ≥ 16)),
      ite_eq_left (by decide : Kraken.RISCV.Reg.toNat .x30 ≥ 16),
      Kraken.RISCV.RegFile.get_set_same _ (by decide)]
    rfl
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
    show popMaskedFifos sh 0#4 = sh from rfl,
    show opArchRd (.ADD rd .x0 .x30) = some rd by
      unfold opArchRd bioDestReg
      dsimp only
      rw [reg_bne_x0 hrd0]
      rfl,
    execBioDatapathOp_add_x0 _ _ _ _ _ _ _ hrd0 hget0]
  dsimp only
  rw [hget30, hcw]
  dsimp only
  rw [hwr]

/-- Clean step for 16-bit `c.mv rd, rs` writing non-blocking device registers (`x26..x29`). -/
public theorem stepCoreCleanOp_cmv_deviceWrite (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd rs : Kraken.RISCV.Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock sh env rd = none) (hrs : rs.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (core1, sh1) := applyDeviceWrite core sh rd (core.regs.get rs)
    stepCoreCleanOp cid core sh env (.ADD rd .x0 rs) sz = ({ core1 with pc :=
      nextPc }, sh1, .stepped) := by
  have ⟨hrb, ham, _, hev⟩ := add_x0_lt16_props core sh rd rs hrs
  unfold stepCoreCleanOp
  dsimp only
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hev,
    show opArchRd (.ADD rd .x0 rs) = some rd by
      unfold opArchRd bioDestReg
      dsimp only
      rw [reg_bne_x0 hrd0]
      rfl,
    execBioDatapathOp_add_x0 _ _ _ _ _ _ _ hrd0 rfl]
  dsimp only
  rw [BioRegs.toRegFile_get_lt16 _ hrs, hnb]

/-- Clean step for `JAL x0, imm` (including park loop `j 0`!). -/
public theorem stepCoreCleanOp_jal_x0 (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (imm : Int64) (sz : Nat) :
    let tgtPc := ((core.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32
    stepCoreCleanOp cid core sh env (.JAL .x0 (.int64 imm)) sz =
      ({ core with pc := tgtPc }, sh, .stepped) := by
  have htgt : (Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32
      &&& ~~~1#32 = ((core.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
    have h := congrArg (· &&& ~~~1#32) (show
      (Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32 =
      (core.pc &&& ~~~1#32) + imm.toBitVec.setWidth 32 by
      rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec]
      wnf_omega)
    exact h
  have hrb : checkArchReadBlock core sh (.JAL .x0 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.JAL .x0 (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.JAL .x0 (.int64 imm)) = false from rfl]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.JAL .x0 (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.JAL .x0 (.int64 imm)) = none from rfl]
  unfold execBioDatapathOp
  dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects,
    Kraken.RISCV.ConstExpr.interp!, Kraken.RISCV.ConstExpr.evalBranchTarget]
  congr 1
  congr 1
  rw [← htgt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

/-- Clean step for `ADDI rd, x0, imm` (`li rd, imm`, `rd ∈ x1..x15` or `rd = x16..x29`). -/
public theorem stepCoreCleanOp_li_dev (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd : Kraken.RISCV.Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hnb : checkWriteBlock sh env rd = none) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    let (core1, sh1) := applyDeviceWrite core sh rd (imm.toBitVec.setWidth 32)
    stepCoreCleanOp cid core sh env (.ADDI rd .x0 (.int64 imm)) sz =
      ({ core1 with pc := nextPc }, sh1, .stepped) := by
  have hrb : checkArchReadBlock core sh (.ADDI rd .x0 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [show archFifoRdMask (.ADDI rd .x0 (.int64 imm)) = 0#4 from rfl,
        show firstEmptyFifo sh 0#4 = none from rfl,
        show archEventRd (.ADDI rd .x0 (.int64 imm)) = false from rfl]
    rfl
  unfold stepCoreCleanOp
  rw [hrb, show archFifoRdMask (.ADDI rd .x0 (.int64 imm)) = 0#4 from rfl,
      show popMaskedFifos sh 0#4 = sh from rfl,
      show opArchRd (.ADDI rd .x0 (.int64 imm)) = some rd by
        unfold opArchRd bioDestReg
        dsimp only
        rw [reg_bne_x0 hrd0]
        rfl]
  unfold execBioDatapathOp
  dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects,
    Kraken.RISCV.ConstExpr.interp!]
  simp only [show isFenceOp (.ADDI rd .x0 (.int64 imm)) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, show (archEvalRegs cid core sh env (.ADDI rd .x0 (.int64 imm))).get
    .x0 =
      0#32 from rfl, BitVec.zero_add, Kraken.RISCV.RegFile.get_set_same _ hrd0, hnb, pc_roundtrip32]

/-- Clean step for `XORI rd, rs1, imm` (`rd, rs1 < 16`, `rd ≠ x0`). -/
public theorem stepCoreCleanOp_xori_gpr (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd rs1 : Kraken.RISCV.Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core sh env (.XORI rd rs1 (.int64 imm)) sz =
      ({ core with pc := nextPc,
                   regs := core.regs.set rd (core.regs.get rs1 ^^^ imm.toBitVec.setWidth 32) },
       sh, .stepped) := by
  have hm : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v, applyDeviceWrite core sh rd v = ({ core with regs := core.regs.set rd v }, sh) :=
    fun _ => by cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have ham : archFifoRdMask (.XORI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have hrb : checkArchReadBlock core sh (.XORI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [ham, show firstEmptyFifo sh 0#4 = none from rfl]
    have : archEventRd (.XORI rd rs1 (.int64 imm)) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      rw [he]
      rfl
    rw [this]
    rfl
  have hev : archEvalRegs cid core sh env (.XORI rd rs1 (.int64 imm)) = core.regs.toRegFile := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hev,
    show opArchRd (.XORI rd rs1 (.int64 imm)) = some rd by
      unfold opArchRd bioDestReg
      dsimp only
      rw [reg_bne_x0 hrd0]
      rfl]
  unfold execBioDatapathOp
  dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects,
    Kraken.RISCV.ConstExpr.interp!]
  simp only [show isFenceOp (.XORI rd rs1 (.int64 imm)) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, Kraken.RISCV.RegFile.get_set_same _ hrd0,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hwr, pc_roundtrip32]

/-- Clean step for `ANDI rd, rs1, imm` (`rd, rs1 < 16`, `rd ≠ x0`). -/
public theorem stepCoreCleanOp_andi_gpr (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd rs1 : Kraken.RISCV.Reg) (imm : Int64) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (hrs1 : rs1.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core sh env (.ANDI rd rs1 (.int64 imm)) sz =
      ({ core with pc := nextPc,
                   regs := core.regs.set rd (core.regs.get rs1 &&& imm.toBitVec.setWidth 32) },
       sh, .stepped) := by
  have hm : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have he : (some rs1 == some .x30) = false := by
    cases rs1 <;> first | rfl | exact absurd hrs1 (by decide)
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v, applyDeviceWrite core sh rd v = ({ core with regs := core.regs.set rd v }, sh) :=
    fun _ => by cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have ham : archFifoRdMask (.ANDI rd rs1 (.int64 imm)) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm]
    rfl
  have hrb : checkArchReadBlock core sh (.ANDI rd rs1 (.int64 imm)) = none := by
    unfold checkArchReadBlock
    rw [ham, show firstEmptyFifo sh 0#4 = none from rfl]
    have : archEventRd (.ANDI rd rs1 (.int64 imm)) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      rw [he]
      rfl
    rw [this]
    rfl
  have hev : archEvalRegs cid core sh env (.ANDI rd rs1 (.int64 imm)) = core.regs.toRegFile := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hev,
    show opArchRd (.ANDI rd rs1 (.int64 imm)) = some rd by
      unfold opArchRd bioDestReg
      dsimp only
      rw [reg_bne_x0 hrd0]
      rfl]
  unfold execBioDatapathOp
  dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects,
    Kraken.RISCV.ConstExpr.interp!]
  simp only [show isFenceOp (.ANDI rd rs1 (.int64 imm)) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, Kraken.RISCV.RegFile.get_set_same _ hrd0,
    BioRegs.toRegFile_get_lt16 _ hrs1, hcw, hwr, pc_roundtrip32]

/-- Clean step for `SLL rd, rs1, rs2` (`rd, rs1, rs2 < 16`, `rd ≠ x0`). -/
public theorem stepCoreCleanOp_sll_gpr (cid : CoreId) (core : BioCoreState)
    (sh : BioSharedState) (env : BioCoreEnv) (rd rs1 rs2 : Kraken.RISCV.Reg) (sz : Nat)
    (hrd0 : rd ≠ .x0) (hrd16 : rd.toNat < 16) (h1 : rs1.toNat < 16) (h2 : rs2.toNat < 16) :
    let nextPc := ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32
    stepCoreCleanOp cid core sh env (.SLL rd rs1 rs2) sz =
      ({ core with pc := nextPc,
                   regs := core.regs.set rd
                     (core.regs.get rs1 <<< ((core.regs.get rs2).toNat % 32)) },
       sh, .stepped) := by
  have hm1 : fifoMaskOfReg rs1 = 0#4 := by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have hm2 : fifoMaskOfReg rs2 = 0#4 := by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have he1 : (some rs1 == some .x30) = false :=
    by cases rs1 <;> first | rfl | exact absurd h1 (by decide)
  have he2 : (some rs2 == some .x30) = false :=
    by cases rs2 <;> first | rfl | exact absurd h2 (by decide)
  have hcw : checkWriteBlock sh env rd = none := by
    cases rd <;> first | rfl | exact absurd hrd16 (by decide)
  have hwr : ∀ v, applyDeviceWrite core sh rd v = ({ core with regs := core.regs.set rd v }, sh) :=
    fun _ => by cases rd <;> first | exact absurd rfl hrd0 | rfl | exact absurd hrd16 (by decide)
  have ham : archFifoRdMask (.SLL rd rs1 rs2) = 0#4 := by
    unfold archFifoRdMask
    dsimp only [opSrcRegs]
    rw [hm1, hm2]
    rfl
  have hrb : checkArchReadBlock core sh (.SLL rd rs1 rs2) = none := by
    unfold checkArchReadBlock
    rw [ham, show firstEmptyFifo sh 0#4 = none from rfl]
    have : archEventRd (.SLL rd rs1 rs2) = false := by
      unfold archEventRd
      dsimp only [opSrcRegs]
      rw [he1, he2]
      rfl
    rw [this]
    rfl
  have hev : archEvalRegs cid core sh env (.SLL rd rs1 rs2) = core.regs.toRegFile := by
    unfold archEvalRegs
    dsimp only [opSrcRegs]
    simp only [show ¬(rs1.toNat ≥ 16) by omega, show ¬(rs2.toNat ≥ 16) by omega, ↓reduceIte]
  unfold stepCoreCleanOp
  rw [hrb, ham, show popMaskedFifos sh 0#4 = sh from rfl, hev,
    show opArchRd (.SLL rd rs1 rs2) = some rd by
      unfold opArchRd bioDestReg
      dsimp only
      rw [reg_bne_x0 hrd0]
      rfl]
  unfold execBioDatapathOp
  dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects]
  simp only [show isFenceOp (.SLL rd rs1 rs2) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, Option.map_some, Kraken.RISCV.RegFile.get_set_same _ hrd0,
    BioRegs.toRegFile_get_lt16 _ h1, BioRegs.toRegFile_get_lt16 _ h2, hcw, hwr, pc_roundtrip32]

/-- Intentional `0x0000#16` (`c.unimp`) BIO halt trap transitions cleanly to `trapped = true`
preserving `shared` completely. -/
public theorem stepCore_halt_trap (cid : CoreId) (core : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hlo : bioFetchHalf cid sh (core.pc &&& ~~~1#32) = 0x0000#16) :
    stepCore cid core sh env = ({ core with trapped := true }, sh, .trapped) := by
  unfold stepCore
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hlo,
    show bioDecode 0x0000#16 (bioFetchWord32 cid sh (core.pc &&& ~~~1#32)) = none by
      unfold bioDecode
      rfl]

/-! ## 4. `BioCoreSteps` & `BioSystemSteps` Compositional Helpers (Pure `BioIsa`) -/

public section

theorem bioCoreSteps_single {cid : CoreId} {c0 c1 : BioCoreState} {sh0 sh1 : BioSharedState}
    {env : BioCoreEnv} (h : stepCore cid c0 sh0 env = (c1, sh1, .stepped)) :
    BioCoreSteps cid 1 c0 sh0 c1 sh1 :=
  .step env h (.zero c1 sh1)

theorem bioCoreSteps_trans {cid : CoreId} {n m : Nat}
    {c0 c1 c2 : BioCoreState} {sh0 sh1 sh2 : BioSharedState}
    (h1 : BioCoreSteps cid n c0 sh0 c1 sh1) (h2 : BioCoreSteps cid m c1 sh1 c2 sh2) :
    BioCoreSteps cid (n + m) c0 sh0 c2 sh2 := by
  induction h1 with
  | zero => simpa using h2
  | step env hs _ ih =>
    rw [Nat.succ_add]
    exact .step env hs (ih h2)

theorem bioSystemSteps_trans {e1 e2 : List BioEvent} {s0 s1 s2 : BioSystem}
    (h1 : BioSystemSteps e1 s0 s1) (h2 : BioSystemSteps e2 s1 s2) :
    BioSystemSteps (e1 ++ e2) s0 s2 := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

theorem bioSystemSteps_single {ev : BioEvent} {s0 s1 : BioSystem}
    (h : (stepSystem s0 ev).1 = s1) : BioSystemSteps [ev] s0 s1 :=
  .cons h (.nil s1)

theorem stepSystem_coreStep_enabled (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (hen : sys.coreEnabled.get cid = true) :
    let r := stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk }
    stepSystem sys (.coreStep cid clk) =
      ({ sys with cores := sys.cores.set cid r.1, shared := r.2.1 }, some r.2.2) := by
  unfold stepSystem
  simp [hen]

/-- Disabled core (`coreEnabled.get cid = false`) is permanently inert under `BioEvent.coreStep`. -/
theorem stepSystem_coreStep_disabled (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (hdis : sys.coreEnabled.get cid = false) :
    stepSystem sys (.coreStep cid clk) = (sys, some (.blocked .disabled)) := by
  unfold stepSystem
  simp [hdis]

/-- Any blocked `stepCore` leaves `BioSystem` completely unchanged. -/
theorem stepSystem_coreStep_blocked (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    {reason : BlockReason} (hen : sys.coreEnabled.get cid = true)
    (hblk : (stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount :=
      clk }).2.2 =
      .blocked reason) :
    stepSystem sys (.coreStep cid clk) = (sys, some (.blocked reason)) := by
  have ⟨hc, hsh⟩ := stepCore_blocked_no_state_change cid (sys.cores.get cid) sys.shared
    { quantum := false, clkCount := clk } hblk
  unfold stepSystem
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases h : stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk } with
    ⟨c', sh', st'⟩
  rw [h] at hc hsh hblk
  subst hc
  subst hsh
  subst hblk
  cases sys
  congr 1
  congr 1
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    cases ‹Vec4 BioCoreState›
    rfl

/-- Core 3 inertness on `3-bio` (`coreEnabled.e3 = false`): every `.coreStep 3 clk` is a no-op. -/
theorem bioSystem_core3_inert (sys : BioSystem) (clk : BitVec 30)
    (h3 : sys.coreEnabled.e3 = false) :
    stepSystem sys (.coreStep 3 clk) = (sys, some (.blocked .disabled)) :=
  stepSystem_coreStep_disabled sys 3 clk h3

/-- Lift any `stepCore` transition on an enabled core into `BioSystemSteps`. -/
theorem bioSystemSteps_of_coreStep (sys : BioSystem) (cid : CoreId) (clk : BitVec 30)
    {c' : BioCoreState} {sh' : BioSharedState} {st : StepStatus}
    (hen : sys.coreEnabled.get cid = true)
    (hstep : stepCore cid (sys.cores.get cid) sys.shared { quantum := false, clkCount := clk } =
      (c', sh', st)) :
    BioSystemSteps [.coreStep cid clk] sys
      { sys with cores := sys.cores.set cid c', shared := sh' } := by
  refine bioSystemSteps_single ?_
  rw [stepSystem_coreStep_enabled sys cid clk hen, hstep]

/-- Lift any env-independent `bioCoreRunEnvs` run on an enabled core into `BioSystemSteps`. -/
theorem bioSystemSteps_of_bioCoreRunEnvs {cid : CoreId} {n : Nat}
    {sys : BioSystem} {c' : BioCoreState} {sh' : BioSharedState}
    (hen : sys.coreEnabled.get cid = true)
    (hrun : ∀ envs : List BioCoreEnv, envs.length = n →
      bioCoreRunEnvs cid (sys.cores.get cid) sys.shared envs = (c', sh')) :
    BioSystemSteps (List.replicate n (.coreStep cid 0#30)) sys
      { sys with cores := sys.cores.set cid c', shared := sh' } := by
  induction n generalizing sys with
  | zero =>
    have h0 := hrun [] rfl
    simp only [bioCoreRunEnvs] at h0
    cases h0
    have hset : sys.cores.set cid (sys.cores.get cid) = sys.cores := by
      rcases cid with ⟨v, hv⟩
      cases sys.cores
      match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hset]
    exact .nil sys
  | succ k ih =>
    let e0 : BioCoreEnv := { quantum := false, clkCount := 0#30 }
    rcases hst : stepCore cid (sys.cores.get cid) sys.shared e0 with ⟨c1, sh1, st1⟩
    let s1 : BioSystem := { sys with cores := sys.cores.set cid c1, shared := sh1 }
    have hstep1 : (stepSystem sys (.coreStep cid 0#30)).1 = s1 := by
      rw [stepSystem_coreStep_enabled sys cid 0#30 hen, hst]
    have htail := ih (sys := s1) hen fun envs hlen => by
      have h := hrun (e0 :: envs) (by simp [hlen])
      simp only [bioCoreRunEnvs, hst] at h
      simpa [s1, Vec4.get_set_same] using h
    have hsEq : { s1 with cores := s1.cores.set cid c', shared := sh' } =
        { sys with cores := sys.cores.set cid c', shared := sh' } := by
      dsimp only [s1]
      congr 1
      rcases cid with ⟨v, hv⟩
      cases sys.cores
      match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [hsEq] at htail
    exact .cons hstep1 htail

/-- Push a list of 32-bit words into `FIFO2` via host APB actions when depth permits. -/
theorem hostPushWords_fifo2 (s : BioSystem) (ws : List (BitVec 32))
    (hlen : (s.shared.fifos.get 2).entries.length + ws.length ≤ bioFifoDepth) :
    ∃ s', BioSystemSteps (ws.map fun w => .host (.pushFifo 2 w)) s s' ∧
      (s'.shared.fifos.get 2).entries = (s.shared.fifos.get 2).entries ++ ws := by
  induction ws generalizing s with
  | nil => exact ⟨s, .nil s, by simp⟩
  | cons w rest ih =>
    let s' := (stepSystem s (.host (.pushFifo 2 w))).1
    have hwr : (s.shared.fifos.get 2).entries.length < bioFifoDepth := by
      simp at hlen
      omega
    have hent : (s'.shared.fifos.get 2).entries = (s.shared.fifos.get 2).entries ++ [w] := by
      dsimp only [s', stepSystem, applyHostAction]
      rw [Vec4.get_set_same]
      unfold BioFifo.push BioFifo.writable
      simp [hwr]
    have ⟨sf, hsf, hfe⟩ := ih s' (by
        rw [hent]
        simp at hlen ⊢
        omega)
    exact ⟨sf, .cons rfl hsf, by
      rw [hfe, hent, List.append_assoc]
      rfl⟩

/-- If bit `b < 24` is set in both `mask : BitVec 32` and `setBits : BitVec 24`, then
`mask &&& { sh with eventBits := sh.eventBits ||| setBits }.aggregatedEvents ≠ 0`. -/
theorem eventBit_or_ne_zero (sh : BioSharedState) (mask : BitVec 32) (setBits : BitVec 24)
    (b : Nat) (hb : b < 24) (hm : mask.getLsbD b = true) (hs : setBits.getLsbD b = true) :
    (mask &&& ({ sh with eventBits := sh.eventBits ||| setBits } : BioSharedState).aggregatedEvents)
      ≠ 0#32 := by
  intro h
  have h0 := congrArg (fun x : BitVec 32 => x.getLsbD b) h
  simp only [BioSharedState.aggregatedEvents, BitVec.getLsbD_and, BitVec.getLsbD_append,
    BitVec.getLsbD_or, hm, hs, hb, Bool.or_true, BitVec.getLsbD_zero] at h0
  cases h0

/-- If bit `b < 24` is set in both `mask : BitVec 32` and `ev : BitVec 24`, then
`mask &&& { sh with eventBits := ev }.aggregatedEvents ≠ 0`. -/
theorem eventBit_const_ne_zero (sh : BioSharedState) (mask : BitVec 32) (ev : BitVec 24)
    (b : Nat) (hb : b < 24) (hm : mask.getLsbD b = true) (he : ev.getLsbD b = true) :
    (mask &&& ({ sh with eventBits := ev } : BioSharedState).aggregatedEvents) ≠ 0#32 := by
  intro h
  have h0 := congrArg (fun x : BitVec 32 => x.getLsbD b) h
  simp only [BioSharedState.aggregatedEvents, BitVec.getLsbD_and, BitVec.getLsbD_append,
    hm, he, hb, BitVec.getLsbD_zero] at h0
  cases h0

/-- RFC 7748 clamping helpers: bit-level exactness of `clampWord0`, `clampWord7`, `clearTopBit`. -/
theorem clampWord0_low3_zero (w : BitVec 32) : (clampWord0 w).toNat % 8 = 0 := by
  unfold clampWord0
  wnf_omega

theorem clampWord7_bounds (w : BitVec 32) :
    2 ^ 30 ≤ (clampWord7 w).toNat ∧ (clampWord7 w).toNat < 2 ^ 31 := by
  unfold clampWord7
  have h1 : ((w <<< 1) >>> 1).toNat < 2 ^ 31 := by wnf_omega
  have h31 : (((w <<< 1) >>> 1) ||| 0x40000000#32).getLsbD 31 = false := by wnf_bv
  have h30 : (((w <<< 1) >>> 1) ||| 0x40000000#32).getLsbD 30 = true := by wnf_bv
  have hlt := (((w <<< 1) >>> 1) ||| 0x40000000#32).isLt
  have h31' : (((w <<< 1) >>> 1) ||| 0x40000000#32).toNat / 2 ^ 31 % 2 = 0 := by
    simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] using h31
  have h30' : (((w <<< 1) >>> 1) ||| 0x40000000#32).toNat / 2 ^ 30 % 2 = 1 := by
    simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] using h30
  omega

theorem clearTopBit_lt (w : BitVec 32) : (clearTopBit w).toNat < 2 ^ 31 := by
  unfold clearTopBit
  wnf_omega

/-- Generic `qPicoRv32` hardware lift from active-low reset (`resetn = 0`) over arbitrary
`BusLive readys` and `envs : Nat → BioCoreEnv` (ZERO Kraken types in signature!). -/
theorem qPicoRv32_lift_from_reset (cid : CoreId) (q0 : PicoRv32State) (core0 : BioCoreState)
    (sh0 : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqr0 : NoQuantaRdAt cid sh0 0#32)
    (Inv : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv (BioCoreState.reset core0) sh0)
    (hInvPre : ∀ c sh t, Inv c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ c sh tRd tWb, Inv c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', sh') := bioCoreSteps cid (BioCoreState.reset core0) sh0 stepEnvs
      runPicoCoreStream cid qRst sh0 envs readys t0 (1 + K) = (q', sh') ∧
      CoreBoundaryRel cid q' core' sh' := by
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 sh0 (envs t0) (readys t0)
      rstInp hregs0 hnqr0Dec hrst hnqr0
  have hRun := qPicoRv32_refines_bioCoreSteps_stream cid qPost
    (BioCoreState.reset core0) sh0 envs readys (t0 + 1) n
    hlive hRel1 Inv hInv0
    (fun c sh t hi => hInvPre c sh t hi)
    (fun c sh tRd tWb hi => hInvNext c sh tRd tWb hi)
  obtain ⟨K, stepEnvs, q', hK, hlen, halign, hstream, hrel'⟩ := hRun
  refine ⟨K, stepEnvs, q', hK, hlen, halign, ?_, hrel'⟩
  have h1 : runPicoCoreStream cid
      (PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1) sh0 envs readys t0 (1 + K) =
      runPicoCoreStream cid qPost sh0 envs readys (t0 + 1) K := by
    rw [runPicoCoreStream_add]
    dsimp only [runPicoCoreStream]
    rw [hStep1]
  rw [h1]
  exact hstream

end

/-! ## 5. O(1) Slice-to-`bioCodeMatchesImage` & Universal `_start` Trampoline (`KrakenBridgeScratch`
+ `qPicoRv32`) -/

private theorem bioHalfwordsToBytes_push_size (ba : ByteArray) (hws : List (BitVec 16)) :
    (hws.foldl (fun b h =>
      (b.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
        (UInt8.ofBitVec (h.extractLsb' 8 8))) ba).size =
    ba.size + 2 * hws.length := by
  induction hws generalizing ba with
  | nil => simp
  | cons h rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ByteArray.size_push, ByteArray.size_push]
    omega

private theorem bioHalfwordsToBytes_size (hws : List (BitVec 16)) :
    (bioHalfwordsToBytes hws).size = 2 * hws.length := by
  simpa [bioHalfwordsToBytes] using bioHalfwordsToBytes_push_size ByteArray.empty hws

private theorem bioHalfwordsToBytes_foldl_get (ba : ByteArray) (hws : List (BitVec 16)) :
    ∀ (i : Nat) (hi : i < ba.size + 2 * hws.length),
      (hws.foldl (fun b h =>
        (b.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) ba)[i]'(by
              rw [bioHalfwordsToBytes_push_size]
              exact hi) =
      if hlt : i < ba.size then ba[i]
      else
        let k := (i - ba.size) / 2
        let hw := hws[k]'(by omega)
        if (i - ba.size) % 2 = 0 then UInt8.ofBitVec (hw.extractLsb' 0 8)
        else UInt8.ofBitVec (hw.extractLsb' 8 8) := by
  induction hws generalizing ba with
  | nil =>
    intro i hi
    simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero] at hi ⊢
    simp [hi]
  | cons h rest ih =>
    intro i hi
    simp only [List.foldl_cons, List.length_cons] at hi ⊢
    let ba1 := (ba.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
      (UInt8.ofBitVec (h.extractLsb' 8 8))
    have hsz1 : ba1.size = ba.size + 2 := by
      simp [ba1, ByteArray.size_push]
    rw [ih ba1 i (by omega)]
    by_cases hlt : i < ba.size
    · have hlt1 : i < ba1.size := by omega
      simp only [hlt, hlt1, ↓reduceDIte]
      have h1 : i < ba.data.size := hlt
      have h2 : i < (ba.data.push (UInt8.ofBitVec (h.extractLsb' 0 8))).size := by
        rw [Array.size_push]
        omega
      change ((ba.data.push _).push _)[i] = ba.data[i]
      rw [Array.getElem_push_lt h2, Array.getElem_push_lt h1]
    · by_cases hlt1 : i < ba1.size
      · simp only [hlt, hlt1, ↓reduceDIte]
        by_cases h0 : i = ba.size
        · subst h0
          simp only [Nat.sub_self, Nat.zero_mod, ↓reduceIte]
          have h2 : ba.data.size < (ba.data.push (UInt8.ofBitVec (h.extractLsb' 0 8))).size := by
            rw [Array.size_push]
            omega
          change ((ba.data.push _).push _)[ba.data.size] = _
          rw [Array.getElem_push_lt h2, Array.getElem_push_eq]
          rfl
        · have h1 : i = ba.size + 1 := by omega
          subst h1
          simp only [Nat.add_sub_cancel_left, show 1 % 2 ≠ 0 by omega, ↓reduceIte]
          change ((ba.data.push _).push _)[ba.data.size + 1] = _
          simpa [Array.size_push] using
            (Array.getElem_push_eq (xs := ba.data.push (UInt8.ofBitVec (h.extractLsb' 0 8)))
              (x := UInt8.ofBitVec (h.extractLsb' 8 8)))
      · rw [dite_eq_right hlt1, dite_eq_right hlt]
        have hk : (i - ba.size) / 2 = (i - ba1.size) / 2 + 1 := by omega
        have hm : (i - ba.size) % 2 = (i - ba1.size) % 2 := by omega
        simp only [hk, hm, List.getElem_cons_succ]

private theorem bioHalfwordsToWords_length (hws : List (BitVec 16)) :
    (bioHalfwordsToWords hws).length = (hws.length + 1) / 2 := by
  match hws with
  | [] => rfl
  | [_] => simp [bioHalfwordsToWords]
  | _ :: _ :: rest =>
    simp only [bioHalfwordsToWords, List.length_cons]
    rw [bioHalfwordsToWords_length rest]
    omega

private theorem bioHalfwordsToWords_getElem_even :
    ∀ (hws : List (BitVec 16)) (w : Nat) (hw : 2 * w + 1 < hws.length),
      (bioHalfwordsToWords hws)[w]'(by
          rw [bioHalfwordsToWords_length]
          omega) =
        hws[2 * w + 1] ++ hws[2 * w]
  | [], _, hw => by simp at hw
  | [_], _, hw => by simp at hw
  | _ :: _ :: _, 0, _ => rfl
  | _ :: _ :: tail, w + 1, hw => by
    simpa [bioHalfwordsToWords, Nat.mul_add, Nat.add_assoc] using
      bioHalfwordsToWords_getElem_even tail w (by
          simp at hw
          omega)

private theorem bioHalfwordsToWords_getElem_odd_last :
    ∀ (hws : List (BitVec 16)) (w : Nat) (hw : 2 * w + 1 = hws.length),
      (bioHalfwordsToWords hws)[w]'(by
          rw [bioHalfwordsToWords_length]
          omega) =
        0x0001#16 ++ hws[2 * w]'(by omega)
  | [], _, hw => by simp at hw
  | [_], 0, _ => rfl
  | [_], _ + 1, hw => by simp at hw
  | _ :: _ :: _, 0, hw => by simp at hw
  | _ :: _ :: tail, w + 1, hw => by
    simpa [bioHalfwordsToWords, Nat.mul_add, Nat.add_assoc] using
      bioHalfwordsToWords_getElem_odd_last tail w (by
          simp at hw
          omega)

/-- O(1) proof that `bioCodeMatchesImage` holds for ANY even byte slice `[startOff, endOff)` of
a loaded `BioCryptoImage` (zero per-byte case split!). -/
public theorem bioCodeMatchesImage_of_bioImageLoaded_slice (cid : CoreId) (img : BioCryptoImage)
    (sh : BioSharedState) (startOff endOff : Nat)
    (hload : bioImageLoaded img (sh.imems.get cid))
    (hs2 : startOff % 2 = 0) (he2 : endOff % 2 = 0) (hle : startOff ≤ endOff)
    (hbound : endOff ≤ img.textHalfwords.length * 2) (hfit : endOff ≤ 0x1000) :
    bioCodeMatchesImage cid sh (bioSliceBytes img startOff endOff) (BitVec.ofNat 32 startOff) := by
  have hlen : (bioSliceHalfwords img startOff endOff).length = (endOff - startOff) / 2 := by
    simp only [bioSliceHalfwords, List.length_take, List.length_drop]
    omega
  have hsz : (bioSliceBytes img startOff endOff).size = endOff - startOff := by
    rw [bioSliceBytes, bioHalfwordsToBytes_size, hlen]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsz]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : startOff < 2 ^ 32)]
    omega
  · intro off hoff
    left
    rw [hsz] at hoff
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : startOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : startOff + off < 2 ^ 32)]
    omega
  · intro off hoff
    have hoff' : off < endOff - startOff := by rwa [hsz] at hoff
    let addr : BitVec 32 := BitVec.ofNat 32 startOff + BitVec.ofNat 32 off
    have haddrNat : addr.toNat = startOff + off := by
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : startOff < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : startOff + off < 2 ^ 32)]
    let w := (startOff + off) / 4
    have hwlt : w < (bioImageWords img).length := by
      rw [bioImageWords, bioHalfwordsToWords_length]
      omega
    have hidx : addr.extractLsb' 2 10 = BitVec.ofNat 10 w := by
      have h : addr.toNat < 0x1000 := by omega
      have hwdef : w = addr.toNat / 4 := by rw [haddrNat]
      rw [hwdef]
      wnf_omega
    have hread : bioReadWord32 cid sh addr = (bioImageWords img)[w]'hwlt :=
      bioReadWord32_local_lt cid sh addr (BitVec.ofNat 10 w) _ (by omega) hidx (hload w hwlt)
    have hbyte : (bioSliceBytes img startOff endOff)[off]'hoff =
        let hw := img.textHalfwords[(startOff + off) / 2]'(by omega)
        if off % 2 = 0 then UInt8.ofBitVec (hw.extractLsb' 0 8)
        else UInt8.ofBitVec (hw.extractLsb' 8 8) := by
      have hget := bioHalfwordsToBytes_foldl_get ByteArray.empty
        (bioSliceHalfwords img startOff endOff) off (by
            rw [ByteArray.size_empty, hlen]
            omega)
      simp only [ByteArray.size_empty, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero] at hget
      have hsliceGet : (bioSliceHalfwords img startOff endOff)[off / 2]'(by omega) =
          img.textHalfwords[(startOff + off) / 2]'(by omega) := by
        simp only [bioSliceHalfwords, List.getElem_take, List.getElem_drop]
        congr 1
        omega
      simpa [bioSliceBytes, bioHalfwordsToBytes, hsliceGet] using hget
    unfold Kraken.RISCV.byteAt
    rw [dite_eq_left hoff, hbyte]
    unfold bioReadByte
    rw [hread]
    have hlane : (addr.extractLsb' 0 2).toNat = (startOff + off) % 4 := by
      have : (addr.extractLsb' 0 2).toNat = addr.toNat % 4 := by wnf_omega
      rw [this, haddrNat]
    rw [hlane]
    by_cases h2w : 2 * w + 1 < img.textHalfwords.length
    · have hwEq : (bioImageWords img)[w]'hwlt =
          img.textHalfwords[2 * w + 1]'h2w ++ img.textHalfwords[2 * w]'(by omega) :=
        bioHalfwordsToWords_getElem_even img.textHalfwords w h2w
      rw [hwEq]
      have hmod : (startOff + off) % 4 = 0 ∨ (startOff + off) % 4 = 1 ∨
                  (startOff + off) % 4 = 2 ∨ (startOff + off) % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm <;> rw [hm] <;> dsimp only
      · have h0 : off % 2 = 0 := by omega
        have hk : (startOff + off) / 2 = 2 * w := by omega
        simp only [h0, ↓reduceIte, hk]
        wnf_bv
      · have h1 : off % 2 ≠ 0 := by omega
        have hk : (startOff + off) / 2 = 2 * w := by omega
        simp only [h1, ↓reduceIte, hk]
        wnf_bv
      · have h0 : off % 2 = 0 := by omega
        have hk : (startOff + off) / 2 = 2 * w + 1 := by omega
        simp only [h0, ↓reduceIte, hk]
        wnf_bv
      · have h1 : off % 2 ≠ 0 := by omega
        have hk : (startOff + off) / 2 = 2 * w + 1 := by omega
        simp only [h1, ↓reduceIte, hk]
        wnf_bv
    · have hodd : 2 * w + 1 = img.textHalfwords.length := by omega
      have hwEq : (bioImageWords img)[w]'hwlt =
          0x0001#16 ++ img.textHalfwords[2 * w]'(by omega) :=
        bioHalfwordsToWords_getElem_odd_last img.textHalfwords w hodd
      rw [hwEq]
      have hmod : (startOff + off) % 4 = 0 ∨ (startOff + off) % 4 = 1 := by omega
      rcases hmod with hm | hm <;> rw [hm] <;> dsimp only
      · have h0 : off % 2 = 0 := by omega
        have hk : (startOff + off) / 2 = 2 * w := by omega
        simp only [h0, ↓reduceIte, hk]
        wnf_bv
      · have h1 : off % 2 ≠ 0 := by omega
        have hk : (startOff + off) / 2 = 2 * w := by omega
        simp only [h1, ↓reduceIte, hk]
        wnf_bv

/-- O(1) proof of `(bioImageWords img).length = (regionsHwLen img.textRegions + 1) / 2`
without flattening `.text`. -/
public theorem bioImageWords_length_fast (img : BioCryptoImage) :
    (bioImageWords img).length = (regionsHwLen img.textRegions + 1) / 2 := by
  rw [bioImageWords, bioHalfwordsToWords_length, BioCryptoImage.textHalfwords,
      regionsToHalfwords_length]

private theorem chunksGetHw_eq_flatten :
    ∀ (cs : List (List (BitVec 16))) (k : Nat),
      chunksGetHw cs k = cs.flatten[k]?
  | [], _ => rfl
  | c :: rest, k => by
    unfold chunksGetHw
    rw [List.flatten_cons]
    by_cases h : k < c.length
    · rw [ite_eq_left h, List.getElem?_append_left h]
    · rw [ite_eq_right h, List.getElem?_append_right (by omega)]
      exact chunksGetHw_eq_flatten rest (k - c.length)

private theorem regionGetHw_eq_toHalfwords :
    ∀ (r : BioTextRegion) (k : Nat), regionGetHw r k = r.toHalfwords[k]?
  | .exec cs, k => chunksGetHw_eq_flatten cs k
  | .haltTrap n, k => by
    dsimp only [regionGetHw, BioTextRegion.toHalfwords]
    by_cases h : k < n
    · rw [ite_eq_left h, List.getElem?_replicate, ite_eq_left h]
    · rw [ite_eq_right h, List.getElem?_replicate, ite_eq_right h]
  | .inlinePool ws, k => by
    induction ws generalizing k with
    | nil => simp [regionGetHw, BioTextRegion.toHalfwords]
    | cons w rest ih =>
      dsimp only [regionGetHw, BioTextRegion.toHalfwords]
      simp only [List.map_cons, List.flatten_cons, word32ToHalfwords, List.cons_append,
        List.nil_append]
      cases k with
      | zero => simp
      | succ k1 =>
        cases k1 with
        | zero => simp
        | succ k2 =>
          have hdiv : (k2 + 2) / 2 = k2 / 2 + 1 := by omega
          have hmod : (k2 + 2) % 2 = k2 % 2 := by omega
          have := ih k2
          dsimp only [regionGetHw, BioTextRegion.toHalfwords] at this
          simpa [hdiv, hmod] using this

private theorem regionsGetHw_eq_toHalfwords :
    ∀ (rs : List BioTextRegion) (k : Nat), regionsGetHw rs k = (regionsToHalfwords rs)[k]?
  | [], _ => rfl
  | r :: rest, k => by
    unfold regionsGetHw regionsToHalfwords
    simp only [List.map_cons, List.flatten_cons]
    have hlen : r.toHalfwords.length = r.hwLen := by
      have h := regionsToHalfwords_length [r]
      simpa [regionsToHalfwords, regionsHwLen] using h
    by_cases h : k < r.hwLen
    · rw [ite_eq_left h, List.getElem?_append_left (by omega)]
      exact regionGetHw_eq_toHalfwords r k
    · rw [ite_eq_right h, List.getElem?_append_right (by omega), hlen]
      exact regionsGetHw_eq_toHalfwords rest (k - r.hwLen)

/-- O(chunks) word lookup soundness: `bioImageGetWord img w = some val` proves
`im.readWord (ofNat 10 w) = val` for any loaded `Imem`, with recursion depth ≤ 64! -/
public theorem bioImageLoaded_readWord_of_getWord {img : BioCryptoImage} {im : Imem}
    (hload : bioImageLoaded img im) (w : Nat) (val : BitVec 32)
    (hw : bioImageGetWord img w = some val) :
    im.readWord (BitVec.ofNat 10 w) = val := by
  unfold bioImageGetWord bioImageGetHw at hw
  rw [regionsGetHw_eq_toHalfwords, regionsGetHw_eq_toHalfwords] at hw
  change (match img.textHalfwords[2 * w]?, img.textHalfwords[2 * w + 1]? with
    | some lo, some hi => some (hi ++ lo)
    | some lo, none    => some (0x0001#16 ++ lo)
    | none, _          => none) = some val at hw
  cases h0 : img.textHalfwords[2 * w]? with
  | none =>
    rw [h0] at hw
    cases hw
  | some lo =>
    have hlt0 : 2 * w < img.textHalfwords.length :=
      List.getElem?_eq_some_iff.mp h0 |>.1
    have hlo : img.textHalfwords[2 * w]'hlt0 = lo :=
      List.getElem?_eq_some_iff.mp h0 |>.2
    have hwlt : w < (bioImageWords img).length := by
      rw [bioImageWords, bioHalfwordsToWords_length]
      omega
    rw [hload w hwlt]
    cases h1 : img.textHalfwords[2 * w + 1]? with
    | some hi =>
      rw [h0, h1] at hw
      cases hw
      have hlt1 : 2 * w + 1 < img.textHalfwords.length :=
        List.getElem?_eq_some_iff.mp h1 |>.1
      have hhi : img.textHalfwords[2 * w + 1]'hlt1 = hi :=
        List.getElem?_eq_some_iff.mp h1 |>.2
      change (bioHalfwordsToWords img.textHalfwords)[w]'(by
          rw [bioHalfwordsToWords_length]
          omega) = _
      rw [bioHalfwordsToWords_getElem_even img.textHalfwords w hlt1, hlo, hhi]
    | none =>
      rw [h0, h1] at hw
      cases hw
      have hge1 : img.textHalfwords.length ≤ 2 * w + 1 :=
        List.getElem?_eq_none_iff.mp h1
      change (bioHalfwordsToWords img.textHalfwords)[w]'(by
          rw [bioHalfwordsToWords_length]
          omega) = _
      rw [bioHalfwordsToWords_getElem_odd_last img.textHalfwords w (by omega), hlo]

/-- O(1)-depth byte-slice equality between `bioImageSliceHws` and `bioSliceHalfwords`. -/
public theorem bioImageSliceHws_eq (img : BioCryptoImage) (s e : Nat)
    (he : e ≤ regionsHwLen img.textRegions * 2) (hle : s ≤ e) :
    bioImageSliceHws img s e = bioSliceHalfwords img s e := by
  have hlen : img.textHalfwords.length = regionsHwLen img.textRegions := by
    rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]
  have goEq : ∀ (k count : Nat) (acc : List (BitVec 16)),
      k + count ≤ img.textHalfwords.length →
      bioImageSliceHws.go img k count acc =
        acc.reverse ++ (img.textHalfwords.drop k).take count := by
    intro k count
    induction count generalizing k with
    | zero =>
      intro acc _
      simp [bioImageSliceHws.go]
    | succ n ih =>
      intro acc hbd
      unfold bioImageSliceHws.go
      have hget : bioImageGetHw img k = some (img.textHalfwords[k]'(by omega)) := by
        unfold bioImageGetHw
        rw [regionsGetHw_eq_toHalfwords]
        change (img.textHalfwords)[k]? = some _
        exact List.getElem?_eq_getElem (by omega)
      rw [hget]
      dsimp only
      rw [ih (k + 1) _ (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hdrop : img.textHalfwords.drop k =
          img.textHalfwords[k]'(by omega) :: img.textHalfwords.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop, List.take_succ_cons]
  unfold bioImageSliceHws bioSliceHalfwords
  simpa using goEq (s / 2) ((e - s) / 2) [] (by omega)

/-- Fast chunk-aware `bioCodeMatchesImage` for any even byte slice `[s, e)`. -/
public theorem bioCodeMatchesImage_of_bioImageLoaded_fast (cid : CoreId) (img : BioCryptoImage)
    (sh : BioSharedState) (s e : Nat)
    (hload : bioImageLoaded img (sh.imems.get cid))
    (hs2 : s % 2 = 0) (he2 : e % 2 = 0) (hle : s ≤ e)
    (hbound : e ≤ regionsHwLen img.textRegions * 2) (hfit : e ≤ 0x1000) :
    bioCodeMatchesImage cid sh (bioHalfwordsToBytes (bioImageSliceHws img s e)) (BitVec.ofNat 32
      s) := by
  rw [bioImageSliceHws_eq img s e hbound hle]
  exact bioCodeMatchesImage_of_bioImageLoaded_slice cid img sh s e hload hs2 he2 hle
    (by
        rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]
        exact hbound) hfit

/-- 16-bit RV32C `bioDecode` independence of the upper halfword of `full32`. -/
public theorem bioDecode_rvc (lo : BitVec 16) (full : BitVec 32)
    (h16 : (lo.extractLsb' 0 2 == 3#2) = false) :
    bioDecode lo full = bioDecode lo (0#16 ++ lo) := by
  unfold bioDecode
  simp [h16]

public theorem int64_setWidth32_zeroExtend_c (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Int64.toBitVec_ofBitVec, BitVec.zeroExtend, hi]

/-- Universal `_start` trampoline lift via `KrakenBridgeScratch` (ZERO Kraken types in signature!):
executes `0x0000: lui sp, 1; 0x0004: jal x0, mainOff` on ANY linked `BioCryptoImage`, setting
`sp := 0x1000` and landing at `pc := 4 + mainOff` while framing all shared BIO state. -/
public theorem bioCore_exec_start_via_kraken_scratch (cid : CoreId) (img : BioCryptoImage)
    (mainOff : Int) (core₀ : BioCoreState) (sh₀ : BioSharedState)
    (hload : bioImageLoaded img (sh₀.imems.get cid))
    (hsz : 8 ≤ regionsHwLen img.textRegions * 2)
    (hpure : checkBioImagePureRv32eScratch (bioHalfwordsToBytes (bioImageSliceHws img 0 8)) = true)
    (hdec0 : Kraken.RISCV.decode32 .RV32
      (Kraken.RISCV.readU32LE (bioHalfwordsToBytes (bioImageSliceHws img 0 8)) 0) =
      some ⟨.LUI .x2 (.int64 1)⟩)
    (hdec4 : Kraken.RISCV.decode32 .RV32
      (Kraken.RISCV.readU32LE (bioHalfwordsToBytes (bioImageSliceHws img 0 8)) 4) =
      some ⟨.JAL .x0 (.int64 (Int64.ofInt mainOff))⟩)
    (hmainLt : 0 ≤ mainOff ∧ mainOff + 4 < 0x1000)
    (hmainEven : mainOff % 2 = 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32) :
    let mainPc : BitVec 32 := BitVec.ofNat 32 (4 + mainOff.toNat)
    ∃ n core' sh',
      (∀ envs : List BioCoreEnv, envs.length = n → bioCoreRunEnvs cid core₀ sh₀ envs =
        (core', sh')) ∧
      BioCoreSteps cid n core₀ sh₀ core' sh' ∧
      core'.pc = mainPc ∧ core'.regs.X2 = 0x1000#32 ∧
      core'.trapped = false ∧ core'.pendingWb = none ∧
      core'.gpioMask = core₀.gpioMask ∧ core'.eventMask = core₀.eventMask ∧
      PureComputeSharedFrame cid sh₀ sh' := by
  let slice := bioHalfwordsToBytes (bioImageSliceHws img 0 8)
  have hcode : bioCodeMatchesImage cid sh₀ slice 0#32 :=
    bioCodeMatchesImage_of_bioImageLoaded_fast cid img sh₀ 0 8 hload rfl rfl (by omega) hsz
      (by omega)
  have hsliceSz : slice.size = 8 := by
    have hEq := bioImageSliceHws_eq img 0 8 hsz (by omega)
    have hlen : img.textHalfwords.length = regionsHwLen img.textRegions := by
      rw [BioCryptoImage.textHalfwords, regionsToHalfwords_length]
    simp only [slice, hEq, bioHalfwordsToBytes_size, bioSliceHalfwords,
      List.length_take, List.length_drop, hlen]
    omega
  have hpureImg : BioImagePureRv32eScratch slice 0#32 :=
    bioImagePureRv32eScratch_of_check rfl hpure
  let ks0 : Kraken.RISCV.MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := ∅, csrs := {} }, Int64.ofNat 0⟩
  let ks1 : Kraken.RISCV.MachineState 32 :=
    ⟨{ ks0.data with regs := ks0.data.regs.set .x2 0x1000#32 }, Int64.ofNat 4⟩
  let mainPc : BitVec 32 := BitVec.ofNat 32 (4 + mainOff.toNat)
  let ks2 : Kraken.RISCV.MachineState 32 :=
    ⟨ks1.data, Int64.ofBitVec (mainPc.zeroExtend 64)⟩
  have hrel0 : BioKrakenRelScratch cid slice 0#32 core₀ sh₀ ks0 :=
    ⟨⟨hnt, hnp, hpc ▸ rfl, hpc ▸ rfl,
      fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      fun _ _ hg => by
        dsimp only [ks0] at hg
        simp [Std.ExtHashMap.get?_eq_getElem?] at hg,
      fun _ ha => by
        dsimp only [ks0] at ha
        simp at ha,
      hcode,
      fun _ ha => by
        dsimp only [ks0] at ha
        simp at ha⟩,
      core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  have hstep0 : Kraken.RISCV.byteStep1 .rv32imc slice 0#32 ks0 (· = ks1) := by
    refine Kraken.RISCV.byteStep1_of_fetch32
      (by
          rw [hsliceSz]
          exact show Kraken.RISCV.pcInImage 0#32 8 (Int64.ofNat 0) by decide) rfl
      (by
          rw [hsliceSz]
          exact show (Int64.ofNat 0).toUInt64.toNat - (0#32).toNat + 4 ≤ 8 by decide)
      hdec0 ?_
    unfold Kraken.RISCV.execDecoded
    dsimp only [Kraken.RISCV.Instr.interp, Kraken.RISCV.Directive.interp,
      Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg,
      Kraken.RISCV.ConstExpr.interp!, Kraken.Effects.All, ks0, ks1]
    rfl
  have hstep1 : Kraken.RISCV.byteStep1 .rv32imc slice 0#32 ks1 (· = ks2) := by
    refine Kraken.RISCV.byteStep1_of_fetch32
      (by
          rw [hsliceSz]
          exact show Kraken.RISCV.pcInImage 0#32 8 (Int64.ofNat 4) by decide)
      (show (Int64.ofNat 4).toUInt64.toNat % 2 = 0 from rfl)
      (by
          rw [hsliceSz]
          exact show (Int64.ofNat 4).toUInt64.toNat - (0#32).toNat + 4 ≤ 8 by decide)
      hdec4 ?_
    unfold Kraken.RISCV.execDecoded
    dsimp only [Kraken.RISCV.Instr.interp, Kraken.RISCV.Directive.interp,
      Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg,
      Kraken.RISCV.ConstExpr.evalBranchTarget, Kraken.RISCV.Config.rv32imc,
      Kraken.RISCV.Config.bits, Kraken.RISCV.Config.ialign, Kraken.RISCV.Xlen.bits,
      Kraken.Effects.All, ks1, ks2]
    have hmo : (Int64.ofInt mainOff).toBitVec = BitVec.ofNat 64 mainOff.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [Int64.toBitVec_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
    have hadd : (Int64.ofNat 4 + Int64.ofInt mainOff).toBitVec =
        BitVec.ofNat 64 (4 + mainOff.toNat) := by
      rw [Int64.toBitVec_add, show (Int64.ofNat 4).toBitVec = BitVec.ofNat 64 4 from rfl,
        hmo, ← BitVec.ofNat_add]
    have hsw : (Int64.ofNat 4 + Int64.ofInt mainOff).toBitVec.setWidth 32 = mainPc := by
      rw [hadd]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, mainPc]
      rw [Nat.mod_eq_of_lt (by omega : 4 + mainOff.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 4 + mainOff.toNat < 2 ^ 32)]
    have hev : mainPc.toNat % 2 = 0 := by
      simp only [mainPc, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 + mainOff.toNat < 2 ^ 32)]
      omega
    have hcond : (BitVec.setWidth 32 (Int64.ofNat 4 + Int64.ofInt mainOff).toBitVec).toNat % 2 =
        0 := by
          rw [hsw]
          exact hev
    simp only [↓reduceIte]
    split
    · dsimp only [Kraken.Effects.All]
      rw [hsw]
      rfl
    · rename_i hneg
      exact absurd hcond hneg
  have hev : Eventually (Kraken.RISCV.byteStep1 .rv32imc slice 0#32)
      (fun ks => ks.pc = Int64.ofBitVec (mainPc.zeroExtend 64) ∧ ks = ks2) ks0 :=
    .step ks0 _ hstep0 fun _ h1 => by
      rw [h1]
      exact .step ks1 _ hstep1 fun _ h2 => by
        rw [h2]
        exact .done ks2 ⟨rfl, rfl⟩
  obtain ⟨n, core', sh', ks', hrun, hsteps, hrel', _, rfl, _, _,
    hfif, hgp, hevb, hfev, hflt, hirq, him⟩ :=
    bioCore_runs_of_kraken_scratch_eventually_anyEnv hrel0 hpureImg hev
  have hpc' : core'.pc = mainPc := by
    have h := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel'.pcEq
    rw [int64_setWidth32_zeroExtend_c, int64_setWidth32_zeroExtend_c] at h
    exact h.symm
  have hx2' : core'.regs.X2 = 0x1000#32 := by
    have h := hrel'.regsEq .x2 (by decide)
    dsimp only [ks2, ks1] at h
    rw [Kraken.RISCV.RegFile.get_set_same _ (by decide)] at h
    exact h.symm
  have hx26' : core'.gpioMask = core₀.gpioMask := by
    have h := hrel'.x26Eq
    dsimp only [ks2, ks1, ks0] at h
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide), core₀.toScratchRegFile_get_x26] at h
    exact h.symm
  have hx27' : core'.eventMask = core₀.eventMask := by
    have h := hrel'.x27Eq
    dsimp only [ks2, ks1, ks0] at h
    rw [Kraken.RISCV.RegFile.get_set_of_ne _ (by decide), core₀.toScratchRegFile_get_x27] at h
    exact h.symm
  exact ⟨n, core', sh', hrun, hsteps, hpc', hx2', hrel'.notTrapped, hrel'.noPending,
    hx26', hx27', hfif, hgp, hevb, hfev, hflt, hirq, him⟩

/-- Universal `qPicoRv32` hardware lift for `_start` (`0x0000: lui sp, 1; 0x0004: jal x0, mainOff`):
proves fabricated 1,202-FF `qPicoRv32` starting from active-low reset (`resetn = 0`) under ANY
`BusLive readys` and `envs : Nat → BioCoreEnv` executes `_start`, sets `sp = 0x1000`, lands at
`pc = mainPc`, and maintains `CoreBoundaryRel` (ZERO Kraken types in signature!). -/
public theorem qPicoRv32_exec_start_trampoline (cid : CoreId) (img : BioCryptoImage)
    (q0 : PicoRv32State) (core0 : BioCoreState) (sh0 : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (w1 : BitVec 32) (mainOff : Int) (mainPc : BitVec 32)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0Dec : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hload : bioImageLoaded img (sh0.imems.get cid))
    (hw0 : bioImageGetWord img 0 = some 0x00001137#32)
    (hw1 : bioImageGetWord img 1 = some w1)
    (hdec1 : ∃ d1 : DecodedBioInstr,
      bioDecode (w1.extractLsb' 0 16) w1 = some d1 ∧
      bioWellFormedInstr d1 = true ∧
      d1.instr.op = .JAL .x0 (.int64 (Int64.ofInt mainOff)) ∧ d1.size = 4)
    (hnqr1 : (picoDecodeAll w1).decoded_rs1 ≠ 20#5 ∧ (picoDecodeAll w1).decoded_rs2 ≠ 20#5)
    (hnqr8 : NoQuantaRdAt cid sh0 8#32)
    (hmainPc : (4#32 + (Int64.ofInt mainOff).toBitVec.setWidth 32) &&& ~~~1#32 = mainPc) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    let cRst := BioCoreState.reset core0
    let cFinal : BioCoreState := { cRst with pc := mainPc, regs := cRst.regs.set .x2 0x1000#32 }
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 2 ∧ stepEnvs.length = 2 ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      bioCoreSteps cid cRst sh0 stepEnvs = (cFinal, sh0) ∧
      runPicoCoreStream cid qRst sh0 envs readys t0 (1 + K) = (q', sh0) ∧
      CoreBoundaryRel cid q' cFinal sh0 := by
  have him0 : (sh0.imems.get cid).readWord 0#10 = 0x00001137#32 :=
    bioImageLoaded_readWord_of_getWord hload 0 0x00001137#32 hw0
  have him1 : (sh0.imems.get cid).readWord 1#10 = w1 :=
    bioImageLoaded_readWord_of_getWord hload 1 w1 hw1
  have hdec0 : bioDecode ((0x00001137#32).extractLsb' 0 16) 0x00001137#32 =
      some ⟨⟨.LUI .x2 (.int64 1)⟩, 4, .x0, .x0, true, false, some .x2⟩ := rfl
  have hnqr0 : NoQuantaRdAt cid sh0 0#32 :=
    LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word
      cid sh0 0 0x00001137#32 (by omega) him0 (by decide) (by decide)
  have hnqr4 : NoQuantaRdAt cid sh0 4#32 :=
    LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.noQuantaRdAt_of_local_word
      cid sh0 1 w1 (by omega) him1 hnqr1.1 hnqr1.2
  obtain ⟨d1, hd1Eq, hd1Wf, hd1Op, hd1Sz⟩ := hdec1
  have hstep0 : ∀ (c : BioCoreState) (e : BioCoreEnv),
      c.trapped = false → c.pendingWb = none → c.pc = 0#32 →
      stepCore cid c sh0 e =
        ({ c with pc := 4#32, regs := c.regs.set .x2 0x1000#32 }, sh0, .stepped) := by
    intro c e hnt hnp hpc
    have hf0 : bioFetchHalf cid sh0 (c.pc &&& ~~~1#32) = (0x00001137#32).extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 cid sh0 0#32 0#10 _ (by decide) rfl rfl him0
    have fw0 : bioFetchWord32 cid sh0 (c.pc &&& ~~~1#32) = 0x00001137#32 := by
      rw [hpc]
      exact bioFetchWord32_of_aligned_word cid sh0 0#32 0#10 _ (by decide) rfl rfl rfl him0
    rw [stepCore_eq_clean_of_wellFormed cid c sh0 e hnt hnp (by
        rw [hf0, fw0]
        exact hdec0) (by decide)]
    unfold stepCoreCleanOp
    rw [show checkArchReadBlock c sh0 (.LUI .x2 (.int64 1)) = none by
          unfold checkArchReadBlock
          rw [show archFifoRdMask (.LUI .x2 (.int64 1)) = 0#4 from rfl,
              show firstEmptyFifo sh0 0#4 = none from rfl,
              show archEventRd (.LUI .x2 (.int64 1)) = false from rfl]
          rfl,
        show archFifoRdMask (.LUI .x2 (.int64 1)) = 0#4 from rfl,
        show popMaskedFifos sh0 0#4 = sh0 from rfl,
        show opArchRd (.LUI .x2 (.int64 1)) = some .x2 from rfl]
    unfold execBioDatapathOp
    dsimp only [Kraken.RISCV.Operation.interp, Kraken.RISCV.MachineData.setReg, evalBioEffects,
      Kraken.RISCV.ConstExpr.interp!]
    rw [hpc]
    rfl
  have hstep1 : ∀ (c : BioCoreState) (e : BioCoreEnv),
      c.trapped = false → c.pendingWb = none → c.pc = 4#32 →
      stepCore cid c sh0 e = ({ c with pc := mainPc }, sh0, .stepped) := by
    intro c e hnt hnp hpc
    have hf1 : bioFetchHalf cid sh0 (c.pc &&& ~~~1#32) = w1.extractLsb' 0 16 := by
      rw [hpc]
      exact bioFetchHalf_of_word0 cid sh0 4#32 1#10 _ (by decide) rfl rfl him1
    have fw1 : bioFetchWord32 cid sh0 (c.pc &&& ~~~1#32) = w1 := by
      rw [hpc]
      exact bioFetchWord32_of_aligned_word cid sh0 4#32 1#10 _ (by decide) rfl rfl rfl him1
    rw [stepCore_eq_clean_of_wellFormed cid c sh0 e hnt hnp (by
        rw [hf1, fw1]
        exact hd1Eq) hd1Wf,
      hd1Op, hd1Sz, stepCoreCleanOp_jal_x0]
    simp only [hpc, show (4#32 &&& ~~~1#32) = 4#32 from rfl, hmainPc]
  obtain ⟨qPost, hRstStep, hRel0⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 sh0 (envs t0) (readys t0)
      rstInp hregs0 hnqr0Dec hrst hnqr0
  let cRst := BioCoreState.reset core0
  let c1 : BioCoreState := { cRst with pc := 4#32, regs := cRst.regs.set .x2 0x1000#32 }
  let cFinal : BioCoreState := { cRst with pc := mainPc, regs := cRst.regs.set .x2 0x1000#32 }
  have hpre0 : ∀ t, StepPrecondStream cid cRst sh0 (envs t) := fun t =>
    LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.stepPrecondStream_of_nonStoreNonBranch_local_word
      cid cRst sh0 (envs t) 0 0x00001137#32 _ (by omega) rfl rfl rfl him0 hdec0 (by decide) hnqr4
      (fun k _ _ _ h => by cases k <;> cases h) (fun k _ _ _ h => by cases k <;> cases h)
  obtain ⟨k1, tRd1, tWb1, q1, hk1, hlo1, hmid1, hhi1, hrun1, hrel1⟩ :=
    qPicoRv32_refines_stepCore_stream cid qPost cRst sh0 envs readys (t0 + 1) hlive hRel0 hpre0
  let e1 : BioCoreEnv := { clkCount := (envs tRd1).clkCount, quantum := (envs tWb1).quantum }
  have hs0 : stepCore cid cRst sh0 e1 = (c1, sh0, .stepped) := hstep0 cRst e1 rfl rfl rfl
  have hrun1' : runPicoCoreStream cid qPost sh0 envs readys (t0 + 1) k1 = (q1, sh0) := by
    have h := hrun1
    change runPicoCoreStream cid qPost sh0 envs readys (t0 + 1) k1 =
      (q1, (stepCore cid cRst sh0 e1).2.1) at h
    rw [hs0] at h
    exact h
  have hrel1' : CoreBoundaryRel cid q1 c1 sh0 := by
    have h := hrel1
    change CoreBoundaryRel cid q1 (stepCore cid cRst sh0 e1).1
      (stepCore cid cRst sh0 e1).2.1 at h
    rw [hs0] at h
    exact h
  have hpre1 : ∀ t, StepPrecondStream cid c1 sh0 (envs t) := fun t =>
    LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.stepPrecondStream_of_nonStoreNonBranch_local_word
      cid c1 sh0 (envs t) 1 w1 d1 (by omega) rfl rfl rfl him1 hd1Eq
      (bioWellFormedInstr_implies_refinable hd1Wf)
      (by
          rw [hd1Sz]
          exact hnqr8)
      (fun k _ _ _ h => by
        rw [hd1Op] at h
        cases k <;> cases h)
      (fun k _ _ _ h => by
        rw [hd1Op] at h
        cases k <;> cases h)
  obtain ⟨k2, tRd2, tWb2, q2, hk2, hlo2, hmid2, hhi2, hrun2, hrel2⟩ :=
    qPicoRv32_refines_stepCore_stream cid q1 c1 sh0 envs readys (t0 + 1 + k1) hlive hrel1' hpre1
  let e2 : BioCoreEnv := { clkCount := (envs tRd2).clkCount, quantum := (envs tWb2).quantum }
  have hs1 : stepCore cid c1 sh0 e2 = (cFinal, sh0, .stepped) := hstep1 c1 e2 rfl rfl rfl
  have hrun2' : runPicoCoreStream cid q1 sh0 envs readys (t0 + 1 + k1) k2 = (q2, sh0) := by
    have h := hrun2
    change runPicoCoreStream cid q1 sh0 envs readys (t0 + 1 + k1) k2 =
      (q2, (stepCore cid c1 sh0 e2).2.1) at h
    rw [hs1] at h
    exact h
  have hrel2' : CoreBoundaryRel cid q2 cFinal sh0 := by
    have h := hrel2
    change CoreBoundaryRel cid q2 (stepCore cid c1 sh0 e2).1
      (stepCore cid c1 sh0 e2).2.1 at h
    rw [hs1] at h
    exact h
  refine ⟨k1 + k2, [e1, e2], q2, by omega, rfl, ?_, ?_, ?_, hrel2'⟩
  · dsimp only [StreamSampleAligned]
    exact ⟨k1, tRd1, tWb1, hk1, by omega, hlo1, hmid1, hhi1, rfl,
      ⟨k2, tRd2, tWb2, hk2, by omega, by omega, hmid2, by omega, rfl, by omega⟩⟩
  · dsimp only [bioCoreSteps]
    rw [hs0]
    dsimp only [bioCoreSteps]
    rw [hs1]
  · rw [runPicoCoreStream_add]
    dsimp only [runPicoCoreStream]
    rw [hRstStep]
    rw [runPicoCoreStream_add, hrun1']
    dsimp only
    exact hrun2'

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519Multi
