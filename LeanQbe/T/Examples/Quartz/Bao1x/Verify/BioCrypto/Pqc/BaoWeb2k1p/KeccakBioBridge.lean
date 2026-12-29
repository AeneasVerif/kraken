/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.ReachableLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakBiExec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.SeqCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Unified Core 0 & Core 1 `CTByteSem` → `CoreIoExec` Bridge (`KeccakBioBridge`)

Shared sequential verification bridge for both BaoWeb `2K+1P` ML-KEM-768 Keccak cores
(`isC1 = false` → Core 0 / `K0` / `FIFO0`, `isC1 = true` → Core 1 / `K1` / `FIFO1`):
1. `KeccakImemLoaded`, `KeccakFifoEmptyEvCfg`, `KeccakSafeOps` (`0 FIFO3`, `0 x28/x29`,
   zero cross-FIFO interference), and `KeccakStreamExec` (zero Kraken types in definition).
2. Kernel-checked static per-word purity certificates (`c0_words_pure_ok`, `c1_words_pure_ok`).
3. One-shot `keccakCt_to_coreIoExec` lifter from `Eventually (byteStepCT ... CtProfile.bao1x)`
   directly into pure `BioIsa` `CoreIoExec (kcCid isC1)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Parameterized Core 0 (`false`) / Core 1 (`true`) Layout & Invariants -/

def kcCid (isC1 : Bool) : CoreId := if isC1 then 1 else 0
def kcCidBits (isC1 : Bool) : BitVec 2 := if isC1 then 1#2 else 0#2
def kcFifo (isC1 : Bool) : FifoId := if isC1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
def kcFifoReg (isC1 : Bool) : Reg := if isC1 then .x17 else .x16
def kcTextWords (isC1 : Bool) : List (BitVec 32) := if isC1 then c1TextWords else c0TextWords
def kcImageWords (isC1 : Bool) : List (BitVec 32) := if isC1 then c1ImageWords else c0ImageWords
def kcTextImg (isC1 : Bool) : ByteArray := if isC1 then c1TextImg else c0TextImg
def kcTextWordCount (isC1 : Bool) : Nat := if isC1 then 659 else 694
def kcImageWordCount (isC1 : Bool) : Nat := if isC1 then 712 else 747
def kcTextBytes (isC1 : Bool) : Nat := if isC1 then 2636 else 2776
def kcRoBase (isC1 : Bool) : BitVec 32 := if isC1 then 0x0a4c#32 else 0x0ad8#32
def kcAuxBase (isC1 : Bool) : BitVec 32 := if isC1 then 0x017c#32 else 0x0208#32
def kcFlushBase (isC1 : Bool) : BitVec 32 := if isC1 then 0x02e4#32 else 0x0370#32
def kcHaltBase (isC1 : Bool) : BitVec 32 := if isC1 then 0x0338#32 else 0x03c4#32
def kcHaltTrapPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x0360#32 else 0x03ec#32
def kcCoreBase (isC1 : Bool) : BitVec 32 := if isC1 then 0x0364#32 else 0x03f0#32
def kcEvMask (isC1 : Bool) : BitVec 32 := if isC1 then 0x04000000#32 else 0x01000000#32

theorem kcTextWords_len (isC1 : Bool) : (kcTextWords isC1).length = kcTextWordCount isC1 := by
  cases isC1 <;>
    simp [kcTextWords, kcTextWordCount, c0TextWords, c1TextWords, c0HeadWords_len, c1HeadWords_len,
      sharedAuxWords_len, c0FlushCycWords_len, c1FlushCycWords_len, sharedHaltWords_len,
      sharedCoreWords_len]

theorem kcImageWords_len (isC1 : Bool) : (kcImageWords isC1).length = kcImageWordCount isC1 := by
  cases isC1 <;>
    simp [kcImageWords, kcImageWordCount, c0ImageWords, c1ImageWords, c0TextWords, c1TextWords,
      c0HeadWords_len, c1HeadWords_len, sharedAuxWords_len, c0FlushCycWords_len,
      c1FlushCycWords_len, sharedHaltWords_len, sharedCoreWords_len, sharedRodataWords_len]

theorem kcTextImg_size (isC1 : Bool) : (kcTextImg isC1).size = kcTextBytes isC1 := by
  cases isC1 <;> simp [kcTextImg, kcTextBytes, c0TextImg, c1TextImg, wordsToByteArray_size,
    c0TextWords, c1TextWords, c0HeadWords_len, c1HeadWords_len, sharedAuxWords_len,
    c0FlushCycWords_len, c1FlushCycWords_len, sharedHaltWords_len, sharedCoreWords_len]

/-- Core `isC1` private IMEM holds the full linked image (`kcImageWords isC1 = .text ++ .rodata`).
  -/
def KeccakImemLoaded (isC1 : Bool) (imems : Vec4 Imem) : Prop :=
  ∀ i (hi : i < (kcImageWords isC1).length),
    (imems.get (kcCid isC1)).readWord (BitVec.ofNat 10 i) = (kcImageWords isC1)[i]'hi

/-- Hardware FIFO-empty event configuration for Core 0 (`ev[24]`, slot 0, `FIFO0.level == 0`) or
Core 1 (`ev[26]`, slot 2, `FIFO1.level == 0`). -/
def KeccakFifoEmptyEvCfg (isC1 : Bool) (cfg : FifoEventConfig) : Prop :=
  if isC1 then cfg.eqMask.getLsbD 2 = true ∧ cfg.level2 = 0#4
  else cfg.eqMask.getLsbD 0 = true ∧ cfg.level0 = 0#4

theorem keccakFifoEmpty_enables_ev {isC1 : Bool} {sh : BioSharedState}
    (hcfg : KeccakFifoEmptyEvCfg isC1 sh.fifoEvents)
    (hempty : (sh.fifos.get (kcFifo isC1)).entries = []) :
    (kcEvMask isC1 &&& sh.aggregatedEvents) ≠ 0#32 := by
  intro h
  cases isC1
  · have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 24) h
    have hempty0 : (sh.fifos.get ⟨0, by decide⟩).entries = [] := hempty
    have hlv : (sh.fifos.get ⟨0, by decide⟩).level = 0#4 := by
      unfold BioFifo.level; rw [hempty0]; rfl
    have hfire : (evalFifoEventBits sh.fifos sh.fifoEvents).getLsbD 0 = true := by
      unfold evalFifoEventBits
      simp only [FifoEventConfig.levelAt, hcfg.1, hcfg.2, hlv, beq_self_eq_true, Bool.and_self,
        Bool.true_or, ↓reduceIte]
      wnf_bv
    simp only [kcEvMask, BioSharedState.aggregatedEvents, BitVec.getLsbD_and, BitVec.getLsbD_append,
      show ¬ (24 < 24) by omega, ↓reduceIte, hfire] at hbit
    cases hbit
  · have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 26) h
    have hempty1 : (sh.fifos.get ⟨1, by decide⟩).entries = [] := hempty
    have hlv : (sh.fifos.get ⟨1, by decide⟩).level = 0#4 := by
      unfold BioFifo.level; rw [hempty1]; rfl
    have hfire : (evalFifoEventBits sh.fifos sh.fifoEvents).getLsbD 2 = true := by
      unfold evalFifoEventBits
      simp only [FifoEventConfig.levelAt, hcfg.1, hcfg.2, hlv, beq_self_eq_true, Bool.and_self,
        Bool.true_or, ↓reduceIte]
      wnf_bv
    simp only [kcEvMask, BioSharedState.aggregatedEvents, BitVec.getLsbD_and, BitVec.getLsbD_append,
      show (0x04000000#32 : BitVec 32).getLsbD 26 = true by decide,
      show ¬ (26 < 24) by omega, ↓reduceIte, show 26 - 24 = 2 from rfl, hfire] at hbit
    cases hbit

/-- A `BioIoOp` touches ONLY `kcFifo isC1` (never `FIFO3`, never any other core's FIFO) and
never writes `x28`/`x29` (`evSet`/`evClr`). -/
def isKeccakSafeOp (isC1 : Bool) : BioIoOp → Prop
  | .fifoPush fid _ => fid = kcFifo isC1
  | .fifoPop fid _ => fid = kcFifo isC1
  | .evSet _ | .evClr _ => False
  | .evWait _ _ | .clkRead _ | .halt => True

def KeccakSafeOps (isC1 : Bool) (ops : List BioIoOp) : Prop :=
  ∀ op ∈ ops, isKeccakSafeOp isC1 op

theorem keccakSafeOps_nil (isC1 : Bool) : KeccakSafeOps isC1 [] := fun _ hm => nomatch hm

theorem keccakSafeOps_append {isC1 : Bool} {a b : List BioIoOp}
    (ha : KeccakSafeOps isC1 a) (hb : KeccakSafeOps isC1 b) :
    KeccakSafeOps isC1 (a ++ b) := fun op hm =>
  (List.mem_append.mp hm).elim (ha op) (hb op)

theorem keccakSafeOps_preserves_other_fifos_and_events {isC1 : Bool} {sh : BioSharedState}
    {ops : List BioIoOp} (hs : KeccakSafeOps isC1 ops) :
    (∀ f' : FifoId, f' ≠ kcFifo isC1 → (applyBioIoOps sh ops).fifos.get f' = sh.fifos.get f') ∧
    (applyBioIoOps sh ops).eventBits = sh.eventBits ∧
    (applyBioIoOps sh ops).fifoEvents = sh.fifoEvents := by
  induction ops generalizing sh with
  | nil => exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | cons op rest ih =>
    have hop := hs op (.head _)
    have hrest : KeccakSafeOps isC1 rest := fun o ho => hs o (.tail _ ho)
    have ⟨hf, he, hfe⟩ := ih (sh := applyBioIoOp sh op) hrest
    cases op with
    | fifoPush fid v =>
      have heq : fid = kcFifo isC1 := hop
      subst heq
      exact ⟨fun f' hf' => (hf f' hf').trans (Vec4.get_set_of_ne _ hf'.symm _), he, hfe⟩
    | fifoPop fid v =>
      have heq : fid = kcFifo isC1 := hop
      subst heq
      exact ⟨fun f' hf' => (hf f' hf').trans (Vec4.get_set_of_ne _ hf'.symm _), he, hfe⟩
    | evSet _ | evClr _ => exact hop.elim
    | evWait _ _ | clkRead _ | halt => exact ⟨hf, he, hfe⟩

/-- **Host-Coupled Stream Execution for Core 0 / Core 1 (`KeccakStreamExec`):**
Pure `BioIsa` execution relation (zero Kraken types!) interleaving `CoreIoExec (kcCid isC1)`
bursts with host pushes/drains on `kcFifo isC1`, matching sibling `Core2StreamExec` so all three
`2K+1P` cores (`c0`, `c1`, `c2`) compose cleanly into a multi-core `BioSystem` schedule. -/
inductive KeccakStreamExec (isC1 : Bool) :
    BioCoreState → BioSharedState → BioCoreState → BioSharedState →
    List (BitVec 32) → List (BitVec 32) → List BioIoOp → List (BitVec 32) → Prop where
  | refl (c : BioCoreState) (sh : BioSharedState) :
      KeccakStreamExec isC1 c sh c sh [] [] [] []
  | coreBurst {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {ops : List BioIoOp} {pcs : List (BitVec 32)} :
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec (kcCid isC1) c₀ sh₀ clks c₁ sh₁ ops pcs) →
      KeccakSafeOps isC1 ops →
      KeccakStreamExec isC1 c₀ sh₀ c₁ sh₁ [] [] ops pcs
  | coreClkStep {c₀ c₁ : BioCoreState} {sh₀ sh₁ : BioSharedState}
      {clk : BitVec 30} {ops : List BioIoOp} {pc : BitVec 32} :
      CoreIoExec (kcCid isC1) c₀ sh₀ [clk] c₁ sh₁ ops [pc] →
      KeccakSafeOps isC1 ops →
      KeccakStreamExec isC1 c₀ sh₀ c₁ sh₁ [] [] ops [pc]
  | hostPush {c : BioCoreState} {sh : BioSharedState} {w : BitVec 32} :
      (sh.fifos.get (kcFifo isC1)).entries.length < 8 →
      KeccakStreamExec isC1 c sh c
        { sh with fifos := sh.fifos.set (kcFifo isC1) ((sh.fifos.get (kcFifo isC1)).push w) }
        [w] [] [] []
  | hostDrain {c : BioCoreState} {sh : BioSharedState} {w : BitVec 32} {tl : List (BitVec 32)} :
      (sh.fifos.get (kcFifo isC1)).entries = w :: tl →
      KeccakStreamExec isC1 c sh c
        { sh with fifos := sh.fifos.set (kcFifo isC1) (sh.fifos.get (kcFifo isC1)).pop.2 }
        [] [w] [] []
  | trans {c₀ c₁ c₂ : BioCoreState} {sh₀ sh₁ sh₂ : BioSharedState}
      {i₁ i₂ o₁ o₂ : List (BitVec 32)} {op₁ op₂ : List BioIoOp} {p₁ p₂ : List (BitVec 32)} :
      KeccakStreamExec isC1 c₀ sh₀ c₁ sh₁ i₁ o₁ op₁ p₁ →
      KeccakStreamExec isC1 c₁ sh₁ c₂ sh₂ i₂ o₂ op₂ p₂ →
      KeccakStreamExec isC1 c₀ sh₀ c₂ sh₂ (i₁ ++ i₂) (o₁ ++ o₂) (op₁ ++ op₂) (p₁ ++ p₂)

theorem KeccakStreamExec.preserves_isolation {isC1 : Bool} {c₀ c₁ : BioCoreState}
    {sh₀ sh₁ : BioSharedState} {ins outs : List (BitVec 32)}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : KeccakStreamExec isC1 c₀ sh₀ c₁ sh₁ ins outs ops pcs) :
    (∀ f' : FifoId, f' ≠ kcFifo isC1 → sh₁.fifos.get f' = sh₀.fifos.get f') ∧
    sh₁.eventBits = sh₀.eventBits ∧
    sh₁.fifoEvents = sh₀.fifoEvents ∧
    sh₁.gpio = sh₀.gpio ∧
    (∀ other : CoreId, other ≠ kcCid isC1 → sh₁.imems.get other = sh₀.imems.get other) := by
  induction h with
  | refl => exact ⟨fun _ _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | @coreBurst c₀ c₁ sh₀ sh₁ ops pcs hex hsafe =>
    have h0 := hex (List.replicate pcs.length 0#30) List.length_replicate
    have ⟨hf, he, hfe⟩ := keccakSafeOps_preserves_other_fifos_and_events (sh := sh₀) hsafe
    exact ⟨fun f' hf' => by rw [h0.comm_eq.1, hf f' hf'],
      by rw [h0.comm_eq.2.1, he], by rw [h0.comm_eq.2.2.1, hfe], h0.gpio_eq, h0.other_imem_eq⟩
  | @coreClkStep c₀ c₁ sh₀ sh₁ clk ops pc hex hsafe =>
    have ⟨hf, he, hfe⟩ := keccakSafeOps_preserves_other_fifos_and_events (sh := sh₀) hsafe
    exact ⟨fun f' hf' => by rw [hex.comm_eq.1, hf f' hf'],
      by rw [hex.comm_eq.2.1, he], by rw [hex.comm_eq.2.2.1, hfe], hex.gpio_eq, hex.other_imem_eq⟩
  | hostPush =>
    exact ⟨fun f' hf' => Vec4.get_set_of_ne _ hf'.symm _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | hostDrain =>
    exact ⟨fun f' hf' => Vec4.get_set_of_ne _ hf'.symm _, rfl, rfl, rfl, fun _ _ => rfl⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun f' hf' => (ih2.1 f' hf').trans (ih1.1 f' hf'),
      ih2.2.1.trans ih1.2.1, ih2.2.2.1.trans ih1.2.2.1, ih2.2.2.2.1.trans ih1.2.2.2.1,
      fun o ho => (ih2.2.2.2.2 o ho).trans (ih1.2.2.2.2 o ho)⟩

/-! ## 2. Exact Static Purity Certificates for All Non-IO PCs of `c0` & `c1` -/

/-- Exact BIO IO / halt-trap byte PCs (incl. upper half of `.word 0`) in
`baoweb_2k1p_768_c0` and `baoweb_2k1p_768_c1`. -/
def isKeccakIoPcNat (isC1 : Bool) (pc : Nat) : Bool :=
  if isC1 then
    pc == 0x00c || pc == 0x054 || pc == 0x0cc || pc == 0x0ce || pc == 0x100 ||
    pc == 0x108 || pc == 0x118 || pc == 0x2e4 || pc == 0x308 || pc == 0x320 ||
    pc == 0x32a || pc == 0x32c || pc == 0x32e || pc == 0x330 || pc == 0x360 || pc == 0x362
  else
    pc == 0x00c || pc == 0x04a || pc == 0x0cc || pc == 0x0ce || pc == 0x108 ||
    pc == 0x110 || pc == 0x120 || pc == 0x1f8 || pc == 0x370 || pc == 0x394 ||
    pc == 0x3ac || pc == 0x3b6 || pc == 0x3b8 || pc == 0x3ba || pc == 0x3bc ||
    pc == 0x3ec || pc == 0x3ee

/-- Check that 32-bit `.text` word `i` (`pc = 4*i`) has `0-mis32` and every non-IO slot
decodes to `isPureRv32eScratchBioInstr = true`. -/
def checkKeccakWordPure (isC1 : Bool) (i : Nat) (w : BitVec 32) : Bool :=
  let pc := 4 * i
  let lo := w.extractLsb' 0 16
  if lo.extractLsb' 0 2 == 3#2 then
    if isKeccakIoPcNat isC1 pc then true
    else match bioDecode lo w with
      | some d => isPureRv32eScratchBioInstr d
      | none => false
  else
    let hi := w.extractLsb' 16 16
    !(hi.extractLsb' 0 2 == 3#2) &&
    (if isKeccakIoPcNat isC1 pc then true
     else match bioDecode lo (0#16 ++ lo) with
       | some d => isPureRv32eScratchBioInstr d
       | none => false) &&
    (if isKeccakIoPcNat isC1 (pc + 2) then true
     else match bioDecode hi (0#16 ++ hi) with
       | some d => isPureRv32eScratchBioInstr d
       | none => false)

theorem c0_words_pure_ok :
    (List.zipWith (checkKeccakWordPure false) (List.range 694) c0TextWords).all id = true := by
  decide +kernel

theorem c1_words_pure_ok :
    (List.zipWith (checkKeccakWordPure true) (List.range 659) c1TextWords).all id = true := by
  decide +kernel

/-- Valid pure compute PC in `baoweb_2k1p_768_c{0,1}`: `< kcTextBytes`, even, non-IO, and never
pointing at the upper halfword of a 32-bit instruction. -/
def IsKeccakPurePc (isC1 : Bool) (pc : BitVec 32) : Prop :=
  pc.toNat < kcTextBytes isC1 ∧ pc.toNat % 2 = 0 ∧ isKeccakIoPcNat isC1 pc.toNat = false ∧
  (pc.toNat % 4 = 2 →
    (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2)

/-- Every `.fetch` in `L` is a valid pure PC and every `.store` targets stack `[0x0c30, 0x1000)`. -/
def KeccakLeakSafe (isC1 : Bool) (L : LeakTrace 32) : Prop :=
  (∀ pc sz, .fetch pc sz ∈ L → IsKeccakPurePc isC1 pc) ∧
  (∀ a mw, .store a mw ∈ L → 0x0c30 ≤ a.toNat ∧ a.toNat < 0x1000)

theorem keccakLeakSafe_nil (isC1 : Bool) : KeccakLeakSafe isC1 [] :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem keccakLeakSafe_append {isC1 : Bool} {a b : LeakTrace 32}
    (ha : KeccakLeakSafe isC1 a) (hb : KeccakLeakSafe isC1 b) :
    KeccakLeakSafe isC1 (a ++ b) :=
  ⟨fun pc sz h => (List.mem_append.mp h).elim (ha.1 pc sz) (hb.1 pc sz),
   fun addr mw h => (List.mem_append.mp h).elim (ha.2 addr mw) (hb.2 addr mw)⟩

theorem keccakLeakSafe_flatten {isC1 : Bool} {ls : List (LeakTrace 32)}
    (h : ∀ l ∈ ls, KeccakLeakSafe isC1 l) : KeccakLeakSafe isC1 ls.flatten := by
  induction ls with
  | nil => exact keccakLeakSafe_nil isC1
  | cons l rest ih =>
    exact keccakLeakSafe_append (h l (.head _)) (ih fun x hx => h x (.tail _ hx))

private theorem keccakWord_pure {isC1 : Bool} {i : Nat} (hi : i < kcTextWordCount isC1) :
    checkKeccakWordPure isC1 i ((kcTextWords isC1).getD i 0#32) = true := by
  have hlen := kcTextWords_len isC1
  have hok : (List.zipWith (checkKeccakWordPure isC1) (List.range (kcTextWordCount isC1))
      (kcTextWords isC1)).all id = true := by
    cases isC1
    · exact c0_words_pure_ok
    · exact c1_words_pure_ok
  have hmem : (List.zipWith (checkKeccakWordPure isC1) (List.range (kcTextWordCount isC1))
      (kcTextWords isC1))[i]'(by simp [List.length_zipWith, hlen]; exact hi) ∈
      List.zipWith (checkKeccakWordPure isC1) (List.range (kcTextWordCount isC1))
        (kcTextWords isC1) := List.getElem_mem ..
  have h1 := List.all_eq_true.mp hok _ hmem
  simp only [id_eq, List.getElem_zipWith, List.getElem_range] at h1
  have hget : (kcTextWords isC1).getD i 0#32 = (kcTextWords isC1)[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hlen, hi]
  rwa [hget]

theorem fetchAtK_aligned {isC1 : Bool} {sh : BioSharedState}
    (him : KeccakImemLoaded isC1 sh.imems) {i : Nat} (hi : i < kcTextWordCount isC1) :
    let w := (kcTextWords isC1).getD i 0#32
    bioReadWord32 (kcCid isC1) sh (BitVec.ofNat 32 (4 * i)) = w ∧
    bioFetchHalf (kcCid isC1) sh (BitVec.ofNat 32 (4 * i)) = w.extractLsb' 0 16 ∧
    bioFetchWord32 (kcCid isC1) sh (BitVec.ofNat 32 (4 * i)) = w := by
  have hiLt : i < 747 := by cases isC1 <;> dsimp [kcTextWordCount] at hi <;> omega
  have hlen := kcTextWords_len isC1
  have hget : (kcTextWords isC1).getD i 0#32 = (kcTextWords isC1)[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hlen, hi]
  have hw : bioReadWord32 (kcCid isC1) sh (BitVec.ofNat 32 (4 * i)) =
      (kcTextWords isC1).getD i 0#32 := by
    have htop : ((BitVec.ofNat 32 (4 * i) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
    unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
    have hidx : ((BitVec.ofNat 32 (4 * i) &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 i := by
      have h1 : (BitVec.ofNat 32 (4 * i) &&& ~~~3#32).toNat = 4 * i := by wnf_omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]; omega
    rw [hidx, hget]
    have hiImg : i < (kcImageWords isC1).length := by
      rw [kcImageWords_len]; cases isC1 <;> dsimp [kcTextWordCount,
        kcImageWordCount] at hi ⊢ <;> omega
    have hEqImg : (kcImageWords isC1)[i]'hiImg = (kcTextWords isC1)[i]'(by omega) := by
      cases isC1
      · exact List.getElem_append_left (by
        rw [show c0TextWords.length = 694 from kcTextWords_len false]; exact hi)
      · exact List.getElem_append_left (by
        rw [show c1TextWords.length = 659 from kcTextWords_len true]; exact hi)
    exact (him i hiImg).trans hEqImg
  have hw2 : bioReadWord32 (kcCid isC1) sh (BitVec.ofNat 32 (4 * i) + 2#32) =
      (kcTextWords isC1).getD i 0#32 := by
    rw [← hw]; unfold bioReadWord32 routeAddr
    rw [show (BitVec.ofNat 32 (4 * i) + 2#32) &&& ~~~3#32 =
      BitVec.ofNat 32 (4 * i) &&& ~~~3#32 by wnf_omega]
  have hb0 : (BitVec.ofNat 32 (4 * i)).getLsbD 1 = false := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_false_iff_not]; omega
  have hb2 : (BitVec.ofNat 32 (4 * i) + 2#32).getLsbD 1 = true := by
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
  refine ⟨hw, ?_, ?_⟩
  · unfold bioFetchHalf bioReadHalf; rw [hw, hb0]; rfl
  · unfold bioFetchWord32 bioReadHalf; rw [hw, hw2, hb0, hb2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    generalize (kcTextWords isC1).getD i 0#32 = w; wnf_bv

private theorem bioDecode_of_keccakPurePc {isC1 : Bool} {sh : BioSharedState}
    (him : KeccakImemLoaded isC1 sh.imems) {pc : BitVec 32} (hp : IsKeccakPurePc isC1 pc) :
    ∃ d, bioDecode (bioFetchHalf (kcCid isC1) sh pc) (bioFetchWord32 (kcCid isC1) sh pc) = some d ∧
      isPureRv32eScratchBioInstr d = true := by
  rcases hp with ⟨hlt, heven, hnoio, hnotmid⟩
  have hi : pc.toNat / 4 < kcTextWordCount isC1 := by
    cases isC1 <;> dsimp [kcTextBytes, kcTextWordCount] at hlt ⊢ <;> omega
  have hwp := keccakWord_pure hi
  unfold checkKeccakWordPure at hwp
  have ⟨hw, hfh, hfw⟩ := fetchAtK_aligned him hi
  by_cases h4 : pc.toNat % 4 = 0
  · have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    rw [hpcEq, hfh, hfw]
    have hio : isKeccakIoPcNat isC1 (4 * (pc.toNat / 4)) = false := by
      rwa [show 4 * (pc.toNat / 4) = pc.toNat by omega]
    by_cases h32 :
        ((((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 == 3#2) =
          true
    · rw [ite_eq_left h32, ite_eq_right (by rw [hio]; decide)] at hwp
      cases hd : bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
          ((kcTextWords isC1).getD (pc.toNat / 4) 0#32) with
      | none => rw [hd] at hwp; cases hwp
      | some d => rw [hd] at hwp; exact ⟨d, rfl, hwp⟩
    · rw [ite_eq_right h32] at hwp
      simp only [Bool.and_eq_true] at hwp
      rw [ite_eq_right (by rw [hio]; decide)] at hwp
      have hloF :
        ((((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ==
          3#2) = false := Bool.eq_false_iff.mpr h32
      have hdecEq : bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
            ((kcTextWords isC1).getD (pc.toNat / 4) 0#32) =
          bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
            (0#16 ++ ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16) := by
        unfold bioDecode; simp only [hloF, Bool.false_eq_true, ↓reduceIte]
      rw [hdecEq]
      cases hd : bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16)
          (0#16 ++ ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16) with
      | none => rw [hd] at hwp; exact absurd hwp.1.2 (by decide)
      | some d => rw [hd] at hwp; exact ⟨d, rfl, hwp.1.2⟩
  · have hmod2 : pc.toNat % 4 = 2 := by omega
    have hpcEq : pc = BitVec.ofNat 32 (4 * (pc.toNat / 4)) + 2#32 :=
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have hlo16 :
      (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2 :=
      hnotmid hmod2
    have hloB : ((((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 0 16).extractLsb' 0 2 ==
        3#2) = false := beq_false_of_ne hlo16
    have hio : isKeccakIoPcNat isC1 (4 * (pc.toNat / 4) + 2) = false := by
      rwa [show 4 * (pc.toNat / 4) + 2 = pc.toNat by omega]
    have hwp' :
        (!(((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 == 3#2)
          = true ∧
        (match bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
            (0#16 ++ ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16) with
         | some d => isPureRv32eScratchBioInstr d
         | none => false) = true := by
      rw [ite_eq_right (by rw [hloB]; decide)] at hwp
      simp only [Bool.and_eq_true] at hwp
      have h2 := hwp.2
      rw [ite_eq_right (by rw [hio]; decide)] at h2
      exact ⟨hwp.1.1, h2⟩
    have hfh2 : bioFetchHalf (kcCid isC1) sh pc =
        ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16 := by
      let idx := pc.toNat / 4
      have hpcEq' : pc = BitVec.ofNat 32 (4 * idx) + 2#32 := hpcEq
      change bioFetchHalf (kcCid isC1) sh pc =
        ((kcTextWords isC1).getD idx 0#32).extractLsb' 16 16
      rw [hpcEq']
      unfold bioFetchHalf bioReadHalf
      have hw2 : bioReadWord32 (kcCid isC1) sh (BitVec.ofNat 32 (4 * idx) + 2#32) =
          (kcTextWords isC1).getD idx 0#32 := by
        rw [← hw]; unfold bioReadWord32 routeAddr
        rw [show (BitVec.ofNat 32 (4 * idx) + 2#32) &&& ~~~3#32 =
          BitVec.ofNat 32 (4 * idx) &&& ~~~3#32 by wnf_omega]
      have hb2 : (BitVec.ofNat 32 (4 * idx) + 2#32).getLsbD 1 = true := by
        simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
      rw [hw2, hb2]; simp only [↓reduceIte]
    rw [hfh2]
    have hhiF :
      ((((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16).extractLsb' 0 2 ==
        3#2) = false := by
      have h1 := hwp'.1; simp only [Bool.not_eq_true'] at h1; exact h1
    have hdecEq : bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
          (bioFetchWord32 (kcCid isC1) sh pc) =
        bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
          (0#16 ++ ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16) := by
      unfold bioDecode; simp only [hhiF, Bool.false_eq_true, ↓reduceIte]
    rw [hdecEq]
    cases hd : bioDecode (((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16)
        (0#16 ++ ((kcTextWords isC1).getD (pc.toNat / 4) 0#32).extractLsb' 16 16) with
    | none => rw [hd] at hwp'; exact absurd hwp'.2 (by decide)
    | some d => rw [hd] at hwp'; exact ⟨d, rfl, hwp'.2⟩

/-! ## 3. Shared Layer-B GPIO Irrelevance & One-Shot `CTByteSem` → `CoreIoExec` Lifter -/

private theorem eventually_ct_leak_ext {img : ByteArray} {baseAddr : BitVec 32}
    {Q : MachineStateCT 32 → Prop} {st₀ : MachineStateCT 32}
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr) Q st₀) :
    ∃ stF Ls, Q stF ∧ stF.leak = st₀.leak ++ Ls := by
  induction hev with
  | done s hq => exact ⟨s, [], hq, by simp⟩
  | step s midP hs _ ih =>
    have hs1 :=
      (byteStepCT_iff_byteStep1_delta Config.rv32imc CtProfile.bao1x img baseAddr s midP).mp hs
    by_cases hin : pcInImage baseAddr img.size s.ms.pc
    · obtain ⟨s1, _, hm1⟩ := byteStepRel_exists hs1
      obtain ⟨stF, Ls, hqF, hLk⟩ := ih
        ⟨s1, s.leak ++ byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms⟩ hm1
      exact ⟨stF, byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms ++ Ls, hqF, by
        simpa [List.append_assoc] using hLk⟩
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr s.ms = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hm : midP s := by
        unfold byteStep1 stepB at hs1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hs1
        exact hs1
      exact ih s hm

private theorem bioWriteMasked_preserves_ext_imem {isC1 : Bool} (sh : BioSharedState)
    (addr wdata : BitVec 32) (strb : BitVec 4) (hlo : 0x0c30 ≤ addr.toNat)
    (hhi : addr.toNat < 0x1000) :
    (bioWriteMasked (kcCid isC1) sh addr wdata strb).extMem = sh.extMem ∧
    ∀ i < kcImageWordCount isC1,
      ((bioWriteMasked (kcCid isC1) sh addr wdata strb).imems.get (kcCid isC1)).readWord
        (BitVec.ofNat 10 i) = (sh.imems.get (kcCid isC1)).readWord (BitVec.ofNat 10 i) := by
  have htop : ((addr &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have hroute : routeAddr sh.filter addr = .localRam ((addr &&& ~~~3#32).extractLsb' 2 10) := by
    unfold routeAddr; dsimp only; rw [htop]; rfl
  unfold bioWriteMasked; rw [hroute]
  refine ⟨rfl, fun i hi => ?_⟩
  have hne : BitVec.ofNat 10 i ≠ (addr &&& ~~~3#32).extractLsb' 2 10 := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    have h2 : (addr &&& ~~~3#32).toNat = (addr.toNat / 4) * 4 := by wnf_omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h2] at h1
    cases isC1 <;> dsimp [kcImageWordCount] at hi <;> omega
  simp only [Vec4.get_set_same, WordMem.writeMasked]
  split
  · rfl
  · unfold WordMem.readWord WordMem.writeWord
    have hne' : (BitVec.ofNat 10 i == (addr &&& 4294967292#32).extractLsb' 2 10) = false :=
      beq_false_of_ne (by simpa [show (~~~3#32 : BitVec 32) = 4294967292#32 by decide] using hne)
    simp [List.lookup, hne']

private def kcEffectsStackStores : Kraken.RISCV.Effects 32 → Prop
  | .done _ => True
  | .require_read_access _ ok | .require_write_access _ ok | .require_exec_access _ ok =>
    kcEffectsStackStores (ok ())
  | .nonmem_load _ _ _ ret => ∀ v m, kcEffectsStackStores (ret v m)
  | @Kraken.Effects.nonmem_store _ _ _ a _ _ ret =>
    (0x0c30 ≤ a.toNat ∧ a.toNat < 0x1000) ∧ ∀ m, kcEffectsStackStores (ret m)
  | _ => True

private theorem kcEffectsStackStores_req {ctor a n k}
    (hctor : ∀ sp c, kcEffectsStackStores (c ()) → kcEffectsStackStores (ctor sp c))
    (hk : kcEffectsStackStores (k ())) :
    kcEffectsStackStores (Kraken.require_access ctor a n k) := by
  unfold Kraken.require_access; dsimp only; split
  · exact hctor _ _ hk
  · exact hctor _ _ (hctor _ _ hk)

private theorem evalBioEffects_preserves_ext_imem {isC1 : Bool} (sh : BioSharedState)
    (eff : Kraken.RISCV.Effects 32) (hloc : kcEffectsStackStores eff)
    {st' : MachineState 32} {sh' : BioSharedState}
    (he : evalBioEffects (kcCid isC1) sh eff = some (st', sh')) :
    sh'.extMem = sh.extMem ∧
    ∀ i < kcImageWordCount isC1,
      (sh'.imems.get (kcCid isC1)).readWord (BitVec.ofNat 10 i) =
      (sh.imems.get (kcCid isC1)).readWord (BitVec.ofNat 10 i) := by
  induction eff generalizing sh with
  | done _ => cases he; exact ⟨rfl, fun _ _ => rfl⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () sh hloc he
  | nonmem_load _ _ _ _ ih => exact ih _ _ sh (hloc _ _) he
  | nonmem_store _ a _ _ ih =>
    simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32] at he
    split at he <;> try split at he
    all_goals
      have ⟨he1, hi1⟩ := ih _ _ (hloc.2 _) he
      have hwm := bioWriteMasked_preserves_ext_imem (isC1 := isC1) sh a
      exact ⟨he1.trans (hwm _ _ hloc.1.1 hloc.1.2).1,
        fun i hi => (hi1 i hi).trans ((hwm _ _ hloc.1.1 hloc.1.2).2 i hi)⟩
  | _ => cases he

private theorem bioReadHalf_eq_bytes_evenK {isC1 : Bool} (sh : BioSharedState) (a : BitVec 32)
    (heven : a.getLsbD 0 = false) :
    bioReadHalf (kcCid isC1) sh a =
      bioReadByte (kcCid isC1) sh (a + 1#32) ++ bioReadByte (kcCid isC1) sh a := by
  have hw : bioReadWord32 (kcCid isC1) sh (a + 1#32) = bioReadWord32 (kcCid isC1) sh a := by
    unfold bioReadWord32 routeAddr
    rw [show (a + 1#32) &&& ~~~3#32 = a &&& ~~~3#32 by wnf_omega]
  have hmod0 : a.toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at heven; omega
  have hbit1 : a.getLsbD 1 = decide ((a.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hl0 : (a.extractLsb' 0 2).toNat = if a.getLsbD 1 then 2 else 0 := by
    rw [hbit1]; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  have hl1 : ((a + 1#32).extractLsb' 0 2).toNat = if a.getLsbD 1 then 3 else 1 := by
    rw [hbit1]; have ha := a.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add, Nat.shiftRight_zero]
    by_cases h1 : (a.toNat / 2) % 2 = 1 <;> simp [h1] <;> omega
  unfold bioReadHalf bioReadByte
  rw [hw, hl0, hl1]
  cases a.getLsbD 1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; wnf_omega)

private theorem keccak_stepCore_pure_ext_imem {isC1 : Bool} {core : BioCoreState}
    {sh : BioSharedState} {ks : MachineState 32} {midP : MachineState 32 → Prop}
    (him : KeccakImemLoaded isC1 sh.imems)
    (hrel : BioKrakenRelScratch (kcCid isC1) (kcTextImg isC1) 0#32 core sh ks)
    (hin : pcInImage 0#32 (kcTextImg isC1).size ks.pc)
    (hstep1 : byteStep1 Config.rv32imc (kcTextImg isC1) 0#32 ks midP)
    (hsafe : KeccakLeakSafe isC1
      (byteStepDelta Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32 ks))
    (hp : IsKeccakPurePc isC1 core.pc) :
    (stepCore (kcCid isC1) core sh {}).2.1.extMem = sh.extMem ∧
    KeccakImemLoaded isC1 (stepCore (kcCid isC1) core sh {}).2.1.imems := by
  obtain ⟨d, hdec, hpure⟩ := bioDecode_of_keccakPurePc him hp
  have hpcAl : core.pc &&& ~~~1#32 = core.pc := by have := hrel.pcEven; wnf_omega
  have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
  have hsup : isBioSupportedOp d.instr.op = true := (bioDecode_spec hdec).1
  have hszEven : d.size = 2 ∨ d.size = 4 := by have := (bioDecode_spec hdec).2.2.1; omega
  obtain ⟨_, hr1, _⟩ := byteStepRel_exists hstep1
  obtain ⟨sz, ins, hfd, _, _⟩ := fetchDecode_some_of_byteStepRel_inImage hin hr1
  have hpcSW : ks.pc.toBitVec.setWidth 32 = core.pc := by
    rw [hrel.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
  have hpcNat : ks.pc.toUInt64.toNat = core.pc.toNat := by rw [hrel.pcEq]; wnf_omega
  have ⟨hszM, hI⟩ : d.size = sz ∧ d.instr = ins := by
    let img := kcTextImg isC1
    have hle : (0#32).toNat ≤ core.pc.toNat := by simp
    have hbo := hrel.codeEq.1
    let off := core.pc.toNat - (0#32).toNat
    have hRB : ∀ k, off + k < img.size →
        bioReadByte (kcCid isC1) sh (core.pc + BitVec.ofNat 32 k) =
          (byteAt img (off + k)).toBitVec := fun k hk => by
      have ha : core.pc + BitVec.ofNat 32 k = 0#32 + BitVec.ofNat 32 (off + k) := by
        have hlt := core.pc.isLt
        dsimp only [off] at hk ⊢
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [ha]; exact hrel.codeEq.2.2 (off + k) hk
    have hloFn : off + 2 ≤ img.size → bioFetchHalf (kcCid isC1) sh core.pc = readU16LE img off :=
      fun h2 => by
        have h0 : bioReadByte (kcCid isC1) sh core.pc = (byteAt img off).toBitVec := by
          simpa using hRB 0 (by omega)
        unfold bioFetchHalf readU16LE
        rw [bioReadHalf_eq_bytes_evenK sh core.pc hrel.pcEven,
          show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl, hRB 1 (by omega), h0]
    have hw32Fn : off + 4 ≤ img.size → bioFetchWord32 (kcCid isC1) sh core.pc = readU32LE img off :=
      fun h4 => by
        have h0 : bioReadByte (kcCid isC1) sh core.pc = (byteAt img off).toBitVec := by
          simpa using hRB 0 (by omega)
        have he2 : (core.pc + 2#32).getLsbD 0 = false := by have := hrel.pcEven; wnf_bv
        unfold bioFetchWord32 readU32LE
        rw [bioReadHalf_eq_bytes_evenK sh core.pc hrel.pcEven,
          bioReadHalf_eq_bytes_evenK sh (core.pc + 2#32) he2,
          show core.pc + 2#32 + 1#32 = core.pc + BitVec.ofNat 32 3 by wnf_omega,
          show core.pc + 2#32 = core.pc + BitVec.ofNat 32 2 from rfl,
          show core.pc + 1#32 = core.pc + BitVec.ofNat 32 1 from rfl,
          hRB 3 (by omega), hRB 2 (by omega), hRB 1 (by omega), h0]; wnf_omega
    unfold fetchDecode at hfd
    simp only [hin, ↓reduceIte, Config.rv32imc, Config.ialign, hpcNat] at hfd
    split at hfd
    · split at hfd
      · rename_i _ h2
        by_cases h32 : ((readU16LE img off).extractLsb' 0 2 == 3#2) = true
        · rw [ite_eq_left h32] at hfd
          split at hfd
          · rename_i h4
            simp only [Config.hasExt32, Bool.or_self] at hfd
            unfold bioDecode at hdec; rw [hloFn h2, hw32Fn h4, ite_eq_left h32] at hdec
            cases hd32 : decode32 .RV32 (readU32LE img off) with
            | none => rw [hd32] at hfd; cases hfd
            | some i0 =>
              rw [hd32] at hfd hdec; dsimp only at hfd hdec; cases hfd
              cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
              · cases hdec
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
                subst hdec; exact ⟨rfl, rfl⟩
          · cases hfd
        · rw [ite_eq_right h32] at hfd
          unfold bioDecode at hdec; rw [hloFn h2, ite_eq_right h32] at hdec
          cases hd16 : decode16 .RV32 (readU16LE img off) with
          | none => rw [hd16] at hfd; cases hfd
          | some i0 =>
            rw [hd16] at hfd hdec; dsimp only at hfd hdec; cases hfd
            cases hs0 : isBioSupportedOp ins.op <;> rw [hs0] at hdec
            · cases hdec
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hdec
              subst hdec; exact ⟨rfl, rfl⟩
      · cases hfd
    · cases hfd
  rw [stepCore_eq_clean_of_wellFormed (kcCid isC1) core sh {} hrel.notTrapped hrel.noPending
    (by rwa [hpcAl]) hwf]
  have hStoreAddr : ∀ (rs2 : Reg) (dst : MemExpr),
      (d.instr.op = .SB rs2 dst ∨ d.instr.op = .SH rs2 dst ∨ d.instr.op = .SW rs2 dst) →
      letI : Kraken.Labels := ⟨fun _ => none⟩
      let pc0 := core.pc &&& ~~~1#32
      let a := dst.eval (archEvalRegs (kcCid isC1) core sh {} d.instr.op)
        ⟨Int64.ofBitVec (pc0.zeroExtend 64),
         Int64.ofBitVec (((pc0 + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩
      0x0c30 ≤ a.toNat ∧ a.toNat < 0x1000 := by
    letI : Kraken.Labels := ⟨fun _ => none⟩
    intro rs2 dst hstore
    have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
    have hbaseSc : isRv32eScratchReg dst.base = true := by
      rcases hstore with h | h | h <;>
        (rw [h] at hopSc
         simp only [opUsesOnlyRv32eScratchRegs, opSrcRegs, opArchRd, Bool.and_eq_true] at hopSc
         exact hopSc.1.2)
    have hRead : ∀ r : Reg, isRv32eScratchReg r = true →
        readBioReg (kcCid isC1) core sh {} r = ks.data.regs.get r := fun r hr => by
      by_cases h16 : r.toNat < 16
      · have : readBioReg (kcCid isC1) core sh {} r = core.regs.get r := by
          cases r <;> first | rfl | exact absurd h16 (by decide)
        rw [this]; exact (hrel.regsEq r h16).symm
      · cases r with
        | x26 => exact hrel.x26Eq.symm
        | x27 => exact hrel.x27Eq.symm
        | _ => first | exact absurd (by decide) h16 | exact absurd hr (by decide)
    have hSetBase (rf : RegFile 32)
        (hlt : dst.base.toNat < 16 → rf.get dst.base = ks.data.regs.get dst.base) :
        (if dst.base.toNat ≥ 16 then rf.set dst.base (readBioReg (kcCid isC1) core sh {} dst.base)
         else rf).get dst.base = ks.data.regs.get dst.base := by
      by_cases h16' : dst.base.toNat ≥ 16
      · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16'; exact absurd h16' (by decide)
        rw [ite_eq_left h16', RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
      · rw [ite_eq_right h16']; exact hlt (by omega)
    have hBaseEq : (archEvalRegs (kcCid isC1) core sh {} d.instr.op).get dst.base =
        ks.data.regs.get dst.base := by
      have hsrc : opSrcRegs d.instr.op = (some dst.base, some rs2) := by
        rcases hstore with h | h | h <;> simp [h, opSrcRegs]
      unfold archEvalRegs; rw [hsrc]; dsimp only
      have hlt0 : dst.base.toNat < 16 →
          core.regs.toRegFile.get dst.base = ks.data.regs.get dst.base :=
        fun h => by rw [BioRegs.toRegFile_get_lt16 _ h, (hrel.regsEq dst.base h).symm]
      by_cases heq : rs2 = dst.base
      · subst heq
        by_cases h16 : dst.base.toNat ≥ 16
        · have hne0 : dst.base ≠ .x0 := fun h => by rw [h] at h16; exact absurd h16 (by decide)
          rw [ite_eq_left h16, RegFile.get_set_same _ hne0, hRead dst.base hbaseSc]
        · rw [ite_eq_right h16, ite_eq_right h16]; exact hlt0 (by omega)
      · by_cases h2 : rs2.toNat ≥ 16
        · rw [ite_eq_left h2, RegFile.get_set_of_ne _ heq]; exact hSetBase _ hlt0
        · rw [ite_eq_right h2]; exact hSetBase _ hlt0
    have hNextEq : (((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32) =
        (ks.pc.toBitVec.setWidth 32) + BitVec.ofNat 32 d.size := by
      rw [hpcAl, hpcSW]
      have hev : (core.pc + BitVec.ofNat 32 d.size).getLsbD 0 = false := by
        have := hrel.pcEven; rcases hszEven with h2 | h2 <;> (rw [h2]; wnf_bv)
      wnf_omega
    let rngK : Std.Rco Int64 :=
      ⟨ks.pc, Int64.ofBitVec (((ks.pc.toBitVec.setWidth 32) +
        BitVec.ofNat 32 d.size).zeroExtend 64)⟩
    have hRangeEq : (⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
        Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
          BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ : Std.Rco Int64) = rngK := by
      dsimp only [rngK]; rw [hNextEq, hpcAl, ← hrel.pcEq]
    have hΔ := hsafe.2
    unfold byteStepDelta at hΔ; rw [hfd, ← hszM, ← hI] at hΔ; dsimp only at hΔ
    have hEvalEq : dst.eval (archEvalRegs (kcCid isC1) core sh {} d.instr.op)
        ⟨Int64.ofBitVec ((core.pc &&& ~~~1#32).zeroExtend 64),
         Int64.ofBitVec ((((core.pc &&& ~~~1#32) +
           BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)⟩ = dst.eval ks.data.regs rngK := by
      unfold MemExpr.eval; rw [hBaseEq, hRangeEq]
    dsimp only; rw [hEvalEq]
    rcases hstore with hop | hop | hop
    · exact hΔ _ .W8 (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
    · exact hΔ _ .W16 (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
    · exact hΔ _ .W32 (by rw [hop]; simp [Operation.leakEvents, Operation.ctClass, rngK])
  have hDev : ∀ c' sh' rd w, (applyDeviceWrite c' sh' rd w).2.extMem = sh'.extMem ∧
      (applyDeviceWrite c' sh' rd w).2.imems = sh'.imems := fun _ _ rd _ => by
    cases rd <;> exact ⟨rfl, rfl⟩
  have hM : ∀ nextPc wbVal? shM,
      execBioDatapathOp (kcCid isC1) (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs (kcCid isC1) core sh {} d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) = some (nextPc, wbVal?, shM) →
      shM.extMem = sh.extMem ∧ KeccakImemLoaded isC1 shM.imems := by
    intro nextPc wbVal? shM hdp
    have hPopE : (popMaskedFifos sh (archFifoRdMask d.instr.op)).extMem = sh.extMem := rfl
    have hPopI : (popMaskedFifos sh (archFifoRdMask d.instr.op)).imems = sh.imems := rfl
    have hStoreEff : ∀ {rf : RegFile 32} {mw : MemWidth} {addr : BitVec 32} {v : mw.type}
        {ret : MachineData 32 → Effects 32},
        (0x0c30 ≤ addr.toNat ∧ addr.toNat < 0x1000) → (∀ md, kcEffectsStackStores (ret md)) →
        kcEffectsStackStores (MachineData.store { regs := rf, dmem := ∅, csrs := {} } addr v ret) :=
          by
      intro rf mw addr v ret hL hret; unfold MachineData.store; split
      · exact trivial
      · refine kcEffectsStackStores_req (fun _ _ h => h) ?_
        cases Mem.loadInt (∅ : Mem 32) _ _ with
        | some _ => exact hret _
        | none => exact ⟨hL, fun _ => hret _⟩
    unfold execBioDatapathOp at hdp; dsimp only at hdp
    cases heff : evalBioEffects (kcCid isC1) (popMaskedFifos sh (archFifoRdMask d.instr.op)) _ with
    | some res =>
      rcases res with ⟨st', sh'⟩; rw [heff] at hdp; cases hdp
      have ⟨he1, hi1⟩ := evalBioEffects_preserves_ext_imem (isC1 := isC1) _ _ ?_ heff
      · refine ⟨he1.trans hPopE, fun i hi => ?_⟩
        exact (hi1 i (by rwa [← kcImageWords_len])).trans (hPopI ▸ him i hi)
      · cases hop : d.instr.op with
        | SB rs2 dst =>
          have hL := hStoreAddr rs2 dst (Or.inl hop); rw [hop] at hL
          dsimp only [Operation.interp, Config.bits, Xlen.bits]; exact hStoreEff hL (fun _ =>
            trivial)
        | SH rs2 dst =>
          have hL := hStoreAddr rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL
          dsimp only [Operation.interp, Config.bits, Xlen.bits]; exact hStoreEff hL (fun _ =>
            trivial)
        | SW rs2 dst =>
          have hL := hStoreAddr rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL
          dsimp only [Operation.interp, Config.bits, Xlen.bits]; exact hStoreEff hL (fun _ =>
            trivial)
        | LB _ _ | LBU _ _ | LH _ _ | LHU _ _ | LW _ _ =>
          unfold Operation.interp MachineData.load
          dsimp only [MemWidth.bytes, MemWidth.bits, Config.bits, Xlen.bits]; split
          · exact trivial
          · refine kcEffectsStackStores_req (fun _ _ h => h) ?_
            cases Mem.loadInt (∅ : Mem 32) _ _ with
            | some _ => exact trivial
            | none => intro _ _; exact trivial
        | LUI _ _ | AUIPC _ _ | JAL _ _ | JALR _ _ _
        | BEQ _ _ _ | BNE _ _ _ | BLT _ _ _ | BGE _ _ _ | BLTU _ _ _ | BGEU _ _ _
        | ADDI _ _ _ | SLTI _ _ _ | SLTIU _ _ _ | XORI _ _ _ | ORI _ _ _ | ANDI _ _ _
        | SLLI _ _ _ | SRLI _ _ _ | SRAI _ _ _
        | ADD _ _ _ | SUB _ _ _ | SLL _ _ _ | SLT _ _ _ | SLTU _ _ _
        | XOR _ _ _ | SRL _ _ _ | SRA _ _ _ | OR _ _ _ | AND _ _ _
        | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ | FENCE _ _ =>
          unfold Operation.interp; dsimp only [Config.bits, Xlen.bits]; repeat split
          all_goals exact trivial
        | _ => rw [hop] at hsup; cases hsup
    | none =>
      rw [heff] at hdp
      cases hop : d.instr.op with
      | SH rs2 dst =>
        have hL := hStoreAddr rs2 dst (Or.inr (Or.inl hop)); rw [hop] at hL hdp
        simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
        rcases hdp with ⟨_, _, rfl⟩
        unfold bioWriteHalf
        split <;>
          exact ⟨(bioWriteMasked_preserves_ext_imem (isC1 := isC1) _ _ _ _ hL.1 hL.2).1.trans hPopE,
            fun i hi =>
              ((bioWriteMasked_preserves_ext_imem (isC1 := isC1) _ _ _ _ hL.1 hL.2).2 i
                (by rwa [← kcImageWords_len])).trans (hPopI ▸ him i hi)⟩
      | SW rs2 dst =>
        have hL := hStoreAddr rs2 dst (Or.inr (Or.inr hop)); rw [hop] at hL hdp
        simp only [execMisalignedFallback, Option.some.injEq, Prod.mk.injEq] at hdp
        rcases hdp with ⟨_, _, rfl⟩
        unfold bioWriteWord32
        exact ⟨(bioWriteMasked_preserves_ext_imem (isC1 := isC1) _ _ _ _ hL.1 hL.2).1.trans hPopE,
          fun i hi =>
            ((bioWriteMasked_preserves_ext_imem (isC1 := isC1) _ _ _ _ hL.1 hL.2).2 i
              (by rwa [← kcImageWords_len])).trans (hPopI ▸ him i hi)⟩
      | _ =>
        rw [hop] at hdp; simp only [execMisalignedFallback] at hdp
        cases hdp <;> exact ⟨hPopE, hPopI ▸ him⟩
  unfold stepCoreCleanOp
  cases checkArchReadBlock core sh d.instr.op with
  | some _ => exact ⟨rfl, him⟩
  | none =>
    dsimp only
    cases hdp : execBioDatapathOp (kcCid isC1) (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs (kcCid isC1) core sh {} d.instr.op) (core.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => exact ⟨rfl, him⟩
    | some res =>
      rcases res with ⟨nextPc, wbVal?, shM⟩
      have ⟨heM, hiM⟩ := hM nextPc wbVal? shM hdp
      cases opArchRd d.instr.op <;> cases wbVal? <;> try exact ⟨heM, hiM⟩
      rename_i rd wdata; dsimp only
      cases checkWriteBlock shM {} rd with
      | none =>
        dsimp only; have ⟨hdE, hdI⟩ := hDev core shM rd wdata
        exact ⟨hdE.trans heM, hdI ▸ hiM⟩
      | some _ => dsimp only; split <;> first | exact ⟨heM, hiM⟩ | exact ⟨rfl, him⟩

/-- Shared Layer-B GPIO-irrelevance theorem for Core 0 / Core 1 clean instructions (no `x21..x25`).
  -/
theorem keccak_bioCoreGpioIrrel_of_clean {isC1 : Bool} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf (kcCid isC1) sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hs1 : (opSrcRegs d.instr.op).1 ≠ some .x21)
    (hs2 : (opSrcRegs d.instr.op).2 ≠ some .x21)
    (hrd : match opArchRd d.instr.op with
      | some rd => rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25
      | none => True) :
    BioCoreGpioIrrel (kcCid isC1) c sh := by
  intro env g
  let sh' : BioSharedState := { sh with gpio := g }
  have hdec' : bioDecode (bioFetchHalf (kcCid isC1) sh' (c.pc &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh' (c.pc &&& ~~~1#32)) = some d := hdec
  dsimp only
  rw [stepCore_eq_clean_of_wellFormed (kcCid isC1) c sh env hnt hnp hdec hwf,
      stepCore_eq_clean_of_wellFormed (kcCid isC1) c sh' env hnt hnp hdec' hwf]
  have hRdReg : ∀ r : Reg, r ≠ .x21 →
      readBioReg (kcCid isC1) c sh' env r = readBioReg (kcCid isC1) c sh env r :=
    fun r hr => by cases r <;> first | rfl | exact absurd rfl hr
  have hEval : archEvalRegs (kcCid isC1) c sh' env d.instr.op =
      archEvalRegs (kcCid isC1) c sh env d.instr.op := by
    unfold archEvalRegs
    cases h1 : (opSrcRegs d.instr.op).1 <;> cases h2 : (opSrcRegs d.instr.op).2
    · simp only [h1, h2]
    · rename_i r2; simp only [h1, h2, hRdReg r2 (fun h => hs2 (by rw [h2, h]))]
    · rename_i r1; simp only [h1, h2, hRdReg r1 (fun h => hs1 (by rw [h1, h]))]
    · rename_i r1 r2
      simp only [h1, h2, hRdReg r1 (fun h => hs1 (by rw [h1, h])),
        hRdReg r2 (fun h => hs2 (by rw [h2, h]))]
  have hWr : ∀ s a w strb, bioWriteMasked (kcCid isC1) { s with gpio := g } a w strb =
      { bioWriteMasked (kcCid isC1) s a w strb with gpio := g } :=
    fun s a _ _ => by cases hr : routeAddr s.filter a <;> simp [bioWriteMasked, hr]
  have hEff : ∀ s eff, evalBioEffects (kcCid isC1) { s with gpio := g } eff =
      (evalBioEffects (kcCid isC1) s eff).map fun p => (p.1, { p.2 with gpio := g }) := fun s eff =>
        by
    induction eff generalizing s with
    | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
      exact ih () s
    | nonmem_load _ _ _ _ ih => exact ih _ _ s
    | nonmem_store _ _ _ _ ih =>
      simp only [evalBioEffects, bioWriteByte, bioWriteHalf, bioWriteWord32]
      split <;> try split
      all_goals exact hWr .. ▸ ih _ _
    | _ => rfl
  have hDp : ∀ s er pc op sz rd?,
      execBioDatapathOp (kcCid isC1) { s with gpio := g } er pc op sz rd? =
        (execBioDatapathOp (kcCid isC1) s er pc op sz rd?).map fun p =>
          (p.1, p.2.1, { p.2.2 with gpio := g }) := fun s er pc op sz rd? => by
    simp only [execBioDatapathOp, hEff]
    cases evalBioEffects (kcCid isC1) s _ <;> try rfl
    cases op <;> simp [execMisalignedFallback, bioReadHalf, bioReadWord32, bioWriteHalf,
      bioWriteWord32, hWr]
  have hDw : ∀ s rd w, (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25) →
      applyDeviceWrite c { s with gpio := g } rd w =
        ((applyDeviceWrite c s rd w).1, { (applyDeviceWrite c s rd w).2 with gpio := g }) :=
    fun _ rd _ h => by cases rd <;> first | rfl | grind
  have hCw : ∀ s rd, checkWriteBlock { s with gpio := g } env rd = checkWriteBlock s env rd :=
    fun _ rd => by cases rd <;> rfl
  unfold stepCoreCleanOp
  change (match checkArchReadBlock c sh' d.instr.op with | _ => _) = _
  rw [show checkArchReadBlock c sh' d.instr.op = checkArchReadBlock c sh d.instr.op from rfl]
  cases checkArchReadBlock c sh d.instr.op with
  | some _ => rfl
  | none =>
    dsimp only
    rw [hEval, show popMaskedFifos sh' (archFifoRdMask d.instr.op) =
      { popMaskedFifos sh (archFifoRdMask d.instr.op) with gpio := g } from rfl, hDp]
    cases execBioDatapathOp (kcCid isC1) (popMaskedFifos sh (archFifoRdMask d.instr.op))
        (archEvalRegs (kcCid isC1) c sh env d.instr.op) (c.pc &&& ~~~1#32)
        d.instr.op d.size (opArchRd d.instr.op) with
    | none => rfl
    | some res =>
      rcases res with ⟨_, wbVal?, shM⟩
      cases hRdOpt : opArchRd d.instr.op <;> cases wbVal? <;> try rfl
      rename_i rd wdata; simp only [Option.map]; rw [hRdOpt] at hrd; rw [hCw]
      cases checkWriteBlock shM env rd with
      | none => simp [hDw shM rd wdata hrd]
      | some _ => dsimp only; split <;> rfl

private theorem keccak_io_of_ct_aux {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {ks₀ : MachineState 32} {k₀ : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hrel₀ : BioKrakenRelScratch (kcCid isC1) (kcTextImg isC1) 0#32 core₀ sh₀ ks₀)
    (hev : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) Q ⟨ks₀, k₀⟩)
    (hSafeQ : ∀ stF Ls, Q stF → stF.leak = k₀ ++ Ls → KeccakLeakSafe isC1 Ls) :
    ∃ (L : LeakTrace 32) (core' : BioCoreState) (sh' : BioSharedState) (ks' : MachineState 32),
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak L).length →
        CoreIoExec (kcCid isC1) core₀ sh₀ clks core' sh' [] (fetchPcsOfLeak L)) ∧
      BioKrakenRelScratch (kcCid isC1) (kcTextImg isC1) 0#32 core' sh' ks' ∧
      KeccakImemLoaded isC1 sh'.imems ∧ Q ⟨ks', k₀ ++ L⟩ := by
  generalize hst₀ : (⟨ks₀, k₀⟩ : MachineStateCT 32) = st₀ at hev
  induction hev generalizing core₀ sh₀ ks₀ k₀ with
  | done st hq =>
    cases hst₀
    exact ⟨[], core₀, sh₀, ks₀,
      (fun clks hcl => by
        cases clks with
        | nil => exact CoreIoExec.refl (kcCid isC1) core₀ sh₀
        | cons _ _ => cases hcl),
      hrel₀, him₀, by simpa using hq⟩
  | step st midP hstep hnext ih =>
    cases hst₀
    have hstep1 : byteStep1 Config.rv32imc (kcTextImg isC1) 0#32 ks₀ (fun ms' =>
        midP ⟨ms', k₀ ++ byteStepDelta Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32 ks₀⟩) :=
      (byteStepCT_iff_byteStep1_delta ..).mp hstep
    by_cases hin : pcInImage 0#32 (kcTextImg isC1).size ks₀.pc
    · let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32 ks₀
      obtain ⟨ks1', hr1, hmid1'⟩ := byteStepRel_exists hstep1
      have hsafeΔ : KeccakLeakSafe isC1 Δ := by
        obtain ⟨stF, Ls, hqF, hLk⟩ := eventually_ct_leak_ext (hnext _ hmid1')
        have hSL := hSafeQ stF (Δ ++ Ls) hqF (by simpa [List.append_assoc] using hLk)
        exact ⟨fun pc sz hm => hSL.1 pc sz (List.mem_append_left _ hm),
          fun a mw hm => hSL.2 a mw (List.mem_append_left _ hm)⟩
      have hpcSW : ks₀.pc.toBitVec.setWidth 32 = core₀.pc := by
        rw [hrel₀.pcEq, Int64.toBitVec_ofBitVec]; wnf_omega
      have hΔpc : fetchPcsOfLeak Δ = [core₀.pc] := by
        rw [fetchPcsOfLeak_byteStepDelta_inImage hin hr1, hpcSW]
      have hpPc : IsKeccakPurePc isC1 core₀.pc := by
        obtain ⟨sz, _, _, hΔeq, _⟩ :=
          byteStepDelta_shape_of_inImage (prof := CtProfile.bao1x) hin hr1
        have hmem : LeakEvent.fetch (ks₀.pc.toBitVec.setWidth 32) sz ∈ Δ := by
          dsimp only [Δ]; rw [hΔeq]; simp
        have hp := hsafeΔ.1 _ _ hmem
        rwa [hpcSW] at hp
      obtain ⟨d, hdec, hpure⟩ := bioDecode_of_keccakPurePc him₀ hpPc
      have hbio : match bioDecode (bioFetchHalf (kcCid isC1) sh₀ core₀.pc)
            (bioFetchWord32 (kcCid isC1) sh₀ core₀.pc) with
          | some d => isPureRv32eScratchBioInstr d = true | none => False := by
        rw [hdec]; exact hpure
      have hsim := stepCore_simulates_byteStep1_scratch (env := {}) hrel₀ hin hstep1 hbio
      have ⟨hext1, him1⟩ := keccak_stepCore_pure_ext_imem him₀ hrel₀ hin hstep1 hsafeΔ hpPc
      rcases hst : stepCore (kcCid isC1) core₀ sh₀ {} with ⟨c1, sh1, st1⟩
      dsimp only at hsim hext1 him1; rw [hst] at hsim hext1 him1
      rcases hsim with ⟨rfl, hfif, hgp, hevb, hfev, hflt, hirq, hoth, _, ks1, _, hrel1, hmid1⟩
      have hpcAl : core₀.pc &&& ~~~1#32 = core₀.pc := by have := hrel₀.pcEven; wnf_omega
      have hirr : ∀ env, stepCore (kcCid isC1) core₀ sh₀ env = (c1, sh1, .stepped) := fun env => by
        rw [← hst]
        exact stepCore_env_irrelevant_of_pureRv32eScratch (kcCid isC1) core₀ sh₀ env {}
          hrel₀.notTrapped hrel₀.noPending (by rwa [hpcAl]) hpure
      have hnoq : NoQuantumAccess (kcCid isC1) core₀ sh₀ :=
        noQuantumAccess_of_stepCore_nonQuantum (kcCid isC1) core₀ sh₀ 0#30
          (by rw [hirr]; intro h; cases h) (by rw [hirr]; intro h; cases h)
      have hnog : BioCoreGpioIrrel (kcCid isC1) core₀ sh₀ := by
        have hwf := isPureRv32eScratchBioInstr_implies_wellFormed hpure
        have hop : opUsesOnlyRv32eScratchRegs d.instr.op = true :=
          ((Bool.and_eq_true _ _).mp hpure).2
        unfold opUsesOnlyRv32eScratchRegs at hop; simp only [Bool.and_eq_true] at hop
        have hng : ∀ r : Reg, isRv32eScratchReg r = true →
            r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x24 ∧ r ≠ .x25 := fun r hr => by
          cases r <;> first | exact absurd hr (by decide) | decide
        refine keccak_bioCoreGpioIrrel_of_clean hrel₀.notTrapped hrel₀.noPending
          (by rwa [hpcAl]) hwf ?_ ?_ ?_
        · cases hs1 : (opSrcRegs d.instr.op).1 with
          | none => simp
          | some r => rw [hs1] at hop; intro h; exact (hng r hop.1.2).1 (Option.some.inj h)
        · cases hs2 : (opSrcRegs d.instr.op).2 with
          | none => simp
          | some r => rw [hs2] at hop; intro h; exact (hng r hop.2).1 (Option.some.inj h)
        · cases hrd : opArchRd d.instr.op with
          | none => trivial
          | some r => rw [hrd] at hop; exact hng r hop.1.1
      have hSafeQ' : ∀ stF Ls, Q stF → stF.leak = (k₀ ++ Δ) ++ Ls → KeccakLeakSafe isC1 Ls :=
        fun stF Ls hqF hLk => by
          have hSL := hSafeQ stF (Δ ++ Ls) hqF (by simpa [List.append_assoc] using hLk)
          exact ⟨fun pc sz hm => hSL.1 pc sz (List.mem_append_right _ hm),
            fun a mw hm => hSL.2 a mw (List.mem_append_right _ hm)⟩
      obtain ⟨L', core', sh', ks', hExec', hrel', him', hQ'⟩ :=
        ih ⟨ks1, k₀ ++ Δ⟩ hmid1 him1 hrel1 hSafeQ' rfl
      refine ⟨Δ ++ L', core', sh', ks', fun clks hcl => ?_, hrel', him',
        by simpa [List.append_assoc] using hQ'⟩
      rw [fetchPcsOfLeak_append, hΔpc] at hcl ⊢
      cases clks with
      | nil => simp at hcl
      | cons clk rest =>
        have h1 : CoreIoExec (kcCid isC1) core₀ sh₀ [clk] c1 sh1 [] [core₀.pc] :=
          CoreIoExec.single (by rw [hirr]; exact ⟨rfl, rfl⟩) hrel₀.notTrapped hnoq hnog
            ⟨hfif, hevb, hfev, hext1, hflt, hirq⟩ hgp hoth
        simpa using h1.trans (hExec' rest (by simp at hcl; exact hcl))
    · have hΔnil : byteStepDelta Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32 ks₀ = [] := by
        unfold byteStepDelta fetchDecode; simp [hin]
      have hmid : midP ⟨ks₀, k₀⟩ := by
        unfold byteStep1 stepB at hstep1
        simp only [hin, ↓reduceIte, Kraken.Effects.All, hΔnil, List.append_nil] at hstep1
        exact hstep1
      exact ih ⟨ks₀, k₀⟩ hmid him₀ hrel₀ hSafeQ rfl

/-- Equivalence between `RelocStep.words32Bytes` and `VexPerspective.words32ToBytes`. -/
theorem words32Bytes_eq_words32ToBytes (ws : List (BitVec 32)) :
    words32Bytes ws = VexPerspective.words32ToBytes ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [words32Bytes, List.map_cons, List.flatten_cons, VexPerspective.words32ToBytes]
    rw [← ih]
    congr 1
    unfold UInt32.toBytes VexPerspective.u32ToLEBytes
    dsimp only [Int.toBytes, Int.take]
    simp only [List.cons.injEq, and_true]
    have hw : w.toInt = if w.toNat < 2 ^ 31 then (w.toNat : Int) else (w.toNat : Int) - 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    have hbyte : ∀ (x : Int) (s : Nat),
        (x % (2 : Int) ^ 8).toNat % 256 = (w.toNat / 2 ^ s) % 256 →
        ((x % (2 : Int) ^ 8).toNat.toUInt8) = UInt8.ofBitVec (w.extractLsb' s 8) := by
      intro x s h
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 8 (x % (2 : Int) ^ 8).toNat).toNat = (w.extractLsb' s 8).toNat
      simpa only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] using h
    refine ⟨hbyte _ 0 ?_, hbyte _ 8 ?_, hbyte _ 16 ?_, hbyte _ 24 ?_⟩ <;>
      (have hlt := w.isLt; rw [hw]; split <;> omega)

theorem words32Mem_eq_words32ToBytes (base : BitVec 32) (ws : List (BitVec 32)) :
    words32Mem base ws = (VexPerspective.words32ToBytes ws).At base := by
  unfold words32Mem; rw [words32Bytes_eq_words32ToBytes]

def kcRoEnd (isC1 : Bool) : BitVec 32 := kcRoBase isC1 + 212#32
def kcGapWordCount (isC1 : Bool) : Nat := if isC1 then 68 else 33

/-- Build the contiguous Kraken data memory from `kcRoBase isC1` through `0x1000`
(`sharedRodataWords ++ gap ++ stk`, where `gap` spans `[kcRoEnd isC1, kStkBase)`). -/
noncomputable def mkKeccakDmem (isC1 : Bool) (gap stk : List (BitVec 32)) : Mem 32 :=
  words32Mem (kcRoBase isC1) (sharedRodataWords ++ gap ++ stk)

theorem mkKeccakDmem_sep (isC1 : Bool) (gap stk : List (BitVec 32))
    (hgap : gap.length = kcGapWordCount isC1) (hlen : stk.length = 244) :
    mkKeccakDmem isC1 gap stk =⋆
      Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆
      Eq (words32Mem (kcRoEnd isC1) gap) := by
  have hbytes : words32Bytes (sharedRodataWords ++ gap ++ stk) =
      words32Bytes sharedRodataWords ++ (words32Bytes gap ++ words32Bytes stk) := by
    simp only [words32Bytes, List.map_append, List.flatten_append, List.append_assoc]
  have h1 : (words32Bytes sharedRodataWords).length +
      (words32Bytes gap ++ words32Bytes stk).length ≤ 2 ^ 32 := by
    simp only [List.length_append, words32Bytes_length, sharedRodataWords_len, hgap, hlen]
    cases isC1 <;> decide
  have h2 : (words32Bytes gap).length + (words32Bytes stk).length ≤ 2 ^ 32 := by
    simp only [words32Bytes_length, hgap, hlen]; cases isC1 <;> decide
  have hroEnd : kcRoBase isC1 + BitVec.ofNat 32 (words32Bytes sharedRodataWords).length =
      kcRoEnd isC1 := by
    rw [words32Bytes_length, sharedRodataWords_len]; cases isC1 <;> decide
  have hstkB : kcRoEnd isC1 + BitVec.ofNat 32 (words32Bytes gap).length = kStkBase := by
    rw [words32Bytes_length, hgap]; cases isC1 <;> decide
  have hEq : Eq (mkKeccakDmem isC1 gap stk) =
      Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆
      Eq (words32Mem (kcRoEnd isC1) gap) := by
    unfold mkKeccakDmem words32Mem
    rw [hbytes, Mem.At_append_sep _ _ _ h1, hroEnd, Mem.At_append_sep _ _ _ h2, hstkB]
    rw [Std.ExtHashMap.sep_comm (Eq ((words32Bytes gap).At (kcRoEnd isC1))),
        ← Std.ExtHashMap.sep_assoc,
        Std.ExtHashMap.sep_comm (Eq ((words32Bytes sharedRodataWords).At (kcRoBase isC1)))]
  exact hEq ▸ rfl

private theorem readBioWords_ro_of_imem {isC1 : Bool} {sh : BioSharedState}
    (him : KeccakImemLoaded isC1 sh.imems) :
    readBioWords (kcCid isC1) sh (kcRoBase isC1) sharedRodataWords.length = sharedRodataWords := by
  have hroLen := sharedRodataWords_len
  apply List.ext_getElem (by simp [readBioWords])
  intro k hk _
  have hk53 : k < 53 := by simp [readBioWords, hroLen] at hk; exact hk
  have hgetR : (readBioWords (kcCid isC1) sh (kcRoBase isC1) sharedRodataWords.length)[k]'hk =
      bioReadWord32 (kcCid isC1) sh (kcRoBase isC1 + BitVec.ofNat 32 (4 * k)) := by
    simp [readBioWords]
  rw [hgetR]
  have hidx : (kcRoBase isC1 + BitVec.ofNat 32 (4 * k)) =
      BitVec.ofNat 32 (4 * (kcTextWordCount isC1 + k)) := by
    cases isC1 <;>
      (apply BitVec.eq_of_toNat_eq
       simp only [kcRoBase, kcTextWordCount, Bool.false_eq_true, ↓reduceIte,
         BitVec.toNat_add, BitVec.toNat_ofNat]
       omega)
  rw [hidx]
  have htop : ((BitVec.ofNat 32 (4 * (kcTextWordCount isC1 + k)) &&& ~~~3#32).extractLsb' 28 4) =
      0#4 := by cases isC1 <;> dsimp [kcTextWordCount] <;> wnf_omega
  unfold bioReadWord32 routeAddr; dsimp only; rw [htop]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hwIdx : ((BitVec.ofNat 32 (4 * (kcTextWordCount isC1 + k)) &&& ~~~3#32).extractLsb' 2 10) =
      BitVec.ofNat 10 (kcTextWordCount isC1 + k) := by
    have h1 : (BitVec.ofNat 32 (4 * (kcTextWordCount isC1 + k)) &&& ~~~3#32).toNat =
        4 * (kcTextWordCount isC1 + k) := by cases isC1 <;> dsimp [kcTextWordCount] <;> wnf_omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
    cases isC1 <;> dsimp [kcTextWordCount] <;> omega
  rw [hwIdx]
  have hltImg : kcTextWordCount isC1 + k < (kcImageWords isC1).length := by
    rw [kcImageWords_len]; cases isC1 <;> dsimp [kcTextWordCount, kcImageWordCount] <;> omega
  rw [him (kcTextWordCount isC1 + k) hltImg]
  cases isC1
  · have hlen0 : c0TextWords.length = 694 := kcTextWords_len false
    exact (List.getElem_append_right (by dsimp [kcTextWordCount]; rw [hlen0]; omega)).trans
      (by dsimp [kcTextWordCount]; simp [hlen0])
  · have hlen1 : c1TextWords.length = 659 := kcTextWords_len true
    exact (List.getElem_append_right (by dsimp [kcTextWordCount]; rw [hlen1]; omega)).trans
      (by dsimp [kcTextWordCount]; simp [hlen1])

private theorem wordsToByteArray_data_eq (ws : List (BitVec 32)) :
    (wordsToByteArray ws).data = (VexPerspective.words32ToBytes ws).toArray := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have hcons : w :: rest = [w] ++ rest := rfl
    have h1 : (wordsToByteArray (w :: rest)).data =
        (wordsToByteArray [w]).data ++ (wordsToByteArray rest).data := by
      unfold wordsToByteArray bioWordsToBytes
      have go : ∀ (xs : List (BitVec 32)) (acc : ByteArray),
          (xs.foldl pushWordLE acc).data = acc.data ++ (xs.foldl pushWordLE ByteArray.empty).data :=
            by
        intro xs; induction xs with
        | nil => intro acc; change acc.data = acc.data ++ #[]; simp
        | cons x tl iht =>
          intro acc
          simp only [List.foldl_cons]
          rw [iht (pushWordLE acc x), iht (pushWordLE ByteArray.empty x)]
          have hp : ∀ b, (pushWordLE b x).data = b.data ++
              #[UInt8.ofBitVec (x.extractLsb' 0 8), UInt8.ofBitVec (x.extractLsb' 8 8),
                UInt8.ofBitVec (x.extractLsb' 16 8), UInt8.ofBitVec (x.extractLsb' 24 8)] := by
            intro b; unfold pushWordLE ByteArray.push
            simp only [Array.push_eq_append, Array.append_assoc]; rfl
          rw [hp acc, hp ByteArray.empty]
          have he : ByteArray.empty.data = #[] := rfl
          rw [he, Array.empty_append, Array.append_assoc]
      simp only [List.foldl_cons]
      exact go rest (pushWordLE ByteArray.empty w)
    rw [h1, ih]
    have hsingle : (wordsToByteArray [w]).data = (VexPerspective.u32ToLEBytes w).toArray := by
      unfold wordsToByteArray bioWordsToBytes pushWordLE ByteArray.push VexPerspective.u32ToLEBytes
      simp only [List.foldl_cons, List.foldl_nil, Array.push_eq_append, Array.append_assoc]
      rfl
    rw [hsingle, VexPerspective.words32ToBytes]
    exact (Array.toList_inj.mp (by simp)).symm

private theorem keccakText_codeMatches {isC1 : Bool} {sh : BioSharedState}
    (him : KeccakImemLoaded isC1 sh.imems) :
    bioCodeMatchesImage (kcCid isC1) sh (kcTextImg isC1) 0#32 := by
  have hsz := kcTextImg_size isC1
  refine ⟨by rw [hsz]; cases isC1 <;> decide, fun off hoff => Or.inl (by
      rw [hsz] at hoff; cases isC1 <;> dsimp [kcTextBytes] at hoff <;>
        simp only [BitVec.zero_add, BitVec.toNat_ofNat] <;> omega), fun off hoff => ?_⟩
  have hlt : off < kcTextBytes isC1 := by rwa [hsz] at hoff
  have hi : off / 4 < kcTextWordCount isC1 := by
    cases isC1 <;> dsimp [kcTextBytes, kcTextWordCount] at hlt ⊢ <;> omega
  have ⟨hw, _, _⟩ := fetchAtK_aligned him hi
  have hrb : bioReadWord32 (kcCid isC1) sh (0#32 + BitVec.ofNat 32 off) =
      (kcTextWords isC1).getD (off / 4) 0#32 := by
    rw [← hw]; unfold bioReadWord32 routeAddr
    have ha : (0#32 + BitVec.ofNat 32 off) &&& ~~~3#32 =
        BitVec.ofNat 32 (4 * (off / 4)) &&& ~~~3#32 := by
      cases isC1 <;> dsimp [kcTextBytes] at hlt <;> wnf_omega
    rw [ha]
  have hbyte : (byteAt (kcTextImg isC1) off).toBitVec =
      ((kcTextWords isC1).getD (off / 4) 0#32).extractLsb' (8 * (off % 4)) 8 := by
    have hda : (kcTextImg isC1).data = (VexPerspective.words32ToBytes (kcTextWords isC1)).toArray :=
      by
      cases isC1 <;> exact wordsToByteArray_data_eq _
    unfold byteAt; rw [dite_eq_left hoff]
    have hlenB : off < (VexPerspective.words32ToBytes (kcTextWords isC1)).length := by
      rw [VexPerspective.words32ToBytes_length, kcTextWords_len]
      cases isC1 <;> dsimp [kcTextWordCount, kcTextBytes] at hlt ⊢ <;> omega
    have hg : (kcTextImg isC1).data[off]'hoff =
        (VexPerspective.words32ToBytes (kcTextWords isC1))[off]'hlenB := by
      have h1 := congrArg (fun a : Array UInt8 => a[off]?) hda
      have hL : (kcTextImg isC1).data[off]? = some ((kcTextImg isC1).data[off]'hoff) :=
        Array.getElem?_eq_getElem hoff
      have hR : (VexPerspective.words32ToBytes (kcTextWords isC1)).toArray[off]? =
          some ((VexPerspective.words32ToBytes (kcTextWords isC1))[off]'hlenB) := by
        rw [List.getElem?_toArray, List.getElem?_eq_getElem hlenB]
      rw [hL, hR] at h1
      exact Option.some.inj h1
    rw [show (kcTextImg isC1)[off]'hoff = (kcTextImg isC1).data[off]'hoff from rfl, hg]
    have hbv : ∀ (ws : List (BitVec 32)) (o : Nat) (ho : o < 4 * ws.length),
        ((VexPerspective.words32ToBytes ws)[o]'(by
          rw [VexPerspective.words32ToBytes_length]; exact ho)).toBitVec =
          (ws.getD (o / 4) 0#32).extractLsb' (8 * (o % 4)) 8 := by
      intro ws; induction ws with
      | nil => intro _ ho; simp at ho
      | cons w rest ih =>
        intro o ho
        simp only [VexPerspective.words32ToBytes]
        by_cases ho4 : o < 4
        · rw [List.getElem_append_left (by simp [VexPerspective.u32ToLEBytes]; exact ho4)]
          have hdiv0 : o / 4 = 0 := by omega
          have hmod : o % 4 = o := Nat.mod_eq_of_lt ho4
          rw [hdiv0, hmod, List.getD_cons_zero]
          have ho4c : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
          rcases ho4c with rfl | rfl | rfl | rfl <;> rfl
        · rw [List.getElem_append_right (by simp [VexPerspective.u32ToLEBytes]; omega)]
          have hlen4 : (VexPerspective.u32ToLEBytes w).length = 4 := rfl
          simp only [hlen4]
          have hsub : o - 4 < 4 * rest.length := by simp at ho; omega
          rw [ih (o - 4) hsub]
          have hdiv : o / 4 = (o - 4) / 4 + 1 := by omega
          have hmod : (o - 4) % 4 = o % 4 := by omega
          rw [hdiv, hmod, List.getD_cons_succ]
    exact hbv (kcTextWords isC1) off (by
      rw [kcTextWords_len]; cases isC1 <;> dsimp [kcTextWordCount, kcTextBytes] at hlt ⊢ <;> omega)
  unfold bioReadByte
  rw [hrb, hbyte]
  have hlow : ((0#32 + BitVec.ofNat 32 off).extractLsb' 0 2).toNat = off % 4 := by
    cases isC1 <;> dsimp [kcTextBytes] at hlt <;> wnf_omega
  rw [hlow]
  have h4 : off % 4 = 0 ∨ off % 4 = 1 ∨ off % 4 = 2 ∨ off % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [h]

private theorem readBioWords_add (cid : CoreId) (sh : BioSharedState) (base : BitVec 32) (n m :
  Nat) :
    readBioWords cid sh base (n + m) =
      readBioWords cid sh base n ++ readBioWords cid sh (base + BitVec.ofNat 32 (4 * n)) m := by
  apply List.ext_getElem (by simp [readBioWords])
  intro k hk _
  simp only [readBioWords, List.getElem_map, List.getElem_range] at hk ⊢
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp; exact hkn)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem bioMemAgrees_mkKeccakDmem {isC1 : Bool} {sh : BioSharedState}
    (him : KeccakImemLoaded isC1 sh.imems) (stk : List (BitVec 32))
    (hstk : readBioWords (kcCid isC1) sh kStkBase 244 = stk) :
    bioMemAgrees (kcCid isC1) sh
      (mkKeccakDmem isC1 (readBioWords (kcCid isC1) sh (kcRoEnd isC1) (kcGapWordCount isC1)) stk) :=
        by
  unfold mkKeccakDmem
  rw [words32Mem_eq_words32ToBytes]
  have hroW := readBioWords_ro_of_imem him
  rw [sharedRodataWords_len] at hroW
  have hall : sharedRodataWords ++
    readBioWords (kcCid isC1) sh (kcRoEnd isC1) (kcGapWordCount isC1) ++ stk =
      readBioWords (kcCid isC1) sh (kcRoBase isC1) (53 + kcGapWordCount isC1 + 244) := by
    have ha1 : kcRoBase isC1 + BitVec.ofNat 32 (4 * 53) = kcRoEnd isC1 := by
      cases isC1 <;> decide
    have ha2 : kcRoBase isC1 + BitVec.ofNat 32 (4 * (53 + kcGapWordCount isC1)) = kStkBase := by
      cases isC1 <;> decide
    rw [readBioWords_add, readBioWords_add, ha1, ha2, hroW, hstk]
  rw [hall]
  exact bioMemAgrees_of_readBioWords (kcCid isC1) sh (kcRoBase isC1)
    (53 + kcGapWordCount isC1 + 244)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide)

private theorem bioLocalSramDom_mkKeccakDmem {isC1 : Bool} (gap stk : List (BitVec 32))
    (hgap : gap.length = kcGapWordCount isC1) (hlen : stk.length = 244) :
    BioLocalSramDom (mkKeccakDmem isC1 gap stk) := by
  unfold mkKeccakDmem
  rw [words32Mem_eq_words32ToBytes]
  exact bioLocalSramDom_words (sharedRodataWords ++ gap ++ stk) (kcRoBase isC1)
    (by simp only [List.length_append, sharedRodataWords_len, hgap, hlen]; cases isC1 <;> decide)

private theorem codeDisj_mkKeccakDmem {isC1 : Bool} (gap stk : List (BitVec 32))
    (hgap : gap.length = kcGapWordCount isC1) (hlen : stk.length = 244) :
    ∀ a : BitVec 32, a ∈ mkKeccakDmem isC1 gap stk →
      ¬ ((0#32).toNat ≤ a.toNat ∧ a.toNat < (0#32).toNat + (kcTextImg isC1).size) := by
  rw [kcTextImg_size]
  intro a ha ⟨_, hlt⟩
  unfold mkKeccakDmem words32Mem at ha
  rw [_root_.mem_At_iff, words32Bytes_length, List.length_append, List.length_append,
    sharedRodataWords_len, hgap, hlen] at ha
  rcases ha with ⟨i, hi, rfl⟩
  cases isC1 <;>
    simp only [kcTextBytes, kcRoBase, kcGapWordCount, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_add, BitVec.toNat_ofNat] at hi hlt <;> omega

private theorem keccakCt_to_coreIoExec_core {isC1 : Bool} {core₀ : BioCoreState}
    {sh₀ : BioSharedState} {stk : List (BitVec 32)} {pc₀ pc₁ : BitVec 32}
    {Post : RegFile 32 → List (BitVec 32) → LeakTrace 32 → Prop}
    (hlen : stk.length = 244) (hpc₀Even : pc₀.toNat % 2 = 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = pc₀)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hev : ∀ (dm : Mem 32) (R : Mem 32 → Prop),
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
        (fun st => ∃ regs' stk' dm' Δ,
          st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 pc₁⟩ ∧
          st.leak = Δ ∧ KeccakLeakSafe isC1 Δ ∧ stk'.length = 244 ∧ Post regs' stk' Δ ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := core₀.toScratchRegFile, dmem := dm, csrs := {} },
          pcOf32 pc₀⟩, []⟩) :
    ∃ core₁ sh₁ regs' stk' Δ,
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Δ).length →
        CoreIoExec (kcCid isC1) core₀ sh₀ clks core₁ sh₁ [] (fetchPcsOfLeak Δ)) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core₁.regs.get r = regs'.get r) ∧
      core₁.gpioMask = regs'.get .x26 ∧ core₁.eventMask = regs'.get .x27 ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      stk'.length = 244 ∧ Post regs' stk' Δ ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  let gap := readBioWords (kcCid isC1) sh₀ (kcRoEnd isC1) (kcGapWordCount isC1)
  have hgap : gap.length = kcGapWordCount isC1 := by simp [gap, readBioWords]
  let dm₀ := mkKeccakDmem isC1 gap stk
  let R := Eq (words32Mem (kcRoEnd isC1) gap)
  let ks₀ : MachineState 32 :=
    ⟨{ regs := core₀.toScratchRegFile, dmem := dm₀, csrs := {} }, pcOf32 pc₀⟩
  have hpcEven : core₀.pc.getLsbD 0 = false := by
    rw [hpc]; simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]; omega
  have hrel₀ : BioKrakenRelScratch (kcCid isC1) (kcTextImg isC1) 0#32 core₀ sh₀ ks₀ :=
    ⟨⟨hnt, hnp, hpcEven, by rw [hpc]; rfl,
      fun _ hr => core₀.toScratchRegFile_get_lt16 hr,
      bioMemAgrees_mkKeccakDmem him₀ stk hstk,
      bioLocalSramDom_implies_noAliasDom (bioLocalSramDom_mkKeccakDmem gap stk hgap hlen),
      keccakText_codeMatches him₀, codeDisj_mkKeccakDmem gap stk hgap hlen⟩,
     core₀.toScratchRegFile_get_x26, core₀.toScratchRegFile_get_x27⟩
  obtain ⟨L, core₁, sh₁, ks₁, hExec, hrel₁, him₁,
      ⟨regs', stk', dm', Δ, hks₁, hLk, _, hlen', hPost, hdm'⟩⟩ :=
    keccak_io_of_ct_aux him₀ hrel₀ (hev dm₀ R (mkKeccakDmem_sep isC1 gap stk hgap hlen))
      (fun _ Ls ⟨_, _, _, Δ', _, hL, hsf, _, _, _⟩ hL' => by
        rw [List.nil_append, hL] at hL'; subst hL'; exact hsf)
  have hLeq : L = Δ := by simpa using hLk
  subst hLeq hks₁
  have hpc₁ : core₁.pc = pc₁ := by
    have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) hrel₁.pcEq
    rw [pcOf32_setWidth32] at h32
    have hR : (Int64.ofBitVec (core₁.pc.zeroExtend 64)).toBitVec.setWidth 32 = core₁.pc := by
      wnf_omega
    exact (hR ▸ h32).symm
  have hstk' : readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' := by
    rw [Std.ExtHashMap.sep_assoc, words32Mem_eq_words32ToBytes] at hdm'
    have h := bioMemAgrees_readBioWords_sep (cid := kcCid isC1) (sh := sh₁)
      (baseAddr := kStkBase) (ws := stk') (by decide) (by rw [hlen']; decide)
      hrel₁.memEq hdm'
    rwa [hlen'] at h
  have hEx0 := hExec (List.replicate (fetchPcsOfLeak L).length 0#30) List.length_replicate
  exact ⟨core₁, sh₁, regs', stk', L, hExec, hrel₁.notTrapped, hrel₁.noPending, hpc₁,
    fun r hr => (hrel₁.regsEq r hr).symm, hrel₁.x26Eq.symm, hrel₁.x27Eq.symm,
    him₁, hstk', hlen', hPost, hEx0.comm_eq.1, hEx0.comm_eq.2.1, hEx0.comm_eq.2.2.1⟩

/-- **One-Shot `CTByteSem` → `CoreIoExec` Lifter for Core 0 & Core 1 (`keccakCt_to_coreIoExec`):**
Lifts any `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)` compute
proof whose `LeakTrace 32` satisfies `KeccakLeakSafe isC1` directly into `CoreIoExec (kcCid isC1)`.
  -/
theorem keccakCt_to_coreIoExec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk stk' : List (BitVec 32)} {regs' : RegFile 32} {pc₀ pc₁ : BitVec 32} {Δ : LeakTrace 32}
    (hlen : stk.length = 244) (hlen' : stk'.length = 244)
    (hpc₀Even : pc₀.toNat % 2 = 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = pc₀)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hev : ∀ (dm : Mem 32) (R : Mem 32 → Prop),
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
        (fun st => ∃ dm',
          st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 pc₁⟩ ∧
          st.leak = Δ ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := core₀.toScratchRegFile, dmem := dm, csrs := {} },
          pcOf32 pc₀⟩, []⟩)
    (hsafe : KeccakLeakSafe isC1 Δ) :
    ∃ core₁ sh₁,
      (∀ clks : List (BitVec 30), clks.length = (fetchPcsOfLeak Δ).length →
        CoreIoExec (kcCid isC1) core₀ sh₀ clks core₁ sh₁ [] (fetchPcsOfLeak Δ)) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core₁.regs.get r = regs'.get r) ∧
      core₁.gpioMask = regs'.get .x26 ∧ core₁.eventMask = regs'.get .x27 ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨core₁, sh₁, _, _, _, hExec, hnt₁, hnp₁, hpc₁, hregs, hx26, hx27, him₁, hstk', _,
      ⟨rfl, rfl, rfl⟩, hf, hev₁, hfev⟩ :=
    keccakCt_to_coreIoExec_core
      (Post := fun r s d => r = regs' ∧ s = stk' ∧ d = Δ) hlen hpc₀Even hnt hnp hpc him₀ hstk
      (fun dm R hdm => eventually_bind (hev dm R hdm) fun _ ⟨dm', hms, hL, hd⟩ =>
        .done _ ⟨regs', stk', dm', Δ, hms, hL, hsafe, hlen', ⟨rfl, rfl, rfl⟩, hd⟩)
  exact ⟨core₁, sh₁, hExec, hnt₁, hnp₁, hpc₁, hregs, hx26, hx27, him₁, hstk', hf, hev₁, hfev⟩

/-- **Predicate-Postcondition `CTByteSem` → `CoreIoExec` Lifter (`keccakCt_to_coreIoExec_pred`):**
Lifts any `Eventually (byteStepCT ...)` whose postcondition existentially produces `(regs', stk',
dm', Δ)` with `KeccakLeakSafe isC1 Δ` and arbitrary `Post regs' stk'` into `CoreIoExec`. -/
theorem keccakCt_to_coreIoExec_pred {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {pc₀ pc₁ : BitVec 32}
    {Post : RegFile 32 → List (BitVec 32) → Prop}
    (hlen : stk.length = 244) (hpc₀Even : pc₀.toNat % 2 = 0)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = pc₀)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hev : ∀ (dm : Mem 32) (R : Mem 32 → Prop),
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
        (fun st => ∃ regs' stk' dm' Δ,
          st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 pc₁⟩ ∧
          st.leak = Δ ∧ KeccakLeakSafe isC1 Δ ∧ stk'.length = 244 ∧ Post regs' stk' ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := core₀.toScratchRegFile, dmem := dm, csrs := {} },
          pcOf32 pc₀⟩, []⟩) :
    ∃ core₁ sh₁ regs' stk' pcs,
      (∀ clks : List (BitVec 30), clks.length = pcs.length →
        CoreIoExec (kcCid isC1) core₀ sh₀ clks core₁ sh₁ [] pcs) ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = pc₁ ∧
      (∀ r : Reg, r.toNat < 16 → core₁.regs.get r = regs'.get r) ∧
      core₁.gpioMask = regs'.get .x26 ∧ core₁.eventMask = regs'.get .x27 ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      stk'.length = 244 ∧ Post regs' stk' ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  obtain ⟨core₁, sh₁, regs', stk', Δ, hExec, rest⟩ :=
    keccakCt_to_coreIoExec_core (Post := fun r s _ => Post r s)
      hlen hpc₀Even hnt hnp hpc him₀ hstk hev
  exact ⟨core₁, sh₁, regs', stk', fetchPcsOfLeak Δ, hExec, rest⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
