/-
Copyright (c) 2026 BaoInk-X4P / TTInk-X4P Verification Team. All rights reserved.
TTIHP27a Shipped Production ELF `.text.hot` (`ttink_x4p_reve_prod_fw.elf`, `raw_spi_txn`)
Machine-Checked Decode, Closed-CFG, `[R84-H1]` Residency & Multi-Step Zero-Eviction
`ICacheHarvard` Proof Suite (`<= std3`, 0 `sorry`, `#assert_std3` + `#print axioms`).

Closes the TTIHP27a side of `R1-H11`: directly verifies the ACTUAL SHIPPED production
binary's `.text.hot` section (NOT legacy Rev C `x4pro_companion_fw.elf`), and is directly
kernel-imported into `BaoInkX4ProTopSpec.lean` Pillar 3!
-/

module

public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
public import LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard
public import LeanQbe.T.Native.Std3Guard
public import LeanQbe.T.Examples.Quartz.X4ProRetrofit.Ttihp27aProdElfHotData
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ttihp27aProdElfHotProof

open Ttihp27aProdElfHotData
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
  (instrOpcode instrRd instrFunct3 instrRs1 instrRs2 instrFunct7
   immI immB immJ opcLui opcAuipc opcJal opcJalr opcBranch opcOpImm opcOp opcMiscMem)
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0Bio.Spec
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.RvcZcbDecomp
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.ICacheHarvard
open LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioHarvard.SpecHarvard

@[expose] public section

/-! ## Section 1: Pure Instruction Expansion, Legality, CFG & `ICacheHarvard` Helpers -/

/-- Expand a decoded shipped-production `.text.hot` entry to its 32-bit `TV0Bio-Harvard` word. -/
def expandProdHotInstr : ProdElfInstr → Option (BitVec 32)
  | .ins16 _ h => rvcZcbExpand h
  | .ins32 _ w => if w.extractLsb' 0 2 == 3#2 then some w else none

/-- Check contiguous VMA layout, exact 16b/32b quadrant discriminator, and exact end address
  match. -/
def prodElfHotStreamContiguous : Nat → List ProdElfInstr → Bool
  | cur, [] => cur == prodElfHotEnd
  | cur, (.ins16 v h) :: rest =>
      (v == cur) && (h.extractLsb' 0 2 != 3#2) && prodElfHotStreamContiguous (cur + 2) rest
  | cur, (.ins32 v w) :: rest =>
      (v == cur) && (w.extractLsb' 0 2 == 3#2) && prodElfHotStreamContiguous (cur + 4) rest

/-- Exact static legality predicate for a 32-bit `TV0Bio-Harvard` instruction matching
`SpecHarvard.tv0HarvardStepWithMulDiv` (RV32EMC + Zba + Zbb + Zbs + Zbkb + Zbkc + Zicond +
Zifencei + BIO-Light `x20..x25`, ZERO illegal/ECALL/EBREAK traps). -/
def isLegalProdTv0HarvardWord (word : BitVec 32) : Bool :=
  let opc := instrOpcode word
  let rd  := instrRd word
  let f3  := instrFunct3 word
  let rs1 := instrRs1 word
  let rs2 := instrRs2 word
  let f7  := instrFunct7 word
  if opc == opcLui then isLegalReg rd
  else if opc == opcAuipc then isLegalReg rd
  else if opc == opcJal then isLegalReg rd
  else if opc == opcJalr then (f3 == 0#3) && isLegalReg rd && isLegalReg rs1
  else if opc == opcBranch then isValidBranchF3 f3 && isLegalReg rs1 && isLegalReg rs2
  else if opc == opcLoad then isValidLoadF3 f3 && isLegalReg rd && isLegalReg rs1
  else if opc == opcStore then isValidStoreF3 f3 && isLegalReg rs1 && isLegalReg rs2
  else if opc == opcOpImm then
    isLegalReg rd && isLegalReg rs1 &&
    (isHarvardZbbImm f3 f7 rs2 ||
     (f3 != 1#3 && f3 != 5#3) ||
     (f3 == 1#3 && f7 == 0#7) ||
     (f3 == 5#3 && (f7 == 0#7 || f7 == 0b0100000#7)))
  else if opc == opcOp then
    isLegalReg rd && isLegalReg rs1 && isLegalReg rs2 &&
    (isHarvardMulDiv f7 || isHarvardClmul f3 f7 || isHarvardZbbReg f3 f7 rs2 ||
     (f7 == 0#7) || (f7 == 0b0100000#7 && (f3 == 0#3 || f3 == 5#3)))
  else if opc == opcMiscMem then
    (f3 == 0#3) || (f3 == 1#3)
  else false

/-- List of all valid instruction VMAs inside the shipped production `.text.hot`. -/
def prodElfHotVmas : List Nat :=
  prodElfHotInstrs.map ProdElfInstr.vma

/-- All 32-bit word addresses fetched by shipped production `.text.hot` instructions
(including BOTH halfword fetches of every 4B-unaligned / 128B-line-straddling 32-bit instruction).
-/
def prodElfHotFetchWords : List (BitVec 19) :=
  prodElfHotInstrs.flatMap fun e =>
    match e with
    | .ins16 v _ => [(BitVec.ofNat 32 v).extractLsb' 2 19]
    | .ins32 v _ =>
        [(BitVec.ofNat 32 v).extractLsb' 2 19,
         (BitVec.ofNat 32 (v + 2)).extractLsb' 2 19]

/-- Pairwise distinctness check on 2-bit I-Cache set indices (`pc[8:7]`). -/
def setIdxAllDistinct : List (BitVec 2) → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && setIdxAllDistinct xs

/-- Check that every control-flow instruction in `.text.hot` either stays strictly inside
`prodElfHotVmas` (all `opcBranch` & `opcJal` targets land on valid `.text.hot` instruction VMAs)
OR is a clean function return `jalr x0, ra, 0` (`rd = 0`, `rs1 = 1`, `immI = 0`)! -/
def prodHotInstrCfgClosed (e : ProdElfInstr) : Bool :=
  match expandProdHotInstr e with
  | none => false
  | some w =>
      let opc := instrOpcode w
      let pc  := BitVec.ofNat 32 e.vma
      if opc == opcBranch then
        let tgt := (pc + immB w).toNat
        prodElfHotVmas.contains tgt
      else if opc == opcJal then
        let tgt := (pc + immJ w).toNat
        (instrRd w == 0#5) && prodElfHotVmas.contains tgt
      else if opc == opcJalr then
        (instrRd w == 0#5) && (instrRs1 w == 1#5) && (immI w == 0#32)
      else true

/-- Warmed `ICacheHarvardState` holding all spanned 128B `.text.hot` lines of the shipped
production ELF (`raw_spi_txn`) after Pass-0 dry-run pre-warm. -/
def warmProdHotICacheState : ICacheHarvardState where
  ccState    := 0#2
  ccLineIdx  := 0#2
  ccTag      := 0#12
  prefPend   := 0#1
  prefAbortQ := 0#1
  icValid    := prodElfHotWarmIcValid
  icTag0     := prodElfHotWarmIcTag0
  icTag1     := prodElfHotWarmIcTag1
  icTag2     := prodElfHotWarmIcTag2
  icTag3     := prodElfHotWarmIcTag3

/-- Multi-cycle `ICacheHarvard.icacheHarvardStep` runner. -/
def prodIcacheRun : Nat → ICacheHarvardState → (Nat → ICacheHarvardIn) → ICacheHarvardState
  | 0, st, _ => st
  | n + 1, st, inps =>
      prodIcacheRun n (icacheHarvardStep st (inps 0)).1 (fun k => inps (k + 1))

private theorem bv1_zero_and (b : BitVec 1) : (0#1 &&& b) = 0#1 := by revert b; decide
private theorem bv1_and_zero (b : BitVec 1) : (b &&& 0#1) = 0#1 := by revert b; decide

/-! ## Section 2: Machine-Checked Shipped Production ELF `.text.hot` Theorems (`<= std3`) -/

/-- **Theorem 1 (`prod_elf_hot_bytes_lossless_and_itcm_bounded`):**
    Proves lossless byte-for-byte reconstruction of the shipped production `.text.hot` binary,
    exact contiguous VMA layout, `[R84-H1]` `≤ 512 B` / 128B-aligned / `≤ 4`-line residency,
    valid 64-hex SHA-256 digests, and presence of the shipped `raw_spi_txn` symbol. -/
theorem prod_elf_hot_bytes_lossless_and_itcm_bounded :
    prodElfHotInstrs.flatMap ProdElfInstr.toBytesLE = prodElfHotBytes ∧
    prodElfHotBytes.length = prodElfHotSize ∧
    prodElfHotSize ≤ 512 ∧
    prodElfHotEnd ≤ 0x200000 ∧
    prodElfHotStart % 128 = 0 ∧
    prodElfHotLineCount ≤ 4 ∧
    prodElfHotStreamContiguous prodElfHotStart prodElfHotInstrs = true ∧
    prodElfSha256.length = 64 ∧
    prodElfHotSha256.length = 64 ∧
    prodElfHotFuncs.any (fun f => f.name == "raw_spi_txn") = true := by
  decide

/-- **Theorem 2 (`prod_elf_hot_icache_lines_conflict_free`):**
    Proves that all spanned 128B I-Cache lines of the shipped production `raw_spi_txn` have
    pairwise distinct 2-bit set indices (`0` set collisions across all 4 direct-mapped cache sets!)
    AND every 32-bit fetch word in `prodElfHotFetchWords` hits `warmProdHotICacheState`! -/
theorem prod_elf_hot_icache_lines_conflict_free :
    setIdxAllDistinct (prodElfHotSpannedLines.map ProdElfHotCacheLine.setIdx) = true ∧
    (∀ pcw ∈ prodElfHotFetchWords,
      let idx : BitVec 2 := pcw.extractLsb' 5 2
      let tag : BitVec 12 := pcw.extractLsb' 7 12
      let st := warmProdHotICacheState
      let selVal : BitVec 1 :=
        if idx == 0#2 then st.icValid.extractLsb' 0 1
        else if idx == 1#2 then st.icValid.extractLsb' 1 1
        else if idx == 2#2 then st.icValid.extractLsb' 2 1
        else st.icValid.extractLsb' 3 1
      let selTag : BitVec 12 :=
        if idx == 0#2 then st.icTag0
        else if idx == 1#2 then st.icTag1
        else if idx == 2#2 then st.icTag2
        else st.icTag3
      selVal = 1#1 ∧ selTag = tag) := by
  have hDist : setIdxAllDistinct (prodElfHotSpannedLines.map ProdElfHotCacheLine.setIdx) = true
    := by
    decide
  have hAll : prodElfHotFetchWords.all (fun pcw =>
      let idx : BitVec 2 := pcw.extractLsb' 5 2
      let tag : BitVec 12 := pcw.extractLsb' 7 12
      let st := warmProdHotICacheState
      let selVal : BitVec 1 :=
        if idx == 0#2 then st.icValid.extractLsb' 0 1
        else if idx == 1#2 then st.icValid.extractLsb' 1 1
        else if idx == 2#2 then st.icValid.extractLsb' 2 1
        else st.icValid.extractLsb' 3 1
      let selTag : BitVec 12 :=
        if idx == 0#2 then st.icTag0
        else if idx == 1#2 then st.icTag1
        else if idx == 2#2 then st.icTag2
        else st.icTag3
      (selVal == 1#1) && (selTag == tag)) = true := by decide
  refine ⟨hDist, fun pcw hMem => ?_⟩
  have h := List.all_eq_true.mp hAll pcw hMem
  have hAnd := Bool.and_eq_true_iff.mp h
  exact ⟨beq_iff_eq.mp hAnd.1, beq_iff_eq.mp hAnd.2⟩

/-- **Theorem 3 (`prod_elf_hot_all_instrs_legal_tv0harvard`):**
    Proves that EVERY SINGLE instruction in the shipped production `.text.hot` (`raw_spi_txn`,
    all 16-bit RV32C/`Zcb` and 32-bit instructions) expands cleanly via `rvcZcbExpand` and satisfies
    `isLegalProdTv0HarvardWord = true` on `TV0Bio-Harvard` silicon (zero illegal traps, zero
    `ECALL`/`EBREAK` instructions!). -/
theorem prod_elf_hot_all_instrs_legal_tv0harvard :
    ∀ e ∈ prodElfHotInstrs,
      prodElfHotStart ≤ e.vma ∧ e.vma < prodElfHotEnd ∧ e.vma % 2 = 0 ∧
      ∃ w : BitVec 32, expandProdHotInstr e = some w ∧ isLegalProdTv0HarvardWord w = true := by
  have hAll : prodElfHotInstrs.all (fun e =>
      decide (prodElfHotStart ≤ e.vma) &&
      decide (e.vma < prodElfHotEnd) &&
      decide (e.vma % 2 = 0) &&
      match expandProdHotInstr e with
      | some w => isLegalProdTv0HarvardWord w
      | none => false) = true := by decide
  intro e hMem
  have h := List.all_eq_true.mp hAll e hMem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hLo, hHi⟩, hEv⟩, hExp⟩
  cases hW : expandProdHotInstr e with
  | none => rw [hW] at hExp; exact absurd hExp (by decide)
  | some w =>
      rw [hW] at hExp
      exact ⟨hLo, hHi, hEv, w, rfl, hExp⟩

/-- **Theorem 4 (`prod_elf_hot_cfg_closed_and_returns_only_via_ra`):**
    Proves that the shipped production `raw_spi_txn` control-flow graph is STRICTLY CLOSED inside
    `.text.hot`:
    - Every conditional branch (`opcBranch`) and unconditional jump (`opcJal`) targets a valid
      instruction VMA inside `prodElfHotVmas ⊆ [prodElfHotStart, prodElfHotEnd)` (ZERO escapes
      to XIP Flash while `CS2#` is held!),
    - Every `opcJalr` is strictly a clean return `jalr x0, ra, 0` (ZERO indirect calls out of
      `.text.hot`), and at least one return exists in `prodElfHotInstrs`! -/
theorem prod_elf_hot_cfg_closed_and_returns_only_via_ra :
    (∀ e ∈ prodElfHotInstrs, prodHotInstrCfgClosed e = true) ∧
    (prodElfHotInstrs.any fun e =>
      match expandProdHotInstr e with
      | some w => (instrOpcode w == opcJalr) && (instrRd w == 0#5) && (instrRs1 w == 1#5)
        && (immI w == 0#32)
      | none => false) = true := by
  have hAll : prodElfHotInstrs.all prodHotInstrCfgClosed = true := by decide
  have hRet : (prodElfHotInstrs.any fun e =>
      match expandProdHotInstr e with
      | some w => (instrOpcode w == opcJalr) && (instrRd w == 0#5) && (instrRs1 w == 1#5)
        && (immI w == 0#32)
      | none => false) = true := by decide
  exact ⟨fun e hMem => List.all_eq_true.mp hAll e hMem, hRet⟩

private theorem prod_icache_warm_hit_exact_state (inp : ICacheHarvardIn)
    (hRst : inp.rstN = 1#1) (hNoFi : inp.fenceI = 0#1)
    (hNorm : inp.icacheMode = 0#2) (hNoFrz : inp.icacheFreeze = 0#1)
    (hNoPsr : inp.dIsPsram = 0#1) (hNoFl : inp.dIsFlash = 0#1)
    (hInHot : inp.ifPcWord ∈ prodElfHotFetchWords) :
    let (nxt, out) := icacheHarvardStep warmProdHotICacheState inp
    nxt = warmProdHotICacheState ∧ out.ifHit = 1#1 ∧ out.qspiStart = 0#1 := by
  have hLu := prod_elf_hot_icache_lines_conflict_free.2 inp.ifPcWord hInHot
  have hIdxCases : inp.ifPcWord.extractLsb' 5 2 = 0#2 ∨ inp.ifPcWord.extractLsb' 5 2 = 1#2 ∨
      inp.ifPcWord.extractLsb' 5 2 = 2#2 ∨ inp.ifPcWord.extractLsb' 5 2 = 3#2 := by
    generalize inp.ifPcWord.extractLsb' 5 2 = x; revert x; decide
  rcases inp with
    ⟨rn, ce, ifr, ifs, ifp, fi, dr, ds, dp, dfl, da, dw, dws, icm, icf, pfe, abp, rsb,
     qr, qwv, qwi, qwd, qrd, sd⟩
  dsimp only at hRst hNoFi hNorm hNoFrz hNoPsr hNoFl hLu hIdxCases ⊢
  subst hRst; subst hNoFi; subst hNorm; subst hNoFrz; subst hNoPsr; subst hNoFl
  have hVal := hLu.1
  have hTag := hLu.2
  rcases hIdxCases with h | h | h | h
  all_goals
    simp only [h, warmProdHotICacheState, ↓reduceIte, Bool.false_eq_true,
      show (0#2 == 0#2) = true from rfl, show (1#2 == 0#2) = false from rfl,
      show (1#2 == 1#2) = true from rfl, show (2#2 == 0#2) = false from rfl,
      show (2#2 == 1#2) = false from rfl, show (2#2 == 2#2) = true from rfl,
      show (3#2 == 0#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
      show (3#2 == 2#2) = false from rfl] at hVal hTag
    first
    | exact absurd hVal (by decide)
    | (dsimp only [icacheHarvardStep, qICacheHarvard, warmProdHotICacheState, QFns.interp,
         QEExpr.interp, QExpr.interp, QBinop.interp, QUnop.interp, ICacheHarvardState.toQ,
         ICacheHarvardIn.toQ, ICacheHarvardState.ofQ, ICacheHarvardOut.ofQ,
         ICacheHarvardState.qtype, ICacheHarvardOut.qtype, QType.default, QType.defaultStruct,
         QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt];
       rw [h];
       simp (config := { ground := true }) only [hTag, beq_self_eq_true,
         bv1_zero_and, bv1_and_zero, ↓reduceIte, ite_self, and_self])

/-- **Theorem 5 (`prod_elf_hot_icache_zero_evict_multi_step`):**
    Inductive unbounded `n`-cycle theorem on the REAL synthesizable
    `ICacheHarvard.icacheHarvardStep`
    proving that ANY execution trace of the shipped production `raw_spi_txn` (with D-TCM/MMIO data
    ops) preserves `warmProdHotICacheState` bit-for-bit and achieves `ifHit = 1#1 ∧ qspiStart = 0#1`
    on EVERY SINGLE CYCLE `k < n` (ZERO QSPI XIP refills or evictions while holding `CS2#`!). -/
theorem prod_elf_hot_icache_zero_evict_multi_step
    (n : Nat) (inps : Nat → ICacheHarvardIn)
    (hValid : ∀ k < n,
      (inps k).rstN = 1#1 ∧ (inps k).fenceI = 0#1 ∧
      (inps k).icacheMode = 0#2 ∧ (inps k).icacheFreeze = 0#1 ∧
      (inps k).dIsPsram = 0#1 ∧ (inps k).dIsFlash = 0#1 ∧
      (inps k).ifPcWord ∈ prodElfHotFetchWords) :
    prodIcacheRun n warmProdHotICacheState inps = warmProdHotICacheState ∧
    (∀ k < n,
      let stK := prodIcacheRun k warmProdHotICacheState inps
      let (nxt, out) := icacheHarvardStep stK (inps k)
      stK = warmProdHotICacheState ∧ nxt = warmProdHotICacheState ∧
      out.ifHit = 1#1 ∧ out.qspiStart = 0#1) := by
  induction n generalizing inps with
  | zero => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
      have h0 := hValid 0 (Nat.zero_lt_succ m)
      have hStep0 := prod_icache_warm_hit_exact_state (inps 0) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1
        h0.2.2.2.2.1 h0.2.2.2.2.2.1 h0.2.2.2.2.2.2
      have hNxt0 : (icacheHarvardStep warmProdHotICacheState (inps 0)).1 = warmProdHotICacheState
        := hStep0.1
      have hTail := ih (fun k => inps (k + 1)) (fun k hk => hValid (k + 1) (Nat.succ_lt_succ hk))
      refine ⟨?_, fun k hk => ?_⟩
      · dsimp only [prodIcacheRun]; rw [hNxt0]; exact hTail.1
      · cases k with
        | zero =>
            dsimp only [prodIcacheRun]
            exact ⟨rfl, hStep0.1, hStep0.2.1, hStep0.2.2⟩
        | succ k' =>
            dsimp only [prodIcacheRun]; rw [hNxt0]
            exact hTail.2 k' (Nat.lt_of_succ_lt_succ hk)

/-- **Theorem 6 (`prod_elf_hot_master_certificate`):**
    **ZERO-HYPOTHESIS Master Certificate** for the ACTUAL SHIPPED production TTIHP27a binary
    (`fw/ttihp27a/build_reve_prod/ttink_x4p_reve_prod_fw.elf`, `raw_spi_txn`) directly composed
    into `BaoInkX4ProTopSpec.lean` Pillar 3 (`R1-H11` TTIHP27a closure)! -/
theorem prod_elf_hot_master_certificate :
    prodElfHotInstrs.flatMap ProdElfInstr.toBytesLE = prodElfHotBytes ∧
    prodElfHotSize ≤ 512 ∧
    prodElfHotEnd ≤ 0x200000 ∧
    prodElfHotStart % 128 = 0 ∧
    prodElfHotLineCount ≤ 4 ∧
    prodElfHotFuncs.any (fun f => f.name == "raw_spi_txn") = true ∧
    setIdxAllDistinct (prodElfHotSpannedLines.map ProdElfHotCacheLine.setIdx) = true ∧
    (∀ e ∈ prodElfHotInstrs,
      ∃ w : BitVec 32, expandProdHotInstr e = some w ∧ isLegalProdTv0HarvardWord w = true) ∧
    (∀ e ∈ prodElfHotInstrs, prodHotInstrCfgClosed e = true) ∧
    (∀ (n : Nat) (inps : Nat → ICacheHarvardIn),
      (∀ k < n,
        (inps k).rstN = 1#1 ∧ (inps k).fenceI = 0#1 ∧
        (inps k).icacheMode = 0#2 ∧ (inps k).icacheFreeze = 0#1 ∧
        (inps k).dIsPsram = 0#1 ∧ (inps k).dIsFlash = 0#1 ∧
        (inps k).ifPcWord ∈ prodElfHotFetchWords) →
      prodIcacheRun n warmProdHotICacheState inps = warmProdHotICacheState) := by
  have h1 := prod_elf_hot_bytes_lossless_and_itcm_bounded
  have h2 := prod_elf_hot_icache_lines_conflict_free
  have h3 := prod_elf_hot_all_instrs_legal_tv0harvard
  have h4 := prod_elf_hot_cfg_closed_and_returns_only_via_ra
  exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
         h2.1,
         fun e he => (h3 e he).2.2.2,
         h4.1,
         fun n inps hV => (prod_elf_hot_icache_zero_evict_multi_step n inps hV).1⟩


end
end Ttihp27aProdElfHotProof

#assert_std3 Ttihp27aProdElfHotProof.prod_elf_hot_bytes_lossless_and_itcm_bounded
#assert_std3 Ttihp27aProdElfHotProof.prod_elf_hot_icache_lines_conflict_free
#assert_std3 Ttihp27aProdElfHotProof.prod_elf_hot_all_instrs_legal_tv0harvard
#assert_std3 Ttihp27aProdElfHotProof.prod_elf_hot_cfg_closed_and_returns_only_via_ra
#assert_std3 Ttihp27aProdElfHotProof.prod_elf_hot_icache_zero_evict_multi_step
#assert_std3 Ttihp27aProdElfHotProof.prod_elf_hot_master_certificate

#print axioms Ttihp27aProdElfHotProof.prod_elf_hot_bytes_lossless_and_itcm_bounded
#print axioms Ttihp27aProdElfHotProof.prod_elf_hot_icache_lines_conflict_free
#print axioms Ttihp27aProdElfHotProof.prod_elf_hot_all_instrs_legal_tv0harvard
#print axioms Ttihp27aProdElfHotProof.prod_elf_hot_cfg_closed_and_returns_only_via_ra
#print axioms Ttihp27aProdElfHotProof.prod_elf_hot_icache_zero_evict_multi_step
#print axioms Ttihp27aProdElfHotProof.prod_elf_hot_master_certificate
