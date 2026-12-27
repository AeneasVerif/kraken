/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakIoPrim
import Kraken.OmniSemantics

/-!
# Core 0 & Core 1 Startup, Command Dispatch, `SampleNTT` Lift & Halt-Scrub (`KeccakHeadExec`)

Proves the pure-`BioIsa` (`KeccakStreamExec`) transitions for:
- **`keccak_startup_exec`**: `_start` (`0x0000`) → `.Lcmd_loop` (`0x000c`).
- **`keccak_popCmd_exec`**: pops `cmd` from `kcFifo isC1` (`0x000c` → `0x000e`).
- **`keccak_dispatch_exec`**: decodes `(op, inLen, outWords, rateLanes)` (`0x000e` → halt /
  `.Lop_get_cyc` / `clkStart`) for both Core 0 (`isC1 = false`) and Core 1 (`isC1 = true`).
- **`keccak_haltScrub_exec`**: `.L_cmd_halt` → trapped at `kcHaltTrapPc isC1` with `K_SEED_BUF`
  and all 12 secret GPRs scrubbed to `0`.
- **`keccak_sampNtt_exec`**: lifts `sampNtt_ct` directly to `KeccakStreamExec` (`kcAuxBase` →
  `kcFlushBase`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Parametric Core 0/1 PC Helpers & Decidable Pure-PC Certificate -/

def kcClkStartPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x0054#32 else 0x004a#32
def kcPrfAbsPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x006c#32 else 0x0070#32
def kcSqzStartPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x013c#32 else 0x014c#32
def kcPostAbsPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x0134#32 else 0x013c#32
def kcGetCycPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x0324#32 else 0x03b0#32
def kcWaitEmptyPc (isC1 : Bool) : BitVec 32 := if isC1 then 0x0310#32 else 0x039c#32
def kcHeadImg (isC1 : Bool) : ByteArray := if isC1 then c1HeadImg else c0HeadImg
def kcFlushImg (isC1 : Bool) : ByteArray := if isC1 then c1FlushImg else c0FlushImg

def kcRateLanes (op : Nat) : Nat :=
  if op = 1 then 9 else if op = 3 then 21 else 17

/-- Fast O(1)-depth segment word lookup matching `(kcTextWords isC1).getD i 0#32` without
evaluating list appends. -/
noncomputable def getKcTextWord (isC1 : Bool) (i : Nat) : BitVec 32 :=
  if isC1 then
    if i < 95 then (dropWords16 (i / 16) c1HeadWords).getD (i % 16) 0#32
    else if i < 185 then (dropWords16 ((i - 95) / 16) sharedAuxWords).getD ((i - 95) % 16) 0#32
    else if i < 206 then (dropWords16 ((i - 185) / 16) c1FlushCycWords).getD ((i - 185) % 16) 0#32
    else if i < 216 then (dropWords16 ((i - 206) / 16) sharedHaltWords).getD ((i - 206) % 16) 0#32
    else if i = 216 then 0#32
    else (dropWords16 ((i - 217) / 16) sharedCoreWords).getD ((i - 217) % 16) 0#32
  else
    if i < 130 then (dropWords16 (i / 16) c0HeadWords).getD (i % 16) 0#32
    else if i < 220 then (dropWords16 ((i - 130) / 16) sharedAuxWords).getD ((i - 130) % 16) 0#32
    else if i < 241 then (dropWords16 ((i - 220) / 16) c0FlushCycWords).getD ((i - 220) % 16) 0#32
    else if i < 251 then (dropWords16 ((i - 241) / 16) sharedHaltWords).getD ((i - 241) % 16) 0#32
    else if i = 251 then 0#32
    else (dropWords16 ((i - 252) / 16) sharedCoreWords).getD ((i - 252) % 16) 0#32

private theorem getD_dropWords16' (ws : List (BitVec 32)) (i : Nat) :
    (dropWords16 (i / 16) ws).getD (i % 16) 0#32 = ws.getD i 0#32 := by
  rw [dropWords16_eq_drop]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 16 * (i / 16) + i % 16 = i by omega]

private theorem getD_append_lt {xs ys : List (BitVec 32)} {i : Nat} (h : i < xs.length) :
    (xs ++ ys).getD i 0#32 = xs.getD i 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_ge {xs ys : List (BitVec 32)} {i : Nat} (h : xs.length ≤ i) :
    (xs ++ ys).getD i 0#32 = ys.getD (i - xs.length) 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem getKcTextWord_eq (isC1 : Bool) (i : Nat) :
    getKcTextWord isC1 i = (kcTextWords isC1).getD i 0#32 := by
  cases isC1
  · unfold getKcTextWord kcTextWords c0TextWords
    simp only [Bool.false_eq_true, ↓reduceIte, getD_dropWords16', List.append_assoc]
    have h0 := c0HeadWords_len; have h1 := sharedAuxWords_len
    have h2 := c0FlushCycWords_len; have h3 := sharedHaltWords_len
    split
    · rw [getD_append_lt (by omega)]
    · rw [getD_append_ge (by omega), h0]
      split
      · rw [getD_append_lt (by omega)]
      · rw [getD_append_ge (by omega), h1, show i - 130 - 90 = i - 220 by omega]
        split
        · rw [getD_append_lt (by omega)]
        · rw [getD_append_ge (by omega), h2, show i - 220 - 21 = i - 241 by omega]
          split
          · rw [getD_append_lt (by omega)]
          · rw [getD_append_ge (by omega), h3, show i - 241 - 10 = i - 251 by omega]
            split
            · rename_i heq
              rw [heq, Nat.sub_self, List.singleton_append, List.getD_cons_zero]
            · have h1l : ([0#32] : List (BitVec 32)).length = 1 := rfl
              rw [getD_append_ge (by rw [h1l]; omega), h1l, show i - 251 - 1 = i - 252 by omega]
  · unfold getKcTextWord kcTextWords c1TextWords
    simp only [↓reduceIte, getD_dropWords16', List.append_assoc]
    have h0 := c1HeadWords_len; have h1 := sharedAuxWords_len
    have h2 := c1FlushCycWords_len; have h3 := sharedHaltWords_len
    split
    · rw [getD_append_lt (by omega)]
    · rw [getD_append_ge (by omega), h0]
      split
      · rw [getD_append_lt (by omega)]
      · rw [getD_append_ge (by omega), h1, show i - 95 - 90 = i - 185 by omega]
        split
        · rw [getD_append_lt (by omega)]
        · rw [getD_append_ge (by omega), h2, show i - 185 - 21 = i - 206 by omega]
          split
          · rw [getD_append_lt (by omega)]
          · rw [getD_append_ge (by omega), h3, show i - 206 - 10 = i - 216 by omega]
            split
            · rename_i heq
              rw [heq, Nat.sub_self, List.singleton_append, List.getD_cons_zero]
            · have h1l : ([0#32] : List (BitVec 32)).length = 1 := rfl
              rw [getD_append_ge (by rw [h1l]; omega), h1l, show i - 216 - 1 = i - 217 by omega]

/-- Fast decidable check for `IsKeccakPurePc isC1 (BitVec.ofNat 32 off)` using `getKcTextWord`. -/
noncomputable def checkKcPureOff (isC1 : Bool) (off : Nat) : Bool :=
  off < kcTextBytes isC1 && off % 2 == 0 && !isKeccakIoPcNat isC1 off &&
    (off % 4 != 2 || ((getKcTextWord isC1 (off / 4)).extractLsb' 0 16).extractLsb' 0 2 != 3#2)

theorem isKeccakPurePc_of_check {isC1 : Bool} {off : Nat} (h : checkKcPureOff isC1 off = true) :
    IsKeccakPurePc isC1 (BitVec.ofNat 32 off) := by
  unfold checkKcPureOff at h
  rw [getKcTextWord_eq] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq,
    ne_eq, decide_eq_true_eq] at h
  have hlt32 : off < 2 ^ 32 := by
    have := h.1.1.1; cases isC1 <;> dsimp [kcTextBytes] at this <;> omega
  have hnat : (BitVec.ofNat 32 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32]
  rw [IsKeccakPurePc, hnat]
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun h2 => h.2.resolve_left (fun hc => hc h2)⟩

theorem keccakLeakSafe_cons_off {isC1 : Bool} {off sz : Nat} {tl : LeakTrace 32}
    (h : checkKcPureOff isC1 off = true) (htl : KeccakLeakSafe isC1 tl) :
    KeccakLeakSafe isC1 (.fetch (BitVec.ofNat 32 off) sz :: tl) :=
  keccakLeakSafe_cons_fetch (isKeccakPurePc_of_check h) htl

theorem keccakLeakSafe_cons_off0 {isC1 : Bool} {off sz : Nat} {tl : LeakTrace 32}
    (h : checkKcPureOff isC1 off = true) (htl : KeccakLeakSafe isC1 tl) :
    KeccakLeakSafe isC1 (.fetch (0#32 + BitVec.ofNat 32 off) sz :: tl) := by
  rw [BitVec.zero_add]
  exact keccakLeakSafe_cons_off h htl

theorem kc_subImage_head (isC1 : Bool) : SubImageAt (kcTextImg isC1) (kcHeadImg isC1) 0#32 0#32 :=
  by
  cases isC1
  · exact c0_subImage_head
  · exact c1_subImage_head

theorem kc_subImage_aux (isC1 : Bool) :
    SubImageAt (kcTextImg isC1) sharedAuxImg 0#32 (kcAuxBase isC1) := by
  cases isC1
  · exact c0_subImage_sharedAux
  · exact c1_subImage_sharedAux

theorem kc_subImage_core (isC1 : Bool) :
    SubImageAt (kcTextImg isC1) sharedCoreImg 0#32 (kcCoreBase isC1) := by
  cases isC1
  · exact c0_subImage_sharedCore
  · exact c1_subImage_sharedCore

theorem kc_subImage_halt (isC1 : Bool) :
    SubImageAt (kcTextImg isC1) sharedHaltImg 0#32 (kcHaltBase isC1) := by
  cases isC1
  · exact c0_subImage_sharedHalt
  · exact c1_subImage_sharedHalt

theorem kc_subImage_flush (isC1 : Bool) :
    SubImageAt (kcTextImg isC1) (kcFlushImg isC1) 0#32 (kcFlushBase isC1) := by
  cases isC1
  · exact c0_subImage_flush
  · exact c1_subImage_flush

/-! ## 2. Startup (`0x0000` → `0x000c`) & Command Pop (`0x000c` → `0x000e`) -/

/-- Execute `_start` (`0x0000` → `0x000c`) on Core 0 or Core 1: sets `sp = kStkBase`,
`last_cyc` (`stk[6]`) = `0`, `total_cyc` (`stk[7]`) = `0`. -/
theorem keccak_startup_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} (hlen : stk.length = 244)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0#32)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x000c#32 ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = (stk.set 7 0#32).set 6 0#32 ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  let rf0 := core₀.toScratchRegFile
  let rf1 := (rf0.set .sp (1#32 <<< 12)).set .sp kStkBase
  let stk1 := (stk.set 7 0#32).set 6 0#32
  let Δ : LeakTrace 32 :=
    [.fetch 0#32 4, .fetch 4#32 4, .fetch 8#32 2, .store (kStkBase + 28#32) .W32,
     .fetch 10#32 2, .store (kStkBase + 24#32) .W32]
  have hsafe : KeccakLeakSafe isC1 Δ :=
    keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_store (by decide) (by decide) <|
    keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
    keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil isC1)
  have hEv : ∀ (dm : Mem 32) (R : Mem 32 → Prop),
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32)
        (fun st => ∃ dm',
          st.ms = ⟨{ regs := rf1, dmem := dm', csrs := {} }, pcOf32 0x000c#32⟩ ∧
          st.leak = Δ ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk1) ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := rf0, dmem := dm, csrs := {} }, pcOf32 0#32⟩, []⟩ := by
    intro dm R hdm
    have hf0 : fetchAtOff (kcHeadImg isC1) 0 = some (4, ⟨.LUI .sp (.int64 1)⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 0 (by decide)
      · exact fetchAtOff_c1Head 0 (by decide)
    have hf1 : fetchAtOff (kcHeadImg isC1) 4 = some (4, ⟨.ADDI .sp .sp (.int64 (-976))⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 1 (by decide)
      · exact fetchAtOff_c1Head 1 (by decide)
    have hf2 : fetchAtOff (kcHeadImg isC1) 8 = some (2, ⟨.SW .x0 ⟨.sp, .int64 28⟩⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 2 (by decide)
      · exact fetchAtOff_c1Head 2 (by decide)
    have hf3 : fetchAtOff (kcHeadImg isC1) 10 = some (2, ⟨.SW .x0 ⟨.sp, .int64 24⟩⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 3 (by decide)
      · exact fetchAtOff_c1Head 3 (by decide)
    have hsz : 12 ≤ (kcHeadImg isC1).size := by
      cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
    have hfitH : (0#32 : BitVec 32).toNat + (kcHeadImg isC1).size ≤ 0x1000 := by
      cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size]
    let hHint : Nat → Operation → FlatHint := fun k _ =>
      match k with | 2 => .stk 7 | 3 => .stk 6 | _ => .none
    have hEval : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1) hHint 4 0 0
        rf0 stk sharedRodataWords = some (12, rf1, stk1, Δ) := by
      have hi1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
      have him976 : (-976 : Int64).toBitVec.setWidth 32 = (-976#32 : BitVec 32) := by decide
      have hi28 : (28 : Int64).toBitVec.setWidth 32 = 28#32 := by decide
      have hi24 : (24 : Int64).toBitVec.setWidth 32 = 24#32 := by decide
      have hsp1 : (rf0.set .sp (1#32 <<< 12)).get .sp = 1#32 <<< 12 :=
        RegFile.get_set_same rf0 (by decide) _
      have hspAdd : (1#32 <<< 12) + (-976#32 : BitVec 32) = kStkBase := by decide
      have hsp2 : rf1.get .sp = kStkBase := RegFile.get_set_same _ (by decide) _
      have ha28 : (kStkBase + 28#32 == kStkBase + BitVec.ofNat 32 (4 * 7)) = true := by decide
      have ha24 : (kStkBase + 24#32 == kStkBase + BitVec.ofNat 32 (4 * 6)) = true := by decide
      simp only [evalAutoBlock, show 0 < (kcHeadImg isC1).size by omega,
        show 0 + 4 < (kcHeadImg isC1).size by omega,
        show 0 + 4 + 4 < (kcHeadImg isC1).size by omega,
        show 0 + 4 + 4 + 2 < (kcHeadImg isC1).size by omega,
        show (7 : Nat) < 244 by decide, show (6 : Nat) < 244 by decide,
        hf0, hf1, hf2, hf3, stepFlatOp, hHint, MemExpr.eval, ConstExpr.interp!, hi1, him976,
        hi28, hi24, hsp1, hspAdd, show (rf0.set .sp (1#32 <<< 12)).set .sp kStkBase = rf1 from rfl,
        hsp2, RegFile.get_x0, ha28, ha24, hlen, List.length_set, ↓reduceIte,
        BitVec.zero_add, List.cons_append, List.nil_append, stk1, Δ]
    have hSub : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcHeadImg isC1) 0#32)
        (fun st => ∃ dm', st.ms = ⟨{ regs := rf1, dmem := dm', csrs := {} }, pcOf32 0x000c#32⟩ ∧
          st.leak = Δ ∧ (dm' =⋆ Eq (words32Mem kStkBase stk1) ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := rf0, dmem := dm, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 0)⟩, []⟩ :=
      evalAutoBlock_sound (by decide) hfitH (by decide) (by rw [hlen]; decide)
        (by cases isC1 <;> decide) (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide)
        hdm hEval fun dm' hdm' => .done _ ⟨dm', rfl, rfl, hdm'⟩
    exact eventually_byteStepCT_subimage (kc_subImage_head isC1) (by simpa using hSub)
  obtain ⟨core₁, sh₁, hStr, hnt₁, hnp₁, hpc₁, hregs₁, _, _, him₁, hstk₁, hfif₁, hev₁, hfev₁⟩ :=
    keccakStream_of_ct hlen (by simp [stk1, hlen]) (by decide) hnt hnp hpc him₀ hstk hEv hsafe
  exact ⟨core₁, sh₁, _, hStr, hnt₁, hnp₁, hpc₁,
    (hregs₁ .sp (by decide)).trans (RegFile.get_set_same _ (by decide) _),
    him₁, hstk₁, hfif₁, hev₁, hfev₁⟩

/-- Pop 1 command word `cmd` from `kcFifo isC1` at `.Lcmd_loop` (`0x000c` → `0x000e`). -/
theorem keccak_popCmd_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    (cmd : BitVec 32)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x000c#32)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hempty : (sh₀.fifos.get (kcFifo isC1)).entries = []) :
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [cmd] [] ops pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x000e#32 ∧
      core₁.regs = core₀.regs.set .a0 cmd ∧
      (sh₁.fifos.get (kcFifo isC1)).entries = [] ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      (∀ k, readBioWords (kcCid isC1) sh₁ kStkBase k = readBioWords (kcCid isC1) sh₀ kStkBase k) ∧
      sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents := by
  have hdec : ∃ d, bioDecode (bioFetchHalf (kcCid isC1) sh₀ (0x000c#32 &&& ~~~1#32))
      (bioFetchWord32 (kcCid isC1) sh₀ (0x000c#32 &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.size = 2 ∧ d.instr.op = .ADD .a0 .x0 (kcFifoReg isC1) := by
    cases isC1
    · refine ⟨_, bioDecode_at_kcPc (isC1 := false) him₀ (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
    · refine ⟨_, bioDecode_at_kcPc (isC1 := true) him₀ (by decide) (by decide) (by decide) rfl,
        by decide, by decide, by decide⟩
  obtain ⟨d, hd, hwf, hsz, hop⟩ := hdec
  have ⟨hStr, hnt₁, hnp₁, hpc₁, hemp₁, him₁, hstk₁, hev₁, hfev₁⟩ :=
    keccakStream_hostPush_pop cmd hnt hnp hpc him₀ hempty hd hwf (Or.inl hop)
      (by decide) (by decide)
  exact ⟨_, _, _, _, hStr, hnt₁, hnp₁, hpc₁.trans (by rw [hsz]; decide), rfl, hemp₁, him₁, hstk₁,
    hev₁, hfev₁⟩

/-! ## 3. Command Dispatch (`0x000e` → Halt / `OP_GET_CYC` / `clkStart`) -/

private theorem keccak_dispatch_c0_exec {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {cmd : BitVec 32} (hlen : stk.length = 244)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x000e#32)
    (hsp : core₀.regs.get .sp = kStkBase) (ha0 : core₀.regs.get .a0 = cmd)
    (him₀ : KeccakImemLoaded false sh₀.imems)
    (hstk : readBioWords (kcCid false) sh₀ kStkBase 244 = stk) :
    let op := (cmd &&& 7#32).toNat
    let inLen := ((cmd <<< 15) >>> 18).toNat
    let outWords := (cmd >>> 17).toNat
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded false sh₁.imems ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      (if op ≥ 6 then
        core₁.pc = kcHaltBase false ∧ readBioWords (kcCid false) sh₁ kStkBase 244 = stk
       else if op = 5 then
        core₁.pc = kcGetCycPc false ∧ core₁.regs.get .a2 = BitVec.ofNat 32 inLen ∧
        readBioWords (kcCid false) sh₁ kStkBase 244 = stk
       else
        core₁.pc = kcClkStartPc false ∧ core₁.regs.get .a1 = BitVec.ofNat 32 op ∧
        core₁.regs.get .s1 = BitVec.ofNat 32 inLen ∧
        readBioWords (kcCid false) sh₁ kStkBase 244 =
          ((stk.set 2 (BitVec.ofNat 32 op)).set 4 (BitVec.ofNat 32 outWords)).set 1
            (BitVec.ofNat 32 (kcRateLanes op))) := by
  intro op inLen outWords
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have ha00 : rf0.get .a0 = cmd := (core₀.toScratchRegFile_get_lt16 (by decide)).trans ha0
  have hopLt8 : op < 8 := by
    dsimp only [op]; rw [BitVec.toNat_and, show (7#32).toNat = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hopEq : cmd &&& 7#32 = BitVec.ofNat 32 op :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hinEq : (cmd <<< 15) >>> 18 = BitVec.ofNat 32 inLen :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((cmd <<< 15) >>> 18).isLt])
  have houtEq : cmd >>> 17 = BitVec.ofNat 32 outWords :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cmd >>> 17).isLt])
  have hf5 : fetchAtOff c0HeadImg 0x0e = some (2, ⟨.ADDI .a2 .x0 (.int64 6)⟩) :=
    fetchAtOff_c0Head 5 (by decide)
  have hf6 : fetchAtOff c0HeadImg 0x10 = some (4, ⟨.ANDI .a1 .a0 (.int64 7)⟩) :=
    fetchAtOff_c0Head 6 (by decide)
  have hf7 : fetchAtOff c0HeadImg 0x14 = some (4, ⟨.BGEU .a1 .a2 (.int64 944)⟩) :=
    fetchAtOff_c0Head 7 (by decide)
  let rA := (rf0.set .a2 6#32).set .a1 (BitVec.ofNat 32 op)
  have hE1 : evalAluBlock c0HeadImg 0#32 2 0x0e rf0 =
      some (0x14, rA, [.fetch 0x0e#32 2, .fetch 0x10#32 4]) := by
    have hi6 : (6 : Int64).toBitVec.setWidth 32 = 6#32 := by decide
    have hi7 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have ha0' : (rf0.set .a2 6#32).get .a0 = cmd :=
      (RegFile.get_set_of_ne rf0 (by decide) _).trans ha00
    simp only [evalAluBlock, c0HeadImg_size, show (0x0e : Nat) < 520 by decide,
      show (0x0e + 2 : Nat) < 520 by decide, ↓reduceIte, hf5, hf6, stepFlatOp,
      ConstExpr.interp!, hi6, hi7, RegFile.get_x0, BitVec.zero_add, ha0', hopEq,
      List.cons_append, List.nil_append, rA]
  by_cases hge6 : op ≥ 6
  · obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
        ⟨hsp', hstEq⟩, hfif1, hev1, hfev1⟩ :=
      keccakStream_of_ct_pred (isC1 := false) (pc₁ := kcHaltBase false)
        (Post := fun rf' stk' => rf'.get .sp = kStkBase ∧ stk' = stk)
        hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
          refine eventually_byteStepCT_subimage c0_subImage_head ?_
          rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
          refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE1 ?_
          refine stepReloc_bgeu (by decide) (by rw [c0HeadImg_size]; decide)
            (by rw [c0HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
          have hcond : (!(rA.get .a1).ult (rA.get .a2)) = true := by
            dsimp only [rA]; rw [RegFile.get_set_same _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), BitVec.ult]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32),
              show ¬ (op < 6) by omega, decide_false, Bool.not_false]
          dsimp only; rw [hcond]; simp only [↓reduceIte]
          refine .done _ ⟨rA, stk, dm, _, rfl, rfl, ?_, hlen,
            ⟨by dsimp only [rA]; rw [RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact hsp0, rfl⟩, hdm⟩
          exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
            keccakLeakSafe_cons_off (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))
    exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
      hev1, hfev1, by simp [hge6, hpc1, hstk1, hstEq]⟩
  · have hlt6 : op < 6 := by omega
    have hf8 : fetchAtOff c0HeadImg 0x18 = some (4, ⟨.SLLI .a2 .a0 15⟩) :=
      fetchAtOff_c0Head 8 (by decide)
    have hf9 : fetchAtOff c0HeadImg 0x1c = some (2, ⟨.SRLI .a2 .a2 18⟩) :=
      fetchAtOff_c0Head 9 (by decide)
    have hf10 : fetchAtOff c0HeadImg 0x1e = some (2, ⟨.ADDI .a4 .x0 (.int64 5)⟩) :=
      fetchAtOff_c0Head 10 (by decide)
    have hf11 : fetchAtOff c0HeadImg 0x20 = some (4, ⟨.SRLI .a3 .a0 17⟩) :=
      fetchAtOff_c0Head 11 (by decide)
    have hf12 : fetchAtOff c0HeadImg 0x24 = some (4, ⟨.BEQ .a1 .a4 (.int64 908)⟩) :=
      fetchAtOff_c0Head 12 (by decide)
    let rB1 := rA.set .a2 (cmd <<< 15); let rB2 := rB1.set .a2 (BitVec.ofNat 32 inLen)
    let rB3 := rB2.set .a4 5#32; let rB := rB3.set .a3 (BitVec.ofNat 32 outWords)
    have hE2 : evalAluBlock c0HeadImg 0#32 4 0x18 rA =
        some (0x24, rB, [.fetch 0x18#32 4, .fetch 0x1c#32 2, .fetch 0x1e#32 2, .fetch 0x20#32 4]) :=
          by
      have hi5 : (5 : Int64).toBitVec.setWidth 32 = 5#32 := by decide
      have ha0A : rA.get .a0 = cmd := by
        dsimp only [rA]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]; exact ha00
      have ha2B1 : rB1.get .a2 = cmd <<< 15 := RegFile.get_set_same rA (by decide) _
      have ha0B3 : rB3.get .a0 = cmd := by
        dsimp only [rB3, rB2, rB1]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha0A
      simp only [evalAluBlock, c0HeadImg_size, show (0x18 : Nat) < 520 by decide,
        show (0x18 + 4 : Nat) < 520 by decide, show (0x18 + 4 + 2 : Nat) < 520 by decide,
        show (0x18 + 4 + 2 + 2 : Nat) < 520 by decide, show (15 : Nat) < 32 by decide,
        show (18 : Nat) < 32 by decide, show (17 : Nat) < 32 by decide, ↓reduceIte,
        hf8, hf9, hf10, hf11, stepFlatOp, ConstExpr.interp!, hi5, RegFile.get_x0, BitVec.zero_add,
        ha0A, show rA.set .a2 (cmd <<< 15) = rB1 from rfl, ha2B1, hinEq,
        show rB1.set .a2 (BitVec.ofNat 32 inLen) = rB2 from rfl,
        show rB2.set .a4 5#32 = rB3 from rfl, ha0B3, houtEq, List.cons_append, List.nil_append, rB]
    have hcondGe6 : (!(rA.get .a1).ult (rA.get .a2)) = false := by
      dsimp only [rA]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), BitVec.ult]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32),
        hlt6, decide_true, Bool.not_true]
    have hrB_sp : rB.get .sp = kStkBase := by
      dsimp only [rB, rB3, rB2, rB1, rA]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hsp0
    have hrBa1 : rB.get .a1 = BitVec.ofNat 32 op := by
      dsimp only [rB, rB3, rB2, rB1, rA]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    have hrBa2 : rB.get .a2 = BitVec.ofNat 32 inLen := by
      dsimp only [rB, rB3, rB2]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    have hrBa4 : rB.get .a4 = 5#32 := by
      dsimp only [rB, rB3]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    have hrBa3 : rB.get .a3 = BitVec.ofNat 32 outWords := RegFile.get_set_same _ (by decide) _
    by_cases hop5 : op = 5
    · obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
          ⟨hsp', ha2', hstEq⟩, hfif1, hev1, hfev1⟩ :=
        keccakStream_of_ct_pred (isC1 := false) (pc₁ := kcGetCycPc false)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧ rf'.get .a2 = BitVec.ofNat 32 inLen ∧ stk' = stk)
          hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c0_subImage_head ?_
            rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
            refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE1 ?_
            refine stepReloc_bgeu (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
            dsimp only; rw [hcondGe6]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x18)⟩, _⟩ :
              MachineStateCT 32)
            refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE2 ?_
            refine stepReloc_beq (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf12 (fun _ => by decide) ?_
            have hbeq : (rB.get .a1 == rB.get .a4) = true := by rw [hrBa1, hrBa4, hop5]; rfl
            dsimp only; rw [hbeq]; simp only [↓reduceIte]
            refine .done _ ⟨rB, stk, dm, _, rfl, rfl, ?_, hlen, ⟨hrB_sp, hrBa2, rfl⟩, hdm⟩
            simp only [List.cons_append, List.nil_append]
            exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
              keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) <|
              keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
              keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
              keccakLeakSafe_cons_off (by decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))
      exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
        hev1, hfev1, by simp [hop5, hpc1, (hregs1 .a2 (by decide)).trans ha2', hstk1, hstEq]⟩
    · -- Valid hash op (`op < 5`) on Core 0
      let stkM := (stk.set 2 (BitVec.ofNat 32 op)).set 4 (BitVec.ofNat 32 outWords)
      let stkF := stkM.set 1 (BitVec.ofNat 32 (kcRateLanes op))
      obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
          ⟨hsp', ha1', hs1', hstEq⟩, hfif1, hev1, hfev1⟩ :=
        keccakStream_of_ct_pred (isC1 := false) (pc₁ := kcClkStartPc false)
          (Post := fun rf' stk' =>
            rf'.get .sp = kStkBase ∧ rf'.get .a1 = BitVec.ofNat 32 op ∧
            rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkF)
          hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c0_subImage_head ?_
            rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
            refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE1 ?_
            refine stepReloc_bgeu (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
            dsimp only; rw [hcondGe6]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x18)⟩, _⟩ :
              MachineStateCT 32)
            refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE2 ?_
            refine stepReloc_beq (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf12 (fun _ => by decide) ?_
            have hbeqF : (rB.get .a1 == rB.get .a4) = false := by
              rw [hrBa1, hrBa4]; simp only [beq_eq_false_iff_ne]
              intro h; have hn := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32)] at hn; omega
            dsimp only; rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x28)⟩, _⟩ :
              MachineStateCT 32)
            have hf13 : fetchAtOff c0HeadImg 0x28 = some (4, ⟨.SW .a1 ⟨.sp, .int64 8⟩⟩) :=
              fetchAtOff_c0Head 13 (by decide)
            have hf14 : fetchAtOff c0HeadImg 0x2c = some (2, ⟨.ADD .s1 .x0 .a2⟩) :=
              fetchAtOff_c0Head 14 (by decide)
            have hf15 : fetchAtOff c0HeadImg 0x2e = some (2, ⟨.SW .a3 ⟨.sp, .int64 16⟩⟩) :=
              fetchAtOff_c0Head 15 (by decide)
            have hf16 : fetchAtOff c0HeadImg 0x30 = some (2, ⟨.ADDI .a4 .x0 (.int64 17)⟩) :=
              fetchAtOff_c0Head 16 (by decide)
            have hf17 : fetchAtOff c0HeadImg 0x32 = some (2, ⟨.ADDI .a5 .x0 (.int64 1)⟩) :=
              fetchAtOff_c0Head 17 (by decide)
            let rC1 := rB.set .s1 (BitVec.ofNat 32 inLen)
            let rC2 := rC1.set .a4 17#32; let rC := rC2.set .a5 1#32
            let hHintC : Nat → Operation → FlatHint := fun k _ =>
              match k with | 0 => .stk 2 | 2 => .stk 4 | _ => .none
            have hE3 : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false) hHintC 5 0 0x28
                rB stk sharedRodataWords = some (0x34, rC, stkM,
                  [.fetch 0x28#32 4, .store (kStkBase + 8#32) .W32, .fetch 0x2c#32 2,
                   .fetch 0x2e#32 2, .store (kStkBase + 16#32) .W32,
                   .fetch 0x30#32 2, .fetch 0x32#32 2]) := by
              have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
              have hi16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
              have hi17 : (17 : Int64).toBitVec.setWidth 32 = 17#32 := by decide
              have hi1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
              have hspC1 : rC1.get .sp = kStkBase :=
                (RegFile.get_set_of_ne rB (by decide) _).trans hrB_sp
              have ha3C1 : rC1.get .a3 = BitVec.ofNat 32 outWords :=
                (RegFile.get_set_of_ne rB (by decide) _).trans hrBa3
              have h8 : (kStkBase + 8#32 == kStkBase + BitVec.ofNat 32 (4 * 2)) = true := by decide
              have h16 : (kStkBase + 16#32 == kStkBase + BitVec.ofNat 32 (4 * 4)) = true := by
                decide
              simp only [evalAutoBlock, c0HeadImg_size, show (0x28 : Nat) < 520 by decide,
                show (0x28 + 4 : Nat) < 520 by decide, show (0x28 + 4 + 2 : Nat) < 520 by decide,
                show (0x28 + 4 + 2 + 2 : Nat) < 520 by decide,
                show (0x28 + 4 + 2 + 2 + 2 : Nat) < 520 by decide,
                show (2 : Nat) < 244 by decide, show (4 : Nat) < 244 by decide,
                hf13, hf14, hf15, hf16, hf17, stepFlatOp, hHintC, MemExpr.eval, ConstExpr.interp!,
                hi8, hi16, hi17, hi1, hrB_sp, hrBa1, hrBa2, RegFile.get_x0, BitVec.zero_add,
                show rB.set .s1 (BitVec.ofNat 32 inLen) = rC1 from rfl, hspC1, ha3C1,
                show rC1.set .a4 17#32 = rC2 from rfl, show rC2.set .a5 1#32 = rC from rfl,
                h8, h16, hlen, List.length_set, ↓reduceIte, List.cons_append, List.nil_append, stkM]
            refine evalAutoBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) (by decide)
              (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
              hdm hE3 fun dmM hdmM => ?_
            have hrCsp : rC.get .sp = kStkBase := by
              dsimp only [rC, rC2, rC1]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact hrB_sp
            have hrCa1 : rC.get .a1 = BitVec.ofNat 32 op := by
              dsimp only [rC, rC2, rC1]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact hrBa1
            have hrCs1 : rC.get .s1 = BitVec.ofNat 32 inLen := by
              dsimp only [rC, rC2, rC1]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
            have hrCa5 : rC.get .a5 = 1#32 := RegFile.get_set_same _ (by decide) _
            have hSwRate : ∀ (rfX : RegFile 32) (trX : LeakTrace 32),
                KeccakLeakSafe false trX → rfX.get .sp = kStkBase →
                rfX.get .a1 = BitVec.ofNat 32 op → rfX.get .s1 = BitVec.ofNat 32 inLen →
                rfX.get .a4 = BitVec.ofNat 32 (kcRateLanes op) →
                Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c0HeadImg 0#32)
                  (fun st => ∃ regs' stk' dm' Δ,
                    st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 0x004a#32⟩ ∧
                    st.leak = Δ ∧ KeccakLeakSafe false Δ ∧ stk'.length = 244 ∧
                    (regs'.get .sp = kStkBase ∧ regs'.get .a1 = BitVec.ofNat 32 op ∧
                      regs'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkF) ∧
                    (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
                      Eq (words32Mem (kcRoBase false) sharedRodataWords) ⋆ R))
                  ⟨⟨{ regs := rfX, dmem := dmM, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 0x48)⟩,
                    trX⟩ := by
              intro rfX trX hsfX hspX ha1X hs1X ha4X
              have hf24 : fetchAtOff c0HeadImg 0x48 = some (2, ⟨.SW .a4 ⟨.sp, .int64 4⟩⟩) :=
                fetchAtOff_c0Head 24 (by decide)
              have hESw : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false)
                  (fun _ _ => .stk 1) 1 0 0x48 rfX stkM sharedRodataWords =
                  some (0x4a, rfX, stkF, [.fetch 0x48#32 2, .store (kStkBase + 4#32) .W32]) := by
                have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
                have h4 : (kStkBase + 4#32 == kStkBase + BitVec.ofNat 32 (4 * 1)) = true := by
                  decide
                have hlenM : stkM.length = 244 := by simp [stkM, hlen]
                simp only [evalAutoBlock, c0HeadImg_size, show (0x48 : Nat) < 520 by decide,
                  show (1 : Nat) < 244 by decide, hf24, stepFlatOp, MemExpr.eval, ConstExpr.interp!,
                  hi4, hspX, ha4X, h4, hlenM, ↓reduceIte, BitVec.zero_add, List.cons_append,
                  List.nil_append, stkF]
              refine evalAutoBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) (by decide)
                (by simp [stkM, hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
                hdmM hESw fun dmF hdmF => .done _ ⟨rfX, stkF, dmF, _, rfl, rfl,
                  keccakLeakSafe_append hsfX (keccakLeakSafe_cons_off (by decide) <|
                    keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil false)),
                  by simp [stkF, stkM, hlen], ⟨hspX, ha1X, hs1X, rfl⟩, hdmF⟩
            have hsfPre : KeccakLeakSafe false ([] ++
                [.fetch 0x0e#32 2, .fetch 0x10#32 4] ++
                [.fetch (0#32 + 0x14#32) 4, .branch false] ++
                [.fetch 0x18#32 4, .fetch 0x1c#32 2, .fetch 0x1e#32 2, .fetch 0x20#32 4] ++
                [.fetch (0#32 + 0x24#32) 4, .branch false] ++
                [.fetch 0x28#32 4, .store (kStkBase + 8#32) .W32, .fetch 0x2c#32 2,
                 .fetch 0x2e#32 2, .store (kStkBase + 16#32) .W32,
                 .fetch 0x30#32 2, .fetch 0x32#32 2]) := by
              simp only [List.cons_append, List.nil_append, BitVec.zero_add]
              exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) <|
                keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_store (by decide) (by decide) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_store (by decide) (by decide) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide)
                  (keccakLeakSafe_nil false)
            have hf18 : fetchAtOff c0HeadImg 0x34 = some (4, ⟨.BNE .a1 .a5 (.int64 8)⟩) :=
              fetchAtOff_c0Head 18 (by decide)
            refine stepReloc_bne (by decide) (by rw [c0HeadImg_size]; decide)
              (by rw [c0HeadImg_size]; decide) hf18 (fun _ => by decide) ?_
            dsimp only
            by_cases hop1 : op = 1
            · have hne1 : (rC.get .a1 != rC.get .a5) = false := by rw [hrCa1, hrCa5, hop1]; rfl
              rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x38)⟩, _⟩ :
                MachineStateCT 32)
              have hf19 : fetchAtOff c0HeadImg 0x38 = some (2, ⟨.ADDI .a4 .x0 (.int64 9)⟩) :=
                fetchAtOff_c0Head 19 (by decide)
              have hf20 : fetchAtOff c0HeadImg 0x3a = some (2, ⟨.JAL .x0 (.int64 14)⟩) :=
                fetchAtOff_c0Head 20 (by decide)
              have hE9 : evalAluBlock c0HeadImg 0#32 1 0x38 rC =
                  some (0x3a, rC.set .a4 9#32, [.fetch 0x38#32 2]) := by
                have hi9 : (9 : Int64).toBitVec.setWidth 32 = 9#32 := by decide
                simp only [evalAluBlock, c0HeadImg_size, show (0x38 : Nat) < 520 by decide,
                  ↓reduceIte, hf19, stepFlatOp, ConstExpr.interp!, hi9, RegFile.get_x0,
                  BitVec.zero_add, List.cons_append, List.nil_append]
              refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE9 ?_
              refine stepReloc_jal (by decide) (by rw [c0HeadImg_size]; decide)
                (by rw [c0HeadImg_size]; decide) hf20 (by decide) ?_
              rw [RegFile.set_x0]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x48)⟩, _⟩ :
                MachineStateCT 32)
              exact hSwRate (rC.set .a4 9#32) _
                (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append hsfPre
                  (keccakLeakSafe_cons_off0 (by decide) <|
                    keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                  (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                  (keccakLeakSafe_cons_off0 (by decide) <|
                    keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                ((RegFile.get_set_of_ne rC (by decide) 9#32).trans hrCsp)
                ((RegFile.get_set_of_ne rC (by decide) 9#32).trans hrCa1)
                ((RegFile.get_set_of_ne rC (by decide) 9#32).trans hrCs1)
                (by rw [RegFile.get_set_same rC (by decide), hop1]; rfl)
            · have hne1 : (rC.get .a1 != rC.get .a5) = true := by
                rw [hrCa1, hrCa5]; simp only [bne_iff_ne]
                intro h; have hn := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  omega : op < 2 ^ 32)] at hn; omega
              rw [hne1]; simp only [↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x3c)⟩, _⟩ :
                MachineStateCT 32)
              have hf21 : fetchAtOff c0HeadImg 0x3c = some (4, ⟨.ADDI .a5 .x0 (.int64 3)⟩) :=
                fetchAtOff_c0Head 21 (by decide)
              have hf22 : fetchAtOff c0HeadImg 0x40 = some (4, ⟨.BNE .a1 .a5 (.int64 8)⟩) :=
                fetchAtOff_c0Head 22 (by decide)
              have hE3a : evalAluBlock c0HeadImg 0#32 1 0x3c rC =
                  some (0x40, rC.set .a5 3#32, [.fetch 0x3c#32 4]) := by
                have hi3 : (3 : Int64).toBitVec.setWidth 32 = 3#32 := by decide
                simp only [evalAluBlock, c0HeadImg_size, show (0x3c : Nat) < 520 by decide,
                  ↓reduceIte, hf21, stepFlatOp, ConstExpr.interp!, hi3, RegFile.get_x0,
                  BitVec.zero_add, List.cons_append, List.nil_append]
              refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE3a ?_
              refine stepReloc_bne (by decide) (by rw [c0HeadImg_size]; decide)
                (by rw [c0HeadImg_size]; decide) hf22 (fun _ => by decide) ?_
              dsimp only
              have ha1C3 : (rC.set .a5 3#32).get .a1 = BitVec.ofNat 32 op :=
                (RegFile.get_set_of_ne rC (by decide) _).trans hrCa1
              have ha5C3 : (rC.set .a5 3#32).get .a5 = 3#32 := RegFile.get_set_same rC (by decide) _
              by_cases hop3 : op = 3
              · have hne3 : ((rC.set .a5 3#32).get .a1 != (rC.set .a5 3#32).get .a5) = false := by
                  rw [ha1C3, ha5C3, hop3]; rfl
                rw [hne3]; simp only [Bool.false_eq_true, ↓reduceIte]
                change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x44)⟩, _⟩ :
                  MachineStateCT 32)
                have hf23 : fetchAtOff c0HeadImg 0x44 = some (4, ⟨.ADDI .a4 .x0 (.int64 21)⟩) :=
                  fetchAtOff_c0Head 23 (by decide)
                have hE21 : evalAluBlock c0HeadImg 0#32 1 0x44 (rC.set .a5 3#32) =
                    some (0x48, (rC.set .a5 3#32).set .a4 21#32, [.fetch 0x44#32 4]) := by
                  have hi21 : (21 : Int64).toBitVec.setWidth 32 = 21#32 := by decide
                  simp only [evalAluBlock, c0HeadImg_size, show (0x44 : Nat) < 520 by decide,
                    ↓reduceIte, hf23, stepFlatOp, ConstExpr.interp!, hi21, RegFile.get_x0,
                    BitVec.zero_add, List.cons_append, List.nil_append]
                refine evalAluBlock_sound (by decide) (by rw [c0HeadImg_size]; decide) hE21 ?_
                exact hSwRate ((rC.set .a5 3#32).set .a4 21#32) _
                  (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
                    (keccakLeakSafe_append hsfPre (keccakLeakSafe_cons_off0 (by decide) <|
                      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                    (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                    (keccakLeakSafe_cons_off0 (by decide) <|
                      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                    (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                  ((RegFile.get_set_of_ne _ (by decide) 21#32).trans
                    ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCsp))
                  ((RegFile.get_set_of_ne _ (by decide) 21#32).trans ha1C3)
                  ((RegFile.get_set_of_ne _ (by decide) 21#32).trans
                    ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCs1))
                  (by rw [RegFile.get_set_same _ (by decide), hop3]; rfl)
              · have hne3 : ((rC.set .a5 3#32).get .a1 != (rC.set .a5 3#32).get .a5) = true := by
                  rw [ha1C3, ha5C3]; simp only [bne_iff_ne]
                  intro h; have hn := congrArg BitVec.toNat h
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                    omega : op < 2 ^ 32)] at hn; omega
                rw [hne3]; simp only [↓reduceIte]
                change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x48)⟩, _⟩ :
                  MachineStateCT 32)
                exact hSwRate (rC.set .a5 3#32) _
                  (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append hsfPre
                    (keccakLeakSafe_cons_off0 (by decide) <|
                      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                    (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                    (keccakLeakSafe_cons_off0 (by decide) <|
                      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                  ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCsp) ha1C3
                  ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCs1)
                  (by rw [RegFile.get_set_of_ne rC (by decide) 3#32]; dsimp only [rC, rC2]
                      rw [RegFile.get_set_of_ne rC2 (by decide) 1#32,
                        RegFile.get_set_same rC1 (by decide)]
                      simp [kcRateLanes, hop1, hop3]))
      exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
        hev1, hfev1, by
          simp [hge6, hop5, hpc1, (hregs1 .a1 (by decide)).trans ha1',
            (hregs1 .s1 (by decide)).trans hs1', hstk1, hstEq, stkF, stkM]⟩

private theorem c1_rate_select_ct {op inLen : Nat} {stkM : List (BitVec 32)}
    {rC : RegFile 32} {dmM : Mem 32} {trPre : LeakTrace 32} {R : Mem 32 → Prop}
    (hlenM : stkM.length = 244) (hopLt : op < 8)
    (hsfPre : KeccakLeakSafe true trPre)
    (hrCsp : rC.get .sp = kStkBase) (hrCa1 : rC.get .a1 = BitVec.ofNat 32 op)
    (hrCs1 : rC.get .s1 = BitVec.ofNat 32 inLen) (hrCa4 : rC.get .a4 = 17#32)
    (hrCa5 : rC.get .a5 = 1#32)
    (hdmM : dmM =⋆ Eq (words32Mem kStkBase stkM) ⋆
      Eq (words32Mem (kcRoBase true) sharedRodataWords) ⋆ R) :
    let stkF := stkM.set 1 (BitVec.ofNat 32 (kcRateLanes op))
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c1HeadImg 0#32)
      (fun st => ∃ regs' stk' dm' Δ,
        st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 0x0054#32⟩ ∧
        st.leak = Δ ∧ KeccakLeakSafe true Δ ∧ stk'.length = 244 ∧
        (regs'.get .sp = kStkBase ∧ regs'.get .a1 = BitVec.ofNat 32 op ∧
          regs'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkF) ∧
        (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
          Eq (words32Mem (kcRoBase true) sharedRodataWords) ⋆ R))
      ⟨⟨{ regs := rC, dmem := dmM, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 0x3c)⟩,
        trPre⟩ := by
  intro stkF
  have hSwRate : ∀ (rfX : RegFile 32) (trX : LeakTrace 32),
      KeccakLeakSafe true trX → rfX.get .sp = kStkBase →
      rfX.get .a1 = BitVec.ofNat 32 op → rfX.get .s1 = BitVec.ofNat 32 inLen →
      rfX.get .a4 = BitVec.ofNat 32 (kcRateLanes op) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x c1HeadImg 0#32)
        (fun st => ∃ regs' stk' dm' Δ,
          st.ms = ⟨{ regs := regs', dmem := dm', csrs := {} }, pcOf32 0x0054#32⟩ ∧
          st.leak = Δ ∧ KeccakLeakSafe true Δ ∧ stk'.length = 244 ∧
          (regs'.get .sp = kStkBase ∧ regs'.get .a1 = BitVec.ofNat 32 op ∧
            regs'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkF) ∧
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase true) sharedRodataWords) ⋆ R))
        ⟨⟨{ regs := rfX, dmem := dmM, csrs := {} }, pcOf32 (0#32 + BitVec.ofNat 32 0x50)⟩,
          trX⟩ := by
    intro rfX trX hsfX hspX ha1X hs1X ha4X
    have hf26 : fetchAtOff c1HeadImg 0x50 = some (4, ⟨.SW .a4 ⟨.sp, .int64 4⟩⟩) :=
      fetchAtOff_c1Head 26 (by decide)
    have hESw : evalAutoBlock c1HeadImg 0#32 kStkBase (kcRoBase true)
        (fun _ _ => .stk 1) 1 0 0x50 rfX stkM sharedRodataWords =
        some (0x54, rfX, stkF, [.fetch 0x50#32 4, .store (kStkBase + 4#32) .W32]) := by
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have h4 : (kStkBase + 4#32 == kStkBase + BitVec.ofNat 32 (4 * 1)) = true := by decide
      simp only [evalAutoBlock, c1HeadImg_size, show (0x50 : Nat) < 380 by decide,
        show (1 : Nat) < 244 by decide, hf26, stepFlatOp, MemExpr.eval, ConstExpr.interp!,
        hi4, hspX, ha4X, h4, hlenM, ↓reduceIte, BitVec.zero_add, List.cons_append,
        List.nil_append, stkF]
    refine evalAutoBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) (by decide)
      (by rw [hlenM]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
      hdmM hESw fun dmF hdmF => .done _ ⟨rfX, stkF, dmF, _, rfl, rfl,
        keccakLeakSafe_append hsfX (keccakLeakSafe_cons_off (by decide) <|
          keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil true)),
        by simp [stkF, hlenM], ⟨hspX, ha1X, hs1X, rfl⟩, hdmF⟩
  have hf20 : fetchAtOff c1HeadImg 0x3c = some (4, ⟨.BNE .a1 .a5 (.int64 8)⟩) :=
    fetchAtOff_c1Head 20 (by decide)
  refine stepReloc_bne (by decide) (by rw [c1HeadImg_size]; decide)
    (by rw [c1HeadImg_size]; decide) hf20 (fun _ => by decide) ?_
  dsimp only
  by_cases hop1 : op = 1
  · have hne1 : (rC.get .a1 != rC.get .a5) = false := by rw [hrCa1, hrCa5, hop1]; rfl
    rw [hne1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x40)⟩, _⟩ : MachineStateCT 32)
    have hf21 : fetchAtOff c1HeadImg 0x40 = some (2, ⟨.ADDI .a4 .x0 (.int64 9)⟩) :=
      fetchAtOff_c1Head 21 (by decide)
    have hf22 : fetchAtOff c1HeadImg 0x42 = some (2, ⟨.JAL .x0 (.int64 14)⟩) :=
      fetchAtOff_c1Head 22 (by decide)
    have hE9 : evalAluBlock c1HeadImg 0#32 1 0x40 rC =
        some (0x42, rC.set .a4 9#32, [.fetch 0x40#32 2]) := by
      have hi9 : (9 : Int64).toBitVec.setWidth 32 = 9#32 := by decide
      simp only [evalAluBlock, c1HeadImg_size, show (0x40 : Nat) < 380 by decide,
        ↓reduceIte, hf21, stepFlatOp, ConstExpr.interp!, hi9, RegFile.get_x0,
        BitVec.zero_add, List.cons_append, List.nil_append]
    refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE9 ?_
    refine stepReloc_jal (by decide) (by rw [c1HeadImg_size]; decide)
      (by rw [c1HeadImg_size]; decide) hf22 (by decide) ?_
    rw [RegFile.set_x0]
    change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x50)⟩, _⟩ : MachineStateCT 32)
    exact hSwRate (rC.set .a4 9#32) _
      (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append hsfPre
        (keccakLeakSafe_cons_off0 (by decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
        (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil true)))
        (keccakLeakSafe_cons_off0 (by decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
      ((RegFile.get_set_of_ne rC (by decide) 9#32).trans hrCsp)
      ((RegFile.get_set_of_ne rC (by decide) 9#32).trans hrCa1)
      ((RegFile.get_set_of_ne rC (by decide) 9#32).trans hrCs1)
      (by rw [RegFile.get_set_same rC (by decide), hop1]; rfl)
  · have hne1 : (rC.get .a1 != rC.get .a5) = true := by
      rw [hrCa1, hrCa5]
      simp only [bne_iff_ne]
      intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32)] at hn
      omega
    rw [hne1]
    simp only [↓reduceIte]
    change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x44)⟩, _⟩ : MachineStateCT 32)
    have hf23 : fetchAtOff c1HeadImg 0x44 = some (4, ⟨.ADDI .a5 .x0 (.int64 3)⟩) :=
      fetchAtOff_c1Head 23 (by decide)
    have hf24 : fetchAtOff c1HeadImg 0x48 = some (4, ⟨.BNE .a1 .a5 (.int64 8)⟩) :=
      fetchAtOff_c1Head 24 (by decide)
    have hE3a : evalAluBlock c1HeadImg 0#32 1 0x44 rC =
        some (0x48, rC.set .a5 3#32, [.fetch 0x44#32 4]) := by
      have hi3 : (3 : Int64).toBitVec.setWidth 32 = 3#32 := by decide
      simp only [evalAluBlock, c1HeadImg_size, show (0x44 : Nat) < 380 by decide,
        ↓reduceIte, hf23, stepFlatOp, ConstExpr.interp!, hi3, RegFile.get_x0,
        BitVec.zero_add, List.cons_append, List.nil_append]
    refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE3a ?_
    refine stepReloc_bne (by decide) (by rw [c1HeadImg_size]; decide)
      (by rw [c1HeadImg_size]; decide) hf24 (fun _ => by decide) ?_
    dsimp only
    have ha1C3 : (rC.set .a5 3#32).get .a1 = BitVec.ofNat 32 op :=
      (RegFile.get_set_of_ne rC (by decide) _).trans hrCa1
    have ha5C3 : (rC.set .a5 3#32).get .a5 = 3#32 := RegFile.get_set_same rC (by decide) _
    by_cases hop3 : op = 3
    · have hne3 : ((rC.set .a5 3#32).get .a1 != (rC.set .a5 3#32).get .a5) = false := by
        rw [ha1C3, ha5C3, hop3]; rfl
      rw [hne3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x4c)⟩, _⟩ : MachineStateCT 32)
      have hf25 : fetchAtOff c1HeadImg 0x4c = some (4, ⟨.ADDI .a4 .x0 (.int64 21)⟩) :=
        fetchAtOff_c1Head 25 (by decide)
      have hE21 : evalAluBlock c1HeadImg 0#32 1 0x4c (rC.set .a5 3#32) =
          some (0x50, (rC.set .a5 3#32).set .a4 21#32, [.fetch 0x4c#32 4]) := by
        have hi21 : (21 : Int64).toBitVec.setWidth 32 = 21#32 := by decide
        simp only [evalAluBlock, c1HeadImg_size, show (0x4c : Nat) < 380 by decide,
          ↓reduceIte, hf25, stepFlatOp, ConstExpr.interp!, hi21, RegFile.get_x0,
          BitVec.zero_add, List.cons_append, List.nil_append]
      refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE21 ?_
      exact hSwRate ((rC.set .a5 3#32).set .a4 21#32) _
        (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
          (keccakLeakSafe_append hsfPre (keccakLeakSafe_cons_off0 (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
          (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil true)))
          (keccakLeakSafe_cons_off0 (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
          (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil true)))
        ((RegFile.get_set_of_ne _ (by decide) 21#32).trans
          ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCsp))
        ((RegFile.get_set_of_ne _ (by decide) 21#32).trans ha1C3)
        ((RegFile.get_set_of_ne _ (by decide) 21#32).trans
          ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCs1))
        (by rw [RegFile.get_set_same _ (by decide), hop3]; rfl)
    · have hne3 : ((rC.set .a5 3#32).get .a1 != (rC.set .a5 3#32).get .a5) = true := by
        rw [ha1C3, ha5C3]
        simp only [bne_iff_ne]
        intro h
        have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32)] at hn
        omega
      rw [hne3]
      simp only [↓reduceIte]
      change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x50)⟩, _⟩ : MachineStateCT 32)
      exact hSwRate (rC.set .a5 3#32) _
        (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append hsfPre
          (keccakLeakSafe_cons_off0 (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
          (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil true)))
          (keccakLeakSafe_cons_off0 (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
        ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCsp) ha1C3
        ((RegFile.get_set_of_ne rC (by decide) 3#32).trans hrCs1)
        (by rw [RegFile.get_set_of_ne rC (by decide) 3#32, hrCa4]; simp [kcRateLanes, hop1, hop3])

private theorem keccak_dispatch_c1_exec {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {cmd : BitVec 32} (hlen : stk.length = 244)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x000e#32)
    (hsp : core₀.regs.get .sp = kStkBase) (ha0 : core₀.regs.get .a0 = cmd)
    (him₀ : KeccakImemLoaded true sh₀.imems)
    (hstk : readBioWords (kcCid true) sh₀ kStkBase 244 = stk) :
    let op := (cmd &&& 7#32).toNat
    let inLen := ((cmd <<< 15) >>> 18).toNat
    let outWords := (cmd >>> 17).toNat
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec true core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded true sh₁.imems ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      (if op ≥ 6 ∨ op = 4 then
        core₁.pc = kcHaltBase true ∧ readBioWords (kcCid true) sh₁ kStkBase 244 = stk
       else if op = 5 then
        core₁.pc = kcGetCycPc true ∧ core₁.regs.get .a2 = BitVec.ofNat 32 inLen ∧
        readBioWords (kcCid true) sh₁ kStkBase 244 = stk
       else
        core₁.pc = kcClkStartPc true ∧ core₁.regs.get .a1 = BitVec.ofNat 32 op ∧
        core₁.regs.get .s1 = BitVec.ofNat 32 inLen ∧
        readBioWords (kcCid true) sh₁ kStkBase 244 =
          ((stk.set 2 (BitVec.ofNat 32 op)).set 4 (BitVec.ofNat 32 outWords)).set 1
            (BitVec.ofNat 32 (kcRateLanes op))) := by
  intro op inLen outWords
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have ha00 : rf0.get .a0 = cmd := (core₀.toScratchRegFile_get_lt16 (by decide)).trans ha0
  have hopLt8 : op < 8 := by
    dsimp only [op]; rw [BitVec.toNat_and, show (7#32).toNat = 2 ^ 3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hopEq : cmd &&& 7#32 = BitVec.ofNat 32 op :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hinEq : (cmd <<< 15) >>> 18 = BitVec.ofNat 32 inLen :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((cmd <<< 15) >>> 18).isLt])
  have houtEq : cmd >>> 17 = BitVec.ofNat 32 outWords :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cmd >>> 17).isLt])
  have hf5 : fetchAtOff c1HeadImg 0x0e = some (2, ⟨.ADDI .a2 .x0 (.int64 6)⟩) :=
    fetchAtOff_c1Head 5 (by decide)
  have hf6 : fetchAtOff c1HeadImg 0x10 = some (4, ⟨.ANDI .a1 .a0 (.int64 7)⟩) :=
    fetchAtOff_c1Head 6 (by decide)
  have hf7 : fetchAtOff c1HeadImg 0x14 = some (4, ⟨.BGEU .a1 .a2 (.int64 804)⟩) :=
    fetchAtOff_c1Head 7 (by decide)
  let rA := (rf0.set .a2 6#32).set .a1 (BitVec.ofNat 32 op)
  have hE1 : evalAluBlock c1HeadImg 0#32 2 0x0e rf0 =
      some (0x14, rA, [.fetch 0x0e#32 2, .fetch 0x10#32 4]) := by
    have hi6 : (6 : Int64).toBitVec.setWidth 32 = 6#32 := by decide
    have hi7 : (7 : Int64).toBitVec.setWidth 32 = 7#32 := by decide
    have ha0' : (rf0.set .a2 6#32).get .a0 = cmd :=
      (RegFile.get_set_of_ne rf0 (by decide) _).trans ha00
    simp only [evalAluBlock, c1HeadImg_size, show (0x0e : Nat) < 380 by decide,
      show (0x0e + 2 : Nat) < 380 by decide, ↓reduceIte, hf5, hf6, stepFlatOp,
      ConstExpr.interp!, hi6, hi7, RegFile.get_x0, BitVec.zero_add, ha0', hopEq,
      List.cons_append, List.nil_append, rA]
  by_cases hge6 : op ≥ 6
  · obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
        ⟨hsp', hstEq⟩, hfif1, hev1, hfev1⟩ :=
      keccakStream_of_ct_pred (isC1 := true) (pc₁ := kcHaltBase true)
        (Post := fun rf' stk' => rf'.get .sp = kStkBase ∧ stk' = stk)
        hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
          refine eventually_byteStepCT_subimage c1_subImage_head ?_
          rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
          refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE1 ?_
          refine stepReloc_bgeu (by decide) (by rw [c1HeadImg_size]; decide)
            (by rw [c1HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
          have hcond : (!(rA.get .a1).ult (rA.get .a2)) = true := by
            dsimp only [rA]; rw [RegFile.get_set_same _ (by decide),
              RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), BitVec.ult]
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32),
              show ¬ (op < 6) by omega, decide_false, Bool.not_false]
          dsimp only; rw [hcond]; simp only [↓reduceIte]
          refine .done _ ⟨rA, stk, dm, _, rfl, rfl, ?_, hlen,
            ⟨by dsimp only [rA]; rw [RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide)]; exact hsp0, rfl⟩, hdm⟩
          exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
            keccakLeakSafe_cons_off (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true))
    exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
      hev1, hfev1, by simp [hge6, hpc1, hstk1, hstEq]⟩
  · have hlt6 : op < 6 := by omega
    have hcondGe6 : (!(rA.get .a1).ult (rA.get .a2)) = false := by
      dsimp only [rA]; rw [RegFile.get_set_same _ (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), BitVec.ult]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32),
        hlt6, decide_true, Bool.not_true]
    have hf8 : fetchAtOff c1HeadImg 0x18 = some (4, ⟨.ADDI .a2 .x0 (.int64 4)⟩) :=
      fetchAtOff_c1Head 8 (by decide)
    have hf9 : fetchAtOff c1HeadImg 0x1c = some (4, ⟨.BEQ .a1 .a2 (.int64 796)⟩) :=
      fetchAtOff_c1Head 9 (by decide)
    let rA4 := rA.set .a2 4#32
    have hE4 : evalAluBlock c1HeadImg 0#32 1 0x18 rA = some (0x1c, rA4, [.fetch 0x18#32 4]) := by
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      simp only [evalAluBlock, c1HeadImg_size, show (0x18 : Nat) < 380 by decide, ↓reduceIte,
        hf8, stepFlatOp, ConstExpr.interp!, hi4, RegFile.get_x0, BitVec.zero_add,
        List.cons_append, List.nil_append, rA4]
    by_cases hop4 : op = 4
    · obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
          ⟨hsp', hstEq⟩, hfif1, hev1, hfev1⟩ :=
        keccakStream_of_ct_pred (isC1 := true) (pc₁ := kcHaltBase true)
          (Post := fun rf' stk' => rf'.get .sp = kStkBase ∧ stk' = stk)
          hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
            refine eventually_byteStepCT_subimage c1_subImage_head ?_
            rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
            refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE1 ?_
            refine stepReloc_bgeu (by decide) (by rw [c1HeadImg_size]; decide)
              (by rw [c1HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
            dsimp only; rw [hcondGe6]; simp only [Bool.false_eq_true, ↓reduceIte]
            change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x18)⟩, _⟩ :
              MachineStateCT 32)
            refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE4 ?_
            refine stepReloc_beq (by decide) (by rw [c1HeadImg_size]; decide)
              (by rw [c1HeadImg_size]; decide) hf9 (fun _ => by decide) ?_
            have hbeq4 : (rA4.get .a1 == rA4.get .a2) = true := by
              dsimp only [rA4, rA]; rw [RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide), hop4]; rfl
            dsimp only; rw [hbeq4]; simp only [↓reduceIte]
            refine .done _ ⟨rA4, stk, dm, _, rfl, rfl, ?_, hlen,
              ⟨by dsimp only [rA4, rA]; rw [RegFile.get_set_of_ne _ (by decide),
                    RegFile.get_set_of_ne _ (by decide),
                      RegFile.get_set_of_ne _ (by decide)]; exact hsp0,
               rfl⟩, hdm⟩
            simp only [List.cons_append, List.nil_append]
            exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
              keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) <|
              keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true))
      exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
        hev1, hfev1, by simp [hop4, hpc1, hstk1, hstEq]⟩
    · have hf10 : fetchAtOff c1HeadImg 0x20 = some (4, ⟨.SLLI .a2 .a0 15⟩) :=
        fetchAtOff_c1Head 10 (by decide)
      have hf11 : fetchAtOff c1HeadImg 0x24 = some (2, ⟨.SRLI .a2 .a2 18⟩) :=
        fetchAtOff_c1Head 11 (by decide)
      have hf12 : fetchAtOff c1HeadImg 0x26 = some (2, ⟨.ADDI .a4 .x0 (.int64 5)⟩) :=
        fetchAtOff_c1Head 12 (by decide)
      have hf13 : fetchAtOff c1HeadImg 0x28 = some (4, ⟨.SRLI .a3 .a0 17⟩) :=
        fetchAtOff_c1Head 13 (by decide)
      have hf14 : fetchAtOff c1HeadImg 0x2c = some (4, ⟨.BEQ .a1 .a4 (.int64 760)⟩) :=
        fetchAtOff_c1Head 14 (by decide)
      let rB1 := rA4.set .a2 (cmd <<< 15); let rB2 := rB1.set .a2 (BitVec.ofNat 32 inLen)
      let rB3 := rB2.set .a4 5#32; let rB := rB3.set .a3 (BitVec.ofNat 32 outWords)
      have hE2 : evalAluBlock c1HeadImg 0#32 4 0x20 rA4 =
          some (0x2c, rB, [.fetch 0x20#32 4, .fetch 0x24#32 2, .fetch 0x26#32 2,
            .fetch 0x28#32 4]) := by
        have hi5 : (5 : Int64).toBitVec.setWidth 32 = 5#32 := by decide
        have ha0A4 : rA4.get .a0 = cmd := by
          dsimp only [rA4, rA]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha00
        have ha2B1 : rB1.get .a2 = cmd <<< 15 := RegFile.get_set_same rA4 (by decide) _
        have ha0B3 : rB3.get .a0 = cmd := by
          dsimp only [rB3, rB2, rB1]; rw [RegFile.get_set_of_ne _ (by decide),
            RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact ha0A4
        simp only [evalAluBlock, c1HeadImg_size, show (0x20 : Nat) < 380 by decide,
          show (0x20 + 4 : Nat) < 380 by decide, show (0x20 + 4 + 2 : Nat) < 380 by decide,
          show (0x20 + 4 + 2 + 2 : Nat) < 380 by decide, show (15 : Nat) < 32 by decide,
          show (18 : Nat) < 32 by decide, show (17 : Nat) < 32 by decide, ↓reduceIte,
          hf10, hf11, hf12, hf13, stepFlatOp, ConstExpr.interp!, hi5, RegFile.get_x0,
            BitVec.zero_add,
          ha0A4, show rA4.set .a2 (cmd <<< 15) = rB1 from rfl, ha2B1, hinEq,
          show rB1.set .a2 (BitVec.ofNat 32 inLen) = rB2 from rfl,
          show rB2.set .a4 5#32 = rB3 from rfl, ha0B3, houtEq, List.cons_append, List.nil_append,
            rB]
      have hbeq4F : (rA4.get .a1 == rA4.get .a2) = false := by
        dsimp only [rA4, rA]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
        simp only [beq_eq_false_iff_ne]
        intro h; have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : op < 2 ^ 32)] at hn; omega
      have hrB_sp : rB.get .sp = kStkBase := by
        dsimp only [rB, rB3, rB2, rB1, rA4, rA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide)]; exact hsp0
      have hrBa1 : rB.get .a1 = BitVec.ofNat 32 op := by
        dsimp only [rB, rB3, rB2, rB1, rA4, rA]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      have hrBa2 : rB.get .a2 = BitVec.ofNat 32 inLen := by
        dsimp only [rB, rB3, rB2]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      have hrBa4 : rB.get .a4 = 5#32 := by
        dsimp only [rB, rB3]; rw [RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_same _ (by decide)]
      have hrBa3 : rB.get .a3 = BitVec.ofNat 32 outWords := RegFile.get_set_same _ (by decide) _
      by_cases hop5 : op = 5
      · obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
            ⟨hsp', ha2', hstEq⟩, hfif1, hev1, hfev1⟩ :=
          keccakStream_of_ct_pred (isC1 := true) (pc₁ := kcGetCycPc true)
            (Post := fun rf' stk' =>
              rf'.get .sp = kStkBase ∧ rf'.get .a2 = BitVec.ofNat 32 inLen ∧ stk' = stk)
            hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
              refine eventually_byteStepCT_subimage c1_subImage_head ?_
              rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
              refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE1 ?_
              refine stepReloc_bgeu (by decide) (by rw [c1HeadImg_size]; decide)
                (by rw [c1HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
              dsimp only; rw [hcondGe6]; simp only [Bool.false_eq_true, ↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x18)⟩, _⟩ :
                MachineStateCT 32)
              refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE4 ?_
              refine stepReloc_beq (by decide) (by rw [c1HeadImg_size]; decide)
                (by rw [c1HeadImg_size]; decide) hf9 (fun _ => by decide) ?_
              dsimp only; rw [hbeq4F]; simp only [Bool.false_eq_true, ↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x20)⟩, _⟩ :
                MachineStateCT 32)
              refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE2 ?_
              refine stepReloc_beq (by decide) (by rw [c1HeadImg_size]; decide)
                (by rw [c1HeadImg_size]; decide) hf14 (fun _ => by decide) ?_
              have hbeq : (rB.get .a1 == rB.get .a4) = true := by rw [hrBa1, hrBa4, hop5]; rfl
              dsimp only; rw [hbeq]; simp only [↓reduceIte]
              refine .done _ ⟨rB, stk, dm, _, rfl, rfl, ?_, hlen, ⟨hrB_sp, hrBa2, rfl⟩, hdm⟩
              simp only [List.cons_append, List.nil_append]
              exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_off (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true))
        exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
          hev1, hfev1, by simp [hop5, hpc1, (hregs1 .a2 (by decide)).trans ha2', hstk1, hstEq]⟩
      · let stkM := (stk.set 2 (BitVec.ofNat 32 op)).set 4 (BitVec.ofNat 32 outWords)
        let stkF := stkM.set 1 (BitVec.ofNat 32 (kcRateLanes op))
        obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
            ⟨hsp', ha1', hs1', hstEq⟩, hfif1, hev1, hfev1⟩ :=
          keccakStream_of_ct_pred (isC1 := true) (pc₁ := kcClkStartPc true)
            (Post := fun rf' stk' =>
              rf'.get .sp = kStkBase ∧ rf'.get .a1 = BitVec.ofNat 32 op ∧
              rf'.get .s1 = BitVec.ofNat 32 inLen ∧ stk' = stkF)
            hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
              refine eventually_byteStepCT_subimage c1_subImage_head ?_
              rw [show (0x000e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x0e by decide]
              refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE1 ?_
              refine stepReloc_bgeu (by decide) (by rw [c1HeadImg_size]; decide)
                (by rw [c1HeadImg_size]; decide) hf7 (fun _ => by decide) ?_
              dsimp only; rw [hcondGe6]; simp only [Bool.false_eq_true, ↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x18)⟩, _⟩ :
                MachineStateCT 32)
              refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE4 ?_
              refine stepReloc_beq (by decide) (by rw [c1HeadImg_size]; decide)
                (by rw [c1HeadImg_size]; decide) hf9 (fun _ => by decide) ?_
              dsimp only; rw [hbeq4F]; simp only [Bool.false_eq_true, ↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x20)⟩, _⟩ :
                MachineStateCT 32)
              refine evalAluBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) hE2 ?_
              refine stepReloc_beq (by decide) (by rw [c1HeadImg_size]; decide)
                (by rw [c1HeadImg_size]; decide) hf14 (fun _ => by decide) ?_
              have hbeqF : (rB.get .a1 == rB.get .a4) = false := by
                rw [hrBa1, hrBa4]; simp only [beq_eq_false_iff_ne]
                intro h; have hn := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                  omega : op < 2 ^ 32)] at hn; omega
              dsimp only; rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
              change Eventually _ _ (⟨⟨_, pcOf32 (0#32 + BitVec.ofNat 32 0x30)⟩, _⟩ :
                MachineStateCT 32)
              have hf15 : fetchAtOff c1HeadImg 0x30 = some (4, ⟨.SW .a1 ⟨.sp, .int64 8⟩⟩) :=
                fetchAtOff_c1Head 15 (by decide)
              have hf16 : fetchAtOff c1HeadImg 0x34 = some (2, ⟨.ADD .s1 .x0 .a2⟩) :=
                fetchAtOff_c1Head 16 (by decide)
              have hf17 : fetchAtOff c1HeadImg 0x36 = some (2, ⟨.SW .a3 ⟨.sp, .int64 16⟩⟩) :=
                fetchAtOff_c1Head 17 (by decide)
              have hf18 : fetchAtOff c1HeadImg 0x38 = some (2, ⟨.ADDI .a4 .x0 (.int64 17)⟩) :=
                fetchAtOff_c1Head 18 (by decide)
              have hf19 : fetchAtOff c1HeadImg 0x3a = some (2, ⟨.ADDI .a5 .x0 (.int64 1)⟩) :=
                fetchAtOff_c1Head 19 (by decide)
              let rC1 := rB.set .s1 (BitVec.ofNat 32 inLen)
              let rC2 := rC1.set .a4 17#32; let rC := rC2.set .a5 1#32
              let hHintC : Nat → Operation → FlatHint := fun k _ =>
                match k with | 0 => .stk 2 | 2 => .stk 4 | _ => .none
              have hE3 : evalAutoBlock c1HeadImg 0#32 kStkBase (kcRoBase true) hHintC 5 0 0x30
                  rB stk sharedRodataWords = some (0x3c, rC, stkM,
                    [.fetch 0x30#32 4, .store (kStkBase + 8#32) .W32, .fetch 0x34#32 2,
                     .fetch 0x36#32 2, .store (kStkBase + 16#32) .W32,
                     .fetch 0x38#32 2, .fetch 0x3a#32 2]) := by
                have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
                have hi16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
                have hi17 : (17 : Int64).toBitVec.setWidth 32 = 17#32 := by decide
                have hi1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
                have hspC1 : rC1.get .sp = kStkBase :=
                  (RegFile.get_set_of_ne rB (by decide) _).trans hrB_sp
                have ha3C1 : rC1.get .a3 = BitVec.ofNat 32 outWords :=
                  (RegFile.get_set_of_ne rB (by decide) _).trans hrBa3
                have h8 : (kStkBase + 8#32 == kStkBase + BitVec.ofNat 32 (4 * 2)) = true := by
                  decide
                have h16 : (kStkBase + 16#32 == kStkBase + BitVec.ofNat 32 (4 * 4)) = true := by
                  decide
                simp only [evalAutoBlock, c1HeadImg_size, show (0x30 : Nat) < 380 by decide,
                  show (0x30 + 4 : Nat) < 380 by decide, show (0x30 + 4 + 2 : Nat) < 380 by decide,
                  show (0x30 + 4 + 2 + 2 : Nat) < 380 by decide,
                  show (0x30 + 4 + 2 + 2 + 2 : Nat) < 380 by decide,
                  show (2 : Nat) < 244 by decide, show (4 : Nat) < 244 by decide,
                  hf15, hf16, hf17, hf18, hf19, stepFlatOp, hHintC, MemExpr.eval, ConstExpr.interp!,
                  hi8, hi16, hi17, hi1, hrB_sp, hrBa1, hrBa2, RegFile.get_x0, BitVec.zero_add,
                  show rB.set .s1 (BitVec.ofNat 32 inLen) = rC1 from rfl, hspC1, ha3C1,
                  show rC1.set .a4 17#32 = rC2 from rfl, show rC2.set .a5 1#32 = rC from rfl,
                  h8, h16, hlen, List.length_set, ↓reduceIte, List.cons_append, List.nil_append,
                    stkM]
              refine evalAutoBlock_sound (by decide) (by rw [c1HeadImg_size]; decide) (by decide)
                (by rw [hlen]; decide) (by decide) (by rw [sharedRodataWords_len]; decide)
                hdm hE3 fun dmM hdmM => ?_
              have hrCsp : rC.get .sp = kStkBase := by
                dsimp only [rC, rC2, rC1]; rw [RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide),
                    RegFile.get_set_of_ne _ (by decide)]; exact hrB_sp
              have hrCa1 : rC.get .a1 = BitVec.ofNat 32 op := by
                dsimp only [rC, rC2, rC1]; rw [RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide),
                    RegFile.get_set_of_ne _ (by decide)]; exact hrBa1
              have hrCs1 : rC.get .s1 = BitVec.ofNat 32 inLen := by
                dsimp only [rC, rC2, rC1]; rw [RegFile.get_set_of_ne _ (by decide),
                  RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
              have hrCa4 : rC.get .a4 = 17#32 := by
                dsimp only [rC, rC2]
                rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
              have hrCa5 : rC.get .a5 = 1#32 := RegFile.get_set_same _ (by decide) _
              have hsfPre : KeccakLeakSafe true ([] ++
                  [.fetch 0x0e#32 2, .fetch 0x10#32 4] ++
                  [.fetch (0#32 + 0x14#32) 4, .branch false] ++
                  [.fetch 0x18#32 4] ++
                  [.fetch (0#32 + 0x1c#32) 4, .branch false] ++
                  [.fetch 0x20#32 4, .fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4] ++
                  [.fetch (0#32 + 0x2c#32) 4, .branch false] ++
                  [.fetch 0x30#32 4, .store (kStkBase + 8#32) .W32, .fetch 0x34#32 2,
                   .fetch 0x36#32 2, .store (kStkBase + 16#32) .W32,
                   .fetch 0x38#32 2, .fetch 0x3a#32 2]) := by
                simp only [List.cons_append, List.nil_append, BitVec.zero_add]
                exact keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_off (by decide) <|
                    keccakLeakSafe_cons_other (by simp) (by simp) <|
                  keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) <|
                  keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_off (by decide) <|
                    keccakLeakSafe_cons_other (by simp) (by simp) <|
                  keccakLeakSafe_cons_off (by decide) <|
                    keccakLeakSafe_cons_store (by decide) (by decide) <|
                  keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_store (by decide) (by decide) <|
                  keccakLeakSafe_cons_off (by decide) <| keccakLeakSafe_cons_off (by decide)
                    (keccakLeakSafe_nil true)
              exact c1_rate_select_ct (by simp [stkM, hlen]) (by omega) hsfPre hrCsp hrCa1 hrCs1
                hrCa4 hrCa5 hdmM)
        exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, (hregs1 .sp (by decide)).trans hsp', him1, hfif1,
          hev1, hfev1, by
            simp [hge6, hop4, hop5, hpc1, (hregs1 .a1 (by decide)).trans ha1',
              (hregs1 .s1 (by decide)).trans hs1', hstk1, hstEq, stkF, stkM]⟩

/-- Unified Core 0 & Core 1 command dispatch (`0x000e` → halt / `OP_GET_CYC` / `clkStart`). -/
theorem keccak_dispatch_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {cmd : BitVec 32} (hlen : stk.length = 244)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none) (hpc : core₀.pc = 0x000e#32)
    (hsp : core₀.regs.get .sp = kStkBase) (ha0 : core₀.regs.get .a0 = cmd)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let op := (cmd &&& 7#32).toNat
    let inLen := ((cmd <<< 15) >>> 18).toNat
    let outWords := (cmd >>> 17).toNat
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧ sh₁.fifoEvents = sh₀.fifoEvents ∧
      (if op ≥ 6 ∨ (isC1 = true ∧ op = 4) then
        core₁.pc = kcHaltBase isC1 ∧ readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk
       else if op = 5 then
        core₁.pc = kcGetCycPc isC1 ∧ core₁.regs.get .a2 = BitVec.ofNat 32 inLen ∧
        readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk
       else
        core₁.pc = kcClkStartPc isC1 ∧ core₁.regs.get .a1 = BitVec.ofNat 32 op ∧
        core₁.regs.get .s1 = BitVec.ofNat 32 inLen ∧
        readBioWords (kcCid isC1) sh₁ kStkBase 244 =
          ((stk.set 2 (BitVec.ofNat 32 op)).set 4 (BitVec.ofNat 32 outWords)).set 1
            (BitVec.ofNat 32 (kcRateLanes op))) := by
  cases isC1
  · simpa using keccak_dispatch_c0_exec hlen hnt hnp hpc hsp ha0 him₀ hstk
  · simpa using keccak_dispatch_c1_exec hlen hnt hnp hpc hsp ha0 him₀ hstk

/-! ## 4. Halt + Secret Scrub (`kcHaltBase` → Trapped at `kcHaltTrapPc`) & `SampleNTT` Lift -/

/-- Execute `.L_cmd_halt` + `.word 0` halt trap on Core 0 or Core 1: scrubs `K_SEED_BUF`
(`stk[235..242]`) and all 12 secret GPRs (`x5..x15, x26`) to `0`, then traps cleanly at
`kcHaltTrapPc isC1`. -/
theorem keccak_haltScrub_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} (hlen : stk.length = 244)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcHaltBase isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    ∃ core₁ sh₁ ops pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] ops pcs ∧
      core₁.trapped = true ∧ core₁.pc = kcHaltTrapPc isC1 ∧
      (∀ r ∈ [Reg.t0, .t1, .t2, .s0, .s1, .a0, .a1, .a2, .a3, .a4, .a5], core₁.regs.get r = 0#32) ∧
      core₁.gpioMask = 0#32 ∧
      SeedBufScrubbed (readBioWords (kcCid isC1) sh₁ kStkBase 244) ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hsp0 : core₀.toScratchRegFile.get .sp = kStkBase :=
    (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have htrapEq : kcHaltBase isC1 + 0x028#32 = kcHaltTrapPc isC1 := by cases isC1 <;> decide
  obtain ⟨c1, sh1, rf', stk', pcs1, hStr1, hnt1, hnp1, hpc1, hregs1, hgpio1, _, him1, hstk1, _,
      ⟨hscGpr, hscSeed⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcHaltTrapPc isC1)
      (Post := fun rf' stk' => SecretGprsScrubbed rf' ∧ SeedBufScrubbed stk')
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        refine eventually_byteStepCT_subimage (kc_subImage_halt isC1) ?_
        rw [show pcOf32 (kcHaltBase isC1) = pcOf32 (kcHaltBase isC1 + 0#32) by simp]
        refine cmdHalt_ct (subrBase := kcHaltBase isC1) (roBase := kcRoBase isC1)
          (by cases isC1 <;> decide) (by cases isC1 <;> decide)
          (by cases isC1 <;> decide) (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide)
          hsp0 hlen hdm (fun dm' rf' Δ hdm' ⟨hS, hG, hΔ⟩ => ?_)
        rw [htrapEq, List.nil_append, hΔ]
        exact .done _ ⟨rf', zeroStkRange stk 235 8, dm', cmdHaltLeak (kcHaltBase isC1),
          rfl, rfl, keccakLeakSafe_cmdHalt isC1, by rw [zeroStkRange_length, hlen],
          ⟨hG, hS⟩, hdm'⟩)
  have hTrap := keccakStream_haltTrap hnt1 hnp1 hpc1 him1
  refine ⟨{ c1 with trapped := true }, sh1, _, _, hStr1.trans hTrap, rfl, hpc1, ?_,
    hgpio1.trans hscGpr.2.2.2.2.2.2.2.2.2.2.2, by rw [hstk1]; exact hscSeed, him1,
    hfif1, hev1, hfev1⟩
  intro r hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hregs1 .t0 (by decide)).trans hscGpr.1
  · exact (hregs1 .t1 (by decide)).trans hscGpr.2.1
  · exact (hregs1 .t2 (by decide)).trans hscGpr.2.2.1
  · exact (hregs1 .s0 (by decide)).trans hscGpr.2.2.2.1
  · exact (hregs1 .s1 (by decide)).trans hscGpr.2.2.2.2.1
  · exact (hregs1 .a0 (by decide)).trans hscGpr.2.2.2.2.2.1
  · exact (hregs1 .a1 (by decide)).trans hscGpr.2.2.2.2.2.2.1
  · exact (hregs1 .a2 (by decide)).trans hscGpr.2.2.2.2.2.2.2.1
  · exact (hregs1 .a3 (by decide)).trans hscGpr.2.2.2.2.2.2.2.2.1
  · exact (hregs1 .a4 (by decide)).trans hscGpr.2.2.2.2.2.2.2.2.2.1
  · exact (hregs1 .a5 (by decide)).trans hscGpr.2.2.2.2.2.2.2.2.2.2.1

/-- Lift `sampNtt_ct` directly into `KeccakStreamExec` (`kcAuxBase isC1` → `kcFlushBase isC1`)
for both Core 0 and Core 1. -/
theorem keccak_sampNtt_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {st0 : KeccakState} {maxBlocks : Nat} {poly : Poly}
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcAuxBase isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk)
    (hbuf : HasBiBuf stk 8 (encodeCompState st0))
    (hsamp : sampleNTTScan (keccakSqueezeAux 168 maxBlocks (keccakF1600 st0)) [] = some poly) :
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcFlushBase isC1 ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hlen' : stk'.length = 244,
        stk'[0]'(by rw [hlen']; omega) = stk[0]'(by rw [hbuf.stkLen]; omega) ∧
        stk'[4]'(by rw [hlen']; omega) = 128#32 ∧
        stk'[7]'(by rw [hlen']; omega) = stk[7]'(by rw [hbuf.stkLen]; omega) ∧
        (∀ k (hk : k < 128), stk'[115 + k]'(by rw [hlen']; omega) =
          (packPolyU16 poly)[k]'(by rw [packPolyU16_length]; exact hk)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  have hsp0 : core₀.toScratchRegFile.get .sp = kStkBase :=
    (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  have hcoreEq : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
  have hroEq : kcAuxBase isC1 + 0x1e8#32 + 0x6e8#32 = kcRoBase isC1 := by cases isC1 <;> decide
  have hflEq : kcAuxBase isC1 + 0x168#32 = kcFlushBase isC1 := by cases isC1 <;> decide
  obtain ⟨c1, sh1, rf', stk', pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, hlen',
      ⟨hsp', h0', h4', h7', hpack'⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcFlushBase isC1)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧
        stk'.getD 0 0#32 = stk[0]'(by rw [hbuf.stkLen]; omega) ∧
        stk'.getD 4 0#32 = 128#32 ∧
        stk'.getD 7 0#32 = stk[7]'(by rw [hbuf.stkLen]; omega) ∧
        ∀ k (hk : k < 128), stk'.getD (115 + k) 0#32 =
          (packPolyU16 poly)[k]'(by rw [packPolyU16_length]; exact hk))
      hbuf.stkLen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        rw [← hroEq] at hdm
        refine sampNtt_ct (kc_subImage_aux isC1) (hcoreEq.symm ▸ kc_subImage_core isC1)
          (by cases isC1 <;> decide) (by cases isC1 <;> decide) hsp0 hbuf hsamp hdm
          fun rf' stk' dm' Δ hokΔ hlenS hspS h0S h4S h7S hpackS hdmS => ?_
        rw [hflEq, List.nil_append]
        rw [hroEq] at hdmS
        exact .done _ ⟨rf', stk', dm', Δ, rfl, rfl, keccakLeakSafe_of_auxCore hokΔ, hlenS,
          ⟨hspS, by simp [List.getD_eq_getElem?_getD, hlenS, h0S],
            by simp [List.getD_eq_getElem?_getD, hlenS, h4S],
            by simp [List.getD_eq_getElem?_getD, hlenS, h7S],
            fun k hk => by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenS]; omega),
                Option.getD_some]; exact hpackS k hk⟩, hdmS⟩)
  refine ⟨c1, sh1, stk', pcs, hStr, hnt1, hnp1, hpc1, (hregs1 .sp (by decide)).trans hsp', him1,
    hstk1, hlen', ?_, ?_, ?_, ?_, hfif1, hev1, hfev1⟩
  · simpa [List.getD_eq_getElem?_getD, hlen'] using h0'
  · simpa [List.getD_eq_getElem?_getD, hlen'] using h4'
  · simpa [List.getD_eq_getElem?_getD, hlen'] using h7'
  · intro k hk
    have hk' := hpack' k hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen']; omega),
      Option.getD_some] at hk'

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
