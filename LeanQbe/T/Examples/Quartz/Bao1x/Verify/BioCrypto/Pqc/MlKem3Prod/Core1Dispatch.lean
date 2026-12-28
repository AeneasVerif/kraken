/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core1Math
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Boot Prologue, Hardened 16-Slot Dispatch, Barriers & SPSC Ring Commands (`Core1Dispatch`)

Verified directly on the real linked BaoWeb ML-KEM-768 production binaries
`k4_mlkem3_768_prod_c1` (`Core 1`, `cid = 1`, `FIFO = x17`, `0 x19`) and
`k4_mlkem3_768_prod_c2` (`Core 2`, `cid = 2`, `FIFO = x18`, `0 x19`) via `BioKrakenKit v2`:

1. **Boot Prologue (`0x00 → 0x20`):** proves `CoreResetReady` → `MlKemCoreInv` (`phase = 0`,
   `sp = 0xbc0`, `gp = 3329`, `tp = 0x6ba8f301`, `s0 = roBase`, `s1 = 0xffff`) on Core 1 & 2.
2. **Hardened Bounds-Checked Dispatch (`.L_cmd_loop` `0x20`, `MLKEM-17-H01`/`MLKEM-20-M01`/`I03`):**
   proves `c.andi x10, 15` + signed `lh` table lookup for ALL `rawCmd : BitVec 32`, and
   fail-closed `.L_cmd_halt` (`a3 := 0`, `0x0000` trap) on every halt/unused slot (`0, 6, 15`).
3. **`.L_wait_fifo_empty` & `.L_do_barrier` (with exact blocking lemmas):**
   Core 1 (`ev[26]`, 1-phase `set 1<<<p → wait 4<<<p`) and Core 2 (`ev[28]`,
   `wait 1<<<p → set 2<<<p → wait 4<<<p`).
4. **CMD 1 (`barrier`), CMD 2/3 (`timer`), CMD 12 (`v_finalize` noop), CMD 5 (`rotate_vec`
   per-word depth-1 systolic ring), and CMD 11 (`ring_sum_intt3` per-word acyclic DAG).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Math

@[expose] public section

/-! ## 1. Exact Command Target Tables & Image Sub-Slice Helpers -/

/-- Exact 16-slot jump-table target PC for `k4_mlkem3_768_prod_c1` (`Core 1`). -/
def c1CmdTarget (s : Fin 16) : BitVec 32 :=
  match s.val with
  | 0 => 0x044#32 | 1 => 0x69c#32 | 2 => 0x6a4#32 | 3 => 0x6a8#32
  | 4 => 0x6ac#32 | 5 => 0x704#32 | 6 => 0x044#32 | 7 => 0x728#32
  | 8 => 0x7ac#32 | 9 => 0x844#32 | 10 => 0x880#32 | 11 => 0x898#32
  | 12 => 0x8bc#32 | 13 => 0x8c0#32 | 14 => 0x940#32 | _ => 0x044#32

/-- Exact 16-slot jump-table target PC for `k4_mlkem3_768_prod_c2` (`Core 2`). -/
def c2CmdTarget (s : Fin 16) : BitVec 32 :=
  match s.val with
  | 0 => 0x044#32 | 1 => 0x6b4#32 | 2 => 0x6bc#32 | 3 => 0x6c0#32
  | 4 => 0x6c4#32 | 5 => 0x71c#32 | 6 => 0x044#32 | 7 => 0x740#32
  | 8 => 0x7c4#32 | 9 => 0x85c#32 | 10 => 0x898#32 | 11 => 0x8b0#32
  | 12 => 0x8f4#32 | 13 => 0x8f8#32 | 14 => 0x978#32 | _ => 0x044#32

/-- Exact 16-bit halfword stored in `.L_cmd_jtbl[slot]` (`rodataWords[76..83]`). -/
def imgJtblEntry (img : BioCryptoImage) (slot : Fin 16) : BitVec 16 :=
  let w := img.rodataWords.getD (76 + slot.val / 2) 0#32
  if slot.val % 2 = 0 then w.extractLsb' 0 16 else w.extractLsb' 16 16

theorem c1_jtbl_exact :
    ∀ s : Fin 16,
      0x44#32 + (imgJtblEntry k4_mlkem3_768_prod_c1 s).signExtend 32 = c1CmdTarget s := by
  decide

theorem c2_jtbl_exact :
    ∀ s : Fin 16,
      0x44#32 + (imgJtblEntry k4_mlkem3_768_prod_c2 s).signExtend 32 = c2CmdTarget s := by
  decide

/-- Lightweight `BioKrakenRelScratch` constructor on empty `dmem = ∅` (for register-only spans). -/
theorem mkRel_empty {cid : CoreId} {img : BioCryptoImage} {core : BioCoreState}
    {sh : BioSharedState}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hev : core.pc.getLsbD 0 = false)
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hfit : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024) :
    BioKrakenRelScratch cid (imgTextBytes img) 0#32 core sh
      ⟨{ regs := core.toScratchRegFile, dmem := ∅, csrs := {} },
       Int64.ofBitVec (core.pc.zeroExtend 64)⟩ :=
  ⟨⟨hnt, hnp, hev, rfl, fun r hr => core.toScratchRegFile_get_lt16 hr,
    fun _ _ h => by simp [Std.ExtHashMap.get?_eq_getElem?] at h,
    fun _ h => absurd h (by simp), imemMatchesImage_codeMatches him hfit,
    fun _ h => absurd h (by simp)⟩,
   core.toScratchRegFile_get_x26, core.toScratchRegFile_get_x27⟩

/-- Lightweight `BioKrakenRelScratch` constructor on a single aligned word region
`[base, base + 4 * n) ⊆ [textBytes, 0x1000)`. -/
theorem mkRel_words {cid : CoreId} {img : BioCryptoImage} {core : BioCoreState}
    {sh : BioSharedState} {base : BitVec 32} {n : Nat}
    (hnt : core.trapped = false) (hnp : core.pendingWb = none)
    (hev : core.pc.getLsbD 0 = false)
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (hfitImg : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024)
    (hal : base.toNat % 4 = 0) (hhi : base.toNat + 4 * n ≤ 0x1000)
    (hlo : (imgTextBytes img).size ≤ base.toNat) :
    let dm := (words32ToBytes (readBioWords cid sh base n)).At base
    BioKrakenRelScratch cid (imgTextBytes img) 0#32 core sh
      ⟨{ regs := core.toScratchRegFile, dmem := dm, csrs := {} },
       Int64.ofBitVec (core.pc.zeroExtend 64)⟩ := by
  dsimp only
  refine ⟨⟨hnt, hnp, hev, rfl, fun r hr => core.toScratchRegFile_get_lt16 hr,
    bioMemAgrees_of_readBioWords cid sh base n hal hhi,
    bioLocalSramDom_implies_noAliasDom
      (bioLocalSramDom_words _ base (by rw [readBioWords_length]; exact hhi)),
    imemMatchesImage_codeMatches him hfitImg, fun a ha => ?_⟩,
   core.toScratchRegFile_get_x26, core.toScratchRegFile_get_x27⟩
  rw [_root_.mem_At_iff, words32ToBytes_length, readBioWords_length] at ha
  rcases ha with ⟨i, hi, rfl⟩
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, BitVec.toNat_add]
  omega

private theorem readBioWords_add (cid : CoreId) (sh : BioSharedState) (b : BitVec 32)
    (n₁ n₂ : Nat) (_hhi : b.toNat + 4 * (n₁ + n₂) ≤ 0x1000) :
    readBioWords cid sh b (n₁ + n₂) =
      readBioWords cid sh b n₁ ++ readBioWords cid sh (b + BitVec.ofNat 32 (4 * n₁)) n₂ := by
  apply List.ext_getElem
  · simp [readBioWords_length]
  · intro i h1 h2
    rw [readBioWords_length] at h1
    rw [readBioWords_getElem cid sh b h1]
    by_cases hlt : i < n₁
    · rw [List.getElem_append_left (by rw [readBioWords_length]; exact hlt),
        readBioWords_getElem cid sh b hlt]
    · rw [List.getElem_append_right (by rw [readBioWords_length]; omega)]
      simp only [readBioWords_length]
      rw [readBioWords_getElem cid sh _ (by omega)]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- Extract `BioCoreState.regs.get r` from `BioKrakenRelScratch` for any `r < 16`. -/
theorem rel_reg_eq {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch cid img baseAddr c sh ks) {r : Reg} (hr : r.toNat < 16) :
    c.regs.get r = ks.data.regs.get r := (hrel.regsEq r hr).symm

/-- Extract `BioCoreState.pc` from `BioKrakenRelScratch` when
`ks.pc = Int64.ofBitVec (p.zeroExtend 64)`. -/
theorem rel_pc_eq {cid : CoreId} {img : ByteArray} {baseAddr : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {ks : MachineState 32} {p : BitVec 32}
    (hrel : BioKrakenRelScratch cid img baseAddr c sh ks)
    (hpc : ks.pc = Int64.ofBitVec (p.zeroExtend 64)) : c.pc = p := by
  have h := hrel.pcEq.symm.trans hpc
  have h32 := congrArg (fun x : Int64 => x.toBitVec.setWidth 32) h
  have hs : ∀ a : BitVec 32, (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a :=
    fun a => by wnf_omega
  rwa [hs, hs] at h32

/-! ## 2. Boot Prologue (`_start` `0x00 → 0x20`) for Core 1 & Core 2 -/

private def c1BootSubr : ByteArray := ByteArray.mk #[
  0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xbc, 0x17, 0x14, 0x00, 0x00,
  0x13, 0x04, 0x84, 0x94, 0x83, 0x21, 0x04, 0x00, 0x03, 0x22, 0x44, 0x00,
  0xc1, 0x64, 0xfd, 0x14, 0x02, 0xc0, 0x02, 0xc2
]

private def c2BootSubr : ByteArray := ByteArray.mk #[
  0x37, 0x11, 0x00, 0x00, 0x13, 0x01, 0x01, 0xbc, 0x17, 0x14, 0x00, 0x00,
  0x13, 0x04, 0x04, 0x98, 0x83, 0x21, 0x04, 0x00, 0x03, 0x22, 0x44, 0x00,
  0xc1, 0x64, 0xfd, 0x14, 0x02, 0xc0, 0x02, 0xc2
]

private theorem c1BootSubr_sub : SubImageAt c1TextBytes c1BootSubr 0#32 0#32 :=
  subImageAt_of_chunks (by rw [c1_textHalfwords_len]) (by rw [c1_textHalfwords_len]; decide)
    (by decide) (by decide) (by rw [c1_textHalfwords_len]; decide) (by decide)

private theorem c2BootSubr_sub : SubImageAt c2TextBytes c2BootSubr 0#32 0#32 :=
  subImageAt_of_chunks (by rw [c2_textHalfwords_len]) (by rw [c2_textHalfwords_len]; decide)
    (by decide) (by decide) (by rw [c2_textHalfwords_len]; decide) (by decide)

/-- Fixed 10-step boot PC trace (`0x00..0x20`, identical on Core 1 and Core 2). -/
def bootPcs : List (BitVec 32) :=
  [0x00#32, 0x04#32, 0x08#32, 0x0c#32, 0x10#32, 0x14#32, 0x18#32, 0x1a#32, 0x1c#32, 0x1e#32]

private theorem c1Boot_pure :
    ∀ pc ∈ bootPcs, checkBioImageOffsetScratch c1BootSubr pc.toNat = true := by
  intro pc hpc
  simp only [bootPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem c2Boot_pure :
    ∀ pc ∈ bootPcs, checkBioImageOffsetScratch c2BootSubr pc.toNat = true := by
  intro pc hpc
  simp only [bootPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact byte-level equality between `VexPerspective.u32ToLEBytes` and `Kraken.UInt32.toBytes`. -/
theorem u32ToLEBytes_eq_toBytes (x : BitVec 32) :
    u32ToLEBytes x = (UInt32.ofBitVec x).toBytes := by
  have hrec := Int.toBytes_ofBytes_all (u32ToLEBytes x)
  have hlen : (u32ToLEBytes x).length = 4 := rfl
  have hof : Int.ofBytes (u32ToLEBytes x) = (x.toNat : Int) := by
    unfold u32ToLEBytes Int.ofBytes
    simp only [List.foldr_cons, List.foldr_nil, UInt8.toNat_ofBitVec,
      BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have hx := x.isLt
    omega
  have htake : x.toInt.take 32 = (x.toNat : Int) := by
    have hlt := x.isLt
    unfold Int.take
    rw [BitVec.toInt_eq_toNat_bmod]
    have hb :
        (x.toNat : Int).bmod (2 ^ 32) % (2 : Int) ^ 32 = (x.toNat : Int) % (2 : Int) ^ 32 := by
      rw [Int.bmod_def]; split <;> simp
    rw [hb, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
  rw [hlen, hof] at hrec
  unfold UInt32.toBytes
  rw [show (UInt32.ofBitVec x).toBitVec = x from rfl, ← Int.toBytes_emod 4 x.toInt,
    show 8 * 4 = 32 from rfl, htake, hrec]

theorem words32At_cons (w : BitVec 32) (ws : List (BitVec 32)) (addr : BitVec 32)
    (hfit : 4 + 4 * ws.length ≤ 2 ^ 32) :
    Eq ((words32ToBytes (w :: ws)).At addr) =
      Eq ((UInt32.ofBitVec w).At addr) ⋆ Eq ((words32ToBytes ws).At (addr + 4#32)) := by
  change Eq ((u32ToLEBytes w ++ words32ToBytes ws).At addr) = _
  unfold UInt32.At
  rw [u32ToLEBytes_eq_toBytes w,
    Mem.At_append_sep _ _ addr (by simp [UInt32.toBytes_length, words32ToBytes_length, hfit]),
    UInt32.toBytes_length]

theorem words32At_singleton (w : BitVec 32) (addr : BitVec 32) :
    Eq ((words32ToBytes [w]).At addr) = Eq ((UInt32.ofBitVec w).At addr) := by
  simp [words32ToBytes, UInt32.At, u32ToLEBytes_eq_toBytes]

theorem words32At_pair (a b addr : BitVec 32) :
    Eq ((words32ToBytes [a, b]).At addr) =
      Eq ((UInt32.ofBitVec a).At addr) ⋆ Eq ((UInt32.ofBitVec b).At (addr + 4#32)) := by
  rw [words32At_cons a [b] addr (by simp), words32At_singleton]

private theorem isAligned_w32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  rw [isAligned_iff_mod]; exact h

private theorem isAligned_w16_of_mod2 {a : BitVec 32} (h : a.toNat % 2 = 0) :
    isAligned .W16 a = true := by
  rw [isAligned_iff_mod]; exact h

private def BootFetches (subr : ByteArray) (auipcImm addiImm : Int64) : Prop :=
  fetchDecode Config.rv32imc subr 0#32 0x00 = some (4, ⟨.LUI .x2 (.int64 1)⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x04 = some (4, ⟨.ADDI .x2 .x2 (.int64 (-1088))⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x08 = some (4, ⟨.AUIPC .x8 (.int64 auipcImm)⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x0c = some (4, ⟨.ADDI .x8 .x8 (.int64 addiImm)⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x10 = some (4, ⟨.LW .x3 ⟨.x8, .int64 0⟩⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x14 = some (4, ⟨.LW .x4 ⟨.x8, .int64 4⟩⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x18 = some (2, ⟨.LUI .x9 (.int64 16)⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x1a = some (2, ⟨.ADDI .x9 .x9 (.int64 (-1))⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x1c = some (2, ⟨.SW .x0 ⟨.x2, .int64 0⟩⟩) ∧
  fetchDecode Config.rv32imc subr 0#32 0x1e = some (2, ⟨.SW .x0 ⟨.x2, .int64 4⟩⟩)

private theorem c1Boot_fetches : BootFetches c1BootSubr 1 (-1720) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c2Boot_fetches : BootFetches c2BootSubr 1 (-1664) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem boot_core_exec {cid : CoreId} {img : BioCryptoImage} {subr : ByteArray}
    {roBase : BitVec 32} {auipcImm addiImm : Int64}
    {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hsub : SubImageAt (imgTextBytes img) subr 0#32 0#32)
    (hf : BootFetches subr auipcImm addiImm)
    (hpure : ∀ pc ∈ bootPcs, checkBioImageOffsetScratch subr pc.toNat = true)
    (hroEq : (0x08#32 + (auipcImm.toBitVec.setWidth 32 <<< 12)) + addiImm.toBitVec.setWidth 32 =
      roBase)
    (hroNat : img.rodataBase = roBase.toNat)
    (hroBaseEq : img.rodataBase = 4 * (packHalfwordsToWords32 img.textHalfwords).length)
    (hroLen : img.rodataWords.length = 84)
    (hroFit : roBase.toNat + 4 * 84 ≤ 0x1000)
    (hroQ : img.rodataWords.getD 0 0#32 = 3329#32)
    (hroQinv : img.rodataWords.getD 1 0#32 = mlkemQInv32Bv)
    (htxtSz : (imgTextBytes img).size = roBase.toNat)
    (hroBelowSp : roBase.toNat + 8 ≤ spInit.toNat)
    (hImemLen : (imemWordsOfImage img).length * 4 ≤ spInit.toNat)
    (hroAl : roBase.toNat % 4 = 0)
    (hfitImg : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024)
    (hrst : CoreResetReady c₀)
    (him : ImemMatchesImage (sh₀.imems.get cid) img) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 10 →
        CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] bootPcs) ∧
      MlKemCoreInv cid img roBase c₁ sh₁ 0
        (readBioWords cid sh₀ polyABase 128) (readBioWords cid sh₀ vecBufBase 128) := by
  have hroRead :=
    (imemMatchesImage_rodata_agrees him hroBaseEq (by rw [hroNat, hroLen]; exact hroFit)).1
  have hroBaseBv : BitVec.ofNat 32 img.rodataBase = roBase := by
    apply BitVec.eq_of_toNat_eq; simp [hroNat]
  rw [hroBaseBv, hroLen] at hroRead
  have hread2 : readBioWords cid sh₀ roBase 2 = [3329#32, mlkemQInv32Bv] := by
    have hget : ∀ k < 2, bioReadWord32 cid sh₀ (roBase + BitVec.ofNat 32 (4 * k)) =
        img.rodataWords.getD k 0#32 := fun k hk => by
      have h1 := congrArg (fun xs => xs.getD k 0#32) hroRead
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [readBioWords_length]; omega),
        Option.getD_some, readBioWords_getElem cid sh₀ roBase (by omega)] at h1
      exact h1
    have h0 := hget 0 (by decide)
    have h1 := hget 1 (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero, hroQ] at h0
    simp only [Nat.mul_one, hroQinv] at h1
    simp [readBioWords, List.range_succ, h0, h1]
  let nPre := (spInit.toNat - roBase.toNat) / 4
  let nGap := nPre - 2
  let nTot := nPre + 2
  have hspNat : spInit.toNat = 0xbc0 := rfl
  have hnPre : roBase.toNat + 4 * nPre = spInit.toNat := by omega
  have hroGapAddr : roBase + BitVec.ofNat 32 (4 * 2) = roBase + 8#32 := rfl
  have hroSpAddr : roBase + BitVec.ofNat 32 (4 * nPre) = spInit := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hrel0 := mkRel_words (cid := cid) (img := img) (core := c₀) (sh := sh₀)
    (base := roBase) (n := nTot) hrst.2.1 hrst.2.2.1 (by rw [hrst.1]; rfl) him hfitImg
    hroAl (by omega) (by omega)
  rw [hrst.1] at hrel0
  have hs0len : (readBioWords cid sh₀ spInit 2).length = 2 := readBioWords_length ..
  obtain ⟨sp0, sp1, hspEq⟩ : ∃ sp0 sp1, readBioWords cid sh₀ spInit 2 = [sp0, sp1] := by
    cases h : readBioWords cid sh₀ spInit 2 with
    | nil => simp [h] at hs0len
    | cons a rest =>
      cases rest with
      | nil => simp [h] at hs0len
      | cons b tail =>
        cases tail with
        | nil => exact ⟨a, b, rfl⟩
        | cons _ _ => simp [h] at hs0len
  let dm0 := (words32ToBytes (readBioWords cid sh₀ roBase nTot)).At roBase
  let gapMem := (words32ToBytes (readBioWords cid sh₀ (roBase + 8#32) nGap)).At (roBase + 8#32)
  have hsepInit : dm0 =⋆
      Eq ((UInt32.ofBitVec 3329#32).At roBase) ⋆
      Eq ((UInt32.ofBitVec mlkemQInv32Bv).At (roBase + 4#32)) ⋆
      Eq ((UInt32.ofBitVec sp0).At spInit) ⋆
      Eq ((UInt32.ofBitVec sp1).At (spInit + 4#32)) ⋆
      Eq gapMem := by
    have hsplit1 : readBioWords cid sh₀ roBase nTot =
        readBioWords cid sh₀ roBase nPre ++ readBioWords cid sh₀ spInit 2 := by
      have h := readBioWords_add cid sh₀ roBase nPre 2 (by omega)
      rwa [hroSpAddr] at h
    have hsplit2 : readBioWords cid sh₀ roBase nPre =
        readBioWords cid sh₀ roBase 2 ++ readBioWords cid sh₀ (roBase + 8#32) nGap := by
      have h := readBioWords_add cid sh₀ roBase 2 nGap (by omega)
      rw [show 2 + nGap = nPre by omega, hroGapAddr] at h
      exact h
    have hlenPre : (words32ToBytes (readBioWords cid sh₀ roBase nPre)).length = 4 * nPre := by
      rw [words32ToBytes_length, readBioWords_length]
    have hlenRo2 : (words32ToBytes (readBioWords cid sh₀ roBase 2)).length = 8 := by
      rw [words32ToBytes_length, readBioWords_length]
    have hlenGap :
        (words32ToBytes (readBioWords cid sh₀ (roBase + 8#32) nGap)).length = 4 * nGap := by
      rw [words32ToBytes_length, readBioWords_length]
    have hlenSp2 : (words32ToBytes (readBioWords cid sh₀ spInit 2)).length = 8 := by
      rw [words32ToBytes_length, readBioWords_length]
    have h1 := Mem.At_append_sep
      (words32ToBytes (readBioWords cid sh₀ roBase nPre))
      (words32ToBytes (readBioWords cid sh₀ spInit 2)) roBase (by omega)
    rw [hlenPre, hroSpAddr] at h1
    have h2 := Mem.At_append_sep
      (words32ToBytes (readBioWords cid sh₀ roBase 2))
      (words32ToBytes (readBioWords cid sh₀ (roBase + 8#32) nGap)) roBase (by omega)
    rw [hlenRo2, show roBase + BitVec.ofNat 32 8 = roBase + 8#32 from rfl] at h2
    have h0 : dm0 =⋆
        Eq ((words32ToBytes (readBioWords cid sh₀ roBase nPre)).At roBase) ⋆
        Eq ((words32ToBytes (readBioWords cid sh₀ spInit 2)).At spInit) := by
      dsimp only [dm0]
      rw [hsplit1, words32ToBytes_append]
      exact (congrFun h1 _).mp rfl
    rw [hsplit2, words32ToBytes_append, h2, hread2, hspEq, words32At_pair, words32At_pair] at h0
    dsimp only [gapMem]
    simp only [Std.ExtHashMap.sep_assoc] at h0 ⊢
    rw [Std.ExtHashMap.sep_comm (Eq ((words32ToBytes _).At (roBase + 8#32))),
      ← Std.ExtHashMap.sep_assoc] at h0
    simpa only [Std.ExtHashMap.sep_assoc] using h0
  let bootLeak : LeakTrace 32 :=
    [ .fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4,
      .fetch 0x10#32 4, .load roBase .W32, .fetch 0x14#32 4, .load (roBase + 4#32) .W32,
      .fetch 0x18#32 2, .fetch 0x1a#32 2, .fetch 0x1c#32 2, .store spInit .W32,
      .fetch 0x1e#32 2, .store (spInit + 4#32) .W32 ]
  have hroAl4 : isAligned .W32 (roBase + 4#32) = true := isAligned_w32_of_mod4 (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold spInit at hroBelowSp; omega)
  have hadd0 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 0) = a := fun a => by
    change a + 0#32 = a; exact BitVec.add_zero a
  have hadd4 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 4) = a + 4#32 := fun _ => rfl
  have hx2 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12) +
      BitVec.setWidth 32 (Int64.toBitVec (-1088)) = spInit := by decide
  have hx9 : BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 16) <<< 12) +
      BitVec.setWidth 32 (Int64.toBitVec (-1)) = mlkemMask16Bv := by decide
  have hx8 : (BitVec.setWidth 32 (Int64.toBitVec 8) +
      BitVec.signExtend 32 (BitVec.setWidth 32 auipcImm.toBitVec <<< 12)) +
      BitVec.setWidth 32 addiImm.toBitVec = roBase := by
    simpa [BitVec.signExtend_eq] using hroEq
  have hEv : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr 0#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((0x20#32).zeroExtend 64) ∧
        (st.ms.data.regs.get .x2 = spInit ∧ st.ms.data.regs.get .x3 = 3329#32 ∧
         st.ms.data.regs.get .x4 = mlkemQInv32Bv ∧ st.ms.data.regs.get .x8 = roBase ∧
         st.ms.data.regs.get .x9 = mlkemMask16Bv ∧
         st.ms.data.dmem =⋆
           Eq ((UInt32.ofBitVec 3329#32).At roBase) ⋆
           Eq ((UInt32.ofBitVec mlkemQInv32Bv).At (roBase + 4#32)) ⋆
           Eq ((words32ToBytes [0#32, 0#32]).At spInit) ⋆
           Eq gapMem) ∧
        st.leak = [] ++ bootLeak)
      ⟨⟨{ regs := c₀.toScratchRegFile, dmem := dm0, csrs := {} },
        Int64.ofBitVec ((0#32).zeroExtend 64)⟩, []⟩ := by
    rcases hf with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
    generalize c₀.toScratchRegFile = rf0
    rcases rf0 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
      x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
    change Eventually _ _ (⟨⟨_, 0x00⟩, []⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f0 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x04⟩, [.fetch 0x00#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f1 ?_; kstep_bct_norm
    rw [hx2]
    change Eventually _ _ (⟨⟨_, 0x08⟩, [.fetch 0x00#32 4, .fetch 0x04#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f2 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x0c⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f3 ?_; kstep_bct_norm
    rw [hx8]
    change Eventually _ _ (⟨⟨_, 0x10⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f4 ?_; kstep_bct_norm
    rw [hadd0 roBase,
      load_all_u32_sep (v := UInt32.ofBitVec 3329#32) (by ecancel) (isAligned_w32_of_mod4 hroAl)]
    kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x14⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4,
       .fetch 0x10#32 4, .load roBase .W32]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f5 ?_; kstep_bct_norm
    rw [hadd4 roBase,
      load_all_u32_sep (v := UInt32.ofBitVec mlkemQInv32Bv) (by ecancel) hroAl4]
    kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x18⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4,
       .fetch 0x10#32 4, .load roBase .W32, .fetch 0x14#32 4, .load (roBase + 4#32) .W32]⟩ :
      MachineStateCT 32)
    refine byteStepCT_fetch_step f6 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x1a⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4,
       .fetch 0x10#32 4, .load roBase .W32, .fetch 0x14#32 4, .load (roBase + 4#32) .W32,
       .fetch 0x18#32 2]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f7 ?_; kstep_bct_norm
    rw [hx9]
    change Eventually _ _ (⟨⟨_, 0x1c⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4,
       .fetch 0x10#32 4, .load roBase .W32, .fetch 0x14#32 4, .load (roBase + 4#32) .W32,
       .fetch 0x18#32 2, .fetch 0x1a#32 2]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f8 ?_; kstep_bct_norm
    rw [hadd0 spInit]
    refine store_all_u32_sep_cont (old := UInt32.ofBitVec sp0)
      (by ecancel) (by decide) fun dm1 hdm1 => ?_
    kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x1e⟩,
      [.fetch 0x00#32 4, .fetch 0x04#32 4, .fetch 0x08#32 4, .fetch 0x0c#32 4,
       .fetch 0x10#32 4, .load roBase .W32, .fetch 0x14#32 4, .load (roBase + 4#32) .W32,
       .fetch 0x18#32 2, .fetch 0x1a#32 2, .fetch 0x1c#32 2, .store spInit .W32]⟩ :
      MachineStateCT 32)
    refine byteStepCT_fetch_step f9 ?_; kstep_bct_norm
    rw [hadd4 spInit]
    refine store_all_u32_sep_cont (old := UInt32.ofBitVec sp1)
      (by ecancel) (by decide) fun dm2 hdm2 => ?_
    kstep_bct_norm
    refine .done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
    dsimp only
    rw [words32At_pair]
    simp only [BitVec.setWidth_eq] at hdm2
    ecancel
  have hLP : LeakPureScratchLocal subr 0#32 bootLeak := by
    intro e he
    simp only [bootLeak, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun _ => hpure 0x00#32 (by simp [bootPcs])
    · exact fun _ => hpure 0x04#32 (by simp [bootPcs])
    · exact fun _ => hpure 0x08#32 (by simp [bootPcs])
    · exact fun _ => hpure 0x0c#32 (by simp [bootPcs])
    · exact fun _ => hpure 0x10#32 (by simp [bootPcs])
    · trivial
    · exact fun _ => hpure 0x14#32 (by simp [bootPcs])
    · trivial
    · exact fun _ => hpure 0x18#32 (by simp [bootPcs])
    · exact fun _ => hpure 0x1a#32 (by simp [bootPcs])
    · exact fun _ => hpure 0x1c#32 (by simp [bootPcs])
    · simp [spInit]
    · exact fun _ => hpure 0x1e#32 (by simp [bootPcs])
    · simp [spInit]
  have hPcsEq : fetchPcsOfLeak bootLeak = bootPcs := rfl
  dsimp only [dm0] at hEv
  obtain ⟨c₁, sh₁, ks₁, hExec, hrel₁, hpc₁, ⟨hx2', hx3, hx4, hx8', hx9', hdm₁⟩, _, hoff₁⟩ :=
    coreIoExec_of_eventually_subimage_pcs (k₀ := [])
      (P := fun ms =>
        ms.data.regs.get .x2 = spInit ∧ ms.data.regs.get .x3 = 3329#32 ∧
        ms.data.regs.get .x4 = mlkemQInv32Bv ∧ ms.data.regs.get .x8 = roBase ∧
        ms.data.regs.get .x9 = mlkemMask16Bv ∧
        ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec 3329#32).At roBase) ⋆
          Eq ((UInt32.ofBitVec mlkemQInv32Bv).At (roBase + 4#32)) ⋆
          Eq ((words32ToBytes [0#32, 0#32]).At spInit) ⋆
          Eq gapMem)
      hsub hLP hrel0 hEv
  rw [hPcsEq] at hExec
  have hspRead : readBioWords cid sh₁ spInit 2 = [0#32, 0#32] :=
    bioMemAgrees_readBioWords_sep (cid := cid) (sh := sh₁) (dmem := ks₁.data.dmem)
      (ws := [0#32, 0#32]) (baseAddr := spInit) (by decide) (by decide) hrel₁.memEq (by ecancel)
  have hsp0 : bioReadWord32 cid sh₁ spInit = 0#32 := by
    have h0 := congrArg (fun xs => xs.getD 0 0#32) hspRead
    simpa [readBioWords] using h0
  have hroRead₁ : readBioWords cid sh₁ roBase 2 = [3329#32, mlkemQInv32Bv] :=
    bioMemAgrees_readBioWords_sep (cid := cid) (sh := sh₁) (dmem := ks₁.data.dmem)
      (ws := [3329#32, mlkemQInv32Bv]) (baseAddr := roBase) hroAl
      (by simp only [List.length_cons, List.length_nil]; omega) hrel₁.memEq
      (by rw [words32At_pair]; ecancel)
  have hgapAl : (roBase + 8#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hgapRead₁ : readBioWords cid sh₁ (roBase + 8#32) nGap =
      readBioWords cid sh₀ (roBase + 8#32) nGap := by
    simpa only [readBioWords_length] using
      bioMemAgrees_readBioWords_sep (cid := cid) (sh := sh₁) (dmem := ks₁.data.dmem)
        (ws := readBioWords cid sh₀ (roBase + 8#32) nGap) (baseAddr := roBase + 8#32) hgapAl
        (by rw [readBioWords_length]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        hrel₁.memEq (by dsimp only [gapMem] at hdm₁; ecancel)
  have hdmRange : ∀ a : BitVec 32, a ∈ dm0 →
      roBase.toNat ≤ a.toNat ∧ a.toNat < spInit.toNat + 8 := fun a ha => by
    dsimp only [dm0] at ha
    rw [_root_.mem_At_iff, words32ToBytes_length, readBioWords_length] at ha
    rcases ha with ⟨i, hi, rfl⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have him₁ : ImemMatchesImage (sh₁.imems.get cid) img := by
    intro i hi
    have hiLt : i < 1024 := by omega
    by_cases hltRo : 4 * i < roBase.toNat
    · have hnw : ∀ k < 4, (0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k ∉ dm0 :=
        fun k hk hm => by
          have hnat :
              ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
            wnf_omega
          have ⟨ha, _⟩ := hdmRange _ hm
          omega
      rw [hoff₁.2.1 (BitVec.ofNat 10 i) hnw]
      exact him i hi
    · by_cases hro : 4 * i = roBase.toNat ∨ 4 * i = roBase.toNat + 4
      · rcases hro with h0 | h1
        · have h0' := congrArg (fun xs => xs.getD 0 0#32) (hroRead₁.trans hread2.symm)
          simp only [readBioWords, List.getD_eq_getElem?_getD, List.map_cons, List.map_nil,
            List.range_succ, List.range_zero, List.nil_append, List.cons_append,
            List.getElem?_cons_zero, Option.getD_some, Nat.mul_zero] at h0'
          rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at h0'
          have haddr : roBase = BitVec.ofNat 32 (4 * i) := by
            apply BitVec.eq_of_toNat_eq
            simp [h0]
          rw [haddr, bioReadWord32_local_idx cid sh₁ i hiLt,
            bioReadWord32_local_idx cid sh₀ i hiLt] at h0'
          exact h0'.trans (him i hi)
        · have h1' := congrArg (fun xs => xs.getD 1 0#32) (hroRead₁.trans hread2.symm)
          simp only [readBioWords, List.getD_eq_getElem?_getD, List.map_cons, List.map_nil,
            List.range_succ, List.range_zero, List.nil_append, List.cons_append,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h1'
          have haddr : roBase + BitVec.ofNat 32 4 = BitVec.ofNat 32 (4 * i) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          rw [haddr, bioReadWord32_local_idx cid sh₁ i hiLt,
            bioReadWord32_local_idx cid sh₀ i hiLt] at h1'
          exact h1'.trans (him i hi)
      · let j := (4 * i - (roBase.toNat + 8)) / 4
        have hjLt : j < nGap := by omega
        have hjEq := congrArg (fun xs => xs[j]?) hgapRead₁
        rw [List.getElem?_eq_getElem (by rw [readBioWords_length]; exact hjLt),
          List.getElem?_eq_getElem (by rw [readBioWords_length]; exact hjLt),
          Option.some.injEq, readBioWords_getElem cid sh₁ _ hjLt,
          readBioWords_getElem cid sh₀ _ hjLt] at hjEq
        have haddr : (roBase + 8#32) + BitVec.ofNat 32 (4 * j) = BitVec.ofNat 32 (4 * i) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [haddr, bioReadWord32_local_idx cid sh₁ i hiLt,
          bioReadWord32_local_idx cid sh₀ i hiLt] at hjEq
        exact hjEq.trans (him i hi)
  have hpolyEq : readBioWords cid sh₁ polyABase 128 = readBioWords cid sh₀ polyABase 128 :=
    bioOffDmemPreserved_readBioWords (by decide) (by decide) (fun off hoff hm => by
      have hlt : (polyABase + BitVec.ofNat 32 off).toNat ≥ 0xc00 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, polyABase]
        omega
      have ⟨_, hb⟩ := hdmRange _ hm
      omega) hoff₁
  have hvecEq : readBioWords cid sh₁ vecBufBase 128 = readBioWords cid sh₀ vecBufBase 128 :=
    bioOffDmemPreserved_readBioWords (by decide) (by decide) (fun off hoff hm => by
      have hlt : (vecBufBase + BitVec.ofNat 32 off).toNat ≥ 0xe00 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, vecBufBase]
        omega
      have ⟨_, hb⟩ := hdmRange _ hm
      omega) hoff₁
  refine ⟨c₁, sh₁, hExec, rel_pc_eq hrel₁ hpc₁, hrel₁.notTrapped, hrel₁.noPending,
    (rel_reg_eq hrel₁ (by decide)).trans hx2', (rel_reg_eq hrel₁ (by decide)).trans hx3,
    (rel_reg_eq hrel₁ (by decide)).trans hx4, (rel_reg_eq hrel₁ (by decide)).trans hx8',
    (rel_reg_eq hrel₁ (by decide)).trans hx9', him₁, Or.inl rfl, hsp0,
    readBioWords_length .., readBioWords_length .., hpolyEq, hvecEq⟩

private theorem c1_ro_q : k4_mlkem3_768_prod_c1.rodataWords.getD 0 0#32 = 3329#32 := by
  have h := mlkemConstsWords_scalars.1
  rw [← c1_rodata_consts_eq] at h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using h

private theorem c1_ro_qinv : k4_mlkem3_768_prod_c1.rodataWords.getD 1 0#32 = mlkemQInv32Bv := by
  have h := mlkemConstsWords_scalars.2.1
  rw [← c1_rodata_consts_eq] at h
  unfold mlkemQInv32Bv
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using h

private theorem c2_ro_q : k4_mlkem3_768_prod_c2.rodataWords.getD 0 0#32 = 3329#32 := by
  have h := mlkemConstsWords_scalars.1
  rw [← c2_rodata_consts_eq] at h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using h

private theorem c2_ro_qinv : k4_mlkem3_768_prod_c2.rodataWords.getD 1 0#32 = mlkemQInv32Bv := by
  have h := mlkemConstsWords_scalars.2.1
  rw [← c2_rodata_consts_eq] at h
  unfold mlkemQInv32Bv
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take] using h

/-- **Core 1 (`k4_mlkem3_768_prod_c1`) Boot Prologue (`0x00 → 0x20`, Zero Kraken TCB):**
Establishes `MlKemCoreInv` (`phase = 0`, `s0 = 0x950`, `sp = 0xbc0`, `gp = 3329`,
`tp = 0x6ba8f301`, `s1 = 0xffff`) in 10 steps with zero IO and zero `x19` touches! -/
theorem c1_boot_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hrst : CoreResetReady c₀)
    (him : ImemMatchesImage (sh₀.imems.get ⟨1, by decide⟩) k4_mlkem3_768_prod_c1) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 10 →
        CoreIoExec ⟨1, by decide⟩ c₀ sh₀ clks c₁ sh₁ [] bootPcs) ∧
      MlKemCoreInv ⟨1, by decide⟩ k4_mlkem3_768_prod_c1 c1RodataBase c₁ sh₁ 0
        (readBioWords ⟨1, by decide⟩ sh₀ polyABase 128)
        (readBioWords ⟨1, by decide⟩ sh₀ vecBufBase 128) :=
  boot_core_exec c1BootSubr_sub c1Boot_fetches c1Boot_pure (by decide) rfl
    (by rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; rfl) c1_rodata_len
    (by decide) c1_ro_q c1_ro_qinv c1TextBytes_size (by decide)
    (by rw [c1_imemWords_len]; decide) (by decide)
    (by rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; decide) hrst him

/-- **Core 2 (`k4_mlkem3_768_prod_c2`) Boot Prologue (`0x00 → 0x20`, Zero Kraken TCB):**
Establishes `MlKemCoreInv` (`phase = 0`, `s0 = 0x988`, `sp = 0xbc0`, `gp = 3329`,
`tp = 0x6ba8f301`, `s1 = 0xffff`) in 10 steps with zero IO and zero `x19` touches! -/
theorem c2_boot_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hrst : CoreResetReady c₀)
    (him : ImemMatchesImage (sh₀.imems.get ⟨2, by decide⟩) k4_mlkem3_768_prod_c2) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 10 →
        CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks c₁ sh₁ [] bootPcs) ∧
      MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase c₁ sh₁ 0
        (readBioWords ⟨2, by decide⟩ sh₀ polyABase 128)
        (readBioWords ⟨2, by decide⟩ sh₀ vecBufBase 128) :=
  boot_core_exec c2BootSubr_sub c2Boot_fetches c2Boot_pure (by decide) rfl
    (by rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; rfl) c2_rodata_len
    (by decide) c2_ro_q c2_ro_qinv c2TextBytes_size (by decide)
    (by rw [c2_imemWords_len]; decide) (by decide)
    (by rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; decide) hrst him

/-! ## 3. Fast O(chunks) Decode Helpers & 1-Step `JAL` Rule -/

/-- Instant O(chunks) `bioDecode` at concrete PC `pc` returning an existential `DecodedBioInstr`
matching `op` and `sz` with `bioWellFormedInstr d = true`. -/
theorem img_decode_op_at {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (heven : img.textHalfwords.length % 2 = 0)
    (hfit : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2 * img.textHalfwords.length)
    (op : Operation) (sz : Nat)
    (hchk : (match bioDecode (chunksGetHw (imgHwChunks img) (pc / 2))
      (chunksGetHw (imgHwChunks img) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks img) (pc / 2)) with
      | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = sz)
      | none => false) = true) :
    ∃ d, bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.instr.op = op ∧ d.size = sz := by
  have hal : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by
    have hlt32 : pc < 2 ^ 32 := by
      have : img.textHalfwords.length ≤ 2048 := by
        rw [packHalfwordsToWords32_length] at hfit
        omega
      omega
    have hmod : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hpcEven]
    wnf_omega
  have ⟨hlo, hw⟩ := imemMatchesImage_fetch_at him heven hfit pc hpcEven hlt
  rw [hal, hlo, hw]
  cases hd : bioDecode (chunksGetHw (imgHwChunks img) (pc / 2))
      (chunksGetHw (imgHwChunks img) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks img) (pc / 2)) with
  | none => rw [hd] at hchk; cases hchk
  | some d =>
    rw [hd] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨d, rfl, hchk.1.1, hchk.1.2, hchk.2⟩

/-- Instant O(chunks) `bioDecode = none` at concrete PC `pc` (for fail-closed `0x0000` traps). -/
theorem img_decode_none_at {cid : CoreId} {sh : BioSharedState} {img : BioCryptoImage}
    (him : ImemMatchesImage (sh.imems.get cid) img)
    (heven : img.textHalfwords.length % 2 = 0)
    (hfit : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2 * img.textHalfwords.length)
    (hchk : bioDecode (chunksGetHw (imgHwChunks img) (pc / 2))
      (chunksGetHw (imgHwChunks img) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks img) (pc / 2)) = none) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = none := by
  have hal : BitVec.ofNat 32 pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by
    have hlt32 : pc < 2 ^ 32 := by
      have : img.textHalfwords.length ≤ 2048 := by
        rw [packHalfwordsToWords32_length] at hfit
        omega
      omega
    have hmod : (BitVec.ofNat 32 pc).toNat % 2 = 0 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hpcEven]
    wnf_omega
  have ⟨hlo, hw⟩ := imemMatchesImage_fetch_at him heven hfit pc hpcEven hlt
  rw [hal, hlo, hw]
  exact hchk

theorem c1_decode_op_at {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) k4_mlkem3_768_prod_c1)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2384) (op : Operation) (sz : Nat)
    (hchk : (match bioDecode (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c1) (pc / 2))
      (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c1) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c1) (pc / 2)) with
      | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = sz)
      | none => false) = true) :
    ∃ d, bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.instr.op = op ∧ d.size = sz :=
  img_decode_op_at him (by rw [c1_textHalfwords_len])
    (by rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; decide)
    pc hpcEven (by rw [c1_textHalfwords_len]; omega) op sz hchk

theorem c2_decode_op_at {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) k4_mlkem3_768_prod_c2)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2440) (op : Operation) (sz : Nat)
    (hchk : (match bioDecode (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c2) (pc / 2))
      (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c2) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c2) (pc / 2)) with
      | some d => bioWellFormedInstr d && decide (d.instr.op = op) && decide (d.size = sz)
      | none => false) = true) :
    ∃ d, bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = some d ∧
      bioWellFormedInstr d = true ∧ d.instr.op = op ∧ d.size = sz :=
  img_decode_op_at him (by rw [c2_textHalfwords_len])
    (by rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; decide)
    pc hpcEven (by rw [c2_textHalfwords_len]; omega) op sz hchk

theorem c1_decode_none_at {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) k4_mlkem3_768_prod_c1)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2384)
    (hchk : bioDecode (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c1) (pc / 2))
      (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c1) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c1) (pc / 2)) = none) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = none :=
  img_decode_none_at him (by rw [c1_textHalfwords_len])
    (by rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; decide)
    pc hpcEven (by rw [c1_textHalfwords_len]; omega) hchk

theorem c2_decode_none_at {cid : CoreId} {sh : BioSharedState}
    (him : ImemMatchesImage (sh.imems.get cid) k4_mlkem3_768_prod_c2)
    (pc : Nat) (hpcEven : pc % 2 = 0) (hlt : pc + 4 ≤ 2440)
    (hchk : bioDecode (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c2) (pc / 2))
      (chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c2) (pc / 2 + 1) ++
        chunksGetHw (imgHwChunks k4_mlkem3_768_prod_c2) (pc / 2)) = none) :
    bioDecode (bioFetchHalf cid sh (BitVec.ofNat 32 pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (BitVec.ofNat 32 pc &&& ~~~1#32)) = none :=
  img_decode_none_at him (by rw [c2_textHalfwords_len])
    (by rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; decide)
    pc hpcEven (by rw [c2_textHalfwords_len]; omega) hchk

/-- Universal 1-step `CoreIoExec` rule for `JAL x0/x1, imm` (`j`, `c.j`, `jal ra`, `c.jal`):
leaves `sh` identically unchanged! -/
theorem coreIoExec_jal {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} {rd : Reg} {imm : Int64} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .JAL rd (.int64 imm))
    (hrd : rd = .x0 ∨ rd = .x1) :
    let target := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    let link := (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32
    let c' := if rd = .x0 then { c with pc := target }
      else { c with pc := target, regs := c.regs.set .x1 link }
    CoreIoExec cid c sh [clk] c' sh [] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        (if rd = .x0 then { c with pc := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 }
         else { c with pc := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32,
                       regs := c.regs.set .x1 ((c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32) },
         { sh with gpio := g }, .stepped) := fun g e => by
    let s := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c s (.JAL rd (.int64 imm)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl,
        show archEventRd (.JAL rd (.int64 imm)) = false from rfl]
      rfl
    have hpop : popMaskedFifos s (archFifoRdMask (.JAL rd (.int64 imm))) = s := by
      rw [show archFifoRdMask (.JAL rd (.int64 imm)) = 0#4 from rfl]
      unfold popMaskedFifos
      rfl
    have hpcTgt :
        ((Int64.ofBitVec (c.pc.zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32 =
          (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
      have h1 : (Int64.ofBitVec (c.pc.zeroExtend 64) + imm).toBitVec.setWidth 32 =
          c.pc + imm.toBitVec.setWidth 32 := by
        change ((Int64.ofBitVec (c.pc.zeroExtend 64)).toBitVec + imm.toBitVec).setWidth 32 = _
        rw [Int64.toBitVec_ofBitVec]
        generalize imm.toBitVec = y
        wnf_omega
      rw [h1]
    have hlink :
        (Int64.ofBitVec
          (((c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
          (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 := by
      generalize (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 = y
      wnf_omega
    have hpcTgt2 :
        BitVec.setWidth 32 (Int64.ofBitVec
          (((c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32).zeroExtend 64)).toBitVec &&& ~~~1#32 =
          (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 := by
      generalize c.pc + imm.toBitVec.setWidth 32 = y
      wnf_omega
    rcases hrd with rfl | rfl
    · unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.JAL .x0 (.int64 imm)) = none from rfl]
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, evalBioEffects, Option.map, isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [heven, hpcTgt, hpcTgt2]
      rfl
    · unfold stepCoreCleanOp
      dsimp only
      rw [hrb, hpop, show opArchRd (.JAL .x1 (.int64 imm)) = some .x1 from rfl]
      unfold execBioDatapathOp Operation.interp MachineData.setReg
      dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.evalBranchTarget,
        ConstExpr.interp!, evalBioEffects, Option.map, isFenceOp, Bool.false_eq_true, ↓reduceIte]
      rw [heven, hpcTgt, RegFile.get_set_same _ (by decide), hlink]
      dsimp only [checkWriteBlock, applyDeviceWrite, Bool.false_eq_true, ↓reduceIte]
      rw [hpcTgt2]
      rfl
  have h0 : ∀ e, stepCore cid c sh e =
      (if rd = .x0 then { c with pc := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32 }
       else { c with pc := (c.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32,
                     regs := c.regs.set .x1 ((c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32) },
       sh, .stepped) := fun e => by
    have h := hstep sh.gpio e
    have hs : { sh with gpio := sh.gpio } = sh := by cases sh; rfl
    rwa [hs] at h
  exact CoreIoExec.single (by rw [h0]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [h0]; intro h; cases h) (by rw [h0]; intro h; cases h))
    (fun env g => by dsimp only; rw [h0 env, hstep g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-- Universal 1-step `CoreIoExec` rule for `ADDI x13, x0, 0` (`.L_cmd_halt` prologue). -/
theorem coreIoExec_addi_x13_zero {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {d : DecodedBioInstr} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (heven : c.pc &&& ~~~1#32 = c.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true)
    (hop : d.instr.op = .ADDI .x13 .x0 (.int64 0)) :
    let nextPc := (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32
    CoreIoExec cid c sh [clk]
      { c with pc := nextPc, regs := c.regs.set .x13 0#32 } sh [] [c.pc] := by
  have hstep : ∀ (g : GpioState) (e : BioCoreEnv),
      stepCore cid c { sh with gpio := g } e =
        ({ c with pc := (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                  regs := c.regs.set .x13 0#32 }, { sh with gpio := g }, .stepped) := fun g e => by
    let s := { sh with gpio := g }
    rw [stepCore_eq_clean_of_wellFormed cid c s e hnt hnp hdec hwf, hop]
    have hrb : checkArchReadBlock c s (.ADDI .x13 .x0 (.int64 0)) = none := by
      unfold checkArchReadBlock
      rw [show archFifoRdMask (.ADDI .x13 .x0 (.int64 0)) = 0#4 from rfl,
        show archEventRd (.ADDI .x13 .x0 (.int64 0)) = false from rfl]
      rfl
    unfold stepCoreCleanOp
    dsimp only
    rw [hrb,
      show popMaskedFifos s (archFifoRdMask (.ADDI .x13 .x0 (.int64 0))) = s from rfl,
      show opArchRd (.ADDI .x13 .x0 (.int64 0)) = some .x13 from rfl]
    unfold execBioDatapathOp Operation.interp MachineData.setReg
    dsimp only [Config.bits, Xlen.bits, Config.rv32imc, ConstExpr.interp!, evalBioEffects,
      Option.map, isFenceOp, Bool.false_eq_true, ↓reduceIte]
    rw [heven, show (archEvalRegs cid c s e (.ADDI .x13 .x0 (.int64 0))).get .x0 = 0#32 from rfl,
      show (Int64.toBitVec 0).setWidth 32 = 0#32 from rfl, BitVec.add_zero,
      RegFile.get_set_same _ (by decide),
      show (Int64.ofBitVec
        (((c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 &&&
        ~~~1#32 =
        (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32 by
        generalize c.pc + BitVec.ofNat 32 d.size = y
        wnf_omega]
    rfl
  have h0 : ∀ e, stepCore cid c sh e =
      ({ c with pc := (c.pc + BitVec.ofNat 32 d.size) &&& ~~~1#32,
                regs := c.regs.set .x13 0#32 }, sh, .stepped) := fun e => by
    have h := hstep sh.gpio e
    have hs : { sh with gpio := sh.gpio } = sh := by cases sh; rfl
    rwa [hs] at h
  exact CoreIoExec.single (by rw [h0]; exact ⟨rfl, rfl⟩) hnt
    (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
      (by rw [h0]; intro h; cases h) (by rw [h0]; intro h; cases h))
    (fun env g => by dsimp only; rw [h0 env, hstep g env])
    (sharedCommStateEq_refl _) rfl (fun _ _ => rfl)

/-! ## 4. Hardened 16-Slot Dispatch (`.L_cmd_loop`) & Fail-Closed Halt (`.L_cmd_halt`) -/

private def c1DispSubr : ByteArray := ByteArray.mk #[
  0x3d, 0x89, 0x06, 0x05, 0x97, 0x13, 0x00, 0x00, 0x93, 0x83, 0x83, 0xa5,
  0xb3, 0x83, 0xa3, 0x00, 0x83, 0x93, 0x03, 0x00, 0x17, 0x05, 0x00, 0x00,
  0x13, 0x05, 0xc5, 0x00, 0xaa, 0x93, 0x82, 0x83
]

private def c2DispSubr : ByteArray := ByteArray.mk #[
  0x3d, 0x89, 0x06, 0x05, 0x97, 0x13, 0x00, 0x00, 0x93, 0x83, 0x03, 0xa9,
  0xb3, 0x83, 0xa3, 0x00, 0x83, 0x93, 0x03, 0x00, 0x17, 0x05, 0x00, 0x00,
  0x13, 0x05, 0xc5, 0x00, 0xaa, 0x93, 0x82, 0x83
]

private theorem c1DispSubr_sub : SubImageAt c1TextBytes c1DispSubr 0#32 0x24#32 :=
  subImageAt_of_chunks (by rw [c1_textHalfwords_len]) (by rw [c1_textHalfwords_len]; decide)
    (by decide) (by decide) (by rw [c1_textHalfwords_len]; decide) (by decide)

private theorem c2DispSubr_sub : SubImageAt c2TextBytes c2DispSubr 0#32 0x24#32 :=
  subImageAt_of_chunks (by rw [c2_textHalfwords_len]) (by rw [c2_textHalfwords_len]; decide)
    (by decide) (by decide) (by rw [c2_textHalfwords_len]; decide) (by decide)

/-- Fixed 10-step dispatch-tail PC trace (`0x24..0x42`, identical on Core 1 and Core 2). -/
def dispTailPcs : List (BitVec 32) :=
  [0x24#32, 0x26#32, 0x28#32, 0x2c#32, 0x30#32, 0x34#32, 0x38#32, 0x3c#32, 0x40#32, 0x42#32]

/-- Fixed 11-step full `.L_cmd_loop` dispatch PC trace (`0x20 :: dispTailPcs`). -/
def dispPcs : List (BitVec 32) := 0x20#32 :: dispTailPcs

private theorem c1Disp_pure :
    ∀ pc ∈ dispTailPcs, checkBioImageOffsetScratch c1DispSubr (pc.toNat - 0x24) = true := by
  intro pc hpc
  simp only [dispTailPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem c2Disp_pure :
    ∀ pc ∈ dispTailPcs, checkBioImageOffsetScratch c2DispSubr (pc.toNat - 0x24) = true := by
  intro pc hpc
  simp only [dispTailPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private noncomputable def DispFetches (subr : ByteArray) (addiImm : Int64) : Prop :=
  fetchDecode Config.rv32imc subr 0x24#32 0x24 = some (2, ⟨.ANDI .x10 .x10 (.int64 15)⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x26 = some (2, ⟨.SLLI .x10 .x10 1⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x28 = some (4, ⟨.AUIPC .x7 (.int64 1)⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x2c = some (4, ⟨.ADDI .x7 .x7 (.int64 addiImm)⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x30 = some (4, ⟨.ADD .x7 .x7 .x10⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x34 = some (4, ⟨.LH .x7 ⟨.x7, .int64 0⟩⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x38 = some (4, ⟨.AUIPC .x10 (.int64 0)⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x3c = some (4, ⟨.ADDI .x10 .x10 (.int64 12)⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x40 = some (2, ⟨.ADD .x7 .x7 .x10⟩) ∧
  fetchDecode Config.rv32imc subr 0x24#32 0x42 = some (2, ⟨.JALR .x0 .x7 (.int64 0)⟩)

private theorem c1Disp_fetches : DispFetches c1DispSubr (-1448) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem c2Disp_fetches : DispFetches c2DispSubr (-1392) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem jalr_x0_all_done {d : MachineData 32} {rs : Reg} {pc : Int64} {sz : Nat}
    {tr : LeakTrace 32} {Q : MachineStateCT 32 → Prop}
    (hev : (d.regs.get rs).getLsbD 0 = false)
    (hQ : Q ⟨⟨d, Int64.ofBitVec ((d.regs.get rs).zeroExtend 64)⟩,
      tr ++ [.fetch (pc.toBitVec.setWidth 32) sz, .jalr (d.regs.get rs)]⟩) :
    execDecodedCT Config.rv32imc CtProfile.bao1x ⟨⟨d, pc⟩, tr⟩ sz ⟨.JALR .x0 rs (.int64 0)⟩ Q := by
  have htgt :
      d.regs.get rs + BitVec.setWidth 32 (Int64.toBitVec 0) &&& ~~~1#32 = d.regs.get rs := by
    change d.regs.get rs + 0#32 &&& ~~~1#32 = _
    rw [BitVec.add_zero]
    wnf_omega
  have hsw : BitVec.setWidth 32 (Int64.ofBitVec ((d.regs.get rs).zeroExtend 64)).toBitVec =
      d.regs.get rs := by
    wnf_omega
  have hmod2 : (d.regs.get rs).toNat % 2 = 0 := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at hev
    omega
  unfold execDecodedCT execDecoded Instr.interp Operation.interp Operation.leakEvents
    Operation.ctClass MachineData.setReg
  simp only [Config.rv32imc, Config.bits, Config.ialign, Xlen.bits, ConstExpr.interp!,
    htgt, hsw, ↓reduceIte, hmod2, Kraken.Effects.All]
  exact hQ

/-- Parametric dispatch-tail theorem (`0x24 → target(rawCmd % 16)`) shared by Core 1 and Core 2. -/
private theorem dispatch_tail_exec {cid : CoreId} {img : BioCryptoImage} {subr : ByteArray}
    {roBase jtblBase : BitVec 32} {addiImm : Int64} {targetFn : Fin 16 → BitVec 32}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32}
    (hsub : SubImageAt (imgTextBytes img) subr 0#32 0x24#32)
    (hf : DispFetches subr addiImm)
    (hpure : ∀ pc ∈ dispTailPcs, checkBioImageOffsetScratch subr (pc.toNat - 0x24) = true)
    (hjtblEq : (0x28#32 + (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12)) +
      addiImm.toBitVec.setWidth 32 = jtblBase)
    (hjtblRo : jtblBase = roBase + BitVec.ofNat 32 (4 * 76))
    (hjtblTgt : ∀ s : Fin 16,
      0x44#32 + (imgJtblEntry img s).signExtend 32 = targetFn s)
    (htgtEv : ∀ s : Fin 16, (targetFn s).getLsbD 0 = false)
    (hroNat : img.rodataBase = roBase.toNat)
    (hroBaseEq : img.rodataBase = 4 * (packHalfwordsToWords32 img.textHalfwords).length)
    (hroLen : img.rodataWords.length = 84)
    (hroFit : roBase.toNat + 4 * 84 ≤ 0x1000)
    (htxtSz : (imgTextBytes img).size = roBase.toNat)
    (hroBelowSp : roBase.toNat + 4 * 84 ≤ spInit.toNat)
    (hroAl : roBase.toNat % 4 = 0)
    (hfitImg : (packHalfwordsToWords32 img.textHalfwords).length ≤ 1024)
    (hpc : c₀.pc = 0x24#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hx2 : c₀.regs.X2 = spInit) (hx3 : c₀.regs.X3 = BitVec.ofNat 32 mlkemQ)
    (hx4 : c₀.regs.X4 = mlkemQInv32Bv) (hx8 : c₀.regs.X8 = roBase)
    (hx9 : c₀.regs.X9 = mlkemMask16Bv) (hx10 : c₀.regs.X10 = rawCmd)
    (him : ImemMatchesImage (sh₀.imems.get cid) img)
    (_hph : phase = 0 ∨ phase = 3)
    (hsp : bioReadWord32 cid sh₀ spInit = BitVec.ofNat 32 phase)
    (_hpaLen : polyA.length = 128) (_hvbLen : vecBuf.length = 128)
    (hpa : readBioWords cid sh₀ polyABase 128 = polyA)
    (hvb : readBioWords cid sh₀ vecBufBase 128 = vecBuf) :
    let slot : Fin 16 := ⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 10 →
        CoreIoExec cid c₀ sh₀ clks c₁ sh₁ [] dispTailPcs) ∧
      c₁.pc = targetFn slot ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = roBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      bioReadWord32 cid sh₁ spInit = BitVec.ofNat 32 phase ∧
      readBioWords cid sh₁ polyABase 128 = polyA ∧
      readBioWords cid sh₁ vecBufBase 128 = vecBuf := by
  let slot : Fin 16 := ⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩
  let wIdx : Nat := slot.val / 2
  let wordAddr : BitVec 32 := jtblBase + BitVec.ofNat 32 (4 * wIdx)
  let entryAddr : BitVec 32 := jtblBase + BitVec.ofNat 32 (2 * slot.val)
  let entryHw : BitVec 16 := imgJtblEntry img slot
  let wordVal : BitVec 32 := img.rodataWords.getD (76 + wIdx) 0#32
  have hspNat : spInit.toNat = 0xbc0 := rfl
  have hjtblNat : jtblBase.toNat = roBase.toNat + 4 * 76 := by
    rw [hjtblRo, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwAddrNat : wordAddr.toNat = roBase.toNat + 4 * (76 + wIdx) := by
    dsimp only [wordAddr]
    rw [BitVec.toNat_add, hjtblNat, BitVec.toNat_ofNat]
    have : wIdx < 8 := by omega
    omega
  have hwAl : wordAddr.toNat % 4 = 0 := by omega
  have hwHi : wordAddr.toNat + 4 * 1 ≤ 0x1000 := by
    have : wIdx < 8 := by omega
    omega
  have hwLo : (imgTextBytes img).size ≤ wordAddr.toNat := by omega
  have hroRead :=
    (imemMatchesImage_rodata_agrees him hroBaseEq (by rw [hroNat, hroLen]; exact hroFit)).1
  have hroBaseBv : BitVec.ofNat 32 img.rodataBase = roBase := by
    apply BitVec.eq_of_toNat_eq
    simp [hroNat]
  rw [hroBaseBv, hroLen] at hroRead
  have hread1 : readBioWords cid sh₀ wordAddr 1 = [wordVal] := by
    have h1 := congrArg (fun xs => xs.getD (76 + wIdx) 0#32) hroRead
    have hlt : 76 + wIdx < 84 := by omega
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [readBioWords_length]; exact hlt),
      Option.getD_some, readBioWords_getElem cid sh₀ roBase hlt] at h1
    have haddrEq : roBase + BitVec.ofNat 32 (4 * (76 + wIdx)) = wordAddr := by
      apply BitVec.eq_of_toNat_eq
      rw [hwAddrNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddrEq] at h1
    simp [readBioWords, h1, wordVal]
  have hrel0 := mkRel_words (cid := cid) (img := img) (core := c₀) (sh := sh₀)
    (base := wordAddr) (n := 1) hnt hnp (by rw [hpc]; rfl) him hfitImg hwAl hwHi hwLo
  rw [hpc] at hrel0
  let dm0 := (words32ToBytes (readBioWords cid sh₀ wordAddr 1)).At wordAddr
  have hsepEntry :
      dm0 =⋆ Eq ((UInt16.ofBitVec entryHw).At entryAddr) ⋆
        Eq ((UInt16.ofBitVec (if slot.val % 2 = 0 then wordVal.extractLsb' 16 16
          else wordVal.extractLsb' 0 16)).At
          (if slot.val % 2 = 0 then wordAddr + 2#32 else wordAddr)) := by
    have h0 : dm0 =⋆ Eq ((words32ToBytes [wordVal]).At wordAddr) := by
      dsimp only [dm0]
      rw [hread1]
    rw [words32At_singleton, u32_At_eq_u16_sep] at h0
    rcases (by omega : slot.val % 2 = 0 ∨ slot.val % 2 = 1) with hev | hodd
    · have haEq : entryAddr = wordAddr := by
        apply BitVec.eq_of_toNat_eq
        dsimp only [entryAddr, wordAddr]
        rw [BitVec.toNat_add, BitVec.toNat_add, hjtblNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have heEq : entryHw = wordVal.extractLsb' 0 16 := by
        simp [entryHw, imgJtblEntry, wordVal, wIdx, hev]
      simp only [hev, ↓reduceIte, haEq, heEq]
      exact h0
    · have haEq : entryAddr = wordAddr + 2#32 := by
        apply BitVec.eq_of_toNat_eq
        dsimp only [entryAddr, wordAddr]
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hjtblNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have heEq : entryHw = wordVal.extractLsb' 16 16 := by
        simp [entryHw, imgJtblEntry, wordVal, wIdx, hodd]
      simp only [hodd, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte, haEq, heEq]
      rw [Std.ExtHashMap.sep_comm]
      exact h0
  have hslotShift : ((rawCmd &&& BitVec.setWidth 32 (Int64.toBitVec 15)) <<< 1) =
      BitVec.ofNat 32 (2 * slot.val) := by
    have h1 : (rawCmd &&& 15#32).toNat = slot.val := by
      rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    apply BitVec.eq_of_toNat_eq
    change ((rawCmd &&& 15#32) <<< 1).toNat = _
    rw [BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat]
    have : slot.val < 16 := slot.isLt
    omega
  have hbase7 : (BitVec.setWidth 32 (Int64.toBitVec 0x28) +
      BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 1) <<< 12)) +
      BitVec.setWidth 32 addiImm.toBitVec = jtblBase := by
    simpa [BitVec.signExtend_eq] using hjtblEq
  have hadd0 : ∀ a : BitVec 32, a + BitVec.setWidth 32 (Int64.toBitVec 0) = a := fun a => by
    change a + 0#32 = a
    exact BitVec.add_zero a
  have hentryAl : isAligned .W16 entryAddr = true := isAligned_w16_of_mod2 (by
    dsimp only [entryAddr]
    rw [BitVec.toNat_add, hjtblNat, BitVec.toNat_ofNat]
    have : slot.val < 16 := slot.isLt
    omega)
  have h44 : BitVec.setWidth 32 (Int64.toBitVec 0x38) +
      BitVec.signExtend 32 (BitVec.setWidth 32 (Int64.toBitVec 0) <<< 12) +
      BitVec.setWidth 32 (Int64.toBitVec 12) = 0x44#32 := by decide
  have htgtSum : BitVec.signExtend 32 entryHw + 0x44#32 = targetFn slot := by
    rw [BitVec.add_comm]
    exact hjtblTgt slot
  let dispLeak : LeakTrace 32 :=
    [ .fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4,
      .fetch 0x30#32 4, .fetch 0x34#32 4, .load entryAddr .W16,
      .fetch 0x38#32 4, .fetch 0x3c#32 4, .fetch 0x40#32 2, .fetch 0x42#32 2,
      .jalr (targetFn slot) ]
  have hEv : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr 0x24#32)
      (fun st => st.ms.pc = Int64.ofBitVec ((targetFn slot).zeroExtend 64) ∧
        (st.ms.data.regs.get .x2 = spInit ∧ st.ms.data.regs.get .x3 = BitVec.ofNat 32 mlkemQ ∧
         st.ms.data.regs.get .x4 = mlkemQInv32Bv ∧ st.ms.data.regs.get .x8 = roBase ∧
         st.ms.data.regs.get .x9 = mlkemMask16Bv ∧ st.ms.data.dmem = dm0) ∧
        st.leak = [] ++ dispLeak)
      ⟨⟨{ regs := c₀.toScratchRegFile, dmem := dm0, csrs := {} },
        Int64.ofBitVec ((0x24#32).zeroExtend 64)⟩, []⟩ := by
    rcases hf with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
    have hrx2 : c₀.toScratchRegFile.get .x2 = spInit := by
      rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx2
    have hrx3 : c₀.toScratchRegFile.get .x3 = BitVec.ofNat 32 mlkemQ := by
      rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx3
    have hrx4 : c₀.toScratchRegFile.get .x4 = mlkemQInv32Bv := by
      rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx4
    have hrx8 : c₀.toScratchRegFile.get .x8 = roBase := by
      rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx8
    have hrx9 : c₀.toScratchRegFile.get .x9 = mlkemMask16Bv := by
      rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx9
    have hrx10 : c₀.toScratchRegFile.get .x10 = rawCmd := by
      rw [c₀.toScratchRegFile_get_lt16 (by decide)]; exact hx10
    generalize c₀.toScratchRegFile = rf0 at hrx2 hrx3 hrx4 hrx8 hrx9 hrx10
    rcases rf0 with ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
      x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩
    dsimp only [RegFile.get] at hrx2 hrx3 hrx4 hrx8 hrx9 hrx10
    subst hrx2 hrx3 hrx4 hrx8 hrx9 hrx10
    change Eventually _ _ (⟨⟨_, 0x24⟩, []⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f0 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x26⟩, [.fetch 0x24#32 2]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f1 ?_; kstep_bct_norm
    rw [hslotShift]
    change Eventually _ _ (⟨⟨_, 0x28⟩, [.fetch 0x24#32 2, .fetch 0x26#32 2]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f2 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x2c⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f3 ?_; kstep_bct_norm
    rw [hbase7]
    change Eventually _ _ (⟨⟨_, 0x30⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f4 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x34⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4,
       .fetch 0x30#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f5 ?_; kstep_bct_norm
    rw [hadd0, load_all_u16_sep (v := UInt16.ofBitVec entryHw) (by ecancel) hentryAl]
    kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x38⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4,
       .fetch 0x30#32 4, .fetch 0x34#32 4, .load entryAddr .W16]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f6 ?_; kstep_bct_norm
    change Eventually _ _ (⟨⟨_, 0x3c⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4,
       .fetch 0x30#32 4, .fetch 0x34#32 4, .load entryAddr .W16,
       .fetch 0x38#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f7 ?_; kstep_bct_norm
    rw [h44]
    change Eventually _ _ (⟨⟨_, 0x40⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4,
       .fetch 0x30#32 4, .fetch 0x34#32 4, .load entryAddr .W16,
       .fetch 0x38#32 4, .fetch 0x3c#32 4]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f8 ?_; kstep_bct_norm
    rw [htgtSum]
    change Eventually _ _ (⟨⟨_, 0x42⟩,
      [.fetch 0x24#32 2, .fetch 0x26#32 2, .fetch 0x28#32 4, .fetch 0x2c#32 4,
       .fetch 0x30#32 4, .fetch 0x34#32 4, .load entryAddr .W16,
       .fetch 0x38#32 4, .fetch 0x3c#32 4, .fetch 0x40#32 2]⟩ : MachineStateCT 32)
    refine byteStepCT_fetch_step f9 ?_
    exact jalr_x0_all_done (htgtEv slot) (.done _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
  have hLP : LeakPureScratchLocal subr 0x24#32 dispLeak := by
    intro e he
    simp only [dispLeak, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun _ => hpure 0x24#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x26#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x28#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x2c#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x30#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x34#32 (by simp [dispTailPcs])
    · trivial
    · exact fun _ => hpure 0x38#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x3c#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x40#32 (by simp [dispTailPcs])
    · exact fun _ => hpure 0x42#32 (by simp [dispTailPcs])
    · trivial
  have hPcsEq : fetchPcsOfLeak dispLeak = dispTailPcs := rfl
  dsimp only [dm0] at hEv
  obtain ⟨c₁, sh₁, ks₁, hExec, hrel₁, hpc₁, ⟨hx2', hx3', hx4', hx8', hx9', hdmEq⟩, _, hoff₁⟩ :=
    coreIoExec_of_eventually_subimage_pcs (k₀ := [])
      (P := fun ms =>
        ms.data.regs.get .x2 = spInit ∧ ms.data.regs.get .x3 = BitVec.ofNat 32 mlkemQ ∧
        ms.data.regs.get .x4 = mlkemQInv32Bv ∧ ms.data.regs.get .x8 = roBase ∧
        ms.data.regs.get .x9 = mlkemMask16Bv ∧
        ms.data.dmem = (words32ToBytes (readBioWords cid sh₀ wordAddr 1)).At wordAddr)
      hsub hLP hrel0 hEv
  rw [hPcsEq] at hExec
  have hdmRange :
      ∀ a : BitVec 32, a ∈ (words32ToBytes (readBioWords cid sh₀ wordAddr 1)).At wordAddr →
      wordAddr.toNat ≤ a.toNat ∧ a.toNat < wordAddr.toNat + 4 := fun a ha => by
    rw [_root_.mem_At_iff, words32ToBytes_length, readBioWords_length] at ha
    rcases ha with ⟨i, hi, rfl⟩
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hwRead₁ : readBioWords cid sh₁ wordAddr 1 = [wordVal] :=
    bioMemAgrees_readBioWords_sep (cid := cid) (sh := sh₁) (dmem := ks₁.data.dmem)
      (ws := [wordVal]) (baseAddr := wordAddr) hwAl hwHi hrel₁.memEq
      (by rw [hdmEq, hread1, Std.ExtHashMap.sep_emp])
  have him₁ : ImemMatchesImage (sh₁.imems.get cid) img := by
    intro i hi
    have hiLt : i < 1024 := by
      have hlen : (imemWordsOfImage img).length =
          (packHalfwordsToWords32 img.textHalfwords).length + 84 := by
        simp [imemWordsOfImage, hroLen]
      omega
    by_cases hwIdx : 4 * i = wordAddr.toNat
    · have hwEq := congrArg (fun xs => xs.getD 0 0#32) (hwRead₁.trans hread1.symm)
      simp only [readBioWords, List.getD_eq_getElem?_getD, List.map_cons, List.map_nil,
        List.range_succ, List.range_zero, List.nil_append, List.getElem?_cons_zero,
        Option.getD_some, Nat.mul_zero] at hwEq
      rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at hwEq
      have haddr : wordAddr = BitVec.ofNat 32 (4 * i) := by
        apply BitVec.eq_of_toNat_eq
        simp [hwIdx]
      rw [haddr, bioReadWord32_local_idx cid sh₁ i hiLt,
        bioReadWord32_local_idx cid sh₀ i hiLt] at hwEq
      exact hwEq.trans (him i hi)
    · have hnw : ∀ k < 4,
          (0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k ∉
            (words32ToBytes (readBioWords cid sh₀ wordAddr 1)).At wordAddr := fun k hk hm => by
        have hnat : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
          wnf_omega
        have ⟨ha, hb⟩ := hdmRange _ hm
        omega
      rw [hoff₁.2.1 (BitVec.ofNat 10 i) hnw]
      exact him i hi
  have hsp₁ : bioReadWord32 cid sh₁ spInit = BitVec.ofNat 32 phase := by
    have hnw : ∀ off < 4, spInit + BitVec.ofNat 32 off ∉
        (words32ToBytes (readBioWords cid sh₀ wordAddr 1)).At wordAddr := fun off hoff hm => by
      have ⟨_, hb⟩ := hdmRange _ hm
      have hge : (spInit + BitVec.ofNat 32 off).toNat ≥ 0xbc0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, spInit]
        omega
      have : wIdx < 8 := by omega
      omega
    have hr := bioOffDmemPreserved_readBioWords (cid := cid) (baseAddr := spInit) (n := 1)
      (by decide) (by decide) hnw hoff₁
    have h0 := congrArg (fun xs => xs.getD 0 0#32) hr
    simp only [readBioWords, List.getD_eq_getElem?_getD, List.map_cons, List.map_nil,
      List.range_succ, List.range_zero, List.nil_append, List.getElem?_cons_zero,
      Option.getD_some, Nat.mul_zero] at h0
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero] at h0
    exact h0.trans hsp
  have hpa₁ : readBioWords cid sh₁ polyABase 128 = polyA :=
    (bioOffDmemPreserved_readBioWords (by decide) (by decide) (fun off hoff hm => by
      have ⟨_, hb⟩ := hdmRange _ hm
      have hge : (polyABase + BitVec.ofNat 32 off).toNat ≥ 0xc00 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, polyABase]
        omega
      have : wIdx < 8 := by omega
      omega) hoff₁).trans hpa
  have hvb₁ : readBioWords cid sh₁ vecBufBase 128 = vecBuf :=
    (bioOffDmemPreserved_readBioWords (by decide) (by decide) (fun off hoff hm => by
      have ⟨_, hb⟩ := hdmRange _ hm
      have hge : (vecBufBase + BitVec.ofNat 32 off).toNat ≥ 0xe00 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, vecBufBase]
        omega
      have : wIdx < 8 := by omega
      omega) hoff₁).trans hvb
  exact ⟨c₁, sh₁, hExec, rel_pc_eq hrel₁ hpc₁, hrel₁.notTrapped, hrel₁.noPending,
    (rel_reg_eq hrel₁ (by decide)).trans hx2', (rel_reg_eq hrel₁ (by decide)).trans hx3',
    (rel_reg_eq hrel₁ (by decide)).trans hx4', (rel_reg_eq hrel₁ (by decide)).trans hx8',
    (rel_reg_eq hrel₁ (by decide)).trans hx9', him₁, hsp₁, hpa₁, hvb₁⟩

/-- **Core 1 Hardened 16-Slot Dispatch (`.L_cmd_loop` `0x20`, Zero Kraken TCB):**
For ANY `rawCmd : BitVec 32`, pops `rawCmd` from `FIFO1`, masks `slot = rawCmd.toNat % 16`
(`MLKEM-17-H01`), and jumps to `c1CmdTarget slot` preserving `sp/gp/tp/s0/s1/phase/polyA/vecBuf`. -/
theorem c1_dispatch_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32} {rest : List (BitVec 32)}
    (hinv : MlKemCoreInv ⟨1, by decide⟩ k4_mlkem3_768_prod_c1 c1RodataBase
      c₀ sh₀ phase polyA vecBuf)
    (hent : (sh₀.fifos.get ⟨1, by decide⟩).entries = rawCmd :: rest) :
    let slot : Fin 16 := ⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩
    let shPop : BioSharedState :=
      { sh₀ with fifos := sh₀.fifos.set ⟨1, by decide⟩ (sh₀.fifos.get ⟨1, by decide⟩).pop.2 }
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 11 →
        CoreIoExec ⟨1, by decide⟩ c₀ sh₀ clks c₁ sh₁ [.fifoPop ⟨1, by decide⟩ rawCmd] dispPcs) ∧
      c₁.pc = c1CmdTarget slot ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c1RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get ⟨1, by decide⟩) k4_mlkem3_768_prod_c1 ∧
      bioReadWord32 ⟨1, by decide⟩ sh₁ spInit = BitVec.ofNat 32 phase ∧
      readBioWords ⟨1, by decide⟩ sh₁ polyABase 128 = polyA ∧
      readBioWords ⟨1, by decide⟩ sh₁ vecBufBase 128 = vecBuf ∧
      SharedCommStateEq sh₁ shPop := by
  rcases hinv with ⟨hpc, hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, hph, hsp, hpaL, hvbL, hpa, hvb⟩
  obtain ⟨d, hdec, hwf, hop, hsz⟩ :=
    c1_decode_op_at him 0x20 (by decide) (by decide)
      (.ADDI .x10 (fifoReg ⟨1, by decide⟩) (.int64 0)) 4 (by decide)
  rw [← hpc] at hdec
  let cPop : BioCoreState := { c₀ with pc := 0x24#32, regs := c₀.regs.set .x10 rawCmd }
  let shPop : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨1, by decide⟩ (sh₀.fifos.get ⟨1, by decide⟩).pop.2 }
  have hpop : ∀ clk, CoreIoExec ⟨1, by decide⟩ c₀ sh₀ [clk] cPop shPop
      [.fifoPop ⟨1, by decide⟩ rawCmd] [0x20#32] := fun clk => by
    have h := coreIoExec_fifoPop (cid := ⟨1, by decide⟩) (fid := ⟨1, by decide⟩) (rd := .x10) clk
      hnt hnp hdec hwf hop (by decide) (by decide) hent
    simpa [cPop, shPop, hpc, hsz] using h
  obtain ⟨c₁, sh₁, hTail, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, hsp₁, hpa₁, hvb₁⟩ :=
    dispatch_tail_exec (cid := ⟨1, by decide⟩) (img := k4_mlkem3_768_prod_c1) (subr := c1DispSubr)
      (roBase := c1RodataBase) (jtblBase := c1JtblBase) (addiImm := -1448) (targetFn := c1CmdTarget)
      (c₀ := cPop) (sh₀ := shPop) (rawCmd := rawCmd)
      c1DispSubr_sub c1Disp_fetches c1Disp_pure (by decide) (by decide) c1_jtbl_exact (by decide)
      rfl (by rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; rfl) c1_rodata_len
      (by decide) c1TextBytes_size (by decide) (by decide)
      (by rw [packHalfwordsToWords32_length, c1_textHalfwords_len]; decide)
      rfl hnt hnp hx2 hx3 hx4 hx8 hx9 rfl him hph hsp hpaL hvbL hpa hvb
  have hcomm : SharedCommStateEq sh₁ shPop :=
    (hTail (List.replicate 10 0#30) List.length_replicate).comm_eq
  refine ⟨c₁, sh₁, fun clks hcl => ?_, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁,
    hsp₁, hpa₁, hvb₁, hcomm⟩
  cases clks with
  | nil => cases hcl
  | cons clk restClks =>
    simpa [dispPcs] using (hpop clk).trans (hTail restClks (by simp at hcl; exact hcl))

/-- **Core 2 Hardened 16-Slot Dispatch (`.L_cmd_loop` `0x20`, Zero Kraken TCB):**
For ANY `rawCmd : BitVec 32`, pops `rawCmd` from `FIFO2`, masks `slot = rawCmd.toNat % 16`
(`MLKEM-17-H01`), and jumps to `c2CmdTarget slot` preserving `sp/gp/tp/s0/s1/phase/polyA/vecBuf`. -/
theorem c2_dispatch_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32} {rest : List (BitVec 32)}
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase
      c₀ sh₀ phase polyA vecBuf)
    (hent : (sh₀.fifos.get ⟨2, by decide⟩).entries = rawCmd :: rest) :
    let slot : Fin 16 := ⟨rawCmd.toNat % 16, Nat.mod_lt _ (by decide)⟩
    let shPop : BioSharedState :=
      { sh₀ with fifos := sh₀.fifos.set ⟨2, by decide⟩ (sh₀.fifos.get ⟨2, by decide⟩).pop.2 }
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 11 →
        CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks c₁ sh₁ [.fifoPop ⟨2, by decide⟩ rawCmd] dispPcs) ∧
      c₁.pc = c2CmdTarget slot ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      c₁.regs.X2 = spInit ∧ c₁.regs.X3 = BitVec.ofNat 32 mlkemQ ∧
      c₁.regs.X4 = mlkemQInv32Bv ∧ c₁.regs.X8 = c2RodataBase ∧ c₁.regs.X9 = mlkemMask16Bv ∧
      ImemMatchesImage (sh₁.imems.get ⟨2, by decide⟩) k4_mlkem3_768_prod_c2 ∧
      bioReadWord32 ⟨2, by decide⟩ sh₁ spInit = BitVec.ofNat 32 phase ∧
      readBioWords ⟨2, by decide⟩ sh₁ polyABase 128 = polyA ∧
      readBioWords ⟨2, by decide⟩ sh₁ vecBufBase 128 = vecBuf ∧
      SharedCommStateEq sh₁ shPop := by
  rcases hinv with ⟨hpc, hnt, hnp, hx2, hx3, hx4, hx8, hx9, him, hph, hsp, hpaL, hvbL, hpa, hvb⟩
  obtain ⟨d, hdec, hwf, hop, hsz⟩ :=
    c2_decode_op_at him 0x20 (by decide) (by decide)
      (.ADDI .x10 (fifoReg ⟨2, by decide⟩) (.int64 0)) 4 (by decide)
  rw [← hpc] at hdec
  let cPop : BioCoreState := { c₀ with pc := 0x24#32, regs := c₀.regs.set .x10 rawCmd }
  let shPop : BioSharedState :=
    { sh₀ with fifos := sh₀.fifos.set ⟨2, by decide⟩ (sh₀.fifos.get ⟨2, by decide⟩).pop.2 }
  have hpop : ∀ clk, CoreIoExec ⟨2, by decide⟩ c₀ sh₀ [clk] cPop shPop
      [.fifoPop ⟨2, by decide⟩ rawCmd] [0x20#32] := fun clk => by
    have h := coreIoExec_fifoPop (cid := ⟨2, by decide⟩) (fid := ⟨2, by decide⟩) (rd := .x10) clk
      hnt hnp hdec hwf hop (by decide) (by decide) hent
    simpa [cPop, shPop, hpc, hsz] using h
  obtain ⟨c₁, sh₁, hTail, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁, hsp₁, hpa₁, hvb₁⟩ :=
    dispatch_tail_exec (cid := ⟨2, by decide⟩) (img := k4_mlkem3_768_prod_c2) (subr := c2DispSubr)
      (roBase := c2RodataBase) (jtblBase := c2JtblBase) (addiImm := -1392) (targetFn := c2CmdTarget)
      (c₀ := cPop) (sh₀ := shPop) (rawCmd := rawCmd)
      c2DispSubr_sub c2Disp_fetches c2Disp_pure (by decide) (by decide) c2_jtbl_exact (by decide)
      rfl (by rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; rfl) c2_rodata_len
      (by decide) c2TextBytes_size (by decide) (by decide)
      (by rw [packHalfwordsToWords32_length, c2_textHalfwords_len]; decide)
      rfl hnt hnp hx2 hx3 hx4 hx8 hx9 rfl him hph hsp hpaL hvbL hpa hvb
  have hcomm : SharedCommStateEq sh₁ shPop :=
    (hTail (List.replicate 10 0#30) List.length_replicate).comm_eq
  refine ⟨c₁, sh₁, fun clks hcl => ?_, hpc₁, hnt₁, hnp₁, hx2₁, hx3₁, hx4₁, hx8₁, hx9₁, him₁,
    hsp₁, hpa₁, hvb₁, hcomm⟩
  cases clks with
  | nil => cases hcl
  | cons clk restClks =>
    simpa [dispPcs] using (hpop clk).trans (hTail restClks (by simp at hcl; exact hcl))

/-- Core 1 blocks cleanly on `.L_cmd_loop` (`0x20`) when `FIFO1` is empty. -/
theorem c1_dispatch_blocked_empty {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} (env : BioCoreEnv)
    (hinv : MlKemCoreInv ⟨1, by decide⟩ k4_mlkem3_768_prod_c1 c1RodataBase
      c₀ sh₀ phase polyA vecBuf)
    (hempty : (sh₀.fifos.get ⟨1, by decide⟩).entries = []) :
    stepCore ⟨1, by decide⟩ c₀ sh₀ env = (c₀, sh₀, .blocked (.fifoEmpty ⟨1, by decide⟩)) := by
  rcases hinv with ⟨hpc, hnt, hnp, _, _, _, _, _, him, _⟩
  obtain ⟨d, hdec, hwf, hop, _⟩ :=
    c1_decode_op_at him 0x20 (by decide) (by decide) (.ADDI .x10 .x17 (.int64 0)) 4 (by decide)
  rw [← hpc] at hdec
  exact stepCore_fifoPop_blocked_empty env hnt hnp hdec hwf hop hempty

/-- Core 2 blocks cleanly on `.L_cmd_loop` (`0x20`) when `FIFO2` is empty. -/
theorem c2_dispatch_blocked_empty {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} (env : BioCoreEnv)
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase
      c₀ sh₀ phase polyA vecBuf)
    (hempty : (sh₀.fifos.get ⟨2, by decide⟩).entries = []) :
    stepCore ⟨2, by decide⟩ c₀ sh₀ env = (c₀, sh₀, .blocked (.fifoEmpty ⟨2, by decide⟩)) := by
  rcases hinv with ⟨hpc, hnt, hnp, _, _, _, _, _, him, _⟩
  obtain ⟨d, hdec, hwf, hop, _⟩ :=
    c2_decode_op_at him 0x20 (by decide) (by decide) (.ADDI .x10 .x18 (.int64 0)) 4 (by decide)
  rw [← hpc] at hdec
  exact stepCore_fifoPop_blocked_empty env hnt hnp hdec hwf hop hempty

/-- **Core 1 Fail-Closed `.L_cmd_halt` (`0x44 → 0x48 → trapped`, Zero Kraken TCB):**
Sets `a3 (x13) := 0` and traps on `.hword 0x0000` with IO trace `[.halt]`. -/
theorem c1_halt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hpc : c₀.pc = 0x44#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him : ImemMatchesImage (sh₀.imems.get ⟨1, by decide⟩) k4_mlkem3_768_prod_c1)
    (clks : List (BitVec 30)) (hcl : clks.length = 2) :
    CoreIoExec ⟨1, by decide⟩ c₀ sh₀ clks
      { c₀ with pc := 0x48#32, regs := c₀.regs.set .x13 0#32, trapped := true }
      sh₀ [.halt] [0x44#32, 0x48#32] := by
  cases clks with
  | nil => cases hcl
  | cons clk0 rest =>
    cases rest with
    | nil => cases hcl
    | cons clk1 tail =>
      cases tail with
      | cons _ _ => cases hcl
      | nil =>
        obtain ⟨d, hdec0, hwf0, hop0, hsz0⟩ :=
          c1_decode_op_at him 0x44 (by decide) (by decide) (.ADDI .x13 .x0 (.int64 0)) 4 (by decide)
        rw [← hpc] at hdec0
        have hs0 : CoreIoExec ⟨1, by decide⟩ c₀ sh₀ [clk0]
            { c₀ with pc := 0x48#32, regs := c₀.regs.set .x13 0#32 } sh₀ [] [0x44#32] := by
          have h := coreIoExec_addi_x13_zero (cid := ⟨1, by decide⟩) clk0 hnt hnp
            (by rw [hpc]; decide) hdec0 hwf0 hop0
          simpa [hpc, hsz0] using h
        have hdec1 : bioDecode (bioFetchHalf ⟨1, by decide⟩ sh₀ (0x48#32 &&& ~~~1#32))
            (bioFetchWord32 ⟨1, by decide⟩ sh₀ (0x48#32 &&& ~~~1#32)) = none :=
          c1_decode_none_at him 0x48 (by decide) (by decide) (by decide)
        have hs1 := coreIoExec_halt_trap (cid := ⟨1, by decide⟩)
          (c := { c₀ with pc := 0x48#32, regs := c₀.regs.set .x13 0#32 }) clk1 hnt hnp hdec1
        simpa using hs0.trans hs1

/-- **Core 2 Fail-Closed `.L_cmd_halt` (`0x44 → 0x48 → trapped`, Zero Kraken TCB):**
Sets `a3 (x13) := 0` and traps on `.hword 0x0000` with IO trace `[.halt]`. -/
theorem c2_halt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    (hpc : c₀.pc = 0x44#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him : ImemMatchesImage (sh₀.imems.get ⟨2, by decide⟩) k4_mlkem3_768_prod_c2)
    (clks : List (BitVec 30)) (hcl : clks.length = 2) :
    CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks
      { c₀ with pc := 0x48#32, regs := c₀.regs.set .x13 0#32, trapped := true }
      sh₀ [.halt] [0x44#32, 0x48#32] := by
  cases clks with
  | nil => cases hcl
  | cons clk0 rest =>
    cases rest with
    | nil => cases hcl
    | cons clk1 tail =>
      cases tail with
      | cons _ _ => cases hcl
      | nil =>
        obtain ⟨d, hdec0, hwf0, hop0, hsz0⟩ :=
          c2_decode_op_at him 0x44 (by decide) (by decide) (.ADDI .x13 .x0 (.int64 0)) 4 (by decide)
        rw [← hpc] at hdec0
        have hs0 : CoreIoExec ⟨2, by decide⟩ c₀ sh₀ [clk0]
            { c₀ with pc := 0x48#32, regs := c₀.regs.set .x13 0#32 } sh₀ [] [0x44#32] := by
          have h := coreIoExec_addi_x13_zero (cid := ⟨2, by decide⟩) clk0 hnt hnp
            (by rw [hpc]; decide) hdec0 hwf0 hop0
          simpa [hpc, hsz0] using h
        have hdec1 : bioDecode (bioFetchHalf ⟨2, by decide⟩ sh₀ (0x48#32 &&& ~~~1#32))
            (bioFetchWord32 ⟨2, by decide⟩ sh₀ (0x48#32 &&& ~~~1#32)) = none :=
          c2_decode_none_at him 0x48 (by decide) (by decide) (by decide)
        have hs1 := coreIoExec_halt_trap (cid := ⟨2, by decide⟩)
          (c := { c₀ with pc := 0x48#32, regs := c₀.regs.set .x13 0#32 }) clk1 hnt hnp hdec1
        simpa using hs0.trans hs1

/-- **Core 1 Fail-Closed Dispatch on Halt/Unused Slots (`0, 6, 15`, Zero Kraken TCB):**
Any `rawCmd` with `rawCmd.toNat % 16 ∈ {0, 6, 15}` traps cleanly in 13 steps with `x13 = 0`. -/
theorem c1_dispatch_halt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32} {rest : List (BitVec 32)}
    (hinv : MlKemCoreInv ⟨1, by decide⟩ k4_mlkem3_768_prod_c1 c1RodataBase
      c₀ sh₀ phase polyA vecBuf)
    (hent : (sh₀.fifos.get ⟨1, by decide⟩).entries = rawCmd :: rest)
    (hslot : rawCmd.toNat % 16 = 0 ∨ rawCmd.toNat % 16 = 6 ∨ rawCmd.toNat % 16 = 15) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 13 →
        CoreIoExec ⟨1, by decide⟩ c₀ sh₀ clks c₁ sh₁
          [.fifoPop ⟨1, by decide⟩ rawCmd, .halt] (dispPcs ++ [0x44#32, 0x48#32])) ∧
      c₁.trapped = true ∧ c₁.regs.X13 = 0#32 := by
  obtain ⟨cM, shM, hDisp, hpcM, hntM, hnpM, _, _, _, _, _, himM, _⟩ := c1_dispatch_exec hinv hent
  have hpc44 : cM.pc = 0x44#32 := by
    rw [hpcM]
    rcases hslot with h | h | h <;> simp [c1CmdTarget, h]
  refine ⟨{ cM with pc := 0x48#32, regs := cM.regs.set .x13 0#32, trapped := true }, shM,
    fun clks hcl => ?_, rfl, rfl⟩
  have hsp : clks = clks.take 11 ++ clks.drop 11 := (List.take_append_drop 11 clks).symm
  rw [hsp]
  have h1 := hDisp (clks.take 11) (by simp [hcl])
  have h2 := c1_halt_exec hpc44 hntM hnpM himM (clks.drop 11) (by simp [hcl])
  simpa using h1.trans h2

/-- **Core 2 Fail-Closed Dispatch on Halt/Unused Slots (`0, 6, 15`, Zero Kraken TCB):**
Any `rawCmd` with `rawCmd.toNat % 16 ∈ {0, 6, 15}` traps cleanly in 13 steps with `x13 = 0`. -/
theorem c2_dispatch_halt_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {phase : Nat}
    {polyA vecBuf : List (BitVec 32)} {rawCmd : BitVec 32} {rest : List (BitVec 32)}
    (hinv : MlKemCoreInv ⟨2, by decide⟩ k4_mlkem3_768_prod_c2 c2RodataBase
      c₀ sh₀ phase polyA vecBuf)
    (hent : (sh₀.fifos.get ⟨2, by decide⟩).entries = rawCmd :: rest)
    (hslot : rawCmd.toNat % 16 = 0 ∨ rawCmd.toNat % 16 = 6 ∨ rawCmd.toNat % 16 = 15) :
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = 13 →
        CoreIoExec ⟨2, by decide⟩ c₀ sh₀ clks c₁ sh₁
          [.fifoPop ⟨2, by decide⟩ rawCmd, .halt] (dispPcs ++ [0x44#32, 0x48#32])) ∧
      c₁.trapped = true ∧ c₁.regs.X13 = 0#32 := by
  obtain ⟨cM, shM, hDisp, hpcM, hntM, hnpM, _, _, _, _, _, himM, _⟩ := c2_dispatch_exec hinv hent
  have hpc44 : cM.pc = 0x44#32 := by
    rw [hpcM]
    rcases hslot with h | h | h <;> simp [c2CmdTarget, h]
  refine ⟨{ cM with pc := 0x48#32, regs := cM.regs.set .x13 0#32, trapped := true }, shM,
    fun clks hcl => ?_, rfl, rfl⟩
  have hsp : clks = clks.take 11 ++ clks.drop 11 := (List.take_append_drop 11 clks).symm
  rw [hsp]
  have h1 := hDisp (clks.take 11) (by simp [hcl])
  have h2 := c2_halt_exec hpc44 hntM hnpM himM (clks.drop 11) (by simp [hcl])
  simpa using h1.trans h2

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
