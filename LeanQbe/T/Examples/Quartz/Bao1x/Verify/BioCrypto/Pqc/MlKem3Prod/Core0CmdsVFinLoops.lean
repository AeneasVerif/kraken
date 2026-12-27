/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod.Core0CmdsBasic
import Kraken.RISCV.Regs

/-!
# Core 0 Command 12 Helpers: `Decompress_1` & `Compress_1` Loops (`MlKem3Prod.Core0CmdsVFinLoops`)

Pure FIPS 203 `Decompress_1` add and `Compress_1` specifications, soundness theorems, and
`Core0HostExec` loop lemmas for CMD 12 `.L_cmd_v_finalize` (`0x8d8..0x974`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod

open Kraken
open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Pure `Decompress_1` Add & `Compress_1` Specs + FIPS 203 Soundness -/

/-- Branchless 1-coefficient `Decompress_1` add matching `.L_d1_b` (`0x900..0x924`). -/
def decomp1BitStep (c : BitVec 16) (bit : BitVec 32) : BitVec 16 :=
  let m := (0#32 - (bit &&& 1#32)) &&& 1665#32
  let t := (c.zeroExtend 32 + m) - c0Q
  (t + (t.sshiftRight 31 &&& c0Q)).setWidth 16

theorem decomp1BitStep_sound (c : BitVec 16) (bit : BitVec 32) (hc : c.toNat < mlkemQ) :
    (decomp1BitStep c bit).toNat =
      (c.toNat + if bit.toNat % 2 = 1 then 1665 else 0) % mlkemQ := by
  unfold decomp1BitStep
  have hze : (c.zeroExtend 32).toNat = c.toNat := by
    have h16 := c.isLt
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]
  have hbit : bit &&& 1#32 = if bit.toNat % 2 = 1 then 1#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    by_cases h : bit.toNat % 2 = 1 <;> simp [h]
    omega
  rw [hbit]
  have hm : ((0#32 - if bit.toNat % 2 = 1 then 1#32 else 0#32) &&& 1665#32) =
      if bit.toNat % 2 = 1 then 1665#32 else 0#32 := by
    by_cases h : bit.toNat % 2 = 1 <;> simp [h] <;> decide
  rw [hm]
  have hsum : (c.zeroExtend 32 + if bit.toNat % 2 = 1 then 1665#32 else 0#32).toNat =
      c.toNat + if bit.toNat % 2 = 1 then 1665 else 0 := by
    rw [BitVec.toNat_add, hze]
    by_cases h : bit.toNat % 2 = 1
    · simp [h]
      unfold mlkemQ at hc
      omega
    · simp [h]
      unfold mlkemQ at hc
      omega
  let s := c.zeroExtend 32 + if bit.toNat % 2 = 1 then 1665#32 else 0#32
  have hsLt : s.toNat < 4994 := by
    dsimp only [s]
    rw [hsum]
    unfold mlkemQ at hc
    split <;> omega
  have hsub := bv32_sshiftRight31_and (s - c0Q) c0Q
  have hsubLt : (s - c0Q).toNat < 2 ^ 31 ↔ ¬ (s.toNat < 3329) := by
    have hq : c0Q.toNat = 3329 := by decide
    have hsubN : (s - c0Q).toNat = (2 ^ 32 - 3329 + s.toNat) % 2 ^ 32 := by
      rw [BitVec.toNat_sub, hq]
    rw [hsubN]
    by_cases hlt : s.toNat < 3329
    · rw [Nat.mod_eq_of_lt (by omega)]
      constructor <;> intro <;> omega
    · rw [show 2 ^ 32 - 3329 + s.toNat = 2 ^ 32 + (s.toNat - 3329) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      constructor <;> intro <;> omega
  dsimp only
  change ((s - c0Q + ((s - c0Q).sshiftRight 31 &&& c0Q)).setWidth 16).toNat = _
  rw [hsub]
  by_cases hlt : s.toNat < 3329
  · have hn : ¬ ((s - c0Q).toNat < 2 ^ 31) := fun h => hsubLt.mp h hlt
    simp only [hn, ↓reduceIte, BitVec.sub_add_cancel, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : s.toNat < 2 ^ 16)]
    dsimp only [s] at hlt ⊢
    rw [hsum] at hlt ⊢
    unfold mlkemQ
    rw [Nat.mod_eq_of_lt hlt]
  · have hy : (s - c0Q).toNat < 2 ^ 31 := hsubLt.mpr hlt
    simp only [hy, ↓reduceIte, BitVec.add_zero, BitVec.toNat_setWidth]
    have hsubE : (s - c0Q).toNat = s.toNat - 3329 := by
      have := hsLt
      rw [BitVec.toNat_sub, show c0Q.toNat = 3329 by decide,
        show 2 ^ 32 - 3329 + s.toNat = 2 ^ 32 + (s.toNat - 3329) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsubE, Nat.mod_eq_of_lt (by have := hsLt; omega : s.toNat - 3329 < 2 ^ 16)]
    dsimp only [s] at hlt hsLt ⊢
    rw [hsum] at hlt hsLt ⊢
    unfold mlkemQ
    by_cases hb : bit.toNat % 2 = 1 <;> simp only [hb, ↓reduceIte] at hlt hsLt ⊢
    · rw [show c.toNat + 1665 = (c.toNat + 1665 - 3329) + 3329 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega

/-- Apply `n` bits of `w` to `polyA` starting at halfword `idx`. -/
def decomp1WordLoop : Nat → Nat → BitVec 32 → List (BitVec 32) → List (BitVec 32)
  | 0, _, _, pA => pA
  | n + 1, idx, w, pA =>
    let old := if h : idx < 2 * pA.length then words32GetHalf pA idx h else 0#16
    decomp1WordLoop n (idx + 1) (w >>> 1) (words32SetHalf pA idx (decomp1BitStep old w))

theorem decomp1WordLoop_length : ∀ n idx w pA, (decomp1WordLoop n idx w pA).length = pA.length
  | 0, _, _, _ => rfl
  | n + 1, idx, w, pA => by
    unfold decomp1WordLoop
    rw [decomp1WordLoop_length, words32SetHalf_length]

/-- Apply `msgWs` (`8` words = `256` message bits) to `polyA` via `Decompress_1` add. -/
def decomp1ApplyWords : Nat → List (BitVec 32) → List (BitVec 32) → List (BitVec 32)
  | _, [], pA => pA
  | wIdx, w :: ws, pA =>
    decomp1ApplyWords (wIdx + 1) ws (decomp1WordLoop 32 (32 * wIdx) w pA)

theorem decomp1ApplyWords_length : ∀ wIdx ws pA,
    (decomp1ApplyWords wIdx ws pA).length = pA.length
  | _, [], _ => rfl
  | wIdx, w :: ws, pA => by
    unfold decomp1ApplyWords
    rw [decomp1ApplyWords_length, decomp1WordLoop_length]

/-- 1-coefficient `Compress_1` matching `.L_c1_b` (`0x950..0x95c`). -/
def comp1BitStep (c : BitVec 16) : BitVec 32 :=
  if (c.zeroExtend 32 + BitVec.setWidth 32 (Int64.toBitVec (-833))).ult 1664#32
  then 1#32 else 0#32

theorem comp1BitStep_sound (c : BitVec 16) (hc : c.toNat < mlkemQ) :
    (comp1BitStep c).toNat = compress 1 c.toNat := by
  unfold mlkemQ at hc
  unfold comp1BitStep compress mlkemQ
  have hze : (c.zeroExtend 32).toNat = c.toNat := by
    have h16 := c.isLt
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)]
  have h833bv : BitVec.setWidth 32 (Int64.toBitVec (-833)) = 0xfffffcbf#32 := by decide
  rw [h833bv]
  have hult : ((c.zeroExtend 32 + 0xfffffcbf#32).ult 1664#32) =
      decide (833 ≤ c.toNat ∧ c.toNat < 2497) := by
    rw [BitVec.ult, BitVec.toNat_add, hze]
    change decide ((c.toNat + 4294966463) % 4294967296 < 1664) = _
    by_cases hlo : c.toNat < 833
    · rw [Nat.mod_eq_of_lt (by omega)]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [show c.toNat + 4294966463 = 4294967296 + (c.toNat - 833) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hhi : c.toNat < 2497
      · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  rw [hult]
  change (if decide (833 ≤ c.toNat ∧ c.toNat < 2497) then 1#32 else 0#32).toNat =
    ((c.toNat * 4 + 3329) / 6658) % 2
  by_cases h : 833 ≤ c.toNat ∧ c.toNat < 2497
  · simp only [decide_eq_true h, ↓reduceIte]
    change 1 = _
    omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    change 0 = _
    omega

private theorem map_range_push_one (f : Nat → BitVec 32) (wIdx : Nat) :
    ((List.range 1).map fun j => f (wIdx + j)).map (BioIoOp.fifoPush ⟨0, by decide⟩) =
      [BioIoOp.fifoPush ⟨0, by decide⟩ (f wIdx)] := by
  simp [List.range_one]

private theorem map_range_push_succ (f : Nat → BitVec 32) (n wIdx : Nat) :
    ((List.range (n + 1)).map fun j => f (wIdx + j)).map (BioIoOp.fifoPush ⟨0, by decide⟩) =
      [BioIoOp.fifoPush ⟨0, by decide⟩ (f wIdx)] ++
      (((List.range n).map fun j => f (wIdx + 1 + j)).map (BioIoOp.fifoPush ⟨0, by decide⟩)) := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero, List.cons_append,
    List.nil_append]
  congr 2
  funext x
  rw [show wIdx + (x + 1) = wIdx + 1 + x by omega]

/-- Pack `n` `Compress_1` bits into a 32-bit message word starting at halfword `idx`, bit `b`. -/
def comp1WordLoop (pA : List (BitVec 32)) : Nat → Nat → Nat → BitVec 32 → BitVec 32
  | 0, _, _, acc => acc
  | n + 1, idx, b, acc =>
    let c := if h : idx < 2 * pA.length then words32GetHalf pA idx h else 0#16
    comp1WordLoop pA n (idx + 1) (b + 1) (acc ||| (comp1BitStep c <<< b))

/-- Extract all 8 32-bit `Compress_1` message words from `polyA`. -/
def comp1ExtractWords (pA : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 8).map fun wIdx => comp1WordLoop pA 32 (32 * wIdx) 0 0#32

/-! ## 2. PC Traces -/

def vfinD1BitPcs : List (BitVec 32) :=
  [0x900#32, 0x904#32, 0x908#32, 0x90c#32, 0x910#32, 0x914#32, 0x918#32,
   0x91c#32, 0x920#32, 0x924#32, 0x928#32, 0x92a#32, 0x92c#32, 0x92e#32]

def vfinD1WordPcs : List (BitVec 32) :=
  [0x8f8#32, 0x8fc#32] ++ (List.replicate 32 vfinD1BitPcs).flatten ++ [0x930#32]

def vfinC1BitPcs : List (BitVec 32) :=
  [0x950#32, 0x954#32, 0x958#32, 0x95c#32, 0x960#32, 0x962#32, 0x964#32, 0x966#32]

def vfinC1WordPcs : List (BitVec 32) :=
  [0x94c#32, 0x94e#32] ++ (List.replicate 32 vfinC1BitPcs).flatten ++
  [0x968#32, 0x96c#32, 0x96e#32]

noncomputable def c0CmdVFinalizePcs (mode : Nat) : List (BitVec 32) :=
  [0x8d8#32, 0x8dc#32, 0x8de#32, 0x8e0#32] ++
  if mode = 2 then
    [0x93c#32, 0x93e#32, 0x940#32] ++ decompDFullPcs 4 true 0x944#32 ++
    [0x944#32, 0x946#32, 0x948#32] ++ (List.replicate 8 vfinC1WordPcs).flatten ++
    [0x970#32, 0x04c#32, 0x050#32, 0x054#32, 0x056#32]
  else
    [0x8e4#32, 0x8e8#32] ++ cbd2FullPcs true 0x8ec#32 ++
    [0x8ec#32, 0x8f0#32, 0x8f4#32] ++ (List.replicate 8 vfinD1WordPcs).flatten ++
    [0x934#32, 0x938#32, 0x93a#32] ++ compFullPcs 4 (mode == 1)

/-! ## 3. `Decompress_1` Bit & Word Loops (`0x8f8..0x934`) -/

private theorem c0_vfin_d1_bit_exec {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf : List (BitVec 32)} {idx rem : Nat} {w : BitVec 32}
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs)
    (hidx : idx < 256) (hrem : 1 ≤ rem ∧ rem ≤ 32) (hpc : c.pc = 0x900#32)
    (hx10 : c.regs.X10 = w)
    (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : c.regs.X12 = c0PolyABase + 512#32)
    (hx13 : c.regs.X13 = BitVec.ofNat 32 rem) (hx14 : c.regs.X14 = 1665#32) :
    let old := words32GetHalf pA idx (by have := hs.2.2.2.2.1; omega)
    let pA' := words32SetHalf pA idx (decomp1BitStep old w)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = vfinD1BitPcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁ [] vfinD1BitPcs) ∧
      Core0SramState c₁ sh₁ st pA' vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if rem - 1 != 0 then 0x900#32 else 0x930#32) ∧
      c₁.regs.X10 = w >>> 1 ∧
      c₁.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
      c₁.regs.X12 = c0PolyABase + 512#32 ∧
      c₁.regs.X13 = BitVec.ofNat 32 (rem - 1) ∧ c₁.regs.X14 = 1665#32 ∧
      sh₁.fifos = sh.fifos ∧ sh₁.eventBits = sh.eventBits ∧
      sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  let old := words32GetHalf pA idx (by omega)
  let nv := decomp1BitStep old w
  let aH := c0PolyABase + BitVec.ofNat 32 (2 * idx)
  let outPc : BitVec 32 := if rem - 1 != 0 then 0x900#32 else 0x930#32
  let L : LeakTrace 32 :=
    [.fetch 0x900#32 4, .load aH .W16, .fetch 0x904#32 4, .fetch 0x908#32 4,
     .fetch 0x90c#32 4, .fetch 0x910#32 4, .fetch 0x914#32 4, .fetch 0x918#32 4,
     .fetch 0x91c#32 4, .fetch 0x920#32 4, .fetch 0x924#32 4, .store aH .W16,
     .fetch 0x928#32 2, .fetch 0x92a#32 2, .fetch 0x92c#32 2, .fetch 0x92e#32 2,
     .branch (rem - 1 != 0)]
  have hremSub : BitVec.ofNat 32 rem + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
      BitVec.ofNat 32 (rem - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.setWidth 32 (Int64.toBitVec (-1))).toNat = 2 ^ 32 - 1 by decide]
    omega
  have hbne : (BitVec.ofNat 32 (rem - 1) != 0#32) = (rem - 1 != 0) := by
    by_cases h : rem - 1 = 0
    · rw [h]
      decide
    · rw [bne_iff_ne.mpr h, bne_iff_ne]
      intro heq
      have hn := congrArg BitVec.toNat heq
      simp at hn
      omega
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hstE, hpE, hvbE, h1x10, h1x11, h1x13, h1pres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x900) (hi := 0x930) (pc₀ := 0x900) (ra := outPc) (L := L)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = words32SetHalf pA idx nv ∧ vb₁ = vecBuf ∧
        rf.get .x10 = w >>> 1 ∧ rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
        rf.get .x13 = BitVec.ofNat 32 (rem - 1) ∧
        ∀ r : Reg, r.toNat ∉ [5, 6, 10, 11, 13, 15] → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide : vfinD1BitPcs.all c0PcPure = true) pc
        (by simpa [L, fetchPcsOfLeak, vfinD1BitPcs] using hpc'))
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx3' : dr.get .x3 = c0Q := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hreg.2.1
        have hx10' : dr.get .x10 = w := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx10
        have hx11' : dr.get .x11 = aH := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx11
        have hx13' : dr.get .x13 = BitVec.ofNat 32 rem := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx13
        have hx14' : dr.get .x14 = 1665#32 := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx14
        bct_step ⟨.LHU .x15 ⟨.x11, .int64 0⟩⟩
        rw [hx11', words32_load16_sep (ws := pA) (base := c0PolyABase) (j := idx)
          (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) (by ecancel)]
        bct_step ⟨.ANDI .x5 .x10 (.int64 1)⟩
        rw [hx10', show BitVec.setWidth 32 (Int64.toBitVec 1) = 1#32 by decide]
        bct_step ⟨.SUB .x5 .x0 .x5⟩
        bct_step ⟨.AND .x5 .x5 .x14⟩
        rw [hx14']
        bct_step ⟨.ADD .x15 .x15 .x5⟩
        bct_step ⟨.SUB .x5 .x15 .x3⟩
        rw [hx3']
        bct_step ⟨.SRAI .x6 .x5 31⟩
        bct_step ⟨.AND .x6 .x6 .x3⟩
        rw [hx3']
        bct_step ⟨.ADD .x15 .x5 .x6⟩
        bct_step ⟨.SH .x15 ⟨.x11, .int64 0⟩⟩
        rw [hx11']
        refine words32_store16_sep_cont (ws := pA) (base := c0PolyABase) (j := idx)
          (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) (by ecancel) fun dm1 hdm1 => ?_
        have hdm1' : dm1 =⋆ Eq ((words32ToBytes (words32SetHalf pA idx nv)).At c0PolyABase) ⋆
            (Eq ((words32ToBytes c0RodataWords).At c0RodataBase) ⋆
              (Eq ((words32ToBytes st).At c0StackBase) ⋆
                (Eq ((words32ToBytes vecBuf).At c0VecBufBase) ⋆ (R ⋆ Std.ExtHashMap.emp)))) := hdm1
        bct_step ⟨.SRLI .x10 .x10 1⟩
        rw [hx10']
        bct_step ⟨.ADDI .x11 .x11 (.int64 2)⟩
        rw [hx11', c0PolyA_half_add2 idx]
        bct_step ⟨.ADDI .x13 .x13 (.int64 (-1))⟩
        rw [hx13', hremSub]
        bct_step ⟨.BNE .x13 .x0 (.int64 (-46))⟩
        rw [hbne]
        by_cases hc : (rem - 1 != 0) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x92e 0x930 (-46) 0x900
          refine .done _ ⟨by
              simp only [outPc, hc, ↓reduceIte]
              exact (int64_ofNat_eq_zeroExtend 0x900 (by decide)).symm,
            ⟨st, words32SetHalf pA idx nv, vecBuf, hstL, by simp [words32SetHalf_length, hpL],
              hvL, by ecancel, rfl, rfl, rfl,
              by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                not_false_eq_true],
              by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                not_false_eq_true],
              by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)), hregs]⟩,
            by simp [L, aH, hc]⟩
        · have hcf : (rem - 1 != 0) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
              simp only [outPc, hcf, Bool.false_eq_true, ↓reduceIte]
              exact (int64_ofNat_eq_zeroExtend 0x930 (by decide)).symm,
            ⟨st, words32SetHalf pA idx nv, vecBuf, hstL, by simp [words32SetHalf_length, hpL],
              hvL, by ecancel, rfl, rfl, rfl,
              by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                not_false_eq_true],
              by simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
                not_false_eq_true],
              by simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2.2.2)), hregs]⟩,
            by simp [L, aH, hcf]⟩)
  rw [hstE, hpE, hvbE] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [5, 6, 10, 11, 13, 15] →
      c₁.regs.get r = c.regs.get r := fun r hr hnm => by
    rw [hreg₁ r hr, h1pres r hnm, c.toScratchRegFile_get_lt16 hr]
  exact ⟨c₁, sh₁, fun clks hcl => by
      simpa [L, fetchPcsOfLeak, vfinD1BitPcs] using hExec clks (by
        simpa [L, fetchPcsOfLeak, vfinD1BitPcs] using hcl),
    hs₁, core0RegInv_of_pres hreg hrc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc₁, (hreg₁ .x10 (by decide)).trans h1x10, (hreg₁ .x11 (by decide)).trans h1x11,
    (hrc .x12 (by decide) (by decide)).trans hx12, (hreg₁ .x13 (by decide)).trans h1x13,
    (hrc .x14 (by decide) (by decide)).trans hx14, hf₁, he₁, hfe₁⟩

private theorem c0_vfin_d1_bits_exec {st vecBuf : List (BitVec 32)} :
    ∀ (n idx : Nat) (w : BitVec 32) (pA : List (BitVec 32))
      (c : BioCoreState) (sh : BioSharedState),
      1 ≤ n → n ≤ 32 → idx + n ≤ 256 →
      Core0SramState c sh st pA vecBuf → Core0RegInv c.regs → c.pc = 0x900#32 →
      c.regs.X10 = w → c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx) →
      c.regs.X12 = c0PolyABase + 512#32 → c.regs.X13 = BitVec.ofNat 32 n →
      c.regs.X14 = 1665#32 →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE [] (List.replicate n vfinD1BitPcs).flatten ∧
        Core0SramState cE shE st (decomp1WordLoop n idx w pA) vecBuf ∧ Core0RegInv cE.regs ∧
        cE.pc = 0x930#32 ∧ cE.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + n)) ∧
        cE.regs.X12 = c0PolyABase + 512#32 ∧ cE.regs.X14 = 1665#32 ∧
        shE.fifos = sh.fifos ∧ shE.eventBits = sh.eventBits ∧
        shE.fifoEvents = sh.fifoEvents := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ h1
    omega
  | succ m ih =>
    intro idx w pA c sh _ hle hbound hs hreg hpc' hx10' hx11' hx12' hx13' hx14'
    obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x10, h1x11, h1x12, h1x13, h1x14, hf1', he1',
      hfe1'⟩ :=
      c0_vfin_d1_bit_exec hs hreg (by omega) ⟨by omega, hle⟩ hpc' hx10' hx11' hx12' hx13' hx14'
    have hidxLt : idx < 2 * pA.length := by
      have := hs.2.2.2.2.1
      omega
    cases m with
    | zero =>
      have hp1 : (List.replicate 1 vfinD1BitPcs).flatten = vfinD1BitPcs := by
        simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hlp : decomp1WordLoop 1 idx w pA =
          words32SetHalf pA idx (decomp1BitStep (words32GetHalf pA idx hidxLt) w) := by
        unfold decomp1WordLoop
        simp only [dite_eq_left hidxLt]
        rfl
      refine ⟨c1, sh1, by rw [hp1]; exact Core0HostExec.of_coreIoExec hStep,
        by rw [hlp]; exact hs1,
        hreg1, by simpa using hpc1, h1x11, h1x12, h1x14, hf1', he1', hfe1'⟩
    | succ m' =>
      have hCont : (m' + 1 != 0) = true := rfl
      obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hEx11, hEx12, hEx14, hfE, heE, hfeE⟩ :=
        ih (idx + 1) (w >>> 1) _ c1 sh1 (by omega) (by omega) (by omega) hs1 hreg1
          (by simpa [hCont] using hpc1) h1x10 h1x11 h1x12 (by simpa using h1x13) h1x14
      have hpS : (List.replicate (m' + 2) vfinD1BitPcs).flatten =
          vfinD1BitPcs ++ (List.replicate (m' + 1) vfinD1BitPcs).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      have hlp : decomp1WordLoop (m' + 2) idx w pA =
          decomp1WordLoop (m' + 1) (idx + 1) (w >>> 1)
            (words32SetHalf pA idx (decomp1BitStep (words32GetHalf pA idx hidxLt) w)) := by
        conv => lhs; unfold decomp1WordLoop
        simp only [dite_eq_left hidxLt]
      refine ⟨cE, shE,
        by
          rw [hpS]
          have hT := (Core0HostExec.of_coreIoExec hStep).trans hRest
          rwa [List.nil_append] at hT,
        by rw [hlp]; exact hsE,
        hregE, hpcE, by rw [hEx11, show idx + 1 + (m' + 1) = idx + (m' + 2) by omega],
        hEx12, hEx14, hfE.trans hf1', heE.trans he1', hfeE.trans hfe1'⟩

/-- Full 8-word `Decompress_1` add loop (`0x8f8..0x934`). -/
theorem c0_vfin_d1_words_exec {st vecBuf expTail : List (BitVec 32)} :
    ∀ (n wIdx : Nat) (pA ws' : List (BitVec 32)) (c : BioCoreState) (sh : BioSharedState),
      wIdx + n = 8 → 1 ≤ n → ws'.length = n →
      Core0SramState c sh st pA vecBuf → Core0RegInv c.regs → c.pc = 0x8f8#32 →
      c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (32 * wIdx)) →
      c.regs.X12 = c0PolyABase + 512#32 → c.regs.X14 = 1665#32 →
      (sh.fifos.get ⟨0, by decide⟩).entries = ws' ++ expTail →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE (ws'.map (BioIoOp.fifoPop ⟨0, by decide⟩))
          (List.replicate n vfinD1WordPcs).flatten ∧
        Core0SramState cE shE st (decomp1ApplyWords wIdx ws' pA) vecBuf ∧
        Core0RegInv cE.regs ∧ cE.pc = 0x934#32 ∧
        (shE.fifos.get ⟨0, by decide⟩).entries = expTail ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ h1
    omega
  | succ m ih =>
    intro wIdx pA ws' c sh hsum _ hlen hs hreg hpc' hx11' hx12' hx14' hf0C
    match ws', hlen, hf0C with
    | [], hlen, _ => simp at hlen
    | mw :: mwRest, hlen, hf0C =>
      obtain ⟨dM, hdecM, hszM, hopM, hwfM⟩ := c0_bioDecode_spec hs.2.2.1 0x8f8 4
        (.ADDI .x10 .x16 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
      rw [← hpc'] at hdecM
      let cPM : BioCoreState := { setBioScratch c .x10 mw with pc := 0x8fc#32 }
      let shPM : BioSharedState :=
        { sh with fifos := sh.fifos.set ⟨0, by decide⟩ (sh.fifos.get ⟨0, by decide⟩).pop.2 }
      have hPopM : ∀ clk,
          CoreIoExec 0 c sh [clk] cPM shPM [.fifoPop ⟨0, by decide⟩ mw] [0x8f8#32] :=
        fun clk => by
          have h := c0_step_fifoPop (fid := ⟨0, by decide⟩) (rd := .x10) (isAdd := false) clk
            hs.1 hs.2.1 hdecM hwfM (by simpa [fifoReg] using hopM) (by decide) (by decide) hf0C
          rw [hpc', hszM,
            show ((0x8f8#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x8fc#32 by decide] at h
          exact h
      have hsPM : Core0SramState cPM shPM st pA vecBuf :=
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1,
         hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
      obtain ⟨cS, shS, stS, pS, vbS, rfS, hLi, hsS, hpcS, hregS, _, _,
          ⟨hstS, hpS, hvbS, hSx13, hSpres⟩, hfS, heS, hfeS⟩ :=
        c0_lift_subr_pcs (lo := 0x8fc) (hi := 0x900) (pc₀ := 0x8fc) (ra := 0x900#32)
          (L := [.fetch 0x8fc#32 4])
          (fun rf st' p' vb' => st' = st ∧ p' = pA ∧ vb' = vecBuf ∧ rf.get .x13 = 32#32 ∧
            ∀ r : Reg, r ≠ .x13 → rf.get r = cPM.toScratchRegFile.get r)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc'' => by
            simp only [fetchPcsOfLeak, List.mem_singleton] at hpc''
            rw [hpc'']
            decide)
          hsPM rfl
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩
            dsimp only at hregs hmem ⊢
            bct_step ⟨.ADDI .x13 .x0 (.int64 32)⟩
            refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x900 (by decide)).symm,
              ⟨st, pA, vecBuf, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same],
                fun r hr => by
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, rfl⟩)
      rw [hstS, hpS, hvbS] at hsS
      have hSrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [13] → cS.regs.get r = cPM.regs.get r :=
        fun r hr hnm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
          rw [hregS r hr, hSpres r (reg_ne_of_toNat_ne hnm), cPM.toScratchRegFile_get_lt16 hr]
      have hregPM : Core0RegInv cPM.regs := hreg
      have hregS' := core0RegInv_of_pres hregPM hSrc
        (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨cB, shB, hBits, hsB, hregB, hpcB, hBx11, hBx12, hBx14, hfB, heB, hfeB⟩ :=
        c0_vfin_d1_bits_exec 32 (32 * wIdx) mw pA cS shS (by decide) (by decide) (by omega)
          hsS hregS' hpcS
          (by
            change cS.regs.get .x10 = _
            rw [hSrc .x10 (by decide) (by decide)]
            rfl)
          ((hSrc .x11 (by decide) (by decide)).trans hx11')
          ((hSrc .x12 (by decide) (by decide)).trans hx12')
          ((hregS .x13 (by decide)).trans hSx13)
          ((hSrc .x14 (by decide) (by decide)).trans hx14')
      let nxtPc : BitVec 32 := if wIdx + 1 != 8 then 0x8f8#32 else 0x934#32
      have hbneW : (c0PolyABase + BitVec.ofNat 32 (2 * (32 * wIdx + 32)) != c0PolyABase + 512#32) =
          (wIdx + 1 != 8) := by
        by_cases h : wIdx + 1 = 8
        · rw [show 32 * wIdx + 32 = 256 by omega, h]
          decide
        · rw [bne_iff_ne.mpr h, bne_iff_ne]
          intro heq
          have hn := congrArg BitVec.toNat heq
          simp only [c0PolyABase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn
          omega
      obtain ⟨cBr, shBr, stBr, pBr, vbBr, rfBr, hBr, hsBr, hpcBr, hregBr, _, _,
          ⟨hstBr, hpBr, hvbBr, hBrRf⟩, hfBr, heBr, hfeBr⟩ :=
        c0_lift_subr_pcs (lo := 0x930) (hi := 0x934) (pc₀ := 0x930) (ra := nxtPc)
          (L := [.fetch 0x930#32 4, .branch (wIdx + 1 != 8)])
          (fun rf st' p' vb' => st' = st ∧ p' = decomp1WordLoop 32 (32 * wIdx) mw pA ∧
            vb' = vecBuf ∧ rf = cB.toScratchRegFile)
          (by decide) (by decide) (by decide) (by decide)
          (fun pc hpc'' => by
            simp only [fetchPcsOfLeak, List.mem_singleton] at hpc''
            rw [hpc'']
            decide)
          hsB hpcB
          (fun d R hregs hmem => by
            rcases d with ⟨dr, dm, dc⟩
            dsimp only at hregs hmem ⊢
            have hx11'' : dr.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (32 * wIdx + 32)) := by
              rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]
              exact hBx11
            have hx12'' : dr.get .x12 = c0PolyABase + 512#32 := by
              rw [hregs, cB.toScratchRegFile_get_lt16 (by decide)]
              exact hBx12
            bct_step ⟨.BNE .x11 .x12 (.int64 (-56))⟩
            rw [hx11'', hx12'', hbneW]
            by_cases hc : (wIdx + 1 != 8) = true
            · simp only [hc, ↓reduceIte]
              bct_jmp 0x930 0x934 (-56) 0x8f8
              refine .done _ ⟨by
                  simp only [nxtPc, hc, ↓reduceIte]
                  exact (int64_ofNat_eq_zeroExtend 0x8f8 (by decide)).symm,
                ⟨st, decomp1WordLoop 32 (32 * wIdx) mw pA, vecBuf, hs.2.2.2.1,
                  by rw [decomp1WordLoop_length]; exact hs.2.2.2.2.1,
                  hs.2.2.2.2.2.1, hmem, rfl, rfl, rfl, hregs⟩, by simp⟩
            · have hcf : (wIdx + 1 != 8) = false := Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
              refine .done _ ⟨by
                  simp only [nxtPc, hcf, Bool.false_eq_true, ↓reduceIte]
                  exact (int64_ofNat_eq_zeroExtend 0x934 (by decide)).symm,
                ⟨st, decomp1WordLoop 32 (32 * wIdx) mw pA, vecBuf, hs.2.2.2.1,
                  by rw [decomp1WordLoop_length]; exact hs.2.2.2.2.1,
                  hs.2.2.2.2.2.1, hmem, rfl, rfl, rfl, hregs⟩, by simp⟩)
      rw [hstBr, hpBr, hvbBr] at hsBr
      have hBrrc : ∀ r : Reg, r.toNat < 16 → cBr.regs.get r = cB.regs.get r := fun r hr => by
        rw [hregBr r hr, hBrRf, cB.toScratchRegFile_get_lt16 hr]
      have hregBr' := core0RegInv_of_pres (clob := []) hregB (fun r hr _ => hBrrc r hr)
        (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfBr0 : (shBr.fifos.get ⟨0, by decide⟩).entries = mwRest ++ expTail := by
        rw [hfBr, hfB, hfS]
        dsimp only [shPM]
        rw [Vec4.get_set_same]
        cases hf : sh.fifos.get ⟨0, by decide⟩ with
        | mk es lr =>
          simp only [hf] at hf0C
          simp [BioFifo.pop, hf0C]
      have hfBrOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shBr.fifos.get fid = sh.fifos.get fid :=
        fun fid h0 => by
          rw [hfBr, hfB, hfS]
          dsimp only [shPM]
          exact Vec4.get_set_of_ne _ (Ne.symm h0) _
      have hOne : Core0HostExec c sh cBr shBr [.fifoPop ⟨0, by decide⟩ mw] vfinD1WordPcs := by
        have h := (((Core0HostExec.of_single hPopM).trans (Core0HostExec.of_coreIoExec hLi)).trans
          hBits).trans (Core0HostExec.of_coreIoExec hBr)
        have hpcs : [0x8f8#32] ++ fetchPcsOfLeak [.fetch 0x8fc#32 4] ++
            (List.replicate 32 vfinD1BitPcs).flatten ++
            fetchPcsOfLeak [.fetch 0x930#32 4, .branch (wIdx + 1 != 8)] = vfinD1WordPcs := by
          unfold vfinD1WordPcs
          simp only [fetchPcsOfLeak, List.cons_append, List.nil_append]
        have hops : [BioIoOp.fifoPop ⟨0, by decide⟩ mw] ++ [] ++ [] ++ [] =
            [BioIoOp.fifoPop ⟨0, by decide⟩ mw] := rfl
        rwa [hpcs, hops] at h
      cases m with
      | zero =>
        have hNil : mwRest = [] := List.eq_nil_of_length_eq_zero (by
          simp only [List.length_cons] at hlen
          omega)
        subst hNil
        have hEnd : (wIdx + 1 != 8) = false := by
          rw [show wIdx + 1 = 8 by omega]
          rfl
        refine ⟨cBr, shBr, ?_, by simpa [decomp1ApplyWords] using hsBr, hregBr',
          by simpa [nxtPc, hEnd] using hpcBr, by simpa using hfBr0, hfBrOth,
          heBr.trans (heB.trans heS), hfeBr.trans (hfeB.trans hfeS)⟩
        have hp1 : (List.replicate 1 vfinD1WordPcs).flatten = vfinD1WordPcs := by
          simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hp1]
        exact hOne
      | succ m' =>
        have hCont : (wIdx + 1 != 8) = true := by
          simp only [bne_iff_ne, ne_eq]
          omega
        obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hfE0, hfEOth, heE, hfeE⟩ :=
          ih (wIdx + 1) _ mwRest cBr shBr (by omega) (by omega) (by simp at hlen; omega)
            hsBr hregBr' (by simpa [nxtPc, hCont] using hpcBr)
            ((hBrrc .x11 (by decide)).trans (by
              change cB.regs.X11 = _
              rw [hBx11, show 32 * wIdx + 32 = 32 * (wIdx + 1) by omega]))
            ((hBrrc .x12 (by decide)).trans hBx12)
            ((hBrrc .x14 (by decide)).trans hBx14) hfBr0
        refine ⟨cE, shE, ?_, by simpa [decomp1ApplyWords] using hsE, hregE, hpcE, hfE0,
          fun fid h0 => (hfEOth fid h0).trans (hfBrOth fid h0),
          heE.trans (heBr.trans (heB.trans heS)), hfeE.trans (hfeBr.trans (hfeB.trans hfeS))⟩
        have hAll := hOne.trans hRest
        have hpS : (List.replicate (m' + 2) vfinD1WordPcs).flatten =
            vfinD1WordPcs ++ (List.replicate (m' + 1) vfinD1WordPcs).flatten := by
          rw [List.replicate_succ, List.flatten_cons]
        rw [hpS, List.map_cons, ← List.singleton_append]
        exact hAll

/-! ## 4. `Compress_1` Bit & Word Loops (`0x94c..0x970`) -/

private theorem c0_vfin_c1_bit_exec {c : BioCoreState} {sh : BioSharedState}
    {st pA vecBuf : List (BitVec 32)} {idx b : Nat} {acc : BitVec 32}
    (hs : Core0SramState c sh st pA vecBuf) (hreg : Core0RegInv c.regs)
    (hidx : idx < 256) (hb : b < 32) (hpc : c.pc = 0x950#32)
    (hx11 : c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx))
    (hx12 : c.regs.X12 = acc) (hx14 : c.regs.X14 = 1664#32)
    (hx15 : c.regs.X15 = 0xffffffe0#32 + BitVec.ofNat 32 b) :
    let hval := words32GetHalf pA idx (by have := hs.2.2.2.2.1; omega)
    let acc' := acc ||| (comp1BitStep hval <<< b)
    ∃ (c₁ : BioCoreState) (sh₁ : BioSharedState),
      (∀ clks : List (BitVec 30), clks.length = vfinC1BitPcs.length →
        CoreIoExec 0 c sh clks c₁ sh₁ [] vfinC1BitPcs) ∧
      Core0SramState c₁ sh₁ st pA vecBuf ∧ Core0RegInv c₁.regs ∧
      c₁.pc = (if b + 1 != 32 then 0x950#32 else 0x968#32) ∧
      c₁.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧
      c₁.regs.X12 = acc' ∧ c₁.regs.X13 = c.regs.X13 ∧ c₁.regs.X14 = 1664#32 ∧
      c₁.regs.X15 = 0xffffffe0#32 + BitVec.ofNat 32 (b + 1) ∧
      sh₁.fifos = sh.fifos ∧ sh₁.eventBits = sh.eventBits ∧
      sh₁.fifoEvents = sh.fifoEvents := by
  dsimp only
  have hstL := hs.2.2.2.1
  have hpL := hs.2.2.2.2.1
  have hvL := hs.2.2.2.2.2.1
  let hval := words32GetHalf pA idx (by omega)
  let acc' := acc ||| (comp1BitStep hval <<< b)
  let aH := c0PolyABase + BitVec.ofNat 32 (2 * idx)
  let outPc : BitVec 32 := if b + 1 != 32 then 0x950#32 else 0x968#32
  let L : LeakTrace 32 :=
    [.fetch 0x950#32 4, .load aH .W16, .fetch 0x954#32 4, .fetch 0x958#32 4,
     .fetch 0x95c#32 4, .fetch 0x960#32 2, .fetch 0x962#32 2, .fetch 0x964#32 2,
     .fetch 0x966#32 2, .branch (b + 1 != 32)]
  have hsh : (0xffffffe0#32 + BitVec.ofNat 32 b).toNat % 32 = b := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hinc : (0xffffffe0#32 + BitVec.ofNat 32 b) + BitVec.setWidth 32 (Int64.toBitVec 1) =
      0xffffffe0#32 + BitVec.ofNat 32 (b + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (BitVec.setWidth 32 (Int64.toBitVec 1)).toNat = 1 by decide]
    omega
  have hbne : (0xffffffe0#32 + BitVec.ofNat 32 (b + 1) != 0#32) = (b + 1 != 32) := by
    by_cases h : b + 1 = 32
    · rw [h]
      decide
    · rw [bne_iff_ne.mpr h, bne_iff_ne]
      intro heq
      have hn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hn
      omega
  obtain ⟨c₁, sh₁, st₁, p₁, vb₁, rf₁, hExec, hs₁, hpc₁, hreg₁, _, _,
      ⟨hstE, hpE, hvbE, h1x11, h1x12, h1x15, h1pres⟩, hf₁, he₁, hfe₁⟩ :=
    c0_lift_subr_pcs (lo := 0x950) (hi := 0x968) (pc₀ := 0x950) (ra := outPc) (L := L)
      (fun rf st₁ p₁ vb₁ => st₁ = st ∧ p₁ = pA ∧ vb₁ = vecBuf ∧
        rf.get .x11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + 1)) ∧ rf.get .x12 = acc' ∧
        rf.get .x15 = 0xffffffe0#32 + BitVec.ofNat 32 (b + 1) ∧
        ∀ r : Reg, r.toNat ∉ [10, 11, 12, 15] → rf.get r = c.toScratchRegFile.get r)
      (by decide) (by decide) (by decide) (by decide)
      (fun pc hpc' => List.all_eq_true.mp (by decide : vfinC1BitPcs.all c0PcPure = true) pc
        (by simpa [L, fetchPcsOfLeak, vfinC1BitPcs] using hpc'))
      hs hpc
      (fun d R hregs hmem => by
        rcases d with ⟨dr, dm, dc⟩
        dsimp only at hregs hmem ⊢
        have hx11' : dr.get .x11 = aH := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx11
        have hx12' : dr.get .x12 = acc := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx12
        have hx14' : dr.get .x14 = 1664#32 := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx14
        have hx15' : dr.get .x15 = 0xffffffe0#32 + BitVec.ofNat 32 b := by
          rw [hregs, c.toScratchRegFile_get_lt16 (by decide)]
          exact hx15
        bct_step ⟨.LHU .x10 ⟨.x11, .int64 0⟩⟩
        rw [hx11', words32_load16_sep (ws := pA) (base := c0PolyABase) (j := idx)
          (by omega) (by omega) rfl (c0PolyA_half_al idx hidx) (by ecancel)]
        bct_step ⟨.ADDI .x10 .x10 (.int64 (-833))⟩
        bct_step ⟨.SLTU .x10 .x10 .x14⟩
        rw [hx14']
        bct_step ⟨.SLL .x10 .x10 .x15⟩
        rw [hx15', hsh]
        bct_step ⟨.OR .x12 .x12 .x10⟩
        rw [hx12']
        bct_step ⟨.ADDI .x11 .x11 (.int64 2)⟩
        rw [hx11', c0PolyA_half_add2 idx]
        bct_step ⟨.ADDI .x15 .x15 (.int64 1)⟩
        rw [hx15', hinc]
        bct_step ⟨.BNE .x15 .x0 (.int64 (-22))⟩
        rw [hbne]
        by_cases hc : (b + 1 != 32) = true
        · simp only [hc, ↓reduceIte]
          bct_jmp 0x966 0x968 (-22) 0x950
          refine .done _ ⟨by
              simp only [outPc, hc, ↓reduceIte]
              exact (int64_ofNat_eq_zeroExtend 0x950 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by
                simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
                  not_false_eq_true]
                rfl,
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
            by simp [L, aH, hc]⟩
        · have hcf : (b + 1 != 32) = false := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
          refine .done _ ⟨by
              simp only [outPc, hcf, Bool.false_eq_true, ↓reduceIte]
              exact (int64_ofNat_eq_zeroExtend 0x968 (by decide)).symm,
            ⟨st, pA, vecBuf, hstL, hpL, hvL, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by
                simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
                  not_false_eq_true]
                rfl,
              by simp [RegFile.get_set_same],
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2.2.1)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩,
            by simp [L, aH, hcf]⟩)
  rw [hstE, hpE, hvbE] at hs₁
  have hrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [10, 11, 12, 15] →
      c₁.regs.get r = c.regs.get r := fun r hr hnm => by
    rw [hreg₁ r hr, h1pres r hnm, c.toScratchRegFile_get_lt16 hr]
  exact ⟨c₁, sh₁, fun clks hcl => by
      simpa [L, fetchPcsOfLeak, vfinC1BitPcs] using hExec clks (by
        simpa [L, fetchPcsOfLeak, vfinC1BitPcs] using hcl),
    hs₁, core0RegInv_of_pres hreg hrc (by decide) (by decide) (by decide) (by decide) (by decide),
    hpc₁, (hreg₁ .x11 (by decide)).trans h1x11, (hreg₁ .x12 (by decide)).trans h1x12,
    hrc .x13 (by decide) (by decide), (hrc .x14 (by decide) (by decide)).trans hx14,
    (hreg₁ .x15 (by decide)).trans h1x15, hf₁, he₁, hfe₁⟩

private theorem c0_vfin_c1_bits_exec {st pDec vecBuf : List (BitVec 32)} :
    ∀ (n idx b : Nat) (acc : BitVec 32) (c : BioCoreState) (sh : BioSharedState),
      b + n = 32 → 1 ≤ n → idx + n ≤ 256 →
      Core0SramState c sh st pDec vecBuf → Core0RegInv c.regs → c.pc = 0x950#32 →
      c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * idx) → c.regs.X12 = acc →
      c.regs.X14 = 1664#32 → c.regs.X15 = 0xffffffe0#32 + BitVec.ofNat 32 b →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE [] (List.replicate n vfinC1BitPcs).flatten ∧
        Core0SramState cE shE st pDec vecBuf ∧ Core0RegInv cE.regs ∧ cE.pc = 0x968#32 ∧
        cE.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (idx + n)) ∧
        cE.regs.X12 = comp1WordLoop pDec n idx b acc ∧ cE.regs.X13 = c.regs.X13 ∧
        cE.regs.X14 = 1664#32 ∧
        shE.fifos = sh.fifos ∧ shE.eventBits = sh.eventBits ∧
        shE.fifoEvents = sh.fifoEvents := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ h1
    omega
  | succ m ih =>
    intro idx b acc c sh hsum _ hle hs hreg hpc' hx11' hx12' hx14' hx15'
    obtain ⟨c1, sh1, hStep, hs1, hreg1, hpc1, h1x11, h1x12, h1x13, h1x14, h1x15,
        hf1', he1', hfe1'⟩ :=
      c0_vfin_c1_bit_exec hs hreg (by omega) (by omega) hpc' hx11' hx12' hx14' hx15'
    have hidxLt : idx < 2 * pDec.length := by
      have := hs.2.2.2.2.1
      omega
    cases m with
    | zero =>
      have hEnd : (b + 1 != 32) = false := by
        rw [show b + 1 = 32 by omega]
        rfl
      have hp1 : (List.replicate 1 vfinC1BitPcs).flatten = vfinC1BitPcs := by
        simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine ⟨c1, sh1, by rw [hp1]; exact Core0HostExec.of_coreIoExec hStep, hs1, hreg1,
        by simpa [hEnd] using hpc1, h1x11,
        by
          rw [h1x12]
          unfold comp1WordLoop
          simp only [dite_eq_left hidxLt]
          rfl,
        h1x13, h1x14, hf1', he1', hfe1'⟩
    | succ m' =>
      have hCont : (b + 1 != 32) = true := by
        simp only [bne_iff_ne, ne_eq]
        omega
      obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hEx11, hEx12, hEx13, hEx14, hfE, heE, hfeE⟩ :=
        ih (idx + 1) (b + 1) _ c1 sh1 (by omega) (by omega) (by omega) hs1 hreg1
          (by simpa [hCont] using hpc1) h1x11 h1x12 h1x14 h1x15
      have hpS : (List.replicate (m' + 2) vfinC1BitPcs).flatten =
          vfinC1BitPcs ++ (List.replicate (m' + 1) vfinC1BitPcs).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      refine ⟨cE, shE,
        by
          rw [hpS]
          have hT := (Core0HostExec.of_coreIoExec hStep).trans hRest
          rwa [List.nil_append] at hT,
        hsE, hregE, hpcE, by rw [hEx11, show idx + 1 + (m' + 1) = idx + (m' + 2) by omega],
        by
          rw [hEx12]
          conv => rhs; unfold comp1WordLoop
          simp only [dite_eq_left hidxLt],
        hEx13.trans h1x13, hEx14, hfE.trans hf1', heE.trans he1', hfeE.trans hfe1'⟩

/-- Full 8-word `Compress_1` extract + push loop (`0x94c..0x970`). -/
theorem c0_vfin_c1_words_exec {st pDec vecBuf : List (BitVec 32)} :
    ∀ (n wIdx : Nat) (c : BioCoreState) (sh : BioSharedState),
      wIdx + n = 8 → 1 ≤ n →
      Core0SramState c sh st pDec vecBuf → Core0RegInv c.regs → c.pc = 0x94c#32 →
      c.regs.X11 = c0PolyABase + BitVec.ofNat 32 (2 * (32 * wIdx)) →
      c.regs.X13 = BitVec.ofNat 32 n → c.regs.X14 = 1664#32 →
      (sh.fifos.get ⟨0, by decide⟩).entries = [] →
      ∃ (cE : BioCoreState) (shE : BioSharedState),
        Core0HostExec c sh cE shE
          (((List.range n).map fun j => comp1WordLoop pDec 32 (32 * (wIdx + j)) 0 0#32).map
            (BioIoOp.fifoPush ⟨0, by decide⟩))
          (List.replicate n vfinC1WordPcs).flatten ∧
        Core0SramState cE shE st pDec vecBuf ∧ Core0RegInv cE.regs ∧ cE.pc = 0x970#32 ∧
        (shE.fifos.get ⟨0, by decide⟩).entries = [] ∧
        (∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shE.fifos.get fid = sh.fifos.get fid) ∧
        shE.eventBits = sh.eventBits ∧ shE.fifoEvents = sh.fifoEvents := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ h1
    omega
  | succ m ih =>
    intro wIdx c sh hsum _ hs hreg hpc' hx11' hx13' hx14' hf0C
    obtain ⟨cI, shI, stI, pI, vbI, rfI, hInit, hsI, hpcI, hregI, _, _,
        ⟨hstI, hpI, hvbI, hIx12, hIx15, hIpres⟩, hfI, heI, hfeI⟩ :=
      c0_lift_subr_pcs (lo := 0x94c) (hi := 0x950) (pc₀ := 0x94c) (ra := 0x950#32)
        (L := [.fetch 0x94c#32 2, .fetch 0x94e#32 2])
        (fun rf st' p' vb' => st' = st ∧ p' = pDec ∧ vb' = vecBuf ∧
          rf.get .x12 = 0#32 ∧ rf.get .x15 = 0xffffffe0#32 + BitVec.ofNat 32 0 ∧
          ∀ r : Reg, r.toNat ∉ [12, 15] → rf.get r = c.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc'' => List.all_eq_true.mp (by decide :
          ([0x94c#32, 0x94e#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc''))
        hs hpc'
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          bct_step ⟨.ADDI .x12 .x0 (.int64 0)⟩
          bct_step ⟨.ADDI .x15 .x0 (.int64 (-32))⟩
          refine .done _ ⟨(int64_ofNat_eq_zeroExtend 0x950 (by decide)).symm,
            ⟨st, pDec, vecBuf, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hmem, rfl, rfl, rfl,
              by simp [RegFile.get_set_of_ne, RegFile.get_set_same],
              by
                simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true]
                decide,
              fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                dsimp only
                rw [RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.2)),
                  RegFile.get_set_of_ne _ (reg_ne_of_toNat_ne (Ne.symm hr.1)), hregs]⟩, rfl⟩)
    rw [hstI, hpI, hvbI] at hsI
    have hIrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [12, 15] → cI.regs.get r = c.regs.get r :=
      fun r hr hnm => by rw [hregI r hr, hIpres r hnm, c.toScratchRegFile_get_lt16 hr]
    have hregI' := core0RegInv_of_pres hreg hIrc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨cB, shB, hBits, hsB, hregB, hpcB, hBx11, hBx12, hBx13, hBx14, hfB, heB, hfeB⟩ :=
      c0_vfin_c1_bits_exec 32 (32 * wIdx) 0 0#32 cI shI rfl (by decide) (by omega) hsI hregI' hpcI
        ((hIrc .x11 (by decide) (by decide)).trans hx11') ((hregI .x12 (by decide)).trans hIx12)
        ((hIrc .x14 (by decide) (by decide)).trans hx14') ((hregI .x15 (by decide)).trans hIx15)
    let msgW := comp1WordLoop pDec 32 (32 * wIdx) 0 0#32
    obtain ⟨dPu, hdecPu, hszPu, hopPu, hwfPu⟩ := c0_bioDecode_spec hsB.2.2.1 0x968 4
      (.ADDI .x16 .x12 (.int64 0)) (Or.inr rfl) (by decide) (by decide) (by decide)
    rw [← hpcB] at hdecPu
    let cPu : BioCoreState := { cB with pc := 0x96c#32 }
    let shPu : BioSharedState :=
      { shB with fifos := shB.fifos.set ⟨0, by decide⟩ ((shB.fifos.get ⟨0, by decide⟩).push msgW) }
    have hPu : ∀ clk,
        CoreIoExec 0 cB shB [clk] cPu shPu [.fifoPush ⟨0, by decide⟩ msgW] [0x968#32] :=
      fun clk => by
        have h := c0_step_fifoPush (fid := ⟨0, by decide⟩) (rs := .x12) (isAdd := false) clk
          hsB.1 hsB.2.1 hdecPu hwfPu (by simpa [fifoReg] using hopPu) (by decide)
          (by unfold BioFifo.writable; rw [hfB, hfI, hf0C]; decide)
        have hv12 : getBioScratch cB .x12 = msgW := hBx12
        rw [hpcB, hszPu, hv12,
          show ((0x968#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x96c#32 by decide] at h
        exact h
    have hfPu0 : (shPu.fifos.get ⟨0, by decide⟩).entries = [msgW] := by
      dsimp only [shPu]
      rw [Vec4.get_set_same, hfB, hfI]
      unfold BioFifo.push BioFifo.writable
      rw [hf0C]
      simp [bioFifoDepth]
    let shDr : BioSharedState :=
      { shPu with fifos := shPu.fifos.set ⟨0, by decide⟩ (shPu.fifos.get ⟨0, by decide⟩).pop.2 }
    have hfDr0 : (shDr.fifos.get ⟨0, by decide⟩).entries = [] := by
      dsimp only [shDr]
      rw [Vec4.get_set_same]
      cases hf : shPu.fifos.get ⟨0, by decide⟩ with
      | mk es lr =>
        simp only [hf] at hfPu0
        simp [BioFifo.pop, hfPu0]
    have hsDr : Core0SramState cPu shDr st pDec vecBuf :=
      ⟨hsB.1, hsB.2.1, hsB.2.2.1, hsB.2.2.2.1, hsB.2.2.2.2.1, hsB.2.2.2.2.2.1,
       hsB.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.1, hsB.2.2.2.2.2.2.2.2⟩
    let nxtPc : BitVec 32 := if m != 0 then 0x94c#32 else 0x970#32
    have hSub1 : BitVec.ofNat 32 (m + 1) + BitVec.setWidth 32 (Int64.toBitVec (-1)) =
        BitVec.ofNat 32 m := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (BitVec.setWidth 32 (Int64.toBitVec (-1))).toNat = 2 ^ 32 - 1 by decide]
      omega
    have hbneM : (BitVec.ofNat 32 m != 0#32) = (m != 0) := by
      by_cases h : m = 0
      · rw [h]
        decide
      · rw [bne_iff_ne.mpr h, bne_iff_ne]
        intro heq
        have hn := congrArg BitVec.toNat heq
        simp at hn
        omega
    obtain ⟨cN, shN, stN, pN, vbN, rfN, hDecr, hsN, hpcN, hregN, _, _,
        ⟨hstN, hpN, hvbN, hNx13, hNpres⟩, hfN, heN, hfeN⟩ :=
      c0_lift_subr_pcs (lo := 0x96c) (hi := 0x970) (pc₀ := 0x96c) (ra := nxtPc)
        (L := [.fetch 0x96c#32 2, .fetch 0x96e#32 2, .branch (m != 0)])
        (fun rf st' p' vb' => st' = st ∧ p' = pDec ∧ vb' = vecBuf ∧
          rf.get .x13 = BitVec.ofNat 32 m ∧
          ∀ r : Reg, r ≠ .x13 → rf.get r = cPu.toScratchRegFile.get r)
        (by decide) (by decide) (by decide) (by decide)
        (fun pc hpc'' => List.all_eq_true.mp (by decide :
          ([0x96c#32, 0x96e#32].all c0PcPure) = true) pc (by simpa [fetchPcsOfLeak] using hpc''))
        hsDr rfl
        (fun d R hregs hmem => by
          rcases d with ⟨dr, dm, dc⟩
          dsimp only at hregs hmem ⊢
          have hx13'' : dr.get .x13 = BitVec.ofNat 32 (m + 1) := by
            rw [hregs, cPu.toScratchRegFile_get_lt16 (by decide)]
            exact hBx13.trans ((hIrc .x13 (by decide) (by decide)).trans hx13')
          bct_step ⟨.ADDI .x13 .x13 (.int64 (-1))⟩
          rw [hx13'', hSub1]
          bct_step ⟨.BNE .x13 .x0 (.int64 (-34))⟩
          rw [hbneM]
          by_cases hc : (m != 0) = true
          · simp only [hc, ↓reduceIte]
            bct_jmp 0x96e 0x970 (-34) 0x94c
            refine .done _ ⟨by
                simp only [nxtPc, hc, ↓reduceIte]
                exact (int64_ofNat_eq_zeroExtend 0x94c (by decide)).symm,
              ⟨st, pDec, vecBuf, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same],
                fun r hr => by
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩
          · have hcf : (m != 0) = false := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
            refine .done _ ⟨by
                simp only [nxtPc, hcf, Bool.false_eq_true, ↓reduceIte]
                exact (int64_ofNat_eq_zeroExtend 0x970 (by decide)).symm,
              ⟨st, pDec, vecBuf, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hmem, rfl, rfl, rfl,
                by simp [RegFile.get_set_same],
                fun r hr => by
                  dsimp only
                  rw [RegFile.get_set_of_ne _ (Ne.symm hr), hregs]⟩, by simp⟩)
    rw [hstN, hpN, hvbN] at hsN
    have hNrc : ∀ r : Reg, r.toNat < 16 → r.toNat ∉ [13] → cN.regs.get r = cB.regs.get r :=
      fun r hr hnm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rw [hregN r hr, hNpres r (reg_ne_of_toNat_ne hnm), cPu.toScratchRegFile_get_lt16 hr]
    have hregN' := core0RegInv_of_pres hregB hNrc
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hPuH := (Core0HostExec.of_single hPu).trans
      (Core0HostExec.hostDrain0 hfPu0 (Core0HostExec.refl cPu shDr))
    have hOne : Core0HostExec c sh cN shN [.fifoPush ⟨0, by decide⟩ msgW] vfinC1WordPcs := by
      have h := (((Core0HostExec.of_coreIoExec hInit).trans hBits).trans hPuH).trans
        (Core0HostExec.of_coreIoExec hDecr)
      have hpcs : fetchPcsOfLeak [.fetch 0x94c#32 2, .fetch 0x94e#32 2] ++
          (List.replicate 32 vfinC1BitPcs).flatten ++ ([0x968#32] ++ []) ++
          fetchPcsOfLeak [.fetch 0x96c#32 2, .fetch 0x96e#32 2, .branch (m != 0)] =
          vfinC1WordPcs := by
        unfold vfinC1WordPcs
        simp only [fetchPcsOfLeak, List.append_nil, List.cons_append, List.nil_append,
          List.append_assoc]
      have hops : ([] : List BioIoOp) ++ [] ++ ([BioIoOp.fifoPush ⟨0, by decide⟩ msgW] ++ []) ++
        [] =
          [BioIoOp.fifoPush ⟨0, by decide⟩ msgW] := rfl
      rwa [hpcs, hops] at h
    have hfNOth : ∀ fid : FifoId, fid ≠ ⟨0, by decide⟩ → shN.fifos.get fid = sh.fifos.get fid :=
      fun fid h0 => by
        rw [hfN]
        dsimp only [shDr, shPu]
        rw [Vec4.get_set_of_ne _ (Ne.symm h0), Vec4.get_set_of_ne _ (Ne.symm h0), hfB, hfI]
    cases m with
    | zero =>
      refine ⟨cN, shN, ?_, hsN, hregN', by simpa [nxtPc] using hpcN,
        by rw [hfN]; exact hfDr0, hfNOth, heN.trans (heB.trans heI), hfeN.trans (hfeB.trans hfeI)⟩
      have hp1 : (List.replicate 1 vfinC1WordPcs).flatten = vfinC1WordPcs := by
        simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [hp1, map_range_push_one (fun k => comp1WordLoop pDec 32 (32 * k) 0 0#32) wIdx]
      exact hOne
    | succ m' =>
      have hCont : (m' + 1 != 0) = true := rfl
      obtain ⟨cE, shE, hRest, hsE, hregE, hpcE, hfE0, hfEOth, heE, hfeE⟩ :=
        ih (wIdx + 1) cN shN (by omega) (by omega) hsN hregN' (by simpa [nxtPc, hCont] using hpcN)
          ((hNrc .x11 (by decide) (by decide)).trans (by
            change cB.regs.X11 = _
            rw [hBx11, show 32 * wIdx + 32 = 32 * (wIdx + 1) by omega]))
          ((hregN .x13 (by decide)).trans hNx13) ((hNrc .x14 (by decide) (by decide)).trans hBx14)
          (by rw [hfN]; exact hfDr0)
      refine ⟨cE, shE, ?_, hsE, hregE, hpcE, hfE0,
        fun fid h0 => (hfEOth fid h0).trans (hfNOth fid h0),
        heE.trans (heN.trans (heB.trans heI)), hfeE.trans (hfeN.trans (hfeB.trans hfeI))⟩
      have hAll := hOne.trans hRest
      have hpS : (List.replicate (m' + 2) vfinC1WordPcs).flatten =
          vfinC1WordPcs ++ (List.replicate (m' + 1) vfinC1WordPcs).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      rw [hpS, map_range_push_succ (fun k => comp1WordLoop pDec 32 (32 * k) 0 0#32) (m' + 1) wIdx]
      exact hAll

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem3Prod
