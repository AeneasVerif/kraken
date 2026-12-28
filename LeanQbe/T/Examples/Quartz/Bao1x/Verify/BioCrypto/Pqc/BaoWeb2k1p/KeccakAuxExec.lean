/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakBiExec
import Kraken.OmniSemantics

/-!
# Relocatable `to_bi_xor_tp` & `.L_cmd_halt` Secret-Scrub Proofs (`Pqc.BaoWeb2k1p.KeccakAuxExec`)

Proves once parametrically over arbitrary aligned `subrBase` directly on
`Kraken.RISCV.CTByteSem` (`CtProfile.bao1x`) + `Kraken.SeparationMem` + `Kraken.tailrec_loop`:

1. **`toBiXorTp_ct`** (`sharedCoreImg`, `+0x0c4..+0x0f4`):
   encodes `(a0 = lo, a1 = hi)` into bit-interleaved `(toBiEven, toBiOdd)` and XORs into
   `stk[8 + lane]` and `stk[33 + lane]` (`0(tp)` and `100(tp)`), returning to `ra`.
2. **`cmdHalt_ct`** (`sharedHaltImg`, `+0x000..+0x028`, via `Kraken.tailrec_loop`):
   scrubs all 8 words of `K_SEED_BUF = 940..972(sp)` (`stk[235..242]`) to `0#32`, scrubs all
   12 temporary/secret GPRs (`x5..x15, x26`) to `0#32`, and arrives at `subrBase + 0x028`
   (the fail-closed `.word 0x00000000` halt trap PC).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Zero stack words `[start, start + count)` inside `stk`. -/
def zeroStkRange (stk : List (BitVec 32)) (start : Nat) : Nat → List (BitVec 32)
  | 0 => stk
  | n + 1 => zeroStkRange (stk.set start 0#32) (start + 1) n

theorem zeroStkRange_length (stk : List (BitVec 32)) (start n : Nat) :
    (zeroStkRange stk start n).length = stk.length := by
  induction n generalizing stk start with
  | zero => rfl
  | succ m ih => rw [zeroStkRange, ih, List.length_set]

theorem zeroStkRange_getElem_inside (stk : List (BitVec 32)) (start n i : Nat)
    (hi : i < stk.length) (hlo : start ≤ i) (hhi : i < start + n) :
    (zeroStkRange stk start n)[i]'(by rw [zeroStkRange_length]; exact hi) = 0#32 := by
  induction n generalizing stk start with
  | zero => omega
  | succ m ih =>
    unfold zeroStkRange
    by_cases heq : i = start
    · subst heq
      have hpres : ∀ (s : List (BitVec 32)) (a k : Nat) (h : i < s.length),
          i < a → (zeroStkRange s a k)[i]'(by rw [zeroStkRange_length]; exact h) = s[i]'h := by
        intro s a k
        induction k generalizing s a with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro h hlt
          unfold zeroStkRange
          rw [ihr _ _ (by rw [List.length_set]; exact h) (by omega),
            List.getElem_set_ne (by omega)]
      rw [hpres _ (i + 1) m (by rw [List.length_set]; exact hi) (by omega), List.getElem_set_self]
    · exact ih (stk.set start 0#32) (start + 1) (by rw [List.length_set]; exact hi)
        (by omega) (by omega)

theorem zeroStkRange_getElem_outside (stk : List (BitVec 32)) (start n i : Nat)
    (hi : i < stk.length) (hout : i < start ∨ start + n ≤ i) :
    (zeroStkRange stk start n)[i]'(by rw [zeroStkRange_length]; exact hi) = stk[i]'hi := by
  induction n generalizing stk start with
  | zero => rfl
  | succ m ih =>
    unfold zeroStkRange
    rw [ih (stk.set start 0#32) (start + 1) (by rw [List.length_set]; exact hi) (by omega),
      List.getElem_set_ne (by omega)]

/-- Predicate asserting all 12 secret/temporary GPRs (`x5..x15, x26`) are scrubbed to `0#32`. -/
def SecretGprsScrubbed (rf : RegFile 32) : Prop :=
  rf.get .t0 = 0#32 ∧ rf.get .t1 = 0#32 ∧ rf.get .t2 = 0#32 ∧
  rf.get .s0 = 0#32 ∧ rf.get .s1 = 0#32 ∧
  rf.get .a0 = 0#32 ∧ rf.get .a1 = 0#32 ∧ rf.get .a2 = 0#32 ∧
  rf.get .a3 = 0#32 ∧ rf.get .a4 = 0#32 ∧ rf.get .a5 = 0#32 ∧
  rf.get .x26 = 0#32

/-- Predicate asserting `K_SEED_BUF = 940..972(sp)` (`stk[235..242]`) is completely zeroed. -/
def SeedBufScrubbed (stk : List (BitVec 32)) : Prop :=
  stk.length = 244 ∧ ∀ i (hi : i < stk.length), 235 ≤ i → i < 243 → stk[i]'hi = 0#32

/-- Public secret-independent `LeakTrace 32` of `.L_cmd_halt` (38 steps, zero secret dependence). -/
noncomputable def cmdHaltLeak (subrBase : BitVec 32) : LeakTrace 32 :=
  mkFetchTrace subrBase [(0, 2), (2, 2)] ++
  ((List.range 8).map fun k =>
    [.fetch (subrBase + 4#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (235 + k))) .W32,
     .fetch (subrBase + 8#32) 4, .fetch (subrBase + 12#32) 4, .branch (k < 7)]).flatten ++
  mkFetchTrace subrBase
    [(16,2),(18,2),(20,2),(22,2),(24,2),(26,2),(28,2),(30,2),(32,2),(34,2),(36,2),(38,2)]

/-- **Relocatable `CTByteSem` Secret-Scrub Proof for `.L_cmd_halt`** (`sharedHaltImg`,
`+0x000..+0x028`, using `Kraken.tailrec_loop`):
scrubs `K_SEED_BUF = 940..972(sp)` (`8` words) and all 12 secret GPRs (`x5..x15, x26`) to `0`,
stopping cleanly at `subrBase + 0x028` (the fail-closed `.word 0x00000000` halt trap PC) with
exact secret-independent `LeakTrace 32` `cmdHaltLeak subrBase`! -/
theorem cmdHalt_ct {subrBase roBase : BitVec 32} {rf : RegFile 32} {stk ro : List (BitVec 32)}
    {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 40 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hsp : rf.get .sp = kStkBase) (hstkLen : stk.length = 244)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ dm' rf' Δ,
      (dm' =⋆ Eq (words32Mem kStkBase (zeroStkRange stk 235 8)) ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      SeedBufScrubbed (zeroStkRange stk 235 8) ∧
      SecretGprsScrubbed rf' ∧
      Δ = cmdHaltLeak subrBase →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedHaltImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (subrBase + 0x028#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedHaltImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x000#32)⟩, tr⟩ := by
  have hsz : sharedHaltImg.size = 40 := sharedHaltImg_size
  have hstkFit : kStkBase.toNat + 4 * stk.length ≤ 0x1000 := by rw [hstkLen]; decide
  have hf0 : fetchAtOff sharedHaltImg 0 = some (2, ⟨.ADDI .a0 .sp (.int64 940)⟩) := by decide
  have hf1 : fetchAtOff sharedHaltImg 2 = some (2, ⟨.ADDI .a1 .sp (.int64 972)⟩) := by decide
  have hf2 : fetchAtOff sharedHaltImg 4 = some (4, ⟨.SW .x0 ⟨.a0, .int64 0⟩⟩) := by decide
  have hf3 : fetchAtOff sharedHaltImg 8 = some (4, ⟨.ADDI .a0 .a0 (.int64 4)⟩) := by decide
  have hf4 : fetchAtOff sharedHaltImg 12 = some (4, ⟨.BNE .a0 .a1 (.int64 (-8))⟩) := by decide
  -- Phase 1: `c.addi4spn a0, sp, 940; c.addi4spn a1, sp, 972` (2 ALU insns)
  let rfInit := (rf.set .a0 (kStkBase + 940#32)).set .a1 (kStkBase + 972#32)
  have hStep0 : evalAluBlock sharedHaltImg subrBase 2 0 rf =
      some (4, rfInit, mkFetchTrace subrBase [(0,2), (2,2)]) := by
    have h940 : (940 : Int64).toBitVec.setWidth 32 = 940#32 := by decide
    have h972 : (972 : Int64).toBitVec.setWidth 32 = 972#32 := by decide
    cases rf
    dsimp only [RegFile.get] at hsp
    subst hsp
    simp +decide only [evalAluBlock, ↓reduceIte, hf0, hf1, stepFlatOp, ConstExpr.interp!,
      h940, h972, RegFile.get, RegFile.set, List.cons_append, List.nil_append,
      rfInit, mkFetchTrace, List.map_cons, List.map_nil]
  refine evalAluBlock_sound halSub (by rw [hsz]; exact hfitSub) hStep0 ?_
  -- Phase 2: `Kraken.tailrec_loop` over remaining iterations `rem : Nat` (8 → 1)
  let loopTr : Nat → LeakTrace 32 := fun m => ((List.range m).map fun k =>
    [.fetch (subrBase + 4#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * (235 + k))) .W32,
     .fetch (subrBase + 8#32) 4, .fetch (subrBase + 12#32) 4, .branch (k < 7)]).flatten
  let onLoop : Nat → MachineStateCT 32 → Prop := fun rem st =>
    1 ≤ rem ∧ rem ≤ 8 ∧
    ∃ (stkCur : List (BitVec 32)) (dmCur : Mem 32) (rfCur : RegFile 32),
      st = ⟨⟨{ regs := rfCur, dmem := dmCur, csrs := csrs }, pcOf32 (subrBase + 4#32)⟩,
            tr ++ (mkFetchTrace subrBase [(0,2), (2,2)] ++ loopTr (8 - rem))⟩ ∧
      stkCur = zeroStkRange stk 235 (8 - rem) ∧
      rfCur.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (235 + (8 - rem))) ∧
      rfCur.get .a1 = kStkBase + 972#32 ∧
      (dmCur =⋆ Eq (words32Mem kStkBase stkCur) ⋆ Eq (words32Mem roBase ro) ⋆ R)
  let onExit : Nat → MachineStateCT 32 → Prop := fun _ st =>
    ∃ (dmFin : Mem 32) (rfFin : RegFile 32),
      st = ⟨⟨{ regs := rfFin, dmem := dmFin, csrs := csrs }, pcOf32 (subrBase + 16#32)⟩,
            tr ++ (mkFetchTrace subrBase [(0,2), (2,2)] ++ loopTr 8)⟩ ∧
      (dmFin =⋆ Eq (words32Mem kStkBase (zeroStkRange stk 235 8)) ⋆
        Eq (words32Mem roBase ro) ⋆ R)
  have hInitLoop : onLoop 8
      ⟨⟨{ regs := rfInit, dmem := dm, csrs := csrs }, pcOf32 (subrBase + BitVec.ofNat 32 4)⟩,
       tr ++ mkFetchTrace subrBase [(0,2), (2,2)]⟩ := by
    refine ⟨by decide, Nat.le_refl 8, stk, dm, rfInit,
      by simp [loopTr], rfl, ?_, ?_, hmem⟩
    · dsimp only [rfInit]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide)]
    · dsimp only [rfInit]; rw [RegFile.get_set_same _ (by decide)]
  refine eventually_bind
    (tailrec_loop onLoop onExit (· < ·) Nat.lt_wfRel.wf 8 hInitLoop ?_ (fun _ h => h)) ?_
  · intro rem st ⟨hremGe, hremLe, stkCur, dmCur, rfCur, hstEq, hstkEq, ha0Cur, ha1Cur, hdmCur⟩
    subst hstEq
    cases rem with
    | zero => omega
    | succ rem' =>
      let idx := 235 + (8 - (rem' + 1))
      have hidxLt : idx < 243 := by omega
      have hstkCurLen : stkCur.length = 244 := by rw [hstkEq, zeroStkRange_length, hstkLen]
      have hfitCur : kStkBase.toNat + 4 * stkCur.length ≤ 0x1000 := by rw [hstkCurLen]; decide
      let rfNext := rfCur.set .a0 (kStkBase + BitVec.ofNat 32 (4 * (idx + 1)))
      let hHint2 : Nat → Operation → FlatHint := fun k _ => if k == 0 then .stk idx else .none
      have hhi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hhi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hAddr0 : rfCur.get .a0 + 0#32 = kStkBase + BitVec.ofNat 32 (4 * idx) := by
        rw [BitVec.add_zero, ha0Cur]
      have hAddr4 : rfCur.get .a0 + 4#32 = kStkBase + BitVec.ofNat 32 (4 * (idx + 1)) := by
        rw [ha0Cur, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      let Δstep : LeakTrace 32 :=
        [.fetch (subrBase + 4#32) 4, .store (kStkBase + BitVec.ofNat 32 (4 * idx)) .W32,
         .fetch (subrBase + 8#32) 4]
      have h2 : evalAutoBlock sharedHaltImg subrBase kStkBase roBase hHint2 2 0 4 rfCur stkCur ro =
          some (12, rfNext, stkCur.set idx 0#32, Δstep) := by
        have hltIdx : idx < stkCur.length := by omega
        simp +decide only [evalAutoBlock, ↓reduceIte, hf2, hf3, stepFlatOp, hHint2,
          MemExpr.eval, ConstExpr.interp!, hhi0, hhi4, RegFile.get_x0, hltIdx,
          hAddr0, hAddr4, beq_self_eq_true, List.cons_append, List.nil_append, rfNext, Δstep]
      refine evalAutoBlock_sound halSub (by rw [hsz]; exact hfitSub) (by decide) hfitCur
        halRo hfitRo hdmCur h2 fun dmNext hdmNext => ?_
      have hBack : subrBase + 12#32 + (-8 : Int64).toBitVec.setWidth 32 = subrBase + 4#32 := by
        rw [BitVec.add_assoc]; rfl
      refine stepReloc_bne halSub (by rw [hsz]; exact hfitSub) (by rw [hsz]; decide) hf4
        (fun _ => by rw [hBack]; exact even_add_const subrBase 4 halSub (by omega) (by decide)) ?_
      have ha0N : rfNext.get .a0 = kStkBase + BitVec.ofNat 32 (4 * (idx + 1)) :=
        RegFile.get_set_same _ (by decide) _
      have ha1N : rfNext.get .a1 = kStkBase + 972#32 := by
        dsimp only [rfNext]; rw [RegFile.get_set_of_ne _ (by decide)]; exact ha1Cur
      have hstkNext : stkCur.set idx 0#32 = zeroStkRange stk 235 (8 - rem') := by
        have hstepZ : ∀ (s : List (BitVec 32)) (a k : Nat),
            (zeroStkRange s a k).set (a + k) 0#32 = zeroStkRange s a (k + 1) := by
          intro s a k; induction k generalizing s a with
          | zero => simp [zeroStkRange]
          | succ m ihm =>
            unfold zeroStkRange
            rw [show a + (m + 1) = (a + 1) + m by omega, ihm (s.set a 0#32) (a + 1)]
        rw [hstkEq, show 8 - rem' = (8 - (rem' + 1)) + 1 by omega,
          ← hstepZ stk 235 (8 - (rem' + 1))]
      cases rem' with
      | zero =>
        have hEq : rfNext.get .a0 = rfNext.get .a1 := by rw [ha0N, ha1N]; congr 1
        have hne : (rfNext.get .a0 != rfNext.get .a1) = false := by simp [hEq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hpc16 : subrBase + 12#32 + 4#32 = subrBase + 16#32 := by rw [BitVec.add_assoc]; rfl
        rw [hpc16]
        refine .done _ (.break ⟨dmNext, rfNext, ?_, hstkNext ▸ hdmNext⟩)
        congr 1; dsimp only [loopTr]
        rw [show (8 : Nat) = 7 + 1 from rfl, List.range_succ, List.map_append, List.flatten_append,
          List.map_singleton, List.flatten_singleton]
        simp only [Δstep, idx, List.append_assoc, List.cons_append, List.nil_append]
        rfl
      | succ rem'' =>
        have hNe : rfNext.get .a0 ≠ rfNext.get .a1 := by
          rw [ha0N, ha1N]; intro heq
          have hn := congrArg BitVec.toNat heq
          simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
        have hne : (rfNext.get .a0 != rfNext.get .a1) = true := by simp [hNe]
        simp only [hne, ↓reduceIte, hBack]
        refine .done _ (.loop (rem'' + 1)
          ⟨by omega, by omega, _, dmNext, rfNext, ?_, hstkNext,
            by rw [ha0N, show idx + 1 = 235 + (8 - (rem'' + 1)) by omega], ha1N, hdmNext⟩
          (by omega) (fun _ h => h))
        congr 1; dsimp only [loopTr]
        have hklt : 8 - (rem'' + 1 + 1) < 7 := by omega
        rw [show 8 - (rem'' + 1) = (8 - (rem'' + 1 + 1)) + 1 by omega,
          List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        simp only [hklt, decide_true, Δstep, idx, List.append_assoc, List.cons_append,
          List.nil_append]
  · -- Phase 3: 12 × `c.li r, 0` secret GPR scrub (`+0x010..+0x028`)
    rintro _ ⟨dmFin, rfFin, rfl, hdmFin⟩
    have hfG0 : fetchAtOff sharedHaltImg 16 = some (2, ⟨.ADDI .t0 .x0 (.int64 0)⟩) := by decide
    have hfG1 : fetchAtOff sharedHaltImg 18 = some (2, ⟨.ADDI .t1 .x0 (.int64 0)⟩) := by decide
    have hfG2 : fetchAtOff sharedHaltImg 20 = some (2, ⟨.ADDI .t2 .x0 (.int64 0)⟩) := by decide
    have hfG3 : fetchAtOff sharedHaltImg 22 = some (2, ⟨.ADDI .s0 .x0 (.int64 0)⟩) := by decide
    have hfG4 : fetchAtOff sharedHaltImg 24 = some (2, ⟨.ADDI .s1 .x0 (.int64 0)⟩) := by decide
    have hfG5 : fetchAtOff sharedHaltImg 26 = some (2, ⟨.ADDI .a0 .x0 (.int64 0)⟩) := by decide
    have hfG6 : fetchAtOff sharedHaltImg 28 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) := by decide
    have hfG7 : fetchAtOff sharedHaltImg 30 = some (2, ⟨.ADDI .a2 .x0 (.int64 0)⟩) := by decide
    have hfG8 : fetchAtOff sharedHaltImg 32 = some (2, ⟨.ADDI .a3 .x0 (.int64 0)⟩) := by decide
    have hfG9 : fetchAtOff sharedHaltImg 34 = some (2, ⟨.ADDI .a4 .x0 (.int64 0)⟩) := by decide
    have hfG10 : fetchAtOff sharedHaltImg 36 = some (2, ⟨.ADDI .a5 .x0 (.int64 0)⟩) := by decide
    have hfG11 : fetchAtOff sharedHaltImg 38 = some (2, ⟨.ADDI .x26 .x0 (.int64 0)⟩) := by decide
    cases rfFin with
    | mk x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
         x25 x26 x27 x28 x29 x30 x31 =>
      let rfZ : RegFile 32 :=
        ⟨x1, x2, x3, x4, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32,
         x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, 0#32, x27, x28, x29, x30, x31⟩
      let Δg := mkFetchTrace subrBase
        [(16,2),(18,2),(20,2),(22,2),(24,2),(26,2),(28,2),(30,2),(32,2),(34,2),(36,2),(38,2)]
      have hG : evalAluBlock sharedHaltImg subrBase 12 16
          ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
           x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31⟩ = some (40, rfZ, Δg) := by
        have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
        simp +decide only [evalAluBlock, ↓reduceIte, hfG0, hfG1, hfG2, hfG3, hfG4, hfG5,
          hfG6, hfG7, hfG8, hfG9, hfG10, hfG11, stepFlatOp, ConstExpr.interp!, hi0,
          RegFile.get, RegFile.set, BitVec.add_zero, List.cons_append, List.nil_append,
          rfZ, Δg, mkFetchTrace, List.map_cons, List.map_nil]
      refine evalAluBlock_sound halSub (by rw [hsz]; exact hfitSub) hG ?_
      rw [List.append_assoc]
      refine hcont dmFin rfZ _ hdmFin ⟨⟨by rw [zeroStkRange_length, hstkLen],
        fun i hi hlo hhi => zeroStkRange_getElem_inside stk 235 8 i
          (by rw [zeroStkRange_length] at hi; exact hi) hlo (by omega)⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Public secret-independent `LeakTrace 32` of `to_bi_xor_tp` (`+0x0c4..+0x0f4`). -/
noncomputable def toBiXorTpLeak (subrBase retPc : BitVec 32) (lane : Fin 25) : LeakTrace 32 :=
  let b := subrBase + 0x0c4#32
  [.fetch (b + 0#32) 4, .jump] ++ biUnshufLeak subrBase (b + 0#32 + 4#32) ++
  mkFetchTrace b [(4, 2), (6, 2)] ++
  [.fetch (b + 8#32) 4, .jump] ++ biUnshufLeak subrBase (b + 8#32 + 4#32) ++
  mkFetchTrace b [(12, 2), (14, 2)] ++
  [.fetch (b + 16#32) 4, .jump] ++ biSwap16Leak subrBase (b + 16#32 + 4#32) ++
  [.fetch (b + 20#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (8 + lane.val))) .W32,
   .fetch (b + 24#32) 4, .fetch (b + 28#32) 4,
   .store (kStkBase + BitVec.ofNat 32 (4 * (8 + lane.val))) .W32,
   .fetch (b + 32#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * (33 + lane.val))) .W32,
   .fetch (b + 36#32) 4, .fetch (b + 40#32) 4,
   .store (kStkBase + BitVec.ofNat 32 (4 * (33 + lane.val))) .W32,
   .fetch (b + 44#32) 4, .jalr retPc]

/-- **Relocatable `CTByteSem` Spec for `to_bi_xor_tp`** (`sharedCoreImg`, `+0x0c4..+0x0f4`,
`74` steps): encodes `(a0 = lo, a1 = hi)` via `toBi (u64OfWords lo hi)` and XORs `(even, odd)`
into stack words `8 + lane` and `33 + lane` (`0(tp)` and `100(tp)`), returning to `ra` with exact
secret-independent `LeakTrace 32` `toBiXorTpLeak subrBase (ra &&& ~~~1#32) lane`. -/
theorem toBiXorTp_ct {subrBase roBase : BitVec 32} {rf : RegFile 32} {stk ro : List (BitVec 32)}
    {lane : Fin 25} {dm : Mem 32} {csrs : CsrFile 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (halSub : subrBase.toNat % 4 = 0) (hfitSub : subrBase.toNat + 1768 ≤ 0x1000)
    (halRo : roBase.toNat % 4 = 0) (hfitRo : roBase.toNat + 4 * ro.length ≤ 0x1000)
    (hmasks : HasBiMasks rf) (hstkLen : stk.length = 244)
    (htp : rf.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane.val)))
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hmem : dm =⋆ Eq (words32Mem kStkBase stk) ⋆ Eq (words32Mem roBase ro) ⋆ R)
    (hcont : ∀ dm' rf' Δ,
      let w := u64OfWords (rf.get .a0) (rf.get .a1)
      let stk' := (stk.set (8 + lane.val) ((stk[8 + lane.val]'(by omega)) ^^^ toBiEven w)).set
        (33 + lane.val) ((stk[33 + lane.val]'(by omega)) ^^^ toBiOdd w)
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆ Eq (words32Mem roBase ro) ⋆ R) →
      HasBiMasks rf' ∧
      (∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 → rf'.get r = rf.get r) ∧
      Δ = toBiXorTpLeak subrBase (rf.get .ra &&& ~~~1#32) lane →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := csrs }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x sharedCoreImg subrBase) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := csrs }, pcOf32 (subrBase + 0x0c4#32)⟩, tr⟩ := by
  have hsub : SubImageAt sharedCoreImg toBiXorTpImg subrBase (subrBase + 0x0c4#32) := by
    have h := subImageAt_sliceFast sharedCoreWords subrBase 3 1 12
      (by rw [sharedCoreWords_len]; omega) (by rw [sharedCoreWords_len]; decide)
    simpa [sharedCoreImg, toBiXorTpImg] using h
  have hsz : toBiXorTpImg.size = 48 := by decide
  have halC4 : (subrBase + 0x0c4#32).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hfitC4 : (subrBase + 0x0c4#32).toNat + toBiXorTpImg.size ≤ 0x1000 := by
    rw [hsz]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let b := subrBase + 0x0c4#32
  have hb0 : b + 0#32 = subrBase + 0x0c4#32 := BitVec.add_zero _
  have hpc84_1 : b + 0#32 + (-64 : Int64).toBitVec.setWidth 32 = subrBase + 0x084#32 := by
    dsimp only [b]; rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  have hpc84_2 : b + 8#32 + (-72 : Int64).toBitVec.setWidth 32 = subrBase + 0x084#32 := by
    dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hpc14 : b + 16#32 + (-192 : Int64).toBitVec.setWidth 32 = subrBase + 0x014#32 := by
    dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have hret1 : (b + 0#32 + 4#32).toNat % 2 = 0 := by
    rw [show b + 0#32 + 4#32 = subrBase + 0x0c8#32 by
      dsimp only [b]; rw [BitVec.add_zero, BitVec.add_assoc]; rfl]
    exact even_add_const subrBase 0x0c8 halSub (by omega) (by decide)
  have hret2 : (b + 8#32 + 4#32).toNat % 2 = 0 := by
    rw [show b + 8#32 + 4#32 = subrBase + 0x0d0#32 by
      dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact even_add_const subrBase 0x0d0 halSub (by omega) (by decide)
  have hret3 : (b + 16#32 + 4#32).toNat % 2 = 0 := by
    rw [show b + 16#32 + 4#32 = subrBase + 0x0d8#32 by
      dsimp only [b]; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
    exact even_add_const subrBase 0x0d8 halSub (by omega) (by decide)
  -- Step 1: `jal x26, .Lbi_unshuf_a0`
  rw [← hb0]
  refine stepSub_jal hsub halC4 hfitC4 (by rw [hsz]; decide)
    (show fetchAtOff toBiXorTpImg 0 = some (4, ⟨.JAL .x26 (.int64 (-64))⟩) by decide)
    (by rw [hpc84_1]; exact even_add_const subrBase 0x084 halSub (by omega) (by decide)) ?_
  rw [hpc84_1]
  refine biUnshuf_ct halSub hfitSub ⟨
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.2.2⟩
    (by rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret1]; exact hret1) ?_
  intro rf1 Δ1 ⟨ha0_1, hfr1, hlen1⟩
  rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret1]
  have hrf1_a0 : rf1.get .a0 = biUnshuf32 (rf.get .a0) := by
    rw [RegFile.get_set_of_ne _ (by decide)] at ha0_1; exact ha0_1
  have hrf1_a1 : rf1.get .a1 = rf.get .a1 := by
    rw [hfr1 .a1 (by decide) (by decide), RegFile.get_set_of_ne _ (by decide)]
  -- Step 2: `c.mv x5, x10; c.mv x10, x11` (+0x0c8, 2 insns)
  rw [show b + 0#32 + 4#32 = b + BitVec.ofNat 32 4 by rw [BitVec.add_zero]]
  let rf2 := (rf1.set .t0 (rf1.get .a0)).set .a0 (rf1.get .a1)
  have hf2a : fetchAtOff toBiXorTpImg 4 = some (2, ⟨.ADD .t0 .x0 .a0⟩) := by decide
  have hf2b : fetchAtOff toBiXorTpImg 6 = some (2, ⟨.ADD .a0 .x0 .a1⟩) := by decide
  have hStep2 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x toBiXorTpImg b)
      (· = ⟨⟨{ regs := rf2, dmem := dm, csrs := csrs }, pcOf32 (b + 8#32)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ mkFetchTrace b [(4,2), (6,2)]⟩)
      ⟨⟨{ regs := rf1, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 4)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1⟩ := by
    refine evalAluBlock_sound (n := 2) (off := 4) (off' := 8) (rf' := rf2)
      (Δ := mkFetchTrace b [(4,2), (6,2)]) halC4 hfitC4 ?_ (.done _ rfl)
    cases rf1
    simp +decide only [evalAluBlock, ↓reduceIte, hf2a, hf2b, stepFlatOp,
      RegFile.get, RegFile.set, BitVec.zero_add, List.cons_append, List.nil_append,
      rf2, mkFetchTrace, List.map_cons, List.map_nil]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hStep2) fun _ he2 => ?_
  rw [he2]
  -- Step 3: `jal x26, .Lbi_unshuf_a0` (+0x0cc)
  refine stepSub_jal hsub halC4 hfitC4 (by rw [hsz]; decide)
    (show fetchAtOff toBiXorTpImg 8 = some (4, ⟨.JAL .x26 (.int64 (-72))⟩) by decide)
    (by rw [hpc84_2]; exact even_add_const subrBase 0x084 halSub (by omega) (by decide)) ?_
  rw [hpc84_2]
  have hrf2_m : HasBiMasks rf2 := ⟨
    by
      dsimp only [rf2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr1 .a2 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hmasks.1,
    by
      dsimp only [rf2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr1 .a3 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.1,
    by
      dsimp only [rf2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr1 .a4 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.2.1,
    by
      dsimp only [rf2]; rw [RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_of_ne _ (by decide), hfr1 .s0 (by decide) (by decide),
      RegFile.get_set_of_ne _ (by decide)]; exact hmasks.2.2.2⟩
  refine biUnshuf_ct halSub hfitSub ⟨
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf2_m.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf2_m.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf2_m.2.2.1,
    by rw [RegFile.get_set_of_ne _ (by decide)]; exact hrf2_m.2.2.2⟩
    (by rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret2]; exact hret2) ?_
  intro rf3 Δ3 ⟨ha0_3, hfr3, hlen3⟩
  rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret2]
  -- Step 4: `c.mv x11, x10; c.mv x10, x5` (+0x0d0, 2 insns)
  rw [show b + 8#32 + 4#32 = b + BitVec.ofNat 32 12 by rw [BitVec.add_assoc]; rfl]
  let rf4 := (rf3.set .a1 (rf3.get .a0)).set .a0 (rf3.get .t0)
  have hf4a : fetchAtOff toBiXorTpImg 12 = some (2, ⟨.ADD .a1 .x0 .a0⟩) := by decide
  have hf4b : fetchAtOff toBiXorTpImg 14 = some (2, ⟨.ADD .a0 .x0 .t0⟩) := by decide
  have hStep4 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x toBiXorTpImg b)
      (· = ⟨⟨{ regs := rf4, dmem := dm, csrs := csrs }, pcOf32 (b + 16#32)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ mkFetchTrace b [(4,2), (6,2)] ++
        [.fetch (b + 8#32) 4, .jump] ++ Δ3 ++ mkFetchTrace b [(12,2), (14,2)]⟩)
      ⟨⟨{ regs := rf3, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 12)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ mkFetchTrace b [(4,2), (6,2)] ++
        [.fetch (b + 8#32) 4, .jump] ++ Δ3⟩ := by
    refine evalAluBlock_sound (n := 2) (off := 12) (off' := 16) (rf' := rf4)
      (Δ := mkFetchTrace b [(12,2), (14,2)]) halC4 hfitC4 ?_ (.done _ rfl)
    cases rf3
    simp +decide only [evalAluBlock, ↓reduceIte, hf4a, hf4b, stepFlatOp,
      RegFile.get, RegFile.set, BitVec.zero_add, List.cons_append, List.nil_append,
      rf4, mkFetchTrace, List.map_cons, List.map_nil]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hStep4) fun _ he4 => ?_
  rw [he4]
  -- Step 5: `jal x26, .Lbi_swap16` (+0x0d4)
  refine stepSub_jal hsub halC4 hfitC4 (by rw [hsz]; decide)
    (show fetchAtOff toBiXorTpImg 16 = some (4, ⟨.JAL .x26 (.int64 (-192))⟩) by decide)
    (by rw [hpc14]; exact even_add_const subrBase 0x014 halSub (by omega) (by decide)) ?_
  rw [hpc14]
  refine biSwap16_ct halSub hfitSub
    (by rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret3]; exact hret3) ?_
  intro rf5 Δ5 ⟨ha0_5, ha1_5, hfr5, hpcs5⟩
  rw [RegFile.get_set_same _ (by decide), even_and_not1 _ hret3]
  have hPair := biUnshuf_swap16_eq_toBi (rf.get .a0) (rf.get .a1)
  have hrf5_a0 : rf5.get .a0 = toBiEven (u64OfWords (rf.get .a0) (rf.get .a1)) := by
    rw [RegFile.get_set_of_ne (r₁ := .x26) (r₂ := .a0) _ (by decide),
      RegFile.get_set_of_ne (r₁ := .x26) (r₂ := .a1) _ (by decide)] at ha0_5
    have h4a0 : rf4.get .a0 = biUnshuf32 (rf.get .a0) := by
      dsimp only [rf4, rf2]
      rw [RegFile.get_set_same _ (by decide), hfr3 .t0 (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), hrf1_a0]
    have h4a1 : rf4.get .a1 = biUnshuf32 (rf.get .a1) := by
      dsimp only [rf4, rf2]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha0_3,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hrf1_a1]
    rw [h4a0, h4a1] at ha0_5
    exact ha0_5.trans (congrArg Prod.fst hPair)
  have hrf5_a1 : rf5.get .a1 = toBiOdd (u64OfWords (rf.get .a0) (rf.get .a1)) := by
    rw [RegFile.get_set_of_ne (r₁ := .x26) (r₂ := .a0) _ (by decide),
      RegFile.get_set_of_ne (r₁ := .x26) (r₂ := .a1) _ (by decide)] at ha1_5
    have h4a0 : rf4.get .a0 = biUnshuf32 (rf.get .a0) := by
      dsimp only [rf4, rf2]
      rw [RegFile.get_set_same _ (by decide), hfr3 .t0 (by decide) (by decide),
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
        RegFile.get_set_same _ (by decide), hrf1_a0]
    have h4a1 : rf4.get .a1 = biUnshuf32 (rf.get .a1) := by
      dsimp only [rf4, rf2]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), ha0_3,
        RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide), hrf1_a1]
    rw [h4a0, h4a1] at ha1_5
    exact ha1_5.trans (congrArg Prod.snd hPair)
  have hfr5_all : ∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 →
      rf5.get r = rf.get r := fun r h0 h1 h5 ht hx26 => by
    rw [hfr5 r h0 h1 h5 ht, RegFile.get_set_of_ne _ hx26.symm]
    dsimp only [rf4, rf2]
    rw [RegFile.get_set_of_ne _ h0.symm, RegFile.get_set_of_ne _ h1.symm,
      hfr3 r h0 h5, RegFile.get_set_of_ne _ hx26.symm,
      RegFile.get_set_of_ne _ h0.symm, RegFile.get_set_of_ne _ ht.symm,
      hfr1 r h0 h5, RegFile.get_set_of_ne _ hx26.symm]
  have htp5 : rf5.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane.val)) :=
    (hfr5_all .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans htp
  -- Step 6: 6 stack XOR instructions (`+0x0d8..+0x0f0`) + `jalr x0, x1, 0` (`+0x0f0`)
  rw [show b + 16#32 + 4#32 = b + BitVec.ofNat 32 20 by rw [BitVec.add_assoc]; rfl]
  let eIdx := 8 + lane.val
  let oIdx := 33 + lane.val
  have heLt : eIdx < stk.length := by omega
  have hoLt : oIdx < stk.length := by omega
  let w := u64OfWords (rf.get .a0) (rf.get .a1)
  let stk1 := stk.set eIdx ((stk[eIdx]'heLt) ^^^ toBiEven w)
  let stk2 := stk1.set oIdx ((stk[oIdx]'hoLt) ^^^ toBiOdd w)
  let rf6 := rf5.set .a5 ((stk[oIdx]'hoLt) ^^^ toBiOdd w)
  let hhint6 : Nat → Operation → FlatHint := fun k _ =>
    match k with | 0 | 2 => .stk eIdx | 3 | 5 => .stk oIdx | _ => .none
  have hf6_0 : fetchAtOff toBiXorTpImg 20 = some (4, ⟨.LW .a5 ⟨.tp, .int64 0⟩⟩) := by decide
  have hf6_1 : fetchAtOff toBiXorTpImg 24 = some (4, ⟨.XOR .a5 .a5 .a0⟩) := by decide
  have hf6_2 : fetchAtOff toBiXorTpImg 28 = some (4, ⟨.SW .a5 ⟨.tp, .int64 0⟩⟩) := by decide
  have hf6_3 : fetchAtOff toBiXorTpImg 32 = some (4, ⟨.LW .a5 ⟨.tp, .int64 100⟩⟩) := by decide
  have hf6_4 : fetchAtOff toBiXorTpImg 36 = some (4, ⟨.XOR .a5 .a5 .a1⟩) := by decide
  have hf6_5 : fetchAtOff toBiXorTpImg 40 = some (4, ⟨.SW .a5 ⟨.tp, .int64 100⟩⟩) := by decide
  have hf6_6 : fetchAtOff toBiXorTpImg 44 = some (4, ⟨.JALR .x0 .ra (.int64 0)⟩) := by decide
  have hhi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
  have hhi100 : (100 : Int64).toBitVec.setWidth 32 = 100#32 := by decide
  have hAddrE : rf5.get .tp + 0#32 = kStkBase + BitVec.ofNat 32 (4 * eIdx) := by
    rw [BitVec.add_zero, htp5]
  have hAddrO : rf5.get .tp + 100#32 = kStkBase + BitVec.ofNat 32 (4 * oIdx) := by
    rw [htp5, BitVec.add_assoc]
    apply congrArg (kStkBase + ·)
    apply BitVec.eq_of_toNat_eq
    have hlt := lane.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, oIdx]
    omega
  let Δ6 : LeakTrace 32 :=
    [.fetch (b + 20#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * eIdx)) .W32,
     .fetch (b + 24#32) 4, .fetch (b + 28#32) 4,
     .store (kStkBase + BitVec.ofNat 32 (4 * eIdx)) .W32,
     .fetch (b + 32#32) 4, .load (kStkBase + BitVec.ofNat 32 (4 * oIdx)) .W32,
     .fetch (b + 36#32) 4, .fetch (b + 40#32) 4,
     .store (kStkBase + BitVec.ofNat 32 (4 * oIdx)) .W32]
  have hStep6 : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x toBiXorTpImg b)
      (fun st => ∃ dm', st = ⟨⟨{ regs := rf6, dmem := dm', csrs := csrs }, pcOf32 (b + 44#32)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ mkFetchTrace b [(4,2), (6,2)] ++
        [.fetch (b + 8#32) 4, .jump] ++ Δ3 ++ mkFetchTrace b [(12,2), (14,2)] ++
        [.fetch (b + 16#32) 4, .jump] ++ Δ5 ++ Δ6⟩ ∧
        (dm' =⋆ Eq (words32Mem kStkBase stk2) ⋆ Eq (words32Mem roBase ro) ⋆ R))
      ⟨⟨{ regs := rf5, dmem := dm, csrs := csrs }, pcOf32 (b + BitVec.ofNat 32 20)⟩,
        tr ++ [.fetch (b + 0#32) 4, .jump] ++ Δ1 ++ mkFetchTrace b [(4,2), (6,2)] ++
        [.fetch (b + 8#32) 4, .jump] ++ Δ3 ++ mkFetchTrace b [(12,2), (14,2)] ++
        [.fetch (b + 16#32) 4, .jump] ++ Δ5⟩ := by
    refine evalAutoBlock_sound (n := 6) (k := 0) (off := 20) (off' := 44) (hintAt := hhint6)
      (rf' := rf6) (stk' := stk2) (Δ := Δ6) halC4 hfitC4 (by decide) (by rw [hstkLen]; decide)
      halRo hfitRo hmem ?_ (fun dm' hdm' => .done _ ⟨dm', rfl, hdm'⟩)
    cases rf5 with
    | mk y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
         y25 y26 y27 y28 y29 y30 y31 =>
      dsimp only [RegFile.get] at hrf5_a0 hrf5_a1 htp5 hAddrE hAddrO
      simp +decide only [evalAutoBlock, ↓reduceIte,
        hf6_0, hf6_1, hf6_2, hf6_3, hf6_4, hf6_5, stepFlatOp, hhint6, MemExpr.eval,
        ConstExpr.interp!, hhi0, hhi100, heLt, hoLt, List.length_set, ↓reduceDIte,
        RegFile.get, RegFile.set, hAddrE, hAddrO, hrf5_a0, hrf5_a1,
        beq_self_eq_true, List.cons_append, List.nil_append, w, stk1, stk2, rf6, Δ6]
      rw [List.getElem_set_ne (by omega)]
  refine eventually_bind (eventually_byteStepCT_subimage hsub hStep6) ?_
  rintro _ ⟨dm', rfl, hdm'⟩
  have hfr6 : ∀ r : Reg, r ≠ .a0 → r ≠ .a1 → r ≠ .a5 → r ≠ .t0 → r ≠ .x26 →
      rf6.get r = rf.get r := fun r h0 h1 h5 ht hx26 => by
    dsimp only [rf6]; rw [RegFile.get_set_of_ne _ h5.symm]
    exact hfr5_all r h0 h1 h5 ht hx26
  have hra6 : rf6.get .ra = rf.get .ra :=
    hfr6 .ra (by decide) (by decide) (by decide) (by decide) (by decide)
  refine stepSub_jalr0 hsub halC4 hfitC4 (by rw [hsz]; decide) hf6_6 (hra6 ▸ hretEven) ?_
  rw [hra6, RegFile.set_x0 rf6]
  have hM6 : HasBiMasks rf6 := ⟨
    (hfr6 .a2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.1,
    (hfr6 .a3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.2.1,
    (hfr6 .a4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.2.2.1,
    (hfr6 .s0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmasks.2.2.2⟩
  simp only [List.append_assoc]
  refine hcont dm' rf6 _ hdm' ⟨hM6, hfr6, ?_⟩
  rw [hlen1, hlen3, hpcs5, RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide),
    RegFile.get_set_same _ (by decide), even_and_not1 _ hret1, even_and_not1 _ hret2,
    even_and_not1 _ hret3]
  simp only [toBiXorTpLeak, b, Δ6, eIdx, oIdx, List.append_assoc, List.cons_append,
    List.nil_append]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
