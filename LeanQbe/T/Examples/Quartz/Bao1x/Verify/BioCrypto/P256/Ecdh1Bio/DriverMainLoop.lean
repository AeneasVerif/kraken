/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.DriverMainIterPrep

/-!
# 1-Core P-256 ECDH: Main-Loop Second Half (`0x01a0..0x01f6`) & Full 85-Iter Loop
  (`ecdh_mainLoop_exec`)

Verifies `_start` `0x010a..0x01f6`:
1. `mainIter_select_pure` (`0x01aa..0x01f6`): `iter = 0` `R == Q` detector (`2 × is_zero_frozen`),
   constant-time `cmov16` + `cmov8_r` + 24-word `cmov_w`, and loop-counter decrement/branch.
2. `ecdh_mainIter_exec` (`0x010a..0x01f6` / `0x010a`): composes `mainIter_prep_exec`,
   `run_bc bc_madd_2y_8m3s`, `mainIter_select_pure`, and `mainIter_step_math`.
3. `ecdh_mainLoop_exec`: full induction over `iter = 84..0` producing `(S0, S1, S2)` (`out`),
   `(b0, b1, b2)` (`R`), and `0x18(sp) = dblFlagMask` (`0xffffffff#32 ↔ k = n256 - 2`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

private theorem sep_of_ac {P Q : Mem 32 → Prop} {m : Mem 32} (h : P = Q) (hp : P m) : Q m :=
  h ▸ hp

private theorem slots9At_eq (sp0 : BitVec 32) (S : Fin 9 → Fe8) :
    slots9At sp0 S =
      (fe8At (sp0 + 0x20#32) (S 0) ⋆ fe8At (sp0 + 0x40#32) (S 1) ⋆
       fe8At (sp0 + 0x60#32) (S 2) ⋆ fe8At (sp0 + 0x80#32) (S 3) ⋆
       fe8At (sp0 + 0xa0#32) (S 4) ⋆ fe8At (sp0 + 0xc0#32) (S 5) ⋆
       fe8At (sp0 + 0xe0#32) (S 6) ⋆ fe8At (sp0 + 0x100#32) (S 7) ⋆
       fe8At (sp0 + 0x120#32) (S 8)) := rfl

private def bc9Dst : Bc9Op → Fin 9
  | .mul d _ _ | .sqr d _ | .add d _ _ | .sub d _ _ => d

private theorem evalBc9Mont_unchanged (ops : List Bc9Op) (S : Fin 9 → Nat) (k : Fin 9)
    (h : ops.all (fun op => decide (bc9Dst op ≠ k)) = true) :
    evalBc9Mont ops S k = S k := by
  induction ops generalizing S with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalBc9Mont, ih _ h.2]
    cases op <;> simp only [bc9Dst] at h <;> simp [evalBc9OpMont, h.1.symm]

/-! ## 1. Public Trace Builders (`0x01a0..0x01f6` & 85-Iter Loop) -/

noncomputable def mainIterSelectLeak (iter : Nat) : LeakTrace 32 :=
  let head : LeakTrace 32 :=
    [.fetch 0x1aa#32 2, .load (ecdhSp0 + 12#32) .W32,
     .fetch 0x1ac#32 2, .branch (decide (iter ≠ 0))]
  let guard : LeakTrace 32 :=
    if iter = 0 then
      [.fetch 0x1ae#32 2, .fetch 0x1b0#32 2, .jump] ++
      isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x60#32) 0x1b2#32 ++
      [.fetch 0x1b2#32 2, .store (ecdhSp0 + 24#32) .W32,
       .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .jump] ++
      isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x100#32) 0x1b8#32 ++
      [.fetch 0x1b8#32 2, .load (ecdhSp0 + 24#32) .W32,
       .fetch 0x1ba#32 2,
       .fetch 0x1bc#32 2, .load (ecdhSp0 + 20#32) .W32,
       .fetch 0x1be#32 2, .load (ecdhSp0 + 16#32) .W32,
       .fetch 0x1c0#32 2, .fetch 0x1c2#32 4, .fetch 0x1c6#32 2,
       .fetch 0x1c8#32 2, .store (ecdhSp0 + 24#32) .W32]
    else []
  let body : LeakTrace 32 :=
    [.fetch 0x1ca#32 2, .load (ecdhSp0 + 20#32) .W32,
     .fetch 0x1cc#32 2, .load (ecdhSp0 + 16#32) .W32,
     .fetch 0x1ce#32 4, .fetch 0x1d2#32 4,
     .fetch 0x1d6#32 2, .fetch 0x1d8#32 2, .fetch 0x1da#32 2, .jump] ++
    cmov16Leak (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x80#32) 0x1dc#32 ++
    [.fetch 0x1dc#32 2, .fetch 0x1de#32 2, .jump] ++
    cmov8RLeak (ecdhSp0 + 0x60#32) 0x1e0#32 ++
    [.fetch 0x1e0#32 2, .load (ecdhSp0 + 16#32) .W32,
     .fetch 0x1e2#32 2, .fetch 0x1e4#32 2, .fetch 0x1e6#32 2, .fetch 0x1e8#32 4, .jump] ++
    cmovWLoopLeak 0xb30#32 (ecdhSp0 + 0x20#32) (ecdhSp0 + 0x240#32) 24 ++
    [.fetch (0xb30#32 + 22#32) 2, .jalr (0x1ec#32 &&& ~~~1#32),
     .fetch 0x1ec#32 2, .load (ecdhSp0 + 12#32) .W32,
     .fetch 0x1ee#32 2, .branch (decide (iter = 0))]
  let tail : LeakTrace 32 :=
    if iter = 0 then []
    else [.fetch 0x1f0#32 2, .fetch 0x1f2#32 2, .store (ecdhSp0 + 12#32) .W32,
          .fetch 0x1f4#32 2, .jump]
  head ++ guard ++ body ++ tail

noncomputable def ecdhMainIterPcsObs (iter : Nat) : List (BitVec 32) × List BioObsStep :=
  let (pp, po) := mainIterPrepPcsObs iter
  let (mp, mo) := runBcPcsObs ecdhSp0 0x0ce4#32 0x1aa#32 bcMadd2yProg
  let sl := mainIterSelectLeak iter
  (pp ++ [0x1a0#32, 0x1a4#32, 0x1a8#32] ++ mp ++ fetchPcsOfLeak sl,
   po ++ [mkStepObs 0x1a0#32, mkStepObs 0x1a4#32, mkStepObs 0x1a8#32] ++ mo ++ obsTraceOfLeak sl)

noncomputable def ecdhMainLoopFromPcsObs : Nat → List (BitVec 32) × List BioObsStep
  | 0 => ecdhMainIterPcsObs 0
  | n + 1 =>
    let (p1, o1) := ecdhMainIterPcsObs (n + 1)
    let (p2, o2) := ecdhMainLoopFromPcsObs n
    (p1 ++ p2, o1 ++ o2)

noncomputable def ecdhMainLoopPcsObs : List (BitVec 32) × List BioObsStep :=
  ecdhMainLoopFromPcsObs 84

/-! ## 2. Block 4: Pure Selection & Loop Footer (`0x01aa..0x01f6`) -/

private theorem cmov_triple_eq (mask : BitVec 32) (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (d0 d1 d2 s0 s1 s2 : Fe8) :
    cmovWords mask (d0.toList ++ d1.toList ++ d2.toList) (s0.toList ++ s1.toList ++ s2.toList) =
      if mask == 0#32 then d0.toList ++ d1.toList ++ d2.toList
      else s0.toList ++ s1.toList ++ s2.toList := by
  rcases hmask with rfl | rfl
  · rw [cmovWords_zero _ _ (by rfl)]; rfl
  · rw [cmovWords_allOnes _ _ (by rfl)]; rfl

private theorem mainIterSelect_stepA_pure {iter : Nat} (hiter : iter ≤ 84)
    {isMag0 isZ : Bool} {old4 old18 : BitVec 32}
    {S : Fin 9 → Fe8} {b0 b1 b2 : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
      fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ R) :
    let dblFlag : Bool :=
      decide ((S 2).val % p256 = 0) && decide ((S 7).val % p256 = 0) && !isZ && !isMag0
    let w18' : BitVec 32 :=
      if iter = 0 then (if dblFlag then 0xffffffff#32 else 0#32) else old18
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x1ca ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        ∃ (w4a : BitVec 32) (m2' m7' : Fe8),
          m2'.val % p256 = (S 2).val % p256 ∧
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
            fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
            fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
            fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
            fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
            fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
            fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
            fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R) ∧
        st.leak = [.fetch 0x1aa#32 2, .load (ecdhSp0 + 12#32) .W32,
          .fetch 0x1ac#32 2, .branch (decide (iter ≠ 0))] ++
          if iter = 0 then
            [.fetch 0x1ae#32 2, .fetch 0x1b0#32 2, .jump] ++
            isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x60#32) 0x1b2#32 ++
            [.fetch 0x1b2#32 2, .store (ecdhSp0 + 24#32) .W32,
             .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .jump] ++
            isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x100#32) 0x1b8#32 ++
            [.fetch 0x1b8#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x1ba#32 2,
             .fetch 0x1bc#32 2, .load (ecdhSp0 + 20#32) .W32,
             .fetch 0x1be#32 2, .load (ecdhSp0 + 16#32) .W32,
             .fetch 0x1c0#32 2, .fetch 0x1c2#32 4, .fetch 0x1c6#32 2,
             .fetch 0x1c8#32 2, .store (ecdhSp0 + 24#32) .W32]
          else []) ⟨⟨d, pcAt 0#32 0x1aa⟩, []⟩ := by
  dsimp only
  let isMag0Mask : BitVec 32 := if isMag0 then 0xffffffff#32 else 0#32
  let isZMask : BitVec 32 := if isZ then 0xffffffff#32 else 0#32
  let dblFlag : Bool :=
    decide ((S 2).val % p256 = 0) && decide ((S 7).val % p256 = 0) && !isZ && !isMag0
  let w18' : BitVec 32 :=
    if iter = 0 then (if dblFlag then 0xffffffff#32 else 0#32) else old18
  have hStepA : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => st.ms.pc = pcAt 0#32 0x1ca ∧ st.ms.data.regs.get .sp = ecdhSp0 ∧
        ∃ (w4a : BitVec 32) (m2' m7' : Fe8),
          m2'.val % p256 = (S 2).val % p256 ∧
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
            fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
            fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
            fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
            fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
            fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
            fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
            fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R) ∧
        st.leak = [.fetch 0x1aa#32 2, .load (ecdhSp0 + 12#32) .W32,
          .fetch 0x1ac#32 2, .branch (decide (iter ≠ 0))] ++
          if iter = 0 then
            [.fetch 0x1ae#32 2, .fetch 0x1b0#32 2, .jump] ++
            isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x60#32) 0x1b2#32 ++
            [.fetch 0x1b2#32 2, .store (ecdhSp0 + 24#32) .W32,
             .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .jump] ++
            isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x100#32) 0x1b8#32 ++
            [.fetch 0x1b8#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x1ba#32 2,
             .fetch 0x1bc#32 2, .load (ecdhSp0 + 20#32) .W32,
             .fetch 0x1be#32 2, .load (ecdhSp0 + 16#32) .W32,
             .fetch 0x1c0#32 2, .fetch 0x1c2#32 4, .fetch 0x1c6#32 2,
             .fetch 0x1c8#32 2, .store (ecdhSp0 + 24#32) .W32]
          else []) ⟨⟨d, pcAt 0#32 0x1aa⟩, []⟩ := by
    refine reloc_lw_off (pcOff := 0x1aa) (sz := 2) (off := 12) (rd := .a3) (rs1 := .sp)
      (v := BitVec.ofNat 32 iter)
      (R := Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
        Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
        slots9At ecdhSp0 S ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
        fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
        fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp]; dsimp only [isMag0Mask, isZMask]; exact sep_of_ac (by ac_rfl) hmem)
      (by rw [hsp]; exact ecdhSp0_off_aligned 12 (by decide)) ?_
    have hbne : ((d.regs.set .a3 (BitVec.ofNat 32 iter)).get .a3 !=
        (d.regs.set .a3 (BitVec.ofNat 32 iter)).get .x0) = decide (iter ≠ 0) := by
      rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
      by_cases h0 : iter = 0
      · subst h0; decide
      · rw [decide_eq_true h0, bne_iff_ne]
        intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    refine reloc_bne_step (off := 0x1ac) (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 30)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
    dsimp only; rw [hbne]
    by_cases h0 : iter = 0
    · subst h0
      simp only [show decide ((0 : Nat) ≠ 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hsp1 : (d.regs.set .a3 0#32).get .sp = ecdhSp0 := by
        rw [RegFile.get_set_of_ne _ (by decide), hsp]
      refine ecdh_aluBlock_step (off := 0x1ae) (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 0x60))]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      refine reloc_jal_step (off := 0x1b0) (sz := 2) (rd := .ra) (delta := 0x694)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by decide) (by decide) (by decide) ?_
      have hpcIz : pcAt 0#32 (((0x1b0 : Nat) : Int) + (0x694 : Int64).toInt).toNat =
          pcAt 0x844#32 0 := by unfold pcAt; decide
      rw [hpcIz]
      refine eventually_trans _ _ _ _
        (ecdh_isZeroFrozen_spec (sp0 := ecdhSp0) (ptr := ecdhSp0 + 0x60#32)
          (oldRa := old4) (x := S 2)
          (R := Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
            fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
            fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
            fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
            fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
            fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
            fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
          ecdhSp0_aligned (by decide)
          (by rw [RegFile.get_set_of_ne _ (by decide)]
              dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp1])
          (by rw [RegFile.get_set_of_ne _ (by decide)]
              dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide),
                hsp1]; rfl)
          (by rw [slots9At_eq] at hmem; dsimp only [isMag0Mask,
            isZMask]; exact sep_of_ac (by ac_rfl) hmem))
        fun st1 ⟨hpc1, ha0_1, hsp2, _, ⟨m2', hm2Val, _, hdm1⟩, hlk1⟩ => ?_
      have hpc1b2 : st1.ms.pc = pcAt 0#32 0x1b2 := by
        rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
      rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc1b2 ha0_1 hsp2 hdm1 hlk1
      subst hpc1b2
      rw [RegFile.get_set_same _ (by decide)] at hdm1 hlk1
      have h1b2Eq : (0#32 + BitVec.ofNat 32 (0x1b0 + 2) : BitVec 32) = 0x1b2#32 := by decide
      rw [h1b2Eq] at hdm1 hlk1
      let m2z : BitVec 32 := if (S 2).val % p256 = 0 then 0xffffffff#32 else 0#32
      refine reloc_sw_off (pcOff := 0x1b2) (sz := 2) (off := 24) (rs2 := .a0) (rs1 := .sp) (old :=
        old18)
        (R := Eq ((UInt32.ofBitVec 0x1b2#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
          Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
          fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
          fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
          fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) (S 7) ⋆
          fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
          fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [hsp2]; exact sep_of_ac (by ac_rfl) hdm1)
        (by rw [hsp2]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm2 hdm2 => ?_
      rw [hsp2, ha0_1] at hdm2
      refine ecdh_aluBlock_step (off := 0x1b4) (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 0x100))]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      refine reloc_jal_step (off := 0x1b6) (sz := 2) (rd := .ra) (delta := 0x68e)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by decide) (by decide) (by decide) ?_
      have hpcIz2 : pcAt 0#32 (((0x1b6 : Nat) : Int) + (0x68e : Int64).toInt).toNat =
          pcAt 0x844#32 0 := by unfold pcAt; decide
      rw [hpcIz2]
      refine eventually_trans _ _ _ _
        (ecdh_isZeroFrozen_spec (sp0 := ecdhSp0) (ptr := ecdhSp0 + 0x100#32)
          (oldRa := 0x1b2#32) (x := S 7)
          (R := Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec m2z).At (ecdhSp0 + 24#32)) ⋆
            fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
            fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
            fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
            fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
            fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
            fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
          ecdhSp0_aligned (by decide)
          (by rw [RegFile.get_set_of_ne _ (by decide)]
              dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp2])
          (by rw [RegFile.get_set_of_ne _ (by decide)]
              dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide),
                hsp2]; rfl)
          (by dsimp only [m2z]; exact sep_of_ac (by ac_rfl) hdm2))
        fun st2 ⟨hpc2, ha0_2, hsp3, _, ⟨m7', _, _, hdm3⟩, hlk2⟩ => ?_
      have hpc1b8 : st2.ms.pc = pcAt 0#32 0x1b8 := by
        rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
      rcases st2 with ⟨⟨⟨rf2, dm3, cs2⟩, pc2⟩, _⟩; dsimp only at hpc1b8 ha0_2 hsp3 hdm3 hlk2
      subst hpc1b8
      rw [RegFile.get_set_same _ (by decide)] at hdm3 hlk2
      have h1b8Eq : (0#32 + BitVec.ofNat 32 (0x1b6 + 2) : BitVec 32) = 0x1b8#32 := by decide
      rw [h1b8Eq] at hdm3 hlk2
      let m7z : BitVec 32 := if (S 7).val % p256 = 0 then 0xffffffff#32 else 0#32
      refine reloc_lw_off (pcOff := 0x1b8) (sz := 2) (off := 24) (rd := .a3) (rs1 := .sp) (v := m2z)
        (R := Eq ((UInt32.ofBitVec 0x1b8#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
          Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
          fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
          fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
          fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
          fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
          fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [hsp3]; exact sep_of_ac (by ac_rfl) hdm3)
        (by rw [hsp3]; exact ecdhSp0_off_aligned 24 (by decide)) ?_
      refine ecdh_aluBlock_step (off := 0x1ba) (byteLen := 2) [(2, .AND .a0 .a0 .a3)]
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      have hsp4 : (evalAluOps (rf2.set .a3 m2z) [(2, .AND .a0 .a0 .a3)]).get .sp = ecdhSp0 := by
        dsimp only [evalAluOps, evalAluOp32]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp3]
      refine reloc_lw_off (pcOff := 0x1bc) (sz := 2) (off := 20) (rd := .a3) (rs1 := .sp) (v :=
        isZMask)
        (R := Eq ((UInt32.ofBitVec 0x1b8#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
          Eq ((UInt32.ofBitVec m2z).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
          fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
          fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
          fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
          fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
          fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [hsp4]; exact sep_of_ac (by ac_rfl) hdm3)
        (by rw [hsp4]; exact ecdhSp0_off_aligned 20 (by decide)) ?_
      refine reloc_lw_off (pcOff := 0x1be) (sz := 2) (off := 16) (rd := .a4) (rs1 := .sp) (v :=
        isMag0Mask)
        (R := Eq ((UInt32.ofBitVec 0x1b8#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
          Eq ((UInt32.ofBitVec m2z).At (ecdhSp0 + 24#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
          fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
          fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
          fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
          fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
          fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [RegFile.get_set_of_ne _ (by decide), hsp4]; exact sep_of_ac (by ac_rfl) hdm3)
        (by rw [RegFile.get_set_of_ne _ (by decide),
          hsp4]; exact ecdhSp0_off_aligned 16 (by decide)) ?_
      let flgOps : List (Nat × Operation) :=
        [(2, .OR .a3 .a3 .a4), (4, .XORI .a3 .a3 (.int64 (-1))), (2, .AND .a0 .a0 .a3)]
      refine ecdh_aluBlock_step (off := 0x1c0) (byteLen := 8) flgOps
        (by decide) (by decide) (by decide) (by decide +kernel) ?_
      let rf5 := evalAluOps (((evalAluOps (rf2.set .a3 m2z)
        [(2, .AND .a0 .a0 .a3)]).set .a3 isZMask).set .a4 isMag0Mask) flgOps
      have hsp5 : rf5.get .sp = ecdhSp0 := by
        dsimp only [rf5, flgOps, evalAluOps, evalAluOp32]
        simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp3]
      have ha0_5 : rf5.get .a0 = w18' := by
        dsimp only [rf5, flgOps, w18', dblFlag, evalAluOps, evalAluOp32, m2z, m7z, isZMask,
          isMag0Mask]
        simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, ha0_2, ↓reduceIte]
        by_cases h2 : (S 2).val % p256 = 0 <;> by_cases h7 : (S 7).val % p256 = 0 <;>
          cases isZ <;> cases isMag0 <;> simp [h2, h7] <;> decide
      refine reloc_sw_off (pcOff := 0x1c8) (sz := 2) (off := 24) (rs2 := .a0) (rs1 := .sp) (old :=
        m2z)
        (R := Eq ((UInt32.ofBitVec 0x1b8#32).At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec 0#32).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
          Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
          fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
          fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
          fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
          fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
          fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
          fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
          fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
        (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
        (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
        (by rw [hsp5]; exact sep_of_ac (by ac_rfl) hdm3)
        (by rw [hsp5]; exact ecdhSp0_off_aligned 24 (by decide)) fun dm4 hdm4 => ?_
      rw [hsp5, ha0_5] at hdm4
      refine .done _ ⟨rfl, hsp5, 0x1b8#32, m2', m7', by rw [hm2Val, Nat.mod_mod],
        sep_of_ac (by ac_rfl) hdm4, ?_⟩
      rw [hlk2, hlk1, hsp, hsp2, hsp3, hsp4, RegFile.get_set_of_ne _ (by decide), hsp4, hsp5]
      dsimp only [flgOps, aluBlockLeak, blockByteSize]
      simp only [List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
    · simp only [show decide (iter ≠ 0) = true from decide_eq_true h0, ↓reduceIte]
      have h18eq : w18' = old18 := by dsimp only [w18']; exact ite_eq_right h0
      refine .done _ ⟨by dsimp only [pcAt]; decide,
        by rw [RegFile.get_set_of_ne _ (by decide), hsp],
        old4, S 2, S 7, rfl, by
          rw [h18eq]; rw [slots9At_eq] at hmem; dsimp only [isMag0Mask, isZMask]
          exact sep_of_ac (by ac_rfl) hmem, ?_⟩
      rw [hsp]; simp only [h0, ↓reduceIte, List.append_nil, List.nil_append, BitVec.zero_add]; rfl
  exact hStepA

private theorem mainIterSelect_stepB_pure {iter : Nat} (hiter : iter ≤ 84)
    {isMag0 isZ : Bool} {w4a w18' : BitVec 32}
    {S : Fin 9 → Fe8} {m2' m7' b0 b1 b2 : Fe8} {rfA : RegFile 32} {dmA : Mem 32}
    {csA : CsrFile 32} {R : Mem 32 → Prop} {trA : LeakTrace 32}
    (hspA : rfA.get .sp = ecdhSp0) (hm2'Mod : m2'.val % p256 = (S 2).val % p256)
    (hdmA : dmA =⋆
      Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
      fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
      fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (hlkA : trA = [.fetch 0x1aa#32 2, .load (ecdhSp0 + 12#32) .W32,
        .fetch 0x1ac#32 2, .branch (decide (iter ≠ 0))] ++
        if iter = 0 then
          [.fetch 0x1ae#32 2, .fetch 0x1b0#32 2, .jump] ++
          isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x60#32) 0x1b2#32 ++
          [.fetch 0x1b2#32 2, .store (ecdhSp0 + 24#32) .W32,
           .fetch 0x1b4#32 2, .fetch 0x1b6#32 2, .jump] ++
          isZeroFrozenLeak ecdhSp0 (ecdhSp0 + 0x100#32) 0x1b8#32 ++
          [.fetch 0x1b8#32 2, .load (ecdhSp0 + 24#32) .W32, .fetch 0x1ba#32 2,
           .fetch 0x1bc#32 2, .load (ecdhSp0 + 20#32) .W32,
           .fetch 0x1be#32 2, .load (ecdhSp0 + 16#32) .W32,
           .fetch 0x1c0#32 2, .fetch 0x1c2#32 4, .fetch 0x1c6#32 2,
           .fetch 0x1c8#32 2, .store (ecdhSp0 + 24#32) .W32]
        else []) :
    let outX : Fe8 := if isMag0 then b0 else if isZ then S 3 else S 0
    let outY : Fe8 := if isMag0 then b1 else if isZ then S 4 else S 1
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = (if iter = 0 then pcAt 0#32 0x1f6 else pcAt 0#32 0x10a) ∧
        st.ms.data.regs.get .sp = ecdhSp0 ∧
        ∃ (w4' : BitVec 32) (m2'' m7'' : Fe8),
          m2''.val % p256 = (S 2).val % p256 ∧
          let outZ : Fe8 := if isMag0 then b2 else if isZ then constRModPFe8 else m2''
          let S' : Fin 9 → Fe8 := fun i =>
            match i.val with
            | 0 => outX | 1 => outY | 2 => outZ | 7 => m7'' | _ => S i
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec w4').At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (if iter = 0 then 0 else iter - 1))).At
              (ecdhSp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
            slots9At ecdhSp0 S' ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
            fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
            fe8At 0x0bf0#32 constRModPFe8 ⋆ R)) ∧
        st.leak = [] ++ mainIterSelectLeak iter) ⟨⟨⟨rfA, dmA, csA⟩, pcAt 0#32 0x1ca⟩, trA⟩ := by
  dsimp only
  let isMag0Mask : BitVec 32 := if isMag0 then 0xffffffff#32 else 0#32
  let isZMask : BitVec 32 := if isZ then 0xffffffff#32 else 0#32
  change dmA =⋆
    Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
    Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
    fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
    fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
    fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
    fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
    fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
    fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
    fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R at hdmA
  refine reloc_lw_off (pcOff := 0x1ca) (sz := 2) (off := 20) (rd := .a3) (rs1 := .sp) (v := isZMask)
    (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
      fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
      fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hspA]; exact sep_of_ac (by ac_rfl) hdmA)
    (by rw [hspA]; exact ecdhSp0_off_aligned 20 (by decide)) ?_
  refine reloc_lw_off (pcOff := 0x1cc) (sz := 2) (off := 16) (rd := .a4) (rs1 := .sp) (v :=
    isMag0Mask)
    (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (S 0) ⋆ fe8At (ecdhSp0 + 0x40#32) (S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
      fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
      fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [RegFile.get_set_of_ne _ (by decide), hspA]; exact sep_of_ac (by ac_rfl) hdmA)
    (by rw [RegFile.get_set_of_ne _ (by decide), hspA]; exact ecdhSp0_off_aligned 16 (by decide)) ?_
  let selOps : List (Nat × Operation) :=
    [(4, .XORI .a5 .a4 (.int64 (-1))), (4, .AND .t0 .a3 .a5),
     (2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x80))]
  refine ecdh_aluBlock_step (off := 0x1ce) (byteLen := 12) selOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  let selQMask : BitVec 32 := if isZ && !isMag0 then 0xffffffff#32 else 0#32
  let rfB := evalAluOps ((rfA.set .a3 isZMask).set .a4 isMag0Mask) selOps
  have hspB : rfB.get .sp = ecdhSp0 := by
    dsimp only [rfB, selOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hspA]
  have ht0B : rfB.get .t0 = selQMask := by
    dsimp only [rfB, selOps, selQMask, isZMask, isMag0Mask, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    cases isZ <;> cases isMag0 <;> decide
  refine reloc_jal_step (off := 0x1da) (sz := 2) (rd := .ra) (delta := 0x6ae)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCm16 : pcAt 0#32 (((0x1da : Nat) : Int) + (0x6ae : Int64).toInt).toNat =
      pcAt 0x888#32 0 := by unfold pcAt; decide
  rw [hpcCm16]
  have h40eq : ecdhSp0 + 0x20#32 + 32#32 = ecdhSp0 + 0x40#32 := by decide
  have ha0eq : ecdhSp0 + 0x80#32 + 32#32 = ecdhSp0 + 0xa0#32 := by decide
  refine eventually_trans _ _ _ _
    (ecdh_cmov16_spec (dstPtr := ecdhSp0 + 0x20#32) (srcPtr := ecdhSp0 + 0x80#32)
      (mask := selQMask) (dx := S 0) (dy := S 1) (sx := S 3) (sy := S 4)
      (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
        Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x60#32) m2' ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
        fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
        fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
        fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by dsimp only [selQMask]; split <;> simp) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [rfB, selOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hspA]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [rfB, selOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hspA]; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide), ht0B])
      (by rw [h40eq, ha0eq]; exact sep_of_ac (by ac_rfl) hdmA))
    fun st1 ⟨hpc1, hsp1, _, _, _, _, ht01, hdm1, hlk1⟩ => ?_
  have hpc1dc : st1.ms.pc = pcAt 0#32 0x1dc := by
    rw [hpc1, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp1' : st1.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp1, RegFile.get_set_of_ne _ (by decide), hspB]
  rcases st1 with ⟨⟨⟨rf1, dm1, cs1⟩, pc1⟩, _⟩; dsimp only at hpc1dc hsp1' ht01 hdm1 hlk1
  subst hpc1dc
  rw [RegFile.get_set_same _ (by decide)] at hlk1
  rw [h40eq, ha0eq] at hdm1
  let s0_1 : Fe8 := if selQMask == 0#32 then S 0 else S 3
  let s1_1 : Fe8 := if selQMask == 0#32 then S 1 else S 4
  refine ecdh_aluBlock_step (off := 0x1dc) (byteLen := 2) [(2, .ADDI .a0 .sp (.int64 0x60))]
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x1de) (sz := 2) (rd := .ra) (delta := 0x696)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCmR : pcAt 0#32 (((0x1de : Nat) : Int) + (0x696 : Int64).toInt).toNat =
      pcAt 0x874#32 0 := by unfold pcAt; decide
  rw [hpcCmR]
  refine eventually_trans _ _ _ _
    (ecdh_cmov8R_spec (dstPtr := ecdhSp0 + 0x60#32) (mask := selQMask) (dst := m2')
      (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
        Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) s0_1 ⋆ fe8At (ecdhSp0 + 0x40#32) s1_1 ⋆
        fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) m7' ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
        fe8At (ecdhSp0 + 0x280#32) b2 ⋆ R)
      (by dsimp only [selQMask]; split <;> simp) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_same _ (by decide), hsp1']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), ht01])
      (sep_of_ac (by ac_rfl) hdm1))
    fun st2 ⟨hpc2, hsp2, _, _, hdm2, hlk2⟩ => ?_
  have hpc1e0 : st2.ms.pc = pcAt 0#32 0x1e0 := by
    rw [hpc2, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp2' : st2.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp2, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [evalAluOps, evalAluOp32]; rw [RegFile.get_set_of_ne _ (by decide), hsp1']
  rcases st2 with ⟨⟨⟨rf2, dm2, cs2⟩, pc2⟩, _⟩; dsimp only at hpc1e0 hsp2' hdm2 hlk2
  subst hpc1e0
  rw [RegFile.get_set_same _ (by decide)] at hlk2
  let s2_1 : Fe8 := if selQMask == 0#32 then m2' else constRModPFe8
  -- 0x1e0..0x1ec: cmov_w 24 (S0,S1,S2) ← (b0,b1,b2) under isMag0Mask
  refine reloc_lw_off (pcOff := 0x1e0) (sz := 2) (off := 16) (rd := .t0) (rs1 := .sp) (v :=
    isMag0Mask)
    (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) s0_1 ⋆ fe8At (ecdhSp0 + 0x40#32) s1_1 ⋆
      fe8At (ecdhSp0 + 0x60#32) s2_1 ⋆ fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆
      fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆ fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆
      fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆ fe8At (ecdhSp0 + 0x100#32) m7' ⋆
      fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp2']; exact sep_of_ac (by ac_rfl) hdm2)
    (by rw [hsp2']; exact ecdhSp0_off_aligned 16 (by decide)) ?_
  let cmOps : List (Nat × Operation) :=
    [(2, .ADDI .a0 .sp (.int64 0x20)), (2, .ADDI .a1 .sp (.int64 0x240)),
     (2, .ADDI .a2 .x0 (.int64 0x18))]
  refine ecdh_aluBlock_step (off := 0x1e2) (byteLen := 6) cmOps
    (by decide) (by decide) (by decide) (by decide +kernel) ?_
  refine reloc_jal_step (off := 0x1e8) (sz := 4) (rd := .ra) (delta := 0x948)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) ?_
  have hpcCmW : pcAt 0#32 (((0x1e8 : Nat) : Int) + (0x948 : Int64).toInt).toNat =
      pcAt 0xb30#32 0 := by unfold pcAt; decide
  rw [hpcCmW]
  have htrD := fe8_triple_eq_wordsAt (ecdhSp0 + 0x20#32) s0_1 s1_1 s2_1
  have htrS := fe8_triple_eq_wordsAt (ecdhSp0 + 0x240#32) b0 b1 b2
  have htrOut := fe8_triple_eq_wordsAt (ecdhSp0 + 0x20#32)
    (if isMag0 then b0 else if isZ then S 3 else S 0)
    (if isMag0 then b1 else if isZ then S 4 else S 1)
    (if isMag0 then b2 else if isZ then constRModPFe8 else m2')
  simp only [BitVec.add_assoc, show (0x20#32 + 32#32 : BitVec 32) = 0x40#32 by decide,
    show (0x20#32 + 64#32 : BitVec 32) = 0x60#32 by decide,
    show (0x240#32 + 32#32 : BitVec 32) = 0x260#32 by decide,
    show (0x240#32 + 64#32 : BitVec 32) = 0x280#32 by decide] at htrD htrS htrOut
  refine eventually_trans _ _ _ _
    (ecdh_cmovW_regs_spec (dstPtr := ecdhSp0 + 0x20#32) (srcPtr := ecdhSp0 + 0x240#32)
      (mask := isMag0Mask)
      (dst := s0_1.toList ++ s1_1.toList ++ s2_1.toList)
      (src := b0.toList ++ b1.toList ++ b2.toList)
      (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
        Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) m7' ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by change 1 ≤ 24; decide) (by change 24 < 2 ^ 32; decide) (by rfl) (by decide) (by decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cmOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cmOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, hsp2']; rfl)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cmOps, evalAluOps, evalAluOp32]
          rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
          change (0#32 + BitVec.setWidth 32 (Int64.toBitVec 24)) = BitVec.ofNat 32 24; decide)
      (by rw [RegFile.get_set_of_ne _ (by decide)]
          dsimp only [cmOps, evalAluOps, evalAluOp32]
          simp only [RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true])
      (by rw [← htrD, ← htrS]; exact sep_of_ac (by ac_rfl) hdm2))
    fun st3 ⟨hpc3, hsp3, _, _, _, _, _, hdm3, hlk3⟩ => ?_
  have hpc1ec : st3.ms.pc = pcAt 0#32 0x1ec := by
    rw [hpc3, RegFile.get_set_same _ (by decide)]; unfold pcAt; decide
  have hsp3' : st3.ms.data.regs.get .sp = ecdhSp0 := by
    rw [hsp3, RegFile.get_set_of_ne _ (by decide)]
    dsimp only [cmOps, evalAluOps, evalAluOp32]
    simp only [RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hsp2']
  rcases st3 with ⟨⟨⟨rf3, dm3, cs3⟩, pc3⟩, _⟩; dsimp only at hpc1ec hsp3' hdm3 hlk3
  subst hpc1ec
  rw [RegFile.get_set_same _ (by decide)] at hlk3
  have hcmOut : cmovWords isMag0Mask (s0_1.toList ++ s1_1.toList ++ s2_1.toList)
      (b0.toList ++ b1.toList ++ b2.toList) =
      (if isMag0 then b0 else if isZ then S 3 else S 0).toList ++
      (if isMag0 then b1 else if isZ then S 4 else S 1).toList ++
      (if isMag0 then b2 else if isZ then constRModPFe8 else m2').toList := by
    rw [cmov_triple_eq isMag0Mask (by dsimp only [isMag0Mask]; split <;> simp)]
    dsimp only [isMag0Mask, s0_1, s1_1, s2_1, selQMask]
    cases isMag0 <;> cases isZ <;> rfl
  rw [hcmOut, ← htrOut, ← htrS] at hdm3
  -- 0x1ec..0x1f6: lw a3, 0xc(sp); beqz a3, 0x1f6; [addi a3,-1; sw a3,0xc(sp); j 0x10a]
  refine reloc_lw_off (pcOff := 0x1ec) (sz := 2) (off := 12) (rd := .a3) (rs1 := .sp)
    (v := BitVec.ofNat 32 iter)
    (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
      fe8At (ecdhSp0 + 0x20#32) (if isMag0 then b0 else if isZ then S 3 else S 0) ⋆
      fe8At (ecdhSp0 + 0x40#32) (if isMag0 then b1 else if isZ then S 4 else S 1) ⋆
      fe8At (ecdhSp0 + 0x60#32) (if isMag0 then b2 else if isZ then constRModPFe8 else m2') ⋆
      fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
      fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
      fe8At (ecdhSp0 + 0x100#32) m7' ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by rw [hsp3']; exact sep_of_ac (by ac_rfl) hdm3)
    (by rw [hsp3']; exact ecdhSp0_off_aligned 12 (by decide)) ?_
  have hbeq : ((rf3.set .a3 (BitVec.ofNat 32 iter)).get .a3 ==
      (rf3.set .a3 (BitVec.ofNat 32 iter)).get .x0) = decide (iter = 0) := by
    rw [RegFile.get_set_same _ (by decide), RegFile.get_x0]
    by_cases h0 : iter = 0
    · subst h0; decide
    · rw [decide_eq_false h0, beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  refine reloc_beq_step (off := 0x1ee) (sz := 2) (rs1 := .a3) (rs2 := .x0) (delta := 8)
    (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ => by decide) (fun _ => by decide) (fun _ => by decide) ?_
  dsimp only; rw [hbeq]
  by_cases h0 : iter = 0
  · subst h0
    simp only [↓reduceIte]
    refine .done _ ⟨⟨by dsimp only [pcAt]; decide,
      by rw [RegFile.get_set_of_ne _ (by decide), hsp3'],
      w4a, m2', m7', hm2'Mod, by
        have hS' : slots9At ecdhSp0 (fun i : Fin 9 =>
            match i.val with
            | 0 => if isMag0 then b0 else if isZ then S 3 else S 0
            | 1 => if isMag0 then b1 else if isZ then S 4 else S 1
            | 2 => if isMag0 then b2 else if isZ then constRModPFe8 else m2'
            | 7 => m7' | _ => S i) =
            (fe8At (ecdhSp0 + 0x20#32) (if isMag0 then b0 else if isZ then S 3 else S 0) ⋆
             fe8At (ecdhSp0 + 0x40#32) (if isMag0 then b1 else if isZ then S 4 else S 1) ⋆
             fe8At (ecdhSp0 + 0x60#32) (if isMag0 then b2 else if isZ then constRModPFe8 else m2') ⋆
             fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
             fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
             fe8At (ecdhSp0 + 0x100#32) m7' ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8)) := rfl
        rw [hS']; dsimp only [isMag0Mask, isZMask] at hdm3 ⊢
        exact sep_of_ac (by ac_rfl) hdm3⟩, ?_⟩
    rw [hlk3, hlk2, hlk1, hlkA, hspA, RegFile.get_set_of_ne _ (by decide), hspA, hsp2', hsp3']
    dsimp only [mainIterSelectLeak, selOps, cmOps, aluBlockLeak, blockByteSize]
    have hlen24 : (s0_1.toList ++ s1_1.toList ++ s2_1.toList).length = 24 := rfl
    rw [hlen24]
    simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append, BitVec.zero_add]
  · simp only [show decide (iter = 0) = false from decide_eq_false h0, Bool.false_eq_true,
      ↓reduceIte]
    refine ecdh_aluBlock_step (off := 0x1f0) (byteLen := 2) [(2, .ADDI .a3 .a3 (.int64 (-1)))]
      (by decide) (by decide) (by decide) (by decide +kernel) ?_
    have hsp4 : (evalAluOps (rf3.set .a3 (BitVec.ofNat 32 iter))
        [(2, .ADDI .a3 .a3 (.int64 (-1)))]).get .sp = ecdhSp0 := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide), hsp3']
    have ha3_4 : (evalAluOps (rf3.set .a3 (BitVec.ofNat 32 iter))
        [(2, .ADDI .a3 .a3 (.int64 (-1)))]).get .a3 = BitVec.ofNat 32 (iter - 1) := by
      dsimp only [evalAluOps, evalAluOp32]
      rw [RegFile.get_set_same _ (by decide), RegFile.get_set_same _ (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show ((-1 : Int64).toBitVec.setWidth 32).toNat = 2 ^ 32 - 1 from rfl,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    refine reloc_sw_off (pcOff := 0x1f2) (sz := 2) (off := 12) (rs2 := .a3) (rs1 := .sp)
      (old := BitVec.ofNat 32 iter)
      (R := Eq ((UInt32.ofBitVec w4a).At (ecdhSp0 + 4#32)) ⋆
        Eq ((UInt32.ofBitVec isMag0Mask).At (ecdhSp0 + 16#32)) ⋆
        Eq ((UInt32.ofBitVec isZMask).At (ecdhSp0 + 20#32)) ⋆
        Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
        fe8At (ecdhSp0 + 0x20#32) (if isMag0 then b0 else if isZ then S 3 else S 0) ⋆
        fe8At (ecdhSp0 + 0x40#32) (if isMag0 then b1 else if isZ then S 4 else S 1) ⋆
        fe8At (ecdhSp0 + 0x60#32) (if isMag0 then b2 else if isZ then constRModPFe8 else m2') ⋆
        fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
        fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
        fe8At (ecdhSp0 + 0x100#32) m7' ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8) ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
        fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At 0x0bf0#32 constRModPFe8 ⋆ R)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by rw [hsp4]; exact sep_of_ac (by ac_rfl) hdm3)
      (by rw [hsp4]; exact ecdhSp0_off_aligned 12 (by decide)) fun dm4 hdm4 => ?_
    rw [hsp4, ha3_4] at hdm4
    refine reloc_jal_step (off := 0x1f4) (sz := 2) (rd := .x0) (delta := -234)
      (by decide) (by rw [ecdhImg_size]; decide) (by rw [ecdhImg_size]; decide)
      (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide) (by decide) (by decide) ?_
    rw [RegFile.set_x0]
    refine .done _ ⟨⟨by rw [ite_eq_right h0]; dsimp only [pcAt]; decide, hsp4,
      w4a, m2', m7', hm2'Mod, by
        have hS' : slots9At ecdhSp0 (fun i : Fin 9 =>
            match i.val with
            | 0 => if isMag0 then b0 else if isZ then S 3 else S 0
            | 1 => if isMag0 then b1 else if isZ then S 4 else S 1
            | 2 => if isMag0 then b2 else if isZ then constRModPFe8 else m2'
            | 7 => m7' | _ => S i) =
            (fe8At (ecdhSp0 + 0x20#32) (if isMag0 then b0 else if isZ then S 3 else S 0) ⋆
             fe8At (ecdhSp0 + 0x40#32) (if isMag0 then b1 else if isZ then S 4 else S 1) ⋆
             fe8At (ecdhSp0 + 0x60#32) (if isMag0 then b2 else if isZ then constRModPFe8 else m2') ⋆
             fe8At (ecdhSp0 + 0x80#32) (S 3) ⋆ fe8At (ecdhSp0 + 0xa0#32) (S 4) ⋆
             fe8At (ecdhSp0 + 0xc0#32) (S 5) ⋆ fe8At (ecdhSp0 + 0xe0#32) (S 6) ⋆
             fe8At (ecdhSp0 + 0x100#32) m7' ⋆ fe8At (ecdhSp0 + 0x120#32) (S 8)) := rfl
        rw [ite_eq_right h0, hS']; dsimp only [isMag0Mask, isZMask] at hdm4 ⊢
        exact sep_of_ac (by ac_rfl) hdm4⟩, ?_⟩
    rw [hlk3, hlk2, hlk1, hlkA, hspA, RegFile.get_set_of_ne _ (by decide), hspA, hsp2', hsp3', hsp4]
    dsimp only [mainIterSelectLeak, selOps, cmOps, aluBlockLeak, blockByteSize]
    have hlen24 : (s0_1.toList ++ s1_1.toList ++ s2_1.toList).length = 24 := rfl
    rw [hlen24]
    simp only [h0, ↓reduceIte, decide_false, List.append_assoc, List.cons_append, List.nil_append,
      BitVec.zero_add]

private theorem mainIterSelect_pure {iter : Nat} (hiter : iter ≤ 84)
    {isMag0 isZ : Bool} {old4 old18 : BitVec 32}
    {S : Fin 9 → Fe8} {b0 b1 b2 : Fe8} {d : MachineData 32} {R : Mem 32 → Prop}
    (hsp : d.regs.get .sp = ecdhSp0)
    (hmem : d.dmem =⋆
      Eq ((UInt32.ofBitVec old4).At (ecdhSp0 + 4#32)) ⋆
      Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
      Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
      Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
      Eq ((UInt32.ofBitVec old18).At (ecdhSp0 + 24#32)) ⋆
      slots9At ecdhSp0 S ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
      fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
      fe8At 0x0bf0#32 constRModPFe8 ⋆ R) :
    let dblFlag : Bool :=
      decide ((S 2).val % p256 = 0) && decide ((S 7).val % p256 = 0) && !isZ && !isMag0
    let w18' : BitVec 32 :=
      if iter = 0 then (if dblFlag then 0xffffffff#32 else 0#32) else old18
    let outX : Fe8 := if isMag0 then b0 else if isZ then S 3 else S 0
    let outY : Fe8 := if isMag0 then b1 else if isZ then S 4 else S 1
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st => (st.ms.pc = (if iter = 0 then pcAt 0#32 0x1f6 else pcAt 0#32 0x10a) ∧
        st.ms.data.regs.get .sp = ecdhSp0 ∧
        ∃ (w4' : BitVec 32) (m2' m7' : Fe8),
          m2'.val % p256 = (S 2).val % p256 ∧
          let outZ : Fe8 := if isMag0 then b2 else if isZ then constRModPFe8 else m2'
          let S' : Fin 9 → Fe8 := fun i =>
            match i.val with
            | 0 => outX | 1 => outY | 2 => outZ | 7 => m7' | _ => S i
          (st.ms.data.dmem =⋆
            Eq ((UInt32.ofBitVec w4').At (ecdhSp0 + 4#32)) ⋆
            Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (if iter = 0 then 0 else iter - 1))).At
              (ecdhSp0 + 12#32)) ⋆
            Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
            Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
            Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
            slots9At ecdhSp0 S' ⋆ fe8At (ecdhSp0 + 0x240#32) b0 ⋆
            fe8At (ecdhSp0 + 0x260#32) b1 ⋆ fe8At (ecdhSp0 + 0x280#32) b2 ⋆
            fe8At 0x0bf0#32 constRModPFe8 ⋆ R)) ∧
        st.leak = [] ++ mainIterSelectLeak iter) ⟨⟨d, pcAt 0#32 0x1aa⟩, []⟩ := by
  refine eventually_trans _ _ _ _ (mainIterSelect_stepA_pure hiter hsp hmem)
    fun stA ⟨hpcA, hspA, w4a, m2', m7', hm2'Mod, hdmA, hlkA⟩ => ?_
  rcases stA with ⟨⟨⟨rfA, dmA, csA⟩, pcA⟩, trA⟩
  dsimp only at hpcA hspA hdmA hlkA
  subst hpcA
  exact mainIterSelect_stepB_pure hiter hspA hm2'Mod hdmA hlkA

private theorem ecdhPureLeakOk_mainIterSelect (iter : Nat) :
    EcdhPureLeakOk (mainIterSelectLeak iter) := by
  unfold mainIterSelectLeak
  refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
    (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
      (fun _ _ h => by simp at h)) ?_) ?_) ?_
  · by_cases h0 : iter = 0
    · rw [ite_eq_left h0]
      refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (EcdhPureLeakOk.append
          (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun _ _ h => by simp at h))
          (ecdhPureLeakOk_isZeroFrozen (by decide) (by decide)))
          (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun a _ h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
                LeakEvent.store.injEq] at h
              rcases h with ⟨rfl, _⟩; decide)))
          (ecdhPureLeakOk_isZeroFrozen (by decide) (by decide)))
          (ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
            (fun a _ h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
                LeakEvent.store.injEq] at h
              rcases h with ⟨rfl, _⟩; decide))
    · rw [ite_eq_right h0]; trivial
  · refine EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
      (EcdhPureLeakOk.append (EcdhPureLeakOk.append (EcdhPureLeakOk.append
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h))
        (ecdhPureLeakOk_cmov16 (by decide)))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_cmov8R (by decide)))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h)))
        (ecdhPureLeakOk_cmovWLoop (by decide)))
        (ecdhPureLeakOk_of_noStore (by dsimp only [fetchPcsOfLeak]; decide +kernel)
          (fun _ _ h => by simp at h))
  · by_cases h0 : iter = 0
    · rw [ite_eq_left h0]; trivial
    · rw [ite_eq_right h0]
      exact ecdhPureLeakOk_of_fetch_store (by dsimp only [fetchPcsOfLeak]; decide +kernel)
        (fun a _ h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
            LeakEvent.store.injEq] at h
          rcases h with ⟨rfl, _⟩; decide)

/-! ## 3. Full Single Iteration (`ecdh_mainIter_exec`) & 85-Iter Loop (`ecdh_mainLoop_exec`) -/

theorem ecdh_mainIter_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {iter x y : Nat} {r0 r1 r2 w0 w4 savedT6 w10 w14 w18 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    (hiter : iter ≤ 84) (hP : (AffPt.pt x y).onCurve)
    (hOrd : affScalarMul n256 (.pt x y) = .inf) (hk : kFe.val < n256) (hT : Tbl4Rep (.pt x y) T)
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x10a) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hrep : Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩
      (affScalarMul (booth3Acc kFe.val (iter + 1)) (.pt x y)))
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 (BitVec.ofNat 32 iter) w10 w14 w18 w1C ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := ecdhMainIterPcsObs iter
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = (if iter = 0 then pcAt 0#32 0x1f6 else pcAt 0#32 0x10a) ∧
      ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' w4' w10' w14' w18' : BitVec 32) (S' : Fin 9 → Fe8) (b0' b1' b2' : Fe8),
        (1 ≤ iter → Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩
          (affScalarMul (booth3Acc kFe.val iter) (.pt x y))) ∧
        (iter = 0 →
          w18' = (if kFe.val = n256 - 2 then 0xffffffff#32 else 0#32) ∧
          (kFe.val ≠ n256 - 2 → Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩
            (affScalarMul kFe.val (.pt x y))) ∧
          (kFe.val = n256 - 2 →
            Pt2Y.representsMont ⟨b0'.val, b1'.val, b2'.val⟩
              (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) ∧
            affAdd (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y))
              (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) =
              affScalarMul kFe.val (.pt x y))) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt w0' w4' savedT6 (BitVec.ofNat 32 (if iter = 0 then 0 else iter - 1))
            w10' w14' w18' w1C ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T ⋆
          fe8At (ecdhSp0 + 0x240#32) b0' ⋆ fe8At (ecdhSp0 + 0x260#32) b1' ⋆
          fe8At (ecdhSp0 + 0x280#32) b2' ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R) := by
  dsimp only [ecdhMainIterPcsObs]
  simp only [List.append_assoc]
  -- 1. First half (0x10a..0x1a0)
  have hPrep := mainIter_prep_exec hiter hP hrel₀ hdom₀ him₀ hpc hsp hrep hmem hf0 hf1
  refine hPrep.trans fun c1 sh1 ks1 hrel1 hdom1 him1
      ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0_1, r1_1, r2_1, S1, b2', hR1, hQ1x, hQ1y, hb2',
        hdm1⟩ => ?_
  -- 2. 0x1a0..0x1aa: auipc/addi bc_madd_2y_8m3s + jal run_bc
  have hAu := ecdhRun_auipc_addi_at (off := 0x1a0) (rd := .a0) (hi := 1) (lo := -1212)
    (addr := 0x0ce4#32) hrel1 hdom1 him1 hpc1 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  refine hAu.trans fun c2 sh2 ks2 hrel2 hdom2 him2 ⟨hpc2, hdm2, hrf2, hff2⟩ => ?_
  have hJal := ecdhRun_jal_at (off := 0x1a8) (sz := 2) (target := 0x2d8) (delta := 0x130)
    hrel2 hdom2 him2 hpc2 (by decide) (by decide) (by decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine hJal.trans fun c3 sh3 ks3 hrel3 hdom3 him3 ⟨hpc3, hdm3, hrf3, hff3⟩ => ?_
  let isMag0 : Bool := decide (booth3Mag (booth3Raw kFe.val iter) = 0)
  let isZ : Bool := decide ((S1 2).val % p256 = 0)
  have hisM : (if booth3Mag (booth3Raw kFe.val iter) = 0 then 0xffffffff#32 else 0#32) =
      (if isMag0 then 0xffffffff#32 else 0#32) := by
    dsimp only [isMag0]; by_cases h : booth3Mag (booth3Raw kFe.val iter) = 0 <;> simp [h]
  have hisZ : (if (S1 2).val % p256 = 0 then 0xffffffff#32 else 0#32) =
      (if isZ then 0xffffffff#32 else 0#32) := by
    dsimp only [isZ]; by_cases h : (S1 2).val % p256 = 0 <;> simp [h]
  have hra3 : ks3.data.regs.get .ra = 0x1aa#32 := by
    rw [hrf3, RegFile.get_set_same _ (by decide)]
  let RroM : Mem 32 → Prop :=
    fe8At 0x0bf0#32 constRModPFe8 ⋆ fe8At 0x0c10#32 constR2ModPFe8 ⋆
    fe8At 0x0c30#32 constE0MontFe8 ⋆ fe8At 0x0c50#32 constE0FinFe8 ⋆
    hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
    hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R
  let Rbc : Mem 32 → Prop :=
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec (BitVec.ofNat 32 iter)).At (ecdhSp0 + 12#32)) ⋆
    Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
    Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
    Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))).At (ecdhSp0 +
      24#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    tbl4At T ⋆ fe8At (ecdhSp0 + 0x240#32) (S1 0) ⋆ fe8At (ecdhSp0 + 0x260#32) (S1 1) ⋆
    fe8At (ecdhSp0 + 0x280#32) b2' ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ RroM
  have hBc := ecdh_runBc_exec (sp0 := ecdhSp0) (progPtr := 0x0ce4#32)
    (oldRa := r0_1) (oldOut := r1_1) (oldA := r2_1)
    (oldSlot0 := ecdhSp0 + 0xa0#32) (oldSlot4 := 0x19e#32)
    (ops := bcMadd2yProg) (S := S1) (R := Rbc)
    hrel3 hdom3 him3 hpc3 ecdhSp0_aligned (by decide) ecdhSp0_rng
    (isValidEcdhPc_of_fast (by rw [hra3]; decide))
    (by rw [hrf3, RegFile.get_set_of_ne _ (by decide), hrf2,
          RegFile.get_set_of_ne _ (by decide), hsp1])
    (by rw [hrf3, RegFile.get_set_of_ne _ (by decide), hrf2, RegFile.get_set_same _ (by decide)])
    (by rw [hdm3, hdm2]; rw [hisM, hisZ] at hdm1; unfold ecdhHdrAt ecdhRodataAt at hdm1
        dsimp only [Rbc, RroM]; exact sep_of_ac (by ac_rfl) hdm1)
    (by rw [hff3, hff2, hf01]) (by rw [hff3, hff2, hf11])
  rw [hra3] at hBc
  generalize runBcPcsObs ecdhSp0 0x0ce4#32 0x1aa#32 bcMadd2yProg = bcPO at hBc ⊢
  refine hBc.trans fun c4 sh4 ks4 hrel4 hdom4 him4
      ⟨hpc4, hsp4, _, hf04, hf14, hf24, hf34, S2, r0_4, r1_4, r2_4, w0_4, hS2, hdm4⟩ => ?_
  have hpc1aa : ks4.pc = pcAt 0#32 0x1aa := by rw [hpc4]; unfold pcAt; decide
  -- 3. 0x1aa..0x1f6: pure select + loop footer
  let Rsel : Mem 32 → Prop :=
    feMulFrameAt ecdhSp0 r0_4 r1_4 r2_4 ⋆ Eq ((UInt32.ofBitVec w0_4).At ecdhSp0) ⋆
    Eq ((UInt32.ofBitVec savedT6).At (ecdhSp0 + 8#32)) ⋆
    Eq ((UInt32.ofBitVec w1C).At (ecdhSp0 + 28#32)) ⋆
    tbl4At T ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆
    fe8At 0x0c10#32 constR2ModPFe8 ⋆ fe8At 0x0c30#32 constE0MontFe8 ⋆
    fe8At 0x0c50#32 constE0FinFe8 ⋆ hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
    hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
    hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
    hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
    hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆ hwsAt 0x0d0e#32 [0x0000#16] ⋆ R
  let dblFlag : Bool :=
    decide ((S2 2).val % p256 = 0) && decide ((S2 7).val % p256 = 0) && !isZ && !isMag0
  let w18' : BitVec 32 :=
    if iter = 0 then (if dblFlag then 0xffffffff#32 else 0#32)
    else BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter))
  let outX : Fe8 := if isMag0 then S1 0 else if isZ then S2 3 else S2 0
  let outY : Fe8 := if isMag0 then S1 1 else if isZ then S2 4 else S2 1
  have hSel := EcdhRun.of_pure (L := mainIterSelectLeak iter)
    (P := fun ms => ms.pc = (if iter = 0 then pcAt 0#32 0x1f6 else pcAt 0#32 0x10a) ∧
      ms.data.regs.get .sp = ecdhSp0 ∧
      ∃ (w4' : BitVec 32) (m2' m7' : Fe8),
        m2'.val % p256 = (S2 2).val % p256 ∧
        let outZ : Fe8 := if isMag0 then b2' else if isZ then constRModPFe8 else m2'
        let S' : Fin 9 → Fe8 := fun i =>
          match i.val with
          | 0 => outX | 1 => outY | 2 => outZ | 7 => m7' | _ => S2 i
        (ms.data.dmem =⋆
          Eq ((UInt32.ofBitVec w4').At (ecdhSp0 + 4#32)) ⋆
          Eq ((UInt32.ofBitVec (BitVec.ofNat 32 (if iter =
            0 then 0 else iter - 1))).At (ecdhSp0 + 12#32)) ⋆
          Eq ((UInt32.ofBitVec (if isMag0 then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 16#32)) ⋆
          Eq ((UInt32.ofBitVec (if isZ then 0xffffffff#32 else 0#32)).At (ecdhSp0 + 20#32)) ⋆
          Eq ((UInt32.ofBitVec w18').At (ecdhSp0 + 24#32)) ⋆
          slots9At ecdhSp0 S' ⋆ fe8At (ecdhSp0 + 0x240#32) (S1 0) ⋆
          fe8At (ecdhSp0 + 0x260#32) (S1 1) ⋆ fe8At (ecdhSp0 + 0x280#32) b2' ⋆
          fe8At 0x0bf0#32 constRModPFe8 ⋆ Rsel))
    hrel4 hdom4 him4
      (isValidEcdhPc_of_fast (by rw [EcdhRun.pc_eq_of_rel (pc := 0x1aa#32) hrel4 hpc1aa]; decide))
    (by rcases ks4 with ⟨d4, pc4⟩; dsimp only at hpc1aa hsp4 hdm4; subst hpc1aa
        exact mainIterSelect_pure hiter (isMag0 := isMag0) (isZ := isZ) (old4 := 0x1aa#32)
          (old18 := BitVec.ofNat 32 (booth3Sign (booth3Raw kFe.val iter)))
          (S := S2) (b0 := S1 0) (b1 := S1 1) (b2 := b2') (R := Rsel) hsp4 (by
            dsimp only [Rbc, RroM] at hdm4; dsimp only [Rsel]; exact sep_of_ac (by ac_rfl) hdm4))
    (ecdhPureLeakOk_mainIterSelect iter)
    (fun ks h =>
      isValidEcdhPc_of_fast (by rw [h.1]; by_cases h0 : iter = 0 <;> simp [h0] <;> decide))
  -- 4. Bridge to mainIter_step_math (note bcMadd2yProg preserves S3, S4!)
  have hS2_34 : (S2 3).val % p256 = (S1 3).val % p256 ∧ (S2 4).val % p256 = (S1 4).val % p256 := by
    have h3 := hS2 3; have h4 := hS2 4
    rw [evalBc9Mont_unchanged bcMadd2yProg _ 3 (by decide)] at h3
    rw [evalBc9Mont_unchanged bcMadd2yProg _ 4 (by decide)] at h4
    exact ⟨h3, h4⟩
  have hMstep := mainIter_step_math (x := x) (y := y) (k := kFe.val) (iter := iter)
    (T := T) (R0 := S1 0) (R1 := S1 1) (R2 := S1 2) (Qx := S1 3) (Qy := S1 4)
    (M0 := S2 0) (M1 := S2 1) (M2 := S2 2) (M7 := S2 7) (rFe := constRModPFe8)
    (S := fun j => (S1 j).val)
    hP hOrd hk hiter hT (by decide) hR1
    (by dsimp only
        intro hm0
        have hraw : booth3Raw kFe.val iter < 16 := by
          unfold booth3Raw; split <;> exact Nat.mod_lt _ (by decide)
        have h14 : 1 ≤ booth3Mag (booth3Raw kFe.val iter) ∧
          booth3Mag (booth3Raw kFe.val iter) ≤ 4 :=
          ⟨by omega, booth3Mag_le_four _ hraw⟩
        rw [dite_eq_left h14] at hQ1x hQ1y
        exact ⟨hQ1x, hQ1y⟩)
    rfl rfl rfl rfl rfl ⟨hS2 0, hS2 1, hS2 2, hS2 7⟩
  refine hSel.conseq fun ks5 sh5 ⟨⟨hpc5, hsp5, w4', m2', m7', hm2'Mod, hdm5⟩, hff5⟩ => ?_
  let outZ : Fe8 := if isMag0 then b2' else if isZ then constRModPFe8 else m2'
  let Sfin : Fin 9 → Fe8 := fun i =>
    match i.val with
    | 0 => outX | 1 => outY | 2 => outZ | 7 => m7' | _ => S2 i
  have houtCong : ∀ A : AffPt,
      Pt2Y.representsMont
        ⟨(if isMag0 then S1 0 else if isZ then S1 3 else S2 0).val,
         (if isMag0 then S1 1 else if isZ then S1 4 else S2 1).val,
         (if isMag0 then S1 2 else if isZ then constRModPFe8 else S2 2).val⟩ A →
      Pt2Y.representsMont ⟨(Sfin 0).val, (Sfin 1).val, (Sfin 2).val⟩ A := fun A hA => by
    refine pt2Y_representsMont_congr ?_ ?_ ?_ hA
    · dsimp only [Sfin, outX]; cases isMag0 <;> cases isZ <;> simp [hS2_34.1]
    · dsimp only [Sfin, outY]; cases isMag0 <;> cases isZ <;> simp [hS2_34.2]
    · dsimp only [Sfin, outZ]; cases isMag0 <;> cases isZ <;> simp [hb2', hm2'Mod]
  refine ⟨hpc5, hsp5, by rw [hff5, hf04], by rw [hff5, hf14],
    by rw [hff5, hf24, hff3, hff2, hf21], by rw [hff5, hf34, hff3, hff2, hf31],
    r0_4, r1_4, r2_4, w0_4, w4',
    (if isMag0 then 0xffffffff#32 else 0#32), (if isZ then 0xffffffff#32 else 0#32), w18',
    Sfin, S1 0, S1 1, b2',
    fun h1 => houtCong _ (hMstep.1 h1),
    fun hi0 => ?_, by
      unfold ecdhHdrAt ecdhRodataAt; dsimp only [Rsel] at hdm5
      exact sep_of_ac (by ac_rfl) hdm5⟩
  have ⟨hdblIff, hnoDbl, hyesDbl⟩ := hMstep.2 hi0
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [w18']; rw [ite_eq_left hi0]
    by_cases hkEq : kFe.val = n256 - 2
    · rw [ite_eq_left hkEq, ite_eq_left (hdblIff.mpr hkEq)]
    · rw [ite_eq_right hkEq, ite_eq_right (fun h => hkEq (hdblIff.mp h))]
  · intro hkNe
    have hf : dblFlag = false := by
      cases h : dblFlag
      · rfl
      · exact absurd (hdblIff.mp h) hkNe
    exact houtCong _ (hnoDbl hf)
  · intro hkEq
    refine ⟨pt2Y_representsMont_congr (P := ⟨(S1 0).val, (S1 1).val, (S1 2).val⟩)
      (Q := ⟨(S1 0).val, (S1 1).val, b2'.val⟩) rfl rfl
      (by rw [hb2']; exact (Nat.mod_mod (S1 2).val p256).symm)
      (by rw [hi0] at hR1; exact hR1),
      hyesDbl (hdblIff.mpr hkEq)⟩

private theorem ecdh_mainLoop_from_exec :
    ∀ (n : Nat) {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
      {x y : Nat} {r0 r1 r2 w0 w4 savedT6 w10 w14 w18 w1C : BitVec 32}
      {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop},
      n ≤ 84 → (AffPt.pt x y).onCurve → affScalarMul n256 (.pt x y) = .inf →
      kFe.val < n256 → Tbl4Rep (.pt x y) T →
      BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀ →
      EcdhDmemDom ks₀.data.dmem → EcdhImemLoaded sh₀.imems →
      ks₀.pc = pcAt 0#32 0x10a → ks₀.data.regs.get .sp = ecdhSp0 →
      Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩
        (affScalarMul (booth3Acc kFe.val (n + 1)) (.pt x y)) →
      (ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
        ecdhHdrAt w0 w4 savedT6 (BitVec.ofNat 32 n) w10 w14 w18 w1C ⋆
        slots9At ecdhSp0 S ⋆ tbl4At T ⋆
        fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
        fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R) →
      (sh₀.fifos.get 0).entries = [] → (sh₀.fifos.get 1).entries = [] →
      let (pcs, obs) := ecdhMainLoopFromPcsObs n
      EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
        ks₁.pc = pcAt 0#32 0x1f6 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
        (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
        sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
        ∃ (r0' r1' r2' w0' w4' w10' w14' : BitVec 32) (S' : Fin 9 → Fe8) (b0' b1' b2' : Fe8),
          (kFe.val ≠ n256 - 2 → Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩
            (affScalarMul kFe.val (.pt x y))) ∧
          (kFe.val = n256 - 2 →
            Pt2Y.representsMont ⟨b0'.val, b1'.val, b2'.val⟩
              (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) ∧
            affAdd (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y))
              (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) =
              affScalarMul kFe.val (.pt x y)) ∧
          (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
            ecdhHdrAt w0' w4' savedT6 0#32 w10' w14'
              (if kFe.val = n256 - 2 then 0xffffffff#32 else 0#32) w1C ⋆
            slots9At ecdhSp0 S' ⋆ tbl4At T ⋆
            fe8At (ecdhSp0 + 0x240#32) b0' ⋆ fe8At (ecdhSp0 + 0x260#32) b1' ⋆
            fe8At (ecdhSp0 + 0x280#32) b2' ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R) :=
              by
  intro n
  induction n with
  | zero =>
    intro c₀ sh₀ ks₀ x y r0 r1 r2 w0 w4 savedT6 w10 w14 w18 w1C S T b0 b1 b2 kFe R
      _ hP hOrd hk hT hrel₀ hdom₀ him₀ hpc hsp hrep hmem hf0 hf1
    dsimp only [ecdhMainLoopFromPcsObs]
    refine (ecdh_mainIter_exec
      (by decide) hP hOrd hk hT hrel₀ hdom₀ him₀ hpc hsp hrep hmem hf0 hf1).conseq
      fun ks₁ sh₁ ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0', r1', r2', w0', w4', w10', w14', w18',
        S', b0', b1', b2', _, h0, hdm1⟩ => by
      simp only [↓reduceIte] at hpc1 hdm1
      obtain ⟨hw18, hno, hyes⟩ := h0 rfl
      rw [hw18] at hdm1
      exact ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0', r1', r2', w0', w4', w10', w14', S', b0', b1',
        b2',
        hno, hyes, hdm1⟩
  | succ m ih =>
    intro c₀ sh₀ ks₀ x y r0 r1 r2 w0 w4 savedT6 w10 w14 w18 w1C S T b0 b1 b2 kFe R
      hm hP hOrd hk hT hrel₀ hdom₀ him₀ hpc hsp hrep hmem hf0 hf1
    dsimp only [ecdhMainLoopFromPcsObs]
    have hStep := ecdh_mainIter_exec hm hP hOrd hk hT hrel₀ hdom₀ him₀ hpc hsp hrep hmem hf0 hf1
    refine hStep.trans fun c1 sh1 ks1 hrel1 hdom1 him1
        ⟨hpc1, hsp1, hf01, hf11, hf21, hf31, r0', r1', r2', w0', w4', w10', w14', w18',
          S', b0', b1', b2', hge1, _, hdm1⟩ => ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hpc1 hdm1
    refine (ih (by omega) hP hOrd hk hT hrel1 hdom1 him1 hpc1 hsp1 (hge1 (by omega))
      hdm1 hf01 hf11).conseq fun ks2 sh2
        ⟨hpc2, hsp2, hf02, hf12, hf22, hf32, r0'', r1'', r2'', w0'', w4'', w10'', w14'',
          S'', b0'', b1'', b2'', hno, hyes, hdm2⟩ =>
      ⟨hpc2, hsp2, hf02, hf12, hf22.trans hf21, hf32.trans hf31,
        r0'', r1'', r2'', w0'', w4'', w10'', w14'', S'', b0'', b1'', b2'', hno, hyes, hdm2⟩

/-- **Full 85-Iteration Main Loop (`0x010a..0x01f6`):** executes `iter = 84..0` in constant time! -/
theorem ecdh_mainLoop_exec {c₀ : BioCoreState} {sh₀ : BioSharedState} {ks₀ : MachineState 32}
    {x y : Nat} {r0 r1 r2 w0 w4 savedT6 w10 w14 w18 w1C : BitVec 32}
    {S : Fin 9 → Fe8} {T : Fin 4 → Fe8 × Fe8} {b0 b1 b2 kFe : Fe8} {R : Mem 32 → Prop}
    (hP : (AffPt.pt x y).onCurve) (hOrd : affScalarMul n256 (.pt x y) = .inf)
    (hk : kFe.val < n256) (hT : Tbl4Rep (.pt x y) T)
    (hrel₀ : BioKrakenRelScratch 0 ecdhImg 0#32 c₀ sh₀ ks₀)
    (hdom₀ : EcdhDmemDom ks₀.data.dmem) (him₀ : EcdhImemLoaded sh₀.imems)
    (hpc : ks₀.pc = pcAt 0#32 0x10a) (hsp : ks₀.data.regs.get .sp = ecdhSp0)
    (hrep : Pt2Y.representsMont ⟨(S 0).val, (S 1).val, (S 2).val⟩
      (affScalarMul (booth3Acc kFe.val 85) (.pt x y)))
    (hmem : ks₀.data.dmem =⋆ feMulFrameAt ecdhSp0 r0 r1 r2 ⋆
      ecdhHdrAt w0 w4 savedT6 84#32 w10 w14 w18 w1C ⋆
      slots9At ecdhSp0 S ⋆ tbl4At T ⋆
      fe8At (ecdhSp0 + 0x240#32) b0 ⋆ fe8At (ecdhSp0 + 0x260#32) b1 ⋆
      fe8At (ecdhSp0 + 0x280#32) b2 ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R)
    (hf0 : (sh₀.fifos.get 0).entries = []) (hf1 : (sh₀.fifos.get 1).entries = []) :
    let (pcs, obs) := ecdhMainLoopPcsObs
    EcdhRun c₀ sh₀ ks₀ pcs obs fun ks₁ sh₁ =>
      ks₁.pc = pcAt 0#32 0x1f6 ∧ ks₁.data.regs.get .sp = ecdhSp0 ∧
      (sh₁.fifos.get 0).entries = [] ∧ (sh₁.fifos.get 1).entries = [] ∧
      sh₁.fifos.get 2 = sh₀.fifos.get 2 ∧ sh₁.fifos.get 3 = sh₀.fifos.get 3 ∧
      ∃ (r0' r1' r2' w0' w4' w10' w14' : BitVec 32) (S' : Fin 9 → Fe8) (b0' b1' b2' : Fe8),
        (kFe.val ≠ n256 - 2 → Pt2Y.representsMont ⟨(S' 0).val, (S' 1).val, (S' 2).val⟩
          (affScalarMul kFe.val (.pt x y))) ∧
        (kFe.val = n256 - 2 →
          Pt2Y.representsMont ⟨b0'.val, b1'.val, b2'.val⟩
            (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) ∧
          affAdd (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y))
            (affScalarMul (8 * booth3Acc kFe.val 1) (.pt x y)) =
            affScalarMul kFe.val (.pt x y)) ∧
        (ks₁.data.dmem =⋆ feMulFrameAt ecdhSp0 r0' r1' r2' ⋆
          ecdhHdrAt w0' w4' savedT6 0#32 w10' w14'
            (if kFe.val = n256 - 2 then 0xffffffff#32 else 0#32) w1C ⋆
          slots9At ecdhSp0 S' ⋆ tbl4At T ⋆
          fe8At (ecdhSp0 + 0x240#32) b0' ⋆ fe8At (ecdhSp0 + 0x260#32) b1' ⋆
          fe8At (ecdhSp0 + 0x280#32) b2' ⋆ fe8At (ecdhSp0 + 0x2a0#32) kFe ⋆ ecdhRodataAt ⋆ R) :=
  ecdh_mainLoop_from_exec 84 (by decide) hP hOrd hk hT hrel₀ hdom₀ him₀ hpc hsp hrep hmem hf0 hf1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio
