/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.KeccakAbsorbExec
import Kraken.OmniSemantics

/-!
# Post-Absorb Branch, Multi-Block Squeeze, and Core 0 Fused `H`-then-`G` (`KeccakSqueezeExec`)

Proves the pure-`BioIsa` (`KeccakStreamExec`) transitions for:
- `keccak_postAbsorb_branch_exec`: `kcPostAbsPc isC1` → `kcAuxBase isC1` (`SampleNTT`) /
  `0x018c` (Core 0 fused `H`-then-`G`) / `kcSqzStartPc isC1` (generic squeeze).
- `keccak_squeezeGen_exec`: `kcSqzStartPc isC1` → `kcFlushBase isC1`, unpacking
  `bioSqueezeLoop rateLanes outWords st` into `OUT_BUF` and caching `K_SEED_BUF` when `op = 1`.
- `keccak_hThenG_exec`: Core 0 `0x018c` → `kcFlushBase false`, computing `H(ek)` then
  `G(m || H(ek))`, caching `r` in `K_SEED_BUF`, and setting `outWords = 16`.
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

/-! ## 1. `unpackLaneWords = laneWords` & Lifted Aux Subroutines on `kcTextImg` -/

private theorem getElem_eq_of_eq {xs ys : List (BitVec 32)} {i : Nat}
    (h : xs = ys) (hx : i < xs.length) : xs[i]'hx = ys[i]'(h ▸ hx) := by
  subst h; rfl

private theorem getElem_congr_idx {xs : List (BitVec 32)} {i j : Nat}
    (h : i = j) (hi : i < xs.length) : xs[i]'hi = xs[j]'(h ▸ hi) := by
  subst h; rfl

theorem unpackLaneWords_eq_laneWords (st : KeccakState) (lane0 n : Nat) :
    unpackLaneWords st lane0 n = laneWords st lane0 n := by
  induction n generalizing lane0 with
  | zero => rfl
  | succ n ih => simp only [unpackLaneWords, laneWords, ih]

theorem kc_permInit_ct {isC1 : Bool} {st : KeccakState} {rf : RegFile 32} {stk : List (BitVec 32)}
    {dm : Mem 32} {R : Mem 32 → Prop} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hsp : rf.get .sp = kStkBase) (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      (hbuf' : HasBiBuf stk' 8 (encodeCompState (keccakF1600 st))) →
      rf'.get .ra = rf.get .ra → rf'.get .sp = kStkBase →
      rf'.get .s0 = rf.get .s0 → rf'.get .s1 = rf.get .s1 →
      rf'.get .tp = kStkBase + 32#32 → rf'.get .gp = 0x00121106#32 →
      (∀ i (hi : i < 244), (i < 8 ∧ i ≠ 6 ∨ 115 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      KeccakLeakSafe isC1 Δ →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcAuxBase isC1 + 0x120#32)⟩, tr⟩ := by
  have hcoreEq : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
  have hroEq : kcAuxBase isC1 + 0x1e8#32 + 0x6e8#32 = kcRoBase isC1 := by cases isC1 <;> decide
  refine permInit_ct (kc_subImage_aux isC1) (hcoreEq.symm ▸ kc_subImage_core isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide) hsp hretEven hbuf (hroEq.symm ▸ hdm)
    fun rf' stk' dm' hbuf' hra' hsp' hs0' hs1' htp' hgp' hpres' hdm' => ?_
  have hok : KeccakLeakSafe isC1
      (permInitLeakTrace (kcAuxBase isC1) ++ [.jalr (rf.get .ra &&& ~~~1#32)]) :=
    keccakLeakSafe_append (keccakLeakSafe_of_auxCore (auxCoreLeakOk_permInit (kcAuxBase isC1)))
      (keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
  have hstep := hcont rf' stk' dm'
    (permInitLeakTrace (kcAuxBase isC1) ++ [.jalr (rf.get .ra &&& ~~~1#32)])
    hbuf' hra' hsp' hs0' hs1' htp' hgp' hpres' hok (hroEq ▸ hdm')
  generalize permInitLeakTrace (kcAuxBase isC1) = pL at hstep ⊢
  rwa [List.append_assoc]

theorem kc_unpackLanes_ct {isC1 : Bool} {st : KeccakState} {lane0 outIdx count : Nat}
    {rf : RegFile 32} {stk : List (BitVec 32)} {dm : Mem 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hcntPos : 1 ≤ count) (hlaneFit : lane0 + count ≤ 25)
    (houtDisj : 58 ≤ outIdx) (houtFit : outIdx + 2 * count ≤ 244)
    (hsp : rf.get .sp = kStkBase)
    (htp : rf.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0)))
    (ht1 : rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx))
    (ht2 : rf.get .t2 = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)))
    (hgp : rf.get .gp = 0x00121106#32 >>> lane0)
    (hretEven : (rf.get .ra &&& ~~~1#32).toNat % 2 = 0)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      stk' = writeStkWords (stk.set 6 (rf.get .ra)) outIdx (laneWords st lane0 count) →
      HasBiBuf stk' 8 (encodeCompState st) →
      rf'.get .ra = rf.get .ra → rf'.get .sp = kStkBase → rf'.get .s1 = rf.get .s1 →
      rf'.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + lane0 + count)) →
      rf'.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (outIdx + 2 * count)) →
      rf'.get .gp = 0x00121106#32 >>> (lane0 + count) →
      HasBiMasks rf' → KeccakLeakSafe isC1 Δ →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 (rf.get .ra &&& ~~~1#32)⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} }, pcOf32 (kcAuxBase isC1 + 0x134#32)⟩, tr⟩ := by
  have hcoreEq : kcAuxBase isC1 + 0x1e8#32 = kcCoreBase isC1 := by cases isC1 <;> decide
  have hroEq : kcAuxBase isC1 + 0x1e8#32 + 0x6e8#32 = kcRoBase isC1 := by cases isC1 <;> decide
  refine unpackLanes_ct (kc_subImage_aux isC1) (hcoreEq.symm ▸ kc_subImage_core isC1)
    (by cases isC1 <;> decide) (by cases isC1 <;> decide) hcntPos hlaneFit houtDisj houtFit
    hsp htp ht1 ht2 hgp hretEven hbuf (hroEq.symm ▸ hdm)
    fun rf' stk' dm' hstkEq hbuf' hra' hsp' hs1' htp' ht1' hgp' hm' hdm' => ?_
  rw [unpackLaneWords_eq_laneWords] at hstkEq
  exact hcont rf' stk' dm' _ hstkEq hbuf' hra' hsp' hs1' htp' ht1' hgp' hm'
    (keccakLeakSafe_of_auxCore
      (auxCoreLeakOk_unpackLanes (kcAuxBase isC1) (rf.get .ra &&& ~~~1#32) houtFit))
    (hroEq ▸ hdm')

/-! ## 2. Post-Absorb Branch (`kcPostAbsPc` → `kcAuxBase` / `0x018c` / `kcSqzStartPc`) -/

/-- Branch at `kcPostAbsPc isC1` after absorb-pad: `op = 3` → `kcAuxBase isC1` (`SampleNTT`),
Core 0 `op = 4` → `0x018c#32` (`H`-then-`G`), otherwise → `kcSqzStartPc isC1` (generic squeeze). -/
theorem keccak_postAbsorb_branch_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {op : Nat}
    (hlen : stk.length = 244) (hop : op < 5) (hno4 : isC1 = true → op ≠ 4)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcPostAbsPc isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (hstk2 : stk[2]'(by rw [hlen]; omega) = BitVec.ofNat 32 op)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let tgtPc := if op = 3 then kcAuxBase isC1
      else if isC1 = false ∧ op = 4 then 0x018c#32
      else kcSqzStartPc isC1
    ∃ core₁ sh₁ pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = tgtPc ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro tgtPc
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  let off0 : Nat := if isC1 then 0x134 else 0x13c
  obtain ⟨c1, sh1, rf1, stk1, pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hsp1, hst1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := tgtPc)
      (Post := fun rf' stk' => rf'.get .sp = kStkBase ∧ stk' = stk)
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfLw : fetchAtOff (kcHeadImg isC1) off0 = some (2, ⟨.LW .a1 ⟨.sp, .int64 8⟩⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 99 (by decide)
          · exact fetchAtOff_c1Head 96 (by decide)
        have hfLi3 : fetchAtOff (kcHeadImg isC1) (off0 + 2) =
            some (2, ⟨.ADDI .a5 .x0 (.int64 3)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 100 (by decide)
          · exact fetchAtOff_c1Head 97 (by decide)
        have hfBeq3 : fetchAtOff (kcHeadImg isC1) (off0 + 4) =
            some (4, ⟨.BEQ .a1 .a5 (.int64 (if isC1 then 68 else 200))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 101 (by decide)
          · exact fetchAtOff_c1Head 98 (by decide)
        let r1 := (rf0.set .a1 (BitVec.ofNat 32 op)).set .a5 3#32
        have hE1 : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => match i with | 0 => .stk 2 | _ => .none) 2 0 off0 rf0 stk
            sharedRodataWords = some (off0 + 4, r1, stk,
              [.fetch (BitVec.ofNat 32 off0) 2, .load (kStkBase + 8#32) .W32,
               .fetch (BitVec.ofNat 32 (off0 + 2)) 2]) := by
          have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
          have hi3 : (3 : Int64).toBitVec.setWidth 32 = 3#32 := by decide
          have ha8 : (kStkBase + 8#32 == kStkBase + BitVec.ofNat 32 (4 * 2)) = true := by decide
          have hlt0 : off0 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt2 : off0 + 2 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hadd0 : (0#32 : BitVec 32) + BitVec.ofNat 32 off0 = BitVec.ofNat 32 off0 :=
            BitVec.zero_add _
          have hadd2 : (0#32 : BitVec 32) + BitVec.ofNat 32 (off0 + 2) =
              BitVec.ofNat 32 (off0 + 2) := BitVec.zero_add _
          simp only [evalAutoBlock, hlt0, hlt2, show (2 : Nat) < 244 by decide,
            show off0 + 2 + 2 = off0 + 4 by omega, hfLw, hfLi3, stepFlatOp, MemExpr.eval,
            ConstExpr.interp!, hi8, hi3, hsp0, ha8, hlen, hstk2, RegFile.get_x0, BitVec.zero_add,
            hadd0, hadd2, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, r1]
        have hsp1' : r1.get .sp = kStkBase :=
          (RegFile.get_set_of_ne _ (by decide) _).trans
            ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0)
        have ha11 : r1.get .a1 = BitVec.ofNat 32 op :=
          (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same rf0 (by decide) _)
        have ha51 : r1.get .a5 = 3#32 := RegFile.get_set_same _ (by decide) _
        have hsf1 : KeccakLeakSafe isC1
            [.fetch (BitVec.ofNat 32 off0) 2, .load (kStkBase + 8#32) .W32,
             .fetch (BitVec.ofNat 32 (off0 + 2)) 2] :=
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)
        rw [show kcPostAbsPc isC1 = 0#32 + BitVec.ofNat 32 off0 by cases isC1 <;> decide]
        refine kc_evalAuto_head hlen hdm hE1 fun dm1 hdm1 => ?_
        refine kc_beq_head (by
          cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfBeq3 (fun _ => by cases isC1 <;> decide) ?_
        dsimp only
        by_cases hop3 : op = 3
        · have hbeqT : (r1.get .a1 == r1.get .a5) = true := by rw [ha11, ha51, hop3]; rfl
          rw [hbeqT]; simp only [↓reduceIte]
          have htgtEq : (0#32 + BitVec.ofNat 32 (off0 + 4) +
              (if isC1 then (68 : Int64) else 200).toBitVec.setWidth 32 : BitVec 32) = tgtPc := by
            dsimp only [tgtPc, off0]; simp only [hop3, ↓reduceIte]; cases isC1 <;> decide
          rw [htgtEq]
          refine .done _ ⟨r1, stk, dm1, _, rfl, rfl, ?_, hlen, ⟨hsp1', rfl⟩, hdm1⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil isC1) hsf1)
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
        · have hbeqF : (r1.get .a1 == r1.get .a5) = false := by
            rw [ha11, ha51, beq_eq_false_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at hn; omega
          rw [hbeqF]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases isC1
          · -- Core 0: `li a5, 4; beq a1, a5, 68`
            rw [show (0#32 + BitVec.ofNat 32 (off0 + 4) + 4#32 : BitVec 32) =
                0#32 + BitVec.ofNat 32 0x144 by decide]
            have hf102 : fetchAtOff c0HeadImg 0x144 = some (4, ⟨.ADDI .a5 .x0 (.int64 4)⟩) :=
              fetchAtOff_c0Head 102 (by decide)
            have hf103 : fetchAtOff c0HeadImg 0x148 = some (4, ⟨.BEQ .a1 .a5 (.int64 68)⟩) :=
              fetchAtOff_c0Head 103 (by decide)
            let r2 := r1.set .a5 4#32
            have hE2 : evalAluBlock c0HeadImg 0#32 1 0x144 r1 =
                some (0x148, r2, [.fetch 0x144#32 4]) := by
              have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
              simp only [evalAluBlock, c0HeadImg_size, show (0x144 : Nat) < 520 by decide,
                ↓reduceIte, hf102, stepFlatOp, ConstExpr.interp!, hi4, RegFile.get_x0,
                BitVec.zero_add, List.cons_append, List.nil_append, r2]
            refine kc_evalAlu_head (isC1 := false) hE2 ?_
            refine kc_beq_head (isC1 := false) (by simp [kcHeadImg, c0HeadImg_size]) hf103
              (fun _ => by decide) ?_
            dsimp only
            have ha12 : r2.get .a1 = BitVec.ofNat 32 op :=
              (RegFile.get_set_of_ne r1 (by decide) _).trans ha11
            have ha52 : r2.get .a5 = 4#32 := RegFile.get_set_same r1 (by decide) _
            have hsp2 : r2.get .sp = kStkBase :=
              (RegFile.get_set_of_ne r1 (by decide) _).trans hsp1'
            have hpcOut : (if (r2.get .a1 == r2.get .a5) = true then
                0#32 + BitVec.ofNat 32 0x148 + (68 : Int64).toBitVec.setWidth 32
                else 0#32 + BitVec.ofNat 32 0x148 + 4#32) = tgtPc := by
              dsimp only [tgtPc]
              by_cases hop4 : op = 4
              · rw [ha12, ha52, hop4, beq_self_eq_true]; simp only [↓reduceIte]; decide
              · have hne4 : (r2.get .a1 == r2.get .a5) = false := by
                  rw [ha12, ha52, beq_eq_false_iff_ne]
                  intro h; have hn := congrArg BitVec.toNat h
                  simp only [BitVec.toNat_ofNat] at hn; omega
                rw [hne4]; simp only [Bool.false_eq_true, hop3, hop4, ↓reduceIte]; decide
            rw [hpcOut]
            refine .done _ ⟨r2, stk, dm1, _, rfl, rfl, ?_, hlen, ⟨hsp2, rfl⟩, hdm1⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_nil false) hsf1)
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
              (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))
          · -- Core 1: falls straight through to `kcSqzStartPc true` (`0x013c`)
            have htgtEq : (0#32 + BitVec.ofNat 32 (off0 + 4) + 4#32 : BitVec 32) = tgtPc := by
              dsimp only [tgtPc, off0]; simp only [hop3, Bool.true_eq_false, false_and, ↓reduceIte]
              decide
            rw [htgtEq]
            refine .done _ ⟨r1, stk, dm1, _, rfl, rfl, ?_, hlen, ⟨hsp1', rfl⟩, hdm1⟩
            exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_nil true) hsf1)
              (keccakLeakSafe_cons_off0 (by decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil true)))
  exact ⟨c1, sh1, pcs, hStr, hnt1, hnp1, hpc1, (hregs1 .sp (by decide)).trans hsp1, him1,
    by rw [hstk1, hst1], hfif1, hev1, hfev1⟩

/-! ## 3. Multi-Block Squeeze Loop (`.Lsqz_gen_blk`: `kcSqzStartPc` → `kcFlushBase`) -/

private theorem slt_ofNat_lt' {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = decide (a < b) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  have h1 : (BitVec.ofNat 32 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]
  simp [show 2 * a < 4294967296 by omega, show 2 * b < 4294967296 by omega]

private theorem squeezeGen_min_branch_ct {isC1 : Bool} {rateLanes m outIdx : Nat}
    {rC4 : RegFile 32} {dmC4 : Mem 32} {tr trPre : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hrlLe : rateLanes ≤ 25) (hmLe : m + 1 ≤ 235)
    (hsfPre : KeccakLeakSafe isC1 trPre)
    (hspC4 : rC4.get .sp = kStkBase) (hs1C4 : rC4.get .s1 = BitVec.ofNat 32 (m + 1))
    (htpC4 : rC4.get .tp = kStkBase + 32#32) (hgpC4 : rC4.get .gp = 0x00121106#32)
    (ht1C4 : rC4.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx))
    (ht2C4 : rC4.get .t2 = BitVec.ofNat 32 rateLanes)
    (ha5C4 : rC4.get .a5 = BitVec.ofNat 32 ((m + 2) / 2))
    (hAfterMin : ∀ (rfM : RegFile 32) (trM : LeakTrace 32),
      KeccakLeakSafe isC1 trM →
      rfM.get .sp = kStkBase → rfM.get .s1 = BitVec.ofNat 32 (m + 1) →
      rfM.get .tp = kStkBase + 32#32 → rfM.get .gp = 0x00121106#32 →
      rfM.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx) →
      rfM.get .t2 = BitVec.ofNat 32 (min rateLanes ((m + 2) / 2)) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rfM, dmem := dmC4, csrs := {} },
          pcOf32 (0#32 + BitVec.ofNat 32 ((if isC1 then 0x144 else 0x154) + 28))⟩, tr ++ trM⟩) :
    let offL := if isC1 then 0x144 else 0x154
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
      ⟨⟨{ regs := rC4, dmem := dmC4, csrs := {} },
        pcOf32 (0#32 + BitVec.ofNat 32 (offL + 20))⟩, tr ++ trPre⟩ := by
  intro offL
  let cnt := min rateLanes ((m + 2) / 2)
  have hfBltC : fetchAtOff (kcHeadImg isC1) (offL + 20) = some (4, ⟨.BLT .t2 .a5 (.int64 8)⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 113 (by decide)
    · exact fetchAtOff_c1Head 108 (by decide)
  have hfMvC : fetchAtOff (kcHeadImg isC1) (offL + 24) = some (4, ⟨.ADDI .t2 .a5 (.int64 0)⟩) := by
    cases isC1
    · exact fetchAtOff_c0Head 114 (by decide)
    · exact fetchAtOff_c1Head 109 (by decide)
  refine kc_blt_head (by cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
    hfBltC (fun _ => by cases isC1 <;> decide) ?_
  dsimp only
  by_cases hltR : rateLanes < (m + 2) / 2
  · have hsltT : (rC4.get .t2).slt (rC4.get .a5) = true := by
      rw [ht2C4, ha5C4, slt_ofNat_lt' (by omega) (by omega)]; simp only [hltR, decide_true]
    rw [hsltT]; simp only [↓reduceIte]
    rw [show (0#32 + BitVec.ofNat 32 (offL + 20) + (8 : Int64).toBitVec.setWidth 32 : BitVec 32) =
        0#32 + BitVec.ofNat 32 (offL + 28) by cases isC1 <;> decide, List.append_assoc]
    have hcntEq : min rateLanes ((m + 2) / 2) = rateLanes := Nat.min_eq_left (by omega)
    exact hAfterMin rC4 _
      (keccakLeakSafe_append hsfPre
        (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
      hspC4 hs1C4 htpC4 hgpC4 ht1C4 (by rw [hcntEq]; exact ht2C4)
  · have hsltF : (rC4.get .t2).slt (rC4.get .a5) = false := by
      rw [ht2C4, ha5C4, slt_ofNat_lt' (by omega) (by omega)]; simp only [hltR, decide_false]
    rw [hsltF]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (0#32 + BitVec.ofNat 32 (offL + 20) + 4#32 : BitVec 32) =
        0#32 + BitVec.ofNat 32 (offL + 24) by cases isC1 <;> decide]
    have hcntEq : cnt = (m + 2) / 2 := Nat.min_eq_right (by omega)
    let rC5 := rC4.set .t2 (BitVec.ofNat 32 cnt)
    have hEMv : evalAluBlock (kcHeadImg isC1) 0#32 1 (offL + 24) rC4 =
        some (offL + 28, rC5, [.fetch (BitVec.ofNat 32 (offL + 24)) 4]) := by
      have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hlt : offL + 24 < (kcHeadImg isC1).size := by
        cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
      simp only [evalAluBlock, hlt, show offL + 24 + 4 = offL + 28 by omega, ↓reduceIte,
        hfMvC, stepFlatOp, ConstExpr.interp!, hi0, ha5C4, BitVec.add_zero, BitVec.zero_add,
        hcntEq, List.cons_append, List.nil_append, rC5]
    refine kc_evalAlu_head hEMv ?_
    have htrA : tr ++ trPre ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 20)) 4, .branch false] ++
        [.fetch (BitVec.ofNat 32 (offL + 24)) 4] =
        tr ++ (trPre ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 20)) 4, .branch false] ++
          [.fetch (BitVec.ofNat 32 (offL + 24)) 4]) := by simp [List.append_assoc]
    rw [htrA]
    exact hAfterMin rC5 _
      (keccakLeakSafe_append (keccakLeakSafe_append hsfPre
        (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
        (keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
      ((RegFile.get_set_of_ne rC4 (by decide) _).trans hspC4)
      ((RegFile.get_set_of_ne rC4 (by decide) _).trans hs1C4)
      ((RegFile.get_set_of_ne rC4 (by decide) _).trans htpC4)
      ((RegFile.get_set_of_ne rC4 (by decide) _).trans hgpC4)
      ((RegFile.get_set_of_ne rC4 (by decide) _).trans ht1C4)
      (RegFile.get_set_same rC4 (by decide) _)

private theorem squeezeGen_loop_ct {isC1 : Bool} {rateLanes : Nat}
    (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25) :
    ∀ (remWords : Nat) (hev : remWords % 2 = 0)
      (outIdx : Nat) (st : KeccakState) (rf : RegFile 32) (stk : List (BitVec 32))
      (dm : Mem 32) (R : Mem 32 → Prop) (tr : LeakTrace 32) {post : MachineStateCT 32 → Prop}
      (_h115 : 115 ≤ outIdx) (hfit : outIdx + remWords ≤ 235),
      rf.get .sp = kStkBase → rf.get .s1 = BitVec.ofNat 32 remWords →
      rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx) →
      (hbuf : HasBiBuf stk 8 (encodeCompState st)) →
      stk[1]'(by rw [hbuf.stkLen]; decide) = BitVec.ofNat 32 rateLanes →
      (dm =⋆ Eq (words32Mem kStkBase stk) ⋆
        Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
      (∀ rf' stk' dm' Δ,
        KeccakLeakSafe isC1 Δ → rf'.get .sp = kStkBase →
        ∀ (hlen' : stk'.length = 244),
          (∀ j (hj : j < remWords),
            stk'[outIdx + j]'(by rw [hlen']; omega) =
              (bioSqueezeLoop rateLanes remWords st)[j]'(by
                rw [bioSqueezeLoop_length rateLanes (by omega) remWords st hev]; exact hj)) →
          (∀ i (hi : i < 244),
            (i < 8 ∧ i ≠ 3 ∧ i ≠ 6 ∨ (115 ≤ i ∧ (i < outIdx ∨ outIdx + remWords ≤ i))) →
            stk'[i]'(by rw [hlen']; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
          (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
            Eq (words32Mem (kcRoBase isC1) sharedRodataWords) ⋆ R) →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
            ⟨⟨{ regs := rf', dmem := dm', csrs := {} },
              pcOf32 (0#32 + BitVec.ofNat 32 (if isC1 then 0x170 else 0x180))⟩, tr ++ Δ⟩) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
        ⟨⟨{ regs := rf, dmem := dm, csrs := {} },
          pcOf32 (0#32 + BitVec.ofNat 32 (if isC1 then 0x144 else 0x154))⟩, tr⟩ := by
  intro remWords
  induction remWords using Nat.strongRecOn with
  | ind remWords ih =>
    intro hev outIdx st rf stk dm R tr post h115 hfit hsp hs1 ht1 hbuf hstk1 hdm hcont
    let offL : Nat := if isC1 then 0x144 else 0x154
    have hfBeq : fetchAtOff (kcHeadImg isC1) offL = some (4, ⟨.BEQ .s1 .x0 (.int64 44)⟩) := by
      cases isC1
      · exact fetchAtOff_c0Head 106 (by decide)
      · exact fetchAtOff_c1Head 101 (by decide)
    refine kc_beq_head (by cases isC1 <;> simp [kcHeadImg, c0HeadImg_size, c1HeadImg_size])
      hfBeq (fun _ => by cases isC1 <;> decide) ?_
    dsimp only
    cases remWords with
    | zero =>
      have hbeqT : (rf.get .s1 == rf.get .x0) = true := by rw [hs1, RegFile.get_x0]; rfl
      rw [hbeqT]; simp only [↓reduceIte]
      rw [show (0#32 + BitVec.ofNat 32 offL + (44 : Int64).toBitVec.setWidth 32 : BitVec 32) =
          0#32 + BitVec.ofNat 32 (if isC1 then 0x170 else 0x180) by cases isC1 <;> decide]
      exact hcont rf stk dm _
        (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
        hsp hbuf.stkLen (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ _ _ => rfl) hdm
    | succ m =>
      have hne0 : (rf.get .s1 == rf.get .x0) = false := by
        rw [hs1, RegFile.get_x0, beq_eq_false_iff_ne]
        intro h; have hn := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at hn; omega
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (0#32 + BitVec.ofNat 32 offL + 4#32 : BitVec 32) =
          0#32 + BitVec.ofNat 32 (offL + 4) by cases isC1 <;> decide]
      -- `offL+4`: `sw t1, 12(sp)`; `offL+6`: `jal permInit_ct`
      have hfSw : fetchAtOff (kcHeadImg isC1) (offL + 4) =
          some (2, ⟨.SW .t1 ⟨.sp, .int64 12⟩⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 107 (by decide)
        · exact fetchAtOff_c1Head 102 (by decide)
      have hfJalP : fetchAtOff (kcHeadImg isC1) (offL + 6) =
          some (2, ⟨.JAL .ra (.int64 (if isC1 then 338 else 462))⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 108 (by decide)
        · exact fetchAtOff_c1Head 103 (by decide)
      let stkS := stk.set 3 (kStkBase + BitVec.ofNat 32 (4 * outIdx))
      have hlen : stk.length = 244 := hbuf.stkLen
      have hESw : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
          (fun _ _ => .stk 3) 1 0 (offL + 4) rf stk sharedRodataWords =
          some (offL + 6, rf, stkS,
            [.fetch (BitVec.ofNat 32 (offL + 4)) 2, .store (kStkBase + 12#32) .W32]) := by
        have hi12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
        have ha12 : (kStkBase + 12#32 == kStkBase + BitVec.ofNat 32 (4 * 3)) = true := by decide
        have hlt : offL + 4 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hadd : (0#32 : BitVec 32) + BitVec.ofNat 32 (offL + 4) =
            BitVec.ofNat 32 (offL + 4) := BitVec.zero_add _
        simp only [evalAutoBlock, hlt, show (3 : Nat) < 244 by decide,
          show offL + 4 + 2 = offL + 6 by omega, hfSw, stepFlatOp, MemExpr.eval, ConstExpr.interp!,
          hi12, hsp, ht1, ha12, hlen, hadd, ↓reduceIte, List.append_nil, stkS]
      have hbufS : HasBiBuf stkS 8 (encodeCompState st) :=
        ⟨by simp [stkS, hlen], by decide,
         fun i => by dsimp only [stkS]; rw [List.getElem_set_ne (by omega)]; exact hbuf.evenOk i,
         fun i => by dsimp only [stkS]; rw [List.getElem_set_ne (by omega)]; exact hbuf.oddOk i⟩
      refine kc_evalAuto_head hlen hdm hESw fun dmS hdmS => ?_
      refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
        (by cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
        hfJalP (by cases isC1 <;> decide) ?_
      let rfJP := rf.set .ra (0#32 + BitVec.ofNat 32 (offL + 6) + 2#32)
      rw [show (0#32 + BitVec.ofNat 32 (offL + 6) +
          (if isC1 then (338 : Int64) else 462).toBitVec.setWidth 32 : BitVec 32) =
          kcAuxBase isC1 + 0x120#32 by cases isC1 <;> decide]
      have hraJP : rfJP.get .ra &&& ~~~1#32 = 0#32 + BitVec.ofNat 32 (offL + 8) := by
        rw [RegFile.get_set_same rf (by decide)]; cases isC1 <;> decide
      refine kc_permInit_ct ((RegFile.get_set_of_ne rf (by decide) _).trans hsp)
        (by rw [hraJP]; cases isC1 <;> decide) hbufS hdmS
        fun rfP stkP dmP ΔP hbufP _ hspP _ hs1P htpP hgpP hpresP hsfP hdmP => ?_
      rw [hraJP]
      -- `offL+8..offL+44`: compute `cnt = min rateLanes ((m + 2) / 2)`, update `s1, t2`, `jal
      -- unpackLanes_ct`
      let cnt := min rateLanes ((m + 2) / 2)
      have hcntPos : 1 ≤ cnt := by dsimp only [cnt]; omega
      have hcntLeR : cnt ≤ rateLanes := Nat.min_le_left ..
      have h2cntLe : 2 * cnt ≤ m + 1 := by dsimp only [cnt]; omega
      have hs1P' : rfP.get .s1 = BitVec.ofNat 32 (m + 1) :=
        hs1P.trans ((RegFile.get_set_of_ne rf (by decide) _).trans hs1)
      have hstkP3 : stkP[3]'(by rw [hbufP.stkLen]; decide) =
          kStkBase + BitVec.ofNat 32 (4 * outIdx) := by
        rw [hpresP 3 (by decide) (Or.inl ⟨by decide, by decide⟩)]
        simp [stkS]
      have hstkP1 : stkP[1]'(by rw [hbufP.stkLen]; decide) = BitVec.ofNat 32 rateLanes := by
        rw [hpresP 1 (by decide) (Or.inl ⟨by decide, by decide⟩)]
        dsimp only [stkS]; rw [List.getElem_set_ne (by decide)]; exact hstk1
      have hfLwT1 : fetchAtOff (kcHeadImg isC1) (offL + 8) = some (2, ⟨.LW .t1 ⟨.sp, .int64 12⟩⟩) :=
        by
        cases isC1
        · exact fetchAtOff_c0Head 109 (by decide)
        · exact fetchAtOff_c1Head 104 (by decide)
      have hfLwT2 : fetchAtOff (kcHeadImg isC1) (offL + 10) = some (2, ⟨.LW .t2 ⟨.sp, .int64 4⟩⟩) :=
        by
        cases isC1
        · exact fetchAtOff_c0Head 110 (by decide)
        · exact fetchAtOff_c1Head 105 (by decide)
      have hfAdd1 : fetchAtOff (kcHeadImg isC1) (offL + 12) = some (4,
        ⟨.ADDI .a5 .s1 (.int64 1)⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 111 (by decide)
        · exact fetchAtOff_c1Head 106 (by decide)
      have hfSrl1 : fetchAtOff (kcHeadImg isC1) (offL + 16) = some (4, ⟨.SRLI .a5 .a5 1⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 112 (by decide)
        · exact fetchAtOff_c1Head 107 (by decide)
      have hfSll1 : fetchAtOff (kcHeadImg isC1) (offL + 28) = some (4, ⟨.SLLI .a5 .t2 1⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 115 (by decide)
        · exact fetchAtOff_c1Head 110 (by decide)
      have hfSubS : fetchAtOff (kcHeadImg isC1) (offL + 32) = some (4, ⟨.SUB .s1 .s1 .a5⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 116 (by decide)
        · exact fetchAtOff_c1Head 111 (by decide)
      have hfSll2 : fetchAtOff (kcHeadImg isC1) (offL + 36) = some (2, ⟨.SLLI .t2 .t2 2⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 117 (by decide)
        · exact fetchAtOff_c1Head 112 (by decide)
      have hfAddT : fetchAtOff (kcHeadImg isC1) (offL + 38) = some (2, ⟨.ADD .t2 .t2 .tp⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 118 (by decide)
        · exact fetchAtOff_c1Head 113 (by decide)
      have hfJalU : fetchAtOff (kcHeadImg isC1) (offL + 40) =
          some (2, ⟨.JAL .ra (.int64 (if isC1 then 324 else 448))⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 119 (by decide)
        · exact fetchAtOff_c1Head 114 (by decide)
      have hfJLoop : fetchAtOff (kcHeadImg isC1) (offL + 42) = some (2,
        ⟨.JAL .x0 (.int64 (-42))⟩) := by
        cases isC1
        · exact fetchAtOff_c0Head 120 (by decide)
        · exact fetchAtOff_c1Head 115 (by decide)
      let rC1 := rfP.set .t1 (kStkBase + BitVec.ofNat 32 (4 * outIdx))
      let rC2 := rC1.set .t2 (BitVec.ofNat 32 rateLanes)
      let rC3 := rC2.set .a5 (BitVec.ofNat 32 (m + 2))
      let rC4 := rC3.set .a5 (BitVec.ofNat 32 ((m + 2) / 2))
      let trC4 : LeakTrace 32 :=
        [.fetch (BitVec.ofNat 32 (offL + 8)) 2, .load (kStkBase + 12#32) .W32,
         .fetch (BitVec.ofNat 32 (offL + 10)) 2, .load (kStkBase + 4#32) .W32,
         .fetch (BitVec.ofNat 32 (offL + 12)) 4, .fetch (BitVec.ofNat 32 (offL + 16)) 4]
      have hEC4 : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
          (fun i _ => match i with | 0 => .stk 3 | 1 => .stk 1 | _ => .none) 4 0 (offL + 8)
          rfP stkP sharedRodataWords = some (offL + 20, rC4, stkP, trC4) := by
        have hi12 : (12 : Int64).toBitVec.setWidth 32 = 12#32 := by decide
        have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
        have hi1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
        have ha12 : (kStkBase + 12#32 == kStkBase + BitVec.ofNat 32 (4 * 3)) = true := by decide
        have ha4 : (kStkBase + 4#32 == kStkBase + BitVec.ofNat 32 (4 * 1)) = true := by decide
        have hsp1' : rC1.get .sp = kStkBase := (RegFile.get_set_of_ne rfP (by decide) _).trans hspP
        have hs12' : rC2.get .s1 = BitVec.ofNat 32 (m + 1) :=
          (RegFile.get_set_of_ne rC1 (by decide) _).trans
            ((RegFile.get_set_of_ne rfP (by decide) _).trans hs1P')
        have ha53 : rC3.get .a5 = BitVec.ofNat 32 (m + 2) := RegFile.get_set_same rC2 (by decide) _
        have hadd1 : BitVec.ofNat 32 (m + 1) + 1#32 = BitVec.ofNat 32 (m + 2) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hdiv2 : BitVec.ofNat 32 (m + 2) >>> 1 = BitVec.ofNat 32 ((m + 2) / 2) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
          omega
        have hlt1 : offL + 8 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hlt2 : offL + 10 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hlt3 : offL + 12 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        have hlt4 : offL + 16 < (kcHeadImg isC1).size := by
          cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
        simp only [evalAutoBlock, hlt1, hlt2, hlt3, hlt4, show (3 : Nat) < 244 by decide,
          show (1 : Nat) < 244 by decide, show (1 : Nat) < 32 by decide,
          show offL + 8 + 2 = offL + 10 by omega, show offL + 10 + 2 = offL + 12 by omega,
          show offL + 12 + 4 = offL + 16 by omega, show offL + 16 + 4 = offL + 20 by omega,
          hfLwT1, hfLwT2, hfAdd1, hfSrl1, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi12, hi4,
          hi1, hspP, ha12, ha4, hbufP.stkLen, hstkP3, hstkP1,
          show rfP.set .t1 (kStkBase + BitVec.ofNat 32 (4 * outIdx)) = rC1 from rfl, hsp1',
          show rC1.set .t2 (BitVec.ofNat 32 rateLanes) = rC2 from rfl, hs12', hadd1,
          show rC2.set .a5 (BitVec.ofNat 32 (m + 2)) = rC3 from rfl, ha53, hdiv2,
          BitVec.zero_add, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, rC4, trC4]
      refine kc_evalAuto_head hbufP.stkLen hdmP hEC4 fun dmC4 hdmC4 => ?_
      -- Join at `offL + 28` with `t2 = BitVec.ofNat 32 cnt`
      have hAfterMin : ∀ (rfM : RegFile 32) (trM : LeakTrace 32),
          KeccakLeakSafe isC1 trM →
          rfM.get .sp = kStkBase → rfM.get .s1 = BitVec.ofNat 32 (m + 1) →
          rfM.get .tp = kStkBase + 32#32 → rfM.get .gp = 0x00121106#32 →
          rfM.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx) →
          rfM.get .t2 = BitVec.ofNat 32 cnt →
          Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg isC1) 0#32) post
            ⟨⟨{ regs := rfM, dmem := dmC4, csrs := {} },
              pcOf32 (0#32 + BitVec.ofNat 32 (offL + 28))⟩, tr ++ trM⟩ := by
        intro rfM trM hsfM hspM hs1M htpM hgpM ht1M ht2M
        let rU1 := rfM.set .a5 (BitVec.ofNat 32 (2 * cnt))
        let rU2 := rU1.set .s1 (BitVec.ofNat 32 (m + 1 - 2 * cnt))
        let rU3 := rU2.set .t2 (BitVec.ofNat 32 (4 * cnt))
        let rU4 := rU3.set .t2 (kStkBase + BitVec.ofNat 32 (4 * (8 + cnt)))
        let trU : LeakTrace 32 :=
          [.fetch (BitVec.ofNat 32 (offL + 28)) 4, .fetch (BitVec.ofNat 32 (offL + 32)) 4,
           .fetch (BitVec.ofNat 32 (offL + 36)) 2, .fetch (BitVec.ofNat 32 (offL + 38)) 2]
        have hEU : evalAluBlock (kcHeadImg isC1) 0#32 4 (offL + 28) rfM =
            some (offL + 40, rU4, trU) := by
          have hs11 : rU1.get .s1 = BitVec.ofNat 32 (m + 1) :=
            (RegFile.get_set_of_ne rfM (by decide) _).trans hs1M
          have ha51 : rU1.get .a5 = BitVec.ofNat 32 (2 * cnt) :=
            RegFile.get_set_same rfM (by decide) _
          have ht22 : rU2.get .t2 = BitVec.ofNat 32 cnt :=
            (RegFile.get_set_of_ne rU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfM (by decide) _).trans ht2M)
          have ht23 : rU3.get .t2 = BitVec.ofNat 32 (4 * cnt) :=
            RegFile.get_set_same rU2 (by decide) _
          have htp3 : rU3.get .tp = kStkBase + 32#32 :=
            (RegFile.get_set_of_ne rU2 (by decide) _).trans
              ((RegFile.get_set_of_ne rU1 (by decide) _).trans
                ((RegFile.get_set_of_ne rfM (by decide) _).trans htpM))
          have hsh1 : BitVec.ofNat 32 cnt <<< 1 = BitVec.ofNat 32 (2 * cnt) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft,
              BitVec.toNat_ofNat]; omega
          have hsub : BitVec.ofNat 32 (m + 1) - BitVec.ofNat 32 (2 * cnt) =
              BitVec.ofNat 32 (m + 1 - 2 * cnt) := by
            have h : BitVec.ofNat 32 (m + 1) =
                BitVec.ofNat 32 (m + 1 - 2 * cnt) + BitVec.ofNat 32 (2 * cnt) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            rw [h, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
              BitVec.sub_self, BitVec.add_zero]
          have hsh2 : BitVec.ofNat 32 cnt <<< 2 = BitVec.ofNat 32 (4 * cnt) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft,
              BitVec.toNat_ofNat]; omega
          have hadd : BitVec.ofNat 32 (4 * cnt) + (kStkBase + 32#32) =
              kStkBase + BitVec.ofNat 32 (4 * (8 + cnt)) := by
            rw [BitVec.add_comm, BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hlt1 : offL + 28 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt2 : offL + 32 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt3 : offL + 36 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt4 : offL + 38 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          simp only [evalAluBlock, hlt1, hlt2, hlt3, hlt4, show (1 : Nat) < 32 by decide,
            show (2 : Nat) < 32 by decide, show offL + 28 + 4 = offL + 32 by omega,
            show offL + 32 + 4 = offL + 36 by omega, show offL + 36 + 2 = offL + 38 by omega,
            show offL + 38 + 2 = offL + 40 by omega, hfSll1, hfSubS, hfSll2, hfAddT, stepFlatOp,
            ht2M, hsh1, show rfM.set .a5 (BitVec.ofNat 32 (2 * cnt)) = rU1 from rfl, hs11, ha51,
            hsub, show rU1.set .s1 (BitVec.ofNat 32 (m + 1 - 2 * cnt)) = rU2 from rfl, ht22, hsh2,
            show rU2.set .t2 (BitVec.ofNat 32 (4 * cnt)) = rU3 from rfl, ht23, htp3, hadd,
            BitVec.zero_add, ↓reduceIte, List.cons_append, List.nil_append, rU4, trU]
        refine kc_evalAlu_head hEU ?_
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
          (by cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfJalU (by cases isC1 <;> decide) ?_
        let rfJU := rU4.set .ra (0#32 + BitVec.ofNat 32 (offL + 40) + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 (offL + 40) +
            (if isC1 then (324 : Int64) else 448).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase isC1 + 0x134#32 by cases isC1 <;> decide]
        have hraJU : rfJU.get .ra &&& ~~~1#32 = 0#32 + BitVec.ofNat 32 (offL + 42) := by
          rw [RegFile.get_set_same rU4 (by decide)]; cases isC1 <;> decide
        refine kc_unpackLanes_ct (lane0 := 0) (outIdx := outIdx) (count := cnt)
          hcntPos (by omega) (by omega) (by omega)
          (by dsimp only [rfJU, rU4, rU3, rU2, rU1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide)]; exact hspM)
          (by dsimp only [rfJU, rU4, rU3, rU2, rU1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide)]; exact htpM)
          (by dsimp only [rfJU, rU4, rU3, rU2, rU1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide)]; exact ht1M)
          ((RegFile.get_set_of_ne rU4 (by decide) _).trans (RegFile.get_set_same rU3 (by decide) _))
          (by dsimp only [rfJU, rU4, rU3, rU2, rU1]
              rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
                RegFile.get_set_of_ne _ (by decide)]; exact hgpM)
          (by rw [hraJU]; cases isC1 <;> decide) hbufP hdmC4
          fun rfU stkU dmU ΔU hstkUEq hbufU _ hspU hs1U _ ht1U _ _ hsfU hdmU => ?_
        rw [hraJU]
        refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
          (by cases isC1 <;> simp [offL, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfJLoop (by cases isC1 <;> decide) ?_
        rw [RegFile.set_x0, show (0#32 + BitVec.ofNat 32 (offL + 42) +
            (-42 : Int64).toBitVec.setWidth 32 : BitVec 32) = 0#32 + BitVec.ofNat 32 offL by
            cases isC1 <;> decide]
        have hs1U' : rfU.get .s1 = BitVec.ofNat 32 (m + 1 - 2 * cnt) :=
          hs1U.trans ((RegFile.get_set_of_ne rU4 (by decide) _).trans
            ((RegFile.get_set_of_ne rU3 (by decide) _).trans
              ((RegFile.get_set_of_ne rU2 (by decide) _).trans (RegFile.get_set_same rU1 (by decide)
                _))))
        have hstkU1 : stkU[1]'(by rw [hbufU.stkLen]; decide) = BitVec.ofNat 32 rateLanes := by
          subst hstkUEq
          rw [writeStkWords_getElem_outside _ _ _ 1 (by simp [hbufP.stkLen]) (Or.inl (by omega)),
            List.getElem_set_ne (by decide)]
          exact hstkP1
        have hpresU : ∀ i (hi : i < 244),
            (i < 8 ∧ i ≠ 3 ∧ i ≠ 6 ∨ (115 ≤ i ∧ (i < outIdx ∨ outIdx + 2 * cnt ≤ i))) →
            stkU[i]'(by rw [hbufU.stkLen]; exact hi) = stk[i]'(by rw [hlen]; exact hi) := by
          intro i hi hout
          have hlwLen : (laneWords (keccakF1600 st) 0 cnt).length = 2 * cnt := laneWords_length ..
          subst hstkUEq
          rw [writeStkWords_getElem_outside _ _ _ i (by simp [hbufP.stkLen]; exact hi)
            (by rcases hout with ⟨h8, _, _⟩ | ⟨_, hlo | hhi⟩
                · exact Or.inl (by omega)
                · exact Or.inl hlo
                · exact Or.inr (by rw [hlwLen]; exact hhi)),
            List.getElem_set_ne (by rcases hout with ⟨_, _, h6⟩ | ⟨h115', _⟩ <;> omega),
            hpresP i hi (by rcases hout with ⟨h8, _, h6⟩ | ⟨h115', _⟩
                            · exact Or.inl ⟨h8, h6⟩
                            · exact Or.inr h115')]
          dsimp only [stkS]
          rw [List.getElem_set_ne (by rcases hout with ⟨_, h3, _⟩ | ⟨h115', _⟩ <;> omega)]
        have hsfIter : KeccakLeakSafe isC1
            (trM ++ trU ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 40)) 2, .jump] ++ ΔU ++
              [.fetch (0#32 + BitVec.ofNat 32 (offL + 42)) 2, .jump]) :=
          keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
            (keccakLeakSafe_append hsfM
              (keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
               keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
               keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
               keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)))
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))) hsfU)
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
        refine ih (m + 1 - 2 * cnt) (by omega) (by omega) (outIdx + 2 * cnt) (keccakF1600 st)
          rfU stkU dmU R _ (by omega) (by omega) hspU hs1U' ht1U hbufU hstkU1 hdmU
          fun rf' stk' dm' Δ' hsf' hsp' hlen' hsqz' hpres' hdm' => ?_
        have htrEq : tr ++ trM ++ trU ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 40)) 2, .jump] ++
            ΔU ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 42)) 2, .jump] ++ Δ' =
            tr ++ (trM ++ trU ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 40)) 2, .jump] ++
              ΔU ++ [.fetch (0#32 + BitVec.ofNat 32 (offL + 42)) 2, .jump] ++ Δ') := by
          simp [List.append_assoc]
        rw [htrEq]
        refine hcont rf' stk' dm' _ (keccakLeakSafe_append hsfIter hsf') hsp' hlen'
          (fun j hj => ?_) (fun i hi hout => ?_) hdm'
        · have hsqzEq : bioSqueezeLoop rateLanes (m + 1) st =
              laneWords (keccakF1600 st) 0 cnt ++
              bioSqueezeLoop rateLanes (m + 1 - 2 * cnt) (keccakF1600 st) := by
            rw [bioSqueezeLoop]; simp [show rateLanes ≠ 0 by omega, cnt]
          have hlwLen : (laneWords (keccakF1600 st) 0 cnt).length = 2 * cnt := laneWords_length ..
          simp only [hsqzEq]
          by_cases hlt : j < 2 * cnt
          · rw [List.getElem_append_left (by rw [hlwLen]; exact hlt),
              hpres' (outIdx + j) (by omega) (Or.inr ⟨by omega, Or.inl (by omega)⟩),
              getElem_eq_of_eq hstkUEq]
            exact writeStkWords_getElem_inside _ outIdx _ j (by rw [hlwLen]; exact hlt)
              (by rw [List.length_set, hbufP.stkLen, hlwLen]; omega)
          · rw [List.getElem_append_right (by rw [hlwLen]; omega)]
            exact (getElem_congr_idx (show outIdx + j = outIdx + 2 * cnt + (j - 2 * cnt) by omega)
              _).trans ((hsqz' (j - 2 * cnt) (by omega)).trans
                (getElem_congr_idx (by rw [hlwLen]) _))
        · exact (hpres' i hi (by
            rcases hout with h1 | ⟨h115', hlo | hhi⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h115', Or.inl (by omega)⟩
            · exact Or.inr ⟨h115', Or.inr (by omega)⟩)).trans
            (hpresU i hi (by
              rcases hout with h1 | ⟨h115', hlo | hhi⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h115', Or.inl hlo⟩
              · exact Or.inr ⟨h115', Or.inr (by omega)⟩))
      -- Branch on `rateLanes < (m + 2) / 2`
      have ht2C4 : rC4.get .t2 = BitVec.ofNat 32 rateLanes :=
        (RegFile.get_set_of_ne rC3 (by decide) _).trans
          ((RegFile.get_set_of_ne rC2 (by decide) _).trans (RegFile.get_set_same rC1 (by decide) _))
      have ha5C4 : rC4.get .a5 = BitVec.ofNat 32 ((m + 2) / 2) :=
        RegFile.get_set_same rC3 (by decide) _
      have hspC4 : rC4.get .sp = kStkBase := by
        dsimp only [rC4, rC3, rC2, rC1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hspP
      have hs1C4 : rC4.get .s1 = BitVec.ofNat 32 (m + 1) := by
        dsimp only [rC4, rC3, rC2, rC1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hs1P'
      have htpC4 : rC4.get .tp = kStkBase + 32#32 := by
        dsimp only [rC4, rC3, rC2, rC1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact htpP
      have hgpC4 : rC4.get .gp = 0x00121106#32 := by
        dsimp only [rC4, rC3, rC2, rC1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide)]; exact hgpP
      have ht1C4 : rC4.get .t1 = kStkBase + BitVec.ofNat 32 (4 * outIdx) := by
        dsimp only [rC4, rC3, rC2, rC1]
        rw [RegFile.get_set_of_ne _ (by decide), RegFile.get_set_of_ne _ (by decide),
          RegFile.get_set_of_ne _ (by decide), RegFile.get_set_same _ (by decide)]
      have htrPre : tr ++ [.fetch (0#32 + BitVec.ofNat 32 offL) 4, .branch false] ++
          [.fetch (BitVec.ofNat 32 (offL + 4)) 2, .store (kStkBase + 12#32) .W32] ++
          [.fetch (0#32 + BitVec.ofNat 32 (offL + 6)) 2, .jump] ++ ΔP ++ trC4 =
          tr ++ ([.fetch (0#32 + BitVec.ofNat 32 offL) 4, .branch false] ++
            [.fetch (BitVec.ofNat 32 (offL + 4)) 2, .store (kStkBase + 12#32) .W32] ++
            [.fetch (0#32 + BitVec.ofNat 32 (offL + 6)) 2, .jump] ++ ΔP ++ trC4) := by
        simp [List.append_assoc]
      have hsfPre : KeccakLeakSafe isC1 ([.fetch (0#32 + BitVec.ofNat 32 offL) 4, .branch false] ++
          [.fetch (BitVec.ofNat 32 (offL + 4)) 2, .store (kStkBase + 12#32) .W32] ++
          [.fetch (0#32 + BitVec.ofNat 32 (offL + 6)) 2, .jump] ++ ΔP ++ trC4) :=
        keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
          (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
          (keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil isC1)))
          (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))) hsfP)
          (keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
           keccakLeakSafe_cons_other (by simp) (by simp) <|
           keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
           keccakLeakSafe_cons_other (by simp) (by simp) <|
           keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
           keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1))
      rw [htrPre]
      exact squeezeGen_min_branch_ct hrLe (by omega) hsfPre hspC4 hs1C4 htpC4 hgpC4 ht1C4 ht2C4
        ha5C4 hAfterMin

/-- Execute generic squeeze (`kcSqzStartPc isC1` → `kcFlushBase isC1`): unpacks
`bioSqueezeLoop rateLanes outWords st` into `OUT_BUF[0..outWords)` (`stk[115..115+outWords)`),
and if `op = 1` (SHA3-512) caches `OUT_BUF[8..15]` into `K_SEED_BUF` (`stk[235..242]`). -/
theorem keccak_squeezeGen_exec {isC1 : Bool} {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk : List (BitVec 32)} {st : KeccakState} {op rateLanes outWords : Nat}
    (hop : op < 5) (hrPos : 1 ≤ rateLanes) (hrLe : rateLanes ≤ 25)
    (hev : outWords % 2 = 0) (houtLe : outWords ≤ 120)
    (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = kcSqzStartPc isC1) (hsp : core₀.regs.get .sp = kStkBase)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hstk1 : stk[1]'(by rw [hbuf.stkLen]; decide) = BitVec.ofNat 32 rateLanes)
    (hstk2 : stk[2]'(by rw [hbuf.stkLen]; decide) = BitVec.ofNat 32 op)
    (hstk4 : stk[4]'(by rw [hbuf.stkLen]; decide) = BitVec.ofNat 32 outWords)
    (him₀ : KeccakImemLoaded isC1 sh₀.imems)
    (hstk : readBioWords (kcCid isC1) sh₀ kStkBase 244 = stk) :
    let out := bioSqueezeLoop rateLanes outWords st
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec isC1 core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcFlushBase isC1 ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded isC1 sh₁.imems ∧
      readBioWords (kcCid isC1) sh₁ kStkBase 244 = stk' ∧
      ∃ hlen' : stk'.length = 244,
        stk'[0]'(by rw [hlen']; decide) = stk[0]'(by rw [hbuf.stkLen]; decide) ∧
        stk'[4]'(by rw [hlen']; decide) = BitVec.ofNat 32 outWords ∧
        stk'[7]'(by rw [hlen']; decide) = stk[7]'(by rw [hbuf.stkLen]; decide) ∧
        (stk'.drop 115).take outWords = out ∧
        (∀ j (hj : j < 8), stk'[235 + j]'(by rw [hlen']; omega) =
          if op = 1 then
            (if h8 : 8 + j < outWords then
              out[8 + j]'(by
                rw [bioSqueezeLoop_length rateLanes (by omega) outWords st hev]; exact h8)
            else stk[123 + j]'(by rw [hbuf.stkLen]; omega))
          else stk[235 + j]'(by rw [hbuf.stkLen]; omega)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro out
  have hlen : stk.length = 244 := hbuf.stkLen
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  let off0 : Nat := if isC1 then 0x13c else 0x14c
  let offEpi : Nat := if isC1 then 0x170 else 0x180
  obtain ⟨c1, sh1, rf1, stk1, pcs, hStr, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1', hlen1,
      ⟨hsp1, h01, h41, h71, hout1, hseed1⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := isC1) (pc₁ := kcFlushBase isC1)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧
        stk'.getD 0 0#32 = stk[0]'(by rw [hlen]; decide) ∧
        stk'.getD 4 0#32 = BitVec.ofNat 32 outWords ∧
        stk'.getD 7 0#32 = stk[7]'(by rw [hlen]; decide) ∧
        (stk'.drop 115).take outWords = out ∧
        ∀ j (hj : j < 8), stk'.getD (235 + j) 0#32 =
          if op = 1 then
            (if h8 : 8 + j < outWords then
              out[8 + j]'(by
                rw [bioSqueezeLoop_length rateLanes (by omega) outWords st hev]; exact h8)
            else stk[123 + j]'(by rw [hlen]; omega))
          else stk[235 + j]'(by rw [hlen]; omega))
      hlen (by cases isC1 <;> decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        have hfT1 : fetchAtOff (kcHeadImg isC1) off0 = some (4, ⟨.ADDI .t1 .sp (.int64 460)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 104 (by decide)
          · exact fetchAtOff_c1Head 99 (by decide)
        have hfS1 : fetchAtOff (kcHeadImg isC1) (off0 + 4) = some (4, ⟨.LW .s1 ⟨.sp, .int64 16⟩⟩) :=
          by
          cases isC1
          · exact fetchAtOff_c0Head 105 (by decide)
          · exact fetchAtOff_c1Head 100 (by decide)
        let rS1 := rf0.set .t1 (kStkBase + 460#32)
        let rS := rS1.set .s1 (BitVec.ofNat 32 outWords)
        have hES : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => match i with | 1 => .stk 4 | _ => .none) 2 0 off0 rf0 stk
            sharedRodataWords = some (off0 + 8, rS, stk,
              [.fetch (BitVec.ofNat 32 off0) 4, .fetch (BitVec.ofNat 32 (off0 + 4)) 4,
               .load (kStkBase + 16#32) .W32]) := by
          have hi460 : (460 : Int64).toBitVec.setWidth 32 = 460#32 := by decide
          have hi16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
          have ha16 : (kStkBase + 16#32 == kStkBase + BitVec.ofNat 32 (4 * 4)) = true := by decide
          have hspS1 : rS1.get .sp = kStkBase :=
            (RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0
          have hlt0 : off0 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt4 : off0 + 4 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [off0, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          simp only [evalAutoBlock, hlt0, hlt4, show (4 : Nat) < 244 by decide,
            show off0 + 4 + 4 = off0 + 8 by omega, hfT1, hfS1, stepFlatOp, MemExpr.eval,
            ConstExpr.interp!, hi460, hi16, hsp0, show rf0.set .t1 (kStkBase + 460#32) =
              rS1 from rfl,
            hspS1, ha16, hlen, hstk4, BitVec.zero_add, ↓reduceIte, ↓reduceDIte,
            List.cons_append, List.nil_append, rS]
        have hsfS : KeccakLeakSafe isC1
            ([] ++ [.fetch (BitVec.ofNat 32 off0) 4, .fetch (BitVec.ofNat 32 (off0 + 4)) 4,
              .load (kStkBase + 16#32) .W32]) :=
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)
        rw [show kcSqzStartPc isC1 = 0#32 + BitVec.ofNat 32 off0 by cases isC1 <;> decide]
        refine kc_evalAuto_head hlen hdm hES fun dmS hdmS => ?_
        rw [show off0 + 8 = if isC1 then 0x144 else 0x154 by cases isC1 <;> decide]
        refine squeezeGen_loop_ct hrPos hrLe outWords hev 115 st rS stk dmS R _ (by decide)
          (by omega)
          ((RegFile.get_set_of_ne rS1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0))
          (RegFile.get_set_same rS1 (by decide) _)
          ((RegFile.get_set_of_ne rS1 (by decide) _).trans (RegFile.get_set_same rf0 (by decide) _))
          hbuf hstk1 hdmS fun rfL stkL dmL ΔL hsfL hspL hlenL hsqzL hpresL hdmL => ?_
        -- Epilogue at `offEpi`: `lw a1, 8(sp); li a5, 1; bne a1, a5, kcFlushBase; jal saveSeedR; j
        -- kcFlushBase`
        have hstkL2 : stkL[2]'(by rw [hlenL]; decide) = BitVec.ofNat 32 op :=
          (hpresL 2 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩)).trans hstk2
        have hfLwOp : fetchAtOff (kcHeadImg isC1) offEpi = some (2, ⟨.LW .a1 ⟨.sp, .int64 8⟩⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 121 (by decide)
          · exact fetchAtOff_c1Head 116 (by decide)
        have hfLi1 : fetchAtOff (kcHeadImg isC1) (offEpi + 2) =
            some (2, ⟨.ADDI .a5 .x0 (.int64 1)⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 122 (by decide)
          · exact fetchAtOff_c1Head 117 (by decide)
        have hfBne1 : fetchAtOff (kcHeadImg isC1) (offEpi + 4) =
            some (4, ⟨.BNE .a1 .a5 (.int64 (if isC1 then 368 else 492))⟩) := by
          cases isC1
          · exact fetchAtOff_c0Head 123 (by decide)
          · exact fetchAtOff_c1Head 118 (by decide)
        let rE := (rfL.set .a1 (BitVec.ofNat 32 op)).set .a5 1#32
        have hEE : evalAutoBlock (kcHeadImg isC1) 0#32 kStkBase (kcRoBase isC1)
            (fun i _ => match i with | 0 => .stk 2 | _ => .none) 2 0 offEpi rfL stkL
            sharedRodataWords = some (offEpi + 4, rE, stkL,
              [.fetch (BitVec.ofNat 32 offEpi) 2, .load (kStkBase + 8#32) .W32,
               .fetch (BitVec.ofNat 32 (offEpi + 2)) 2]) := by
          have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
          have hi1 : (1 : Int64).toBitVec.setWidth 32 = 1#32 := by decide
          have ha8 : (kStkBase + 8#32 == kStkBase + BitVec.ofNat 32 (4 * 2)) = true := by decide
          have hlt0 : offEpi < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offEpi, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          have hlt2 : offEpi + 2 < (kcHeadImg isC1).size := by
            cases isC1 <;> simp [offEpi, kcHeadImg, c0HeadImg_size, c1HeadImg_size]
          simp only [evalAutoBlock, hlt0, hlt2, show (2 : Nat) < 244 by decide,
            show offEpi + 2 + 2 = offEpi + 4 by omega, hfLwOp, hfLi1, stepFlatOp, MemExpr.eval,
            ConstExpr.interp!, hi8, hi1, hspL, ha8, hlenL, hstkL2, RegFile.get_x0, BitVec.zero_add,
            ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, rE]
        have hspE : rE.get .sp = kStkBase :=
          (RegFile.get_set_of_ne _ (by decide) _).trans
            ((RegFile.get_set_of_ne rfL (by decide) _).trans hspL)
        have ha1E : rE.get .a1 = BitVec.ofNat 32 op :=
          (RegFile.get_set_of_ne _ (by decide) _).trans (RegFile.get_set_same rfL (by decide) _)
        have ha5E : rE.get .a5 = 1#32 := RegFile.get_set_same _ (by decide) _
        have hsfE : KeccakLeakSafe isC1
            [.fetch (BitVec.ofNat 32 offEpi) 2, .load (kStkBase + 8#32) .W32,
             .fetch (BitVec.ofNat 32 (offEpi + 2)) 2] :=
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) <|
          keccakLeakSafe_cons_off (by cases isC1 <;> decide) (keccakLeakSafe_nil isC1)
        have houtL : (stkL.drop 115).take outWords = out := by
          apply List.ext_getElem
          · simp [hlenL, out, bioSqueezeLoop_length rateLanes (by omega) outWords st hev]
            omega
          · intro j hj1 hj2
            simp only [List.getElem_take, List.getElem_drop]
            exact hsqzL j (by
              simp [out, bioSqueezeLoop_length rateLanes (by omega) outWords st hev] at hj2; omega)
        refine kc_evalAuto_head hlenL hdmL hEE fun dmE hdmE => ?_
        refine kc_bne_head (by
          cases isC1 <;> simp [offEpi, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
          hfBne1 (fun _ => by cases isC1 <;> decide) ?_
        dsimp only
        by_cases hop1 : op = 1
        · have hneF : (rE.get .a1 != rE.get .a5) = false := by rw [ha1E, ha5E, hop1]; rfl
          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show (0#32 + BitVec.ofNat 32 (offEpi + 4) + 4#32 : BitVec 32) =
              0#32 + BitVec.ofNat 32 (offEpi + 8) by cases isC1 <;> decide]
          have hfJalS : fetchAtOff (kcHeadImg isC1) (offEpi + 8) =
              some (2, ⟨.JAL .ra (.int64 (if isC1 then 268 else 392))⟩) := by
            cases isC1
            · exact fetchAtOff_c0Head 124 (by decide)
            · exact fetchAtOff_c1Head 119 (by decide)
          have hfJFl : fetchAtOff (kcHeadImg isC1) (offEpi + 10) =
              some (2, ⟨.JAL .x0 (.int64 (if isC1 then 362 else 486))⟩) := by
            cases isC1
            · exact fetchAtOff_c0Head 125 (by decide)
            · exact fetchAtOff_c1Head 120 (by decide)
          refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
            (by cases isC1 <;> simp [offEpi, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
            hfJalS (by cases isC1 <;> decide) ?_
          let rfJS := rE.set .ra (0#32 + BitVec.ofNat 32 (offEpi + 8) + 2#32)
          rw [show (0#32 + BitVec.ofNat 32 (offEpi + 8) +
              (if isC1 then (268 : Int64) else 392).toBitVec.setWidth 32 : BitVec 32) =
              kcAuxBase isC1 + 0x108#32 by cases isC1 <;> decide]
          have hraJS : rfJS.get .ra &&& ~~~1#32 = 0#32 + BitVec.ofNat 32 (offEpi + 10) := by
            rw [RegFile.get_set_same rE (by decide)]; cases isC1 <;> decide
          refine saveSeedR_ct (kc_subImage_aux isC1) (by cases isC1 <;> decide)
            (by cases isC1 <;> decide) (by cases isC1 <;> decide)
            (by cases isC1 <;> rw [sharedRodataWords_len] <;> decide)
            ((RegFile.get_set_of_ne rE (by decide) _).trans hspE) hlenL
            (by rw [hraJS]; cases isC1 <;> decide) hdmE fun rfF dmF hpresF hdmF => ?_
          rw [hraJS]
          refine stepSub_jal (kc_subImage_head isC1) (by decide) (kcHeadImg_fit isC1)
            (by cases isC1 <;> simp [offEpi, kcHeadImg, c0HeadImg_size, c1HeadImg_size])
            hfJFl (by cases isC1 <;> decide) ?_
          rw [RegFile.set_x0, show (0#32 + BitVec.ofNat 32 (offEpi + 10) +
              (if isC1 then (362 : Int64) else 486).toBitVec.setWidth 32 : BitVec 32) =
              kcFlushBase isC1 by cases isC1 <;> decide]
          let stkF := copyStkRange stkL 123 235 8
          have hlenF : stkF.length = 244 := by rw [copyStkRange_length, hlenL]
          refine .done _ ⟨rfF, stkF, dmF, _, rfl, rfl, ?_, hlenF,
            ⟨(hpresF .sp (by decide) (by decide) (by decide) (by decide)).trans
               ((RegFile.get_set_of_ne rE (by decide) _).trans hspE),
             by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; decide),
                  Option.getD_some,
                    copyStkRange_getElem_outside stkL 123 235 8 0 (by rw [hlenL]; decide)
                  (Or.inl (by decide))]
                exact hpresL 0 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩),
             by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; decide),
                  Option.getD_some,
                    copyStkRange_getElem_outside stkL 123 235 8 4 (by rw [hlenL]; decide)
                  (Or.inl (by decide))]
                exact (hpresL 4 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩)).trans hstk4,
             by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; decide),
                  Option.getD_some,
                    copyStkRange_getElem_outside stkL 123 235 8 7 (by rw [hlenL]; decide)
                  (Or.inl (by decide))]
                exact hpresL 7 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩),
             by rw [← houtL]; apply List.ext_getElem
                · simp [hlenF, hlenL]
                · intro j hj1 hj2
                  simp only [List.getElem_take, List.getElem_drop]
                  have hjLt : j < outWords := by simp [hlenL] at hj2; omega
                  exact copyStkRange_getElem_outside stkL 123 235 8 (115 + j)
                    (by rw [hlenL]; omega) (Or.inl (by omega)),
             fun j hj => by
               rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; omega),
                 Option.getD_some, ite_eq_left hop1,
                 copyStkRange_getElem_inside stkL 123 235 8 j (Or.inl (by decide))
                   (by rw [hlenL]; omega) (by rw [hlenL]; omega) hj]
               by_cases hlt : 8 + j < outWords
               · simp only [hlt, ↓reduceDIte]
                 simpa only [show 115 + (8 + j) = 123 + j by omega] using hsqzL (8 + j) hlt
               · simp only [hlt, ↓reduceDIte]
                 exact hpresL (123 + j) (by omega) (Or.inr ⟨by omega, Or.inr (by omega)⟩)⟩, hdmF⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
            (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append hsfS hsfL) hsfE)
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_of_auxCore (auxCoreLeakOk_saveSeedR (kcAuxBase isC1))))
              (keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
              (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
                keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1))
        · have hneT : (rE.get .a1 != rE.get .a5) = true := by
            rw [ha1E, ha5E, bne_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at hn; omega
          rw [hneT]; simp only [↓reduceIte]
          rw [show (0#32 + BitVec.ofNat 32 (offEpi + 4) +
              (if isC1 then (368 : Int64) else 492).toBitVec.setWidth 32 : BitVec 32) =
              kcFlushBase isC1 by cases isC1 <;> decide]
          refine .done _ ⟨rE, stkL, dmE, _, rfl, rfl, ?_, hlenL,
            ⟨hspE,
             by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenL]; decide),
                  Option.getD_some]
                exact hpresL 0 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩),
             by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenL]; decide),
                  Option.getD_some]
                exact (hpresL 4 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩)).trans hstk4,
             by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenL]; decide),
                  Option.getD_some]
                exact hpresL 7 (by decide) (Or.inl ⟨by decide, by decide, by decide⟩),
             houtL, fun j hj => by
               rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenL]; omega),
                 Option.getD_some, ite_eq_right hop1]
               exact hpresL (235 + j) (by omega) (Or.inr ⟨by omega, Or.inr (by omega)⟩)⟩, hdmE⟩
          exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append hsfS hsfL) hsfE)
            (keccakLeakSafe_cons_off0 (by cases isC1 <;> decide) <|
              keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil isC1)))
  refine ⟨c1, sh1, stk1, pcs, hStr, hnt1, hnp1, hpc1, (hregs1 .sp (by decide)).trans hsp1, him1,
    hstk1', hlen1, ?_, ?_, ?_, hout1, fun j hj => ?_, hfif1, hev1, hfev1⟩
  · simpa [List.getD_eq_getElem?_getD, hlen1] using h01
  · simpa [List.getD_eq_getElem?_getD, hlen1] using h41
  · simpa [List.getD_eq_getElem?_getD, hlen1] using h71
  · have := hseed1 j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen1]; omega),
      Option.getD_some] at this

/-! ## 4. Core 0 Fused `H(ek)`-then-`G(m || H(ek))` (`0x018c` → `0x0370`) -/

private theorem hg_absorb8_loop_ct {rem : Nat} (hrem : rem ≤ 8) {st : KeccakState}
    {rf : RegFile 32} {stk : List (BitVec 32)} {dm : Mem 32} {R : Mem 32 → Prop}
    {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hstLen : st.length = 25) (hmasks : HasBiMasks rf) (hsp : rf.get .sp = kStkBase)
    (htp : rf.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + (8 - rem))))
    (ht1 : rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * (8 - rem))))
    (ht2 : rf.get .t2 = kStkBase + 524#32)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hdm : dm =⋆ Eq (words32Mem kStkBase stk) ⋆
      Eq (words32Mem (kcRoBase false) sharedRodataWords) ⋆ R)
    (hcont : ∀ rf' stk' dm' Δ,
      KeccakLeakSafe false Δ →
      (hbuf' : HasBiBuf stk' 8 (encodeCompState
        ((List.range rem).foldl (fun acc j =>
          xorLane acc ((8 - rem) + j)
            (stk.getD (115 + 2 * ((8 - rem) + j)) 0#32)
            (stk.getD (115 + 2 * ((8 - rem) + j) + 1) 0#32)) st))) →
      HasBiMasks rf' → rf'.get .sp = kStkBase → rf'.get .tp = kStkBase + 64#32 →
      (∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
        stk'[i]'(by rw [hbuf'.stkLen]; exact hi) = stk[i]'(by rw [hbuf.stkLen]; exact hi)) →
      (dm' =⋆ Eq (words32Mem kStkBase stk') ⋆
        Eq (words32Mem (kcRoBase false) sharedRodataWords) ⋆ R) →
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg false) 0#32) post
        ⟨⟨{ regs := rf', dmem := dm', csrs := {} }, pcOf32 0x01c0#32⟩, tr ++ Δ⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (kcTextImg false) 0#32) post
      ⟨⟨{ regs := rf, dmem := dm, csrs := {} },
        pcOf32 (if rem = 0 then 0x01c0#32 else 0x01ac#32)⟩, tr⟩ := by
  induction rem generalizing st rf stk dm tr with
  | zero =>
    simpa [List.range_zero] using
      hcont rf stk dm [] (keccakLeakSafe_nil false) hbuf hmasks hsp htp (fun _ _ _ => rfl) hdm
  | succ r ih =>
    let idx := 8 - (r + 1)
    have hidxLt : idx < 8 := by dsimp only [idx]; omega
    have hlen : stk.length = 244 := hbuf.stkLen
    have hfLw0 : fetchAtOff c0HeadImg 0x1ac = some (4, ⟨.LW .a0 ⟨.t1, .int64 0⟩⟩) :=
      fetchAtOff_c0Head 135 (by decide)
    have hfLw1 : fetchAtOff c0HeadImg 0x1b0 = some (4, ⟨.LW .a1 ⟨.t1, .int64 4⟩⟩) :=
      fetchAtOff_c0Head 136 (by decide)
    have hfJal : fetchAtOff c0HeadImg 0x1b4 = some (4, ⟨.JAL .ra (.int64 768)⟩) :=
      fetchAtOff_c0Head 137 (by decide)
    have hfTp : fetchAtOff c0HeadImg 0x1b8 = some (2, ⟨.ADDI .tp .tp (.int64 4)⟩) :=
      fetchAtOff_c0Head 138 (by decide)
    have hfT1 : fetchAtOff c0HeadImg 0x1ba = some (2, ⟨.ADDI .t1 .t1 (.int64 8)⟩) :=
      fetchAtOff_c0Head 139 (by decide)
    have hfBne : fetchAtOff c0HeadImg 0x1bc = some (4, ⟨.BNE .t1 .t2 (.int64 (-16))⟩) :=
      fetchAtOff_c0Head 140 (by decide)
    let w0 := stk[115 + 2 * idx]'(by rw [hlen]; omega)
    let w1 := stk[115 + 2 * idx + 1]'(by rw [hlen]; omega)
    let rfL1 := rf.set .a0 w0
    let rfL := rfL1.set .a1 w1
    let trL : LeakTrace 32 :=
      [.fetch 0x1ac#32 4, .load (kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx))) .W32,
       .fetch 0x1b0#32 4, .load (kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx + 1))) .W32]
    have hEL : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false)
        (fun i _ => match i with | 0 => .stk (115 + 2 * idx) | _ => .stk (115 + 2 * idx + 1))
        2 0 0x1ac rf stk sharedRodataWords = some (0x1b4, rfL, stk, trL) := by
      have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have ht1' : rf.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx)) := ht1
      have ht1L1 : rfL1.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx)) :=
        (RegFile.get_set_of_ne rf (by decide) _).trans ht1'
      have ha1 : kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx)) + 4#32 =
          kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp only [kStkBase, BitVec.toNat_add,
          BitVec.toNat_ofNat]; omega
      simp only [evalAutoBlock, c0HeadImg_size, show (0x1ac : Nat) < 520 by decide,
        show (0x1ac + 4 : Nat) < 520 by decide, show 115 + 2 * idx < 244 by omega,
        show 115 + 2 * idx + 1 < 244 by omega, hfLw0, hfLw1, stepFlatOp, MemExpr.eval,
        ConstExpr.interp!, hi0, hi4, ht1', show rf.set .a0 w0 = rfL1 from rfl, ht1L1, ha1,
        BitVec.add_zero, BitVec.zero_add, beq_self_eq_true, hlen, ↓reduceIte, ↓reduceDIte,
        List.cons_append, List.nil_append, rfL, w0, w1, trL]
    have hsfL : KeccakLeakSafe false trL :=
      keccakLeakSafe_cons_off (by decide) <|
      keccakLeakSafe_cons_other (by simp) (by simp) <|
      keccakLeakSafe_cons_off (by decide) <|
      keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [show (0x01ac#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1ac by decide]
    refine kc_evalAuto_head (isC1 := false) hlen hdm hEL fun dmL hdmL => ?_
    refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
      (by simp [kcHeadImg, c0HeadImg_size]) hfJal (by decide) ?_
    let rfJ := rfL.set .ra (0#32 + BitVec.ofNat 32 0x1b4 + 4#32)
    rw [show (0#32 + BitVec.ofNat 32 0x1b4 + (768 : Int64).toBitVec.setWidth 32 : BitVec 32) =
        kcCoreBase false + 0x0c4#32 by decide]
    have hraJ : rfJ.get .ra &&& ~~~1#32 = 0x01b8#32 := by
      rw [RegFile.get_set_same rfL (by decide)]; decide
    have ha0J : rfJ.get .a0 = w0 :=
      (RegFile.get_set_of_ne rfL (by decide) _).trans
        ((RegFile.get_set_of_ne rfL1 (by decide) _).trans (RegFile.get_set_same rf (by decide) _))
    have ha1J : rfJ.get .a1 = w1 :=
      (RegFile.get_set_of_ne rfL (by decide) _).trans (RegFile.get_set_same rfL1 (by decide) _)
    refine kc_toBiXorTp_ct (isC1 := false) (lane := ⟨idx, by omega⟩)
      (hasBiMasks_set (hasBiMasks_set (hasBiMasks_set hmasks (by decide) (by decide) (by decide)
        (by decide)) (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide))
      hlen
      ((RegFile.get_set_of_ne rfL (by decide) _).trans
        ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
          ((RegFile.get_set_of_ne rf (by decide) _).trans htp)))
      (by rw [hraJ]; decide) hdmL fun dmX rfX ΔX hdmX hmX hpresX hsfX => ?_
    rw [hraJ]
    let stkX := (stk.set (8 + idx) (stk[8 + idx]'(by rw [hlen]; omega) ^^^
        toBiEven (u64OfWords w0 w1))).set
      (33 + idx) (stk[33 + idx]'(by rw [hlen]; omega) ^^^ toBiOdd (u64OfWords w0 w1))
    have hdmX' : (dmX =⋆ Eq (words32Mem kStkBase stkX) ⋆
        Eq (words32Mem (kcRoBase false) sharedRodataWords) ⋆ R) := by
      dsimp only [rfJ] at ha0J ha1J; simpa only [ha0J, ha1J, stkX] using hdmX
    have hbufX : HasBiBuf stkX 8 (encodeCompState (xorLane st idx w0 w1)) :=
      hasBiBuf_xorLane hbuf hstLen ⟨idx, by omega⟩ w0 w1
    have htpX : rfX.get .tp = kStkBase + BitVec.ofNat 32 (4 * (8 + idx)) :=
      (hpresX .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans htp)))
    have ht1X : rfX.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx)) :=
      (hpresX .t1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans ht1)))
    have ht2X : rfX.get .t2 = kStkBase + 524#32 :=
      (hpresX .t2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans ht2)))
    have hspX : rfX.get .sp = kStkBase :=
      (hpresX .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((RegFile.get_set_of_ne rfL (by decide) _).trans
          ((RegFile.get_set_of_ne rfL1 (by decide) _).trans
            ((RegFile.get_set_of_ne rf (by decide) _).trans hsp)))
    let rfN1 := rfX.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + (8 - r))))
    let rfN := rfN1.set .t1 (kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * (8 - r))))
    have hEN : evalAluBlock c0HeadImg 0#32 2 0x1b8 rfX =
        some (0x1bc, rfN, [.fetch 0x1b8#32 2, .fetch 0x1ba#32 2]) := by
      have hi4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := by decide
      have hi8 : (8 : Int64).toBitVec.setWidth 32 = 8#32 := by decide
      have haddTp : kStkBase + BitVec.ofNat 32 (4 * (8 + idx)) + 4#32 =
          kStkBase + BitVec.ofNat 32 (4 * (8 + (8 - r))) := by
        apply BitVec.eq_of_toNat_eq; simp only [kStkBase, BitVec.toNat_add,
          BitVec.toNat_ofNat]; omega
      have haddT1 : kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx)) + 8#32 =
          kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * (8 - r))) := by
        apply BitVec.eq_of_toNat_eq; simp only [kStkBase, BitVec.toNat_add,
          BitVec.toNat_ofNat]; omega
      have ht1N1 : rfN1.get .t1 = kStkBase + BitVec.ofNat 32 (4 * (115 + 2 * idx)) :=
        (RegFile.get_set_of_ne rfX (by decide) _).trans ht1X
      simp only [evalAluBlock, c0HeadImg_size, show (0x1b8 : Nat) < 520 by decide,
        show (0x1b8 + 2 : Nat) < 520 by decide, ↓reduceIte, hfTp, hfT1, stepFlatOp,
        ConstExpr.interp!, hi4, hi8, htpX, haddTp,
        show rfX.set .tp (kStkBase + BitVec.ofNat 32 (4 * (8 + (8 - r)))) = rfN1 from rfl,
        ht1N1, haddT1, BitVec.zero_add, List.cons_append, List.nil_append, rfN]
    rw [show (0x01b8#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1b8 by decide]
    refine kc_evalAlu_head (isC1 := false) hEN ?_
    refine kc_bne_head (isC1 := false) (by simp [kcHeadImg, c0HeadImg_size]) hfBne
      (fun _ => by decide) ?_
    dsimp only
    have hcond : (rfN.get .t1 != rfN.get .t2) = !(r == 0) := by
      rw [RegFile.get_set_same rfN1 (by decide),
        (RegFile.get_set_of_ne rfN1 (by decide) _).trans
          ((RegFile.get_set_of_ne rfX (by decide) _).trans ht2X)]
      cases r with
      | zero => decide
      | succ r' =>
        rw [show (r' + 1 == 0) = false from rfl, Bool.not_false, bne_iff_ne]
        intro h; have hn := congrArg BitVec.toNat h
        simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat] at hn; omega
    have hpcR : (if (!(r == 0)) = true then
        0#32 + BitVec.ofNat 32 0x1bc + (-16 : Int64).toBitVec.setWidth 32
        else 0#32 + BitVec.ofNat 32 0x1bc + 4#32) =
        if r = 0 then 0x01c0#32 else 0x01ac#32 := by cases r <;> simp <;> decide
    rw [hcond, hpcR]
    have hpresStkX : ∀ i (hi : i < 244), (i < 8 ∨ 58 ≤ i) →
        stkX[i]'(by rw [hbufX.stkLen]; exact hi) = stk[i]'(by rw [hlen]; exact hi) := by
      intro i hi hout; dsimp only [stkX]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    have hsfStep : KeccakLeakSafe false
        (trL ++ [.fetch (0#32 + BitVec.ofNat 32 0x1b4) 4, .jump] ++ ΔX ++
          [.fetch 0x1b8#32 2, .fetch 0x1ba#32 2] ++
          [.fetch (0#32 + BitVec.ofNat 32 0x1bc) 4, .branch (!(r == 0))]) :=
      keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
        (keccakLeakSafe_append hsfL
          (keccakLeakSafe_cons_off0 (by decide) <|
            keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfX)
        (keccakLeakSafe_cons_off (by decide) <|
          keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
        (keccakLeakSafe_cons_off0 (by decide) <|
          keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))
    refine ih (by omega) (by rw [xorLane_length, hstLen])
      (hasBiMasks_set (hasBiMasks_set hmX (by decide) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide) (by decide))
      ((RegFile.get_set_of_ne rfN1 (by decide) _).trans
        ((RegFile.get_set_of_ne rfX (by decide) _).trans hspX))
      ((RegFile.get_set_of_ne rfN1 (by decide) _).trans (RegFile.get_set_same rfX (by decide) _))
      (RegFile.get_set_same rfN1 (by decide) _)
      ((RegFile.get_set_of_ne rfN1 (by decide) _).trans
        ((RegFile.get_set_of_ne rfX (by decide) _).trans ht2X))
      hbufX hdmX' fun rf' stk' dm' Δ' hsf' hbuf' hm' hsp' htp' hpres' hdm' => ?_
    have hfold :
        (List.range r).foldl (fun acc j =>
          xorLane acc (8 - r + j) (stkX.getD (115 + 2 * (8 - r + j)) 0#32)
            (stkX.getD (115 + 2 * (8 - r + j) + 1) 0#32)) (xorLane st idx w0 w1) =
        (List.range (r + 1)).foldl (fun acc j =>
          xorLane acc (idx + j) (stk.getD (115 + 2 * (idx + j)) 0#32)
            (stk.getD (115 + 2 * (idx + j) + 1) 0#32)) st := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]; simp only [Nat.add_zero]
      have hw0D : stk.getD (115 + 2 * idx) 0#32 = w0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
          Option.getD_some]
      have hw1D : stk.getD (115 + 2 * idx + 1) 0#32 = w1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; omega),
          Option.getD_some]
      rw [hw0D, hw1D]
      have hgD : ∀ m (hm : 58 ≤ m) (hmlt : m < 244), stkX.getD m 0#32 = stk.getD m 0#32 := by
        intro m hm hmlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hbufX.stkLen]; exact hmlt),
          Option.getD_some, hpresStkX m hmlt (Or.inr hm), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hlen]; exact hmlt), Option.getD_some]
      have hfoldEq : ∀ (xs : List Nat) (acc : KeccakState), (∀ j ∈ xs, j < r) →
          xs.foldl (fun a j => xorLane a (8 - r + j) (stkX.getD (115 + 2 * (8 - r + j)) 0#32)
            (stkX.getD (115 + 2 * (8 - r + j) + 1) 0#32)) acc =
          xs.foldl (fun a j => xorLane a (idx + (j + 1)) (stk.getD (115 + 2 * (idx + (j + 1))) 0#32)
            (stk.getD (115 + 2 * (idx + (j + 1)) + 1) 0#32)) acc := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons j tl iht =>
          intro acc hall
          have hjLt : j < r := hall j (List.mem_cons_self ..)
          have he1 : 8 - r + j = idx + (j + 1) := by dsimp only [idx]; omega
          have hm1 : 115 + 2 * (idx + (j + 1)) < 244 := by dsimp only [idx]; omega
          have hm2 : 115 + 2 * (idx + (j + 1)) + 1 < 244 := by dsimp only [idx]; omega
          simp only [List.foldl_cons, he1, hgD _ (by omega) hm1, hgD _ (by omega) hm2]
          exact iht _ fun x hx => hall x (List.mem_cons_of_mem _ hx)
      exact hfoldEq (List.range r) _ fun j hj => List.mem_range.mp hj
    rw [hfold] at hbuf'
    have htrEq : tr ++ trL ++ [.fetch (0#32 + BitVec.ofNat 32 0x1b4) 4, .jump] ++ ΔX ++
        [.fetch 0x1b8#32 2, .fetch 0x1ba#32 2] ++
        [.fetch (0#32 + BitVec.ofNat 32 0x1bc) 4, .branch (!(r == 0))] ++ Δ' =
        tr ++ (trL ++ [.fetch (0#32 + BitVec.ofNat 32 0x1b4) 4, .jump] ++ ΔX ++
          [.fetch 0x1b8#32 2, .fetch 0x1ba#32 2] ++
          [.fetch (0#32 + BitVec.ofNat 32 0x1bc) 4, .branch (!(r == 0))] ++ Δ') := by
      simp [List.append_assoc]
    rw [htrEq]
    exact hcont rf' stk' dm' _ (keccakLeakSafe_append hsfStep hsf') hbuf' hm' hsp' htp'
      (fun i hi hout => (hpres' i hi hout).trans (hpresStkX i hi hout)) hdm'

private theorem keccak_hThenG_phase1 {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk mWords : List (BitVec 32)} {st : KeccakState}
    (hmLen : mWords.length = 8) (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x018c#32) (hsp : core₀.regs.get .sp = kStkBase)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hmIn : ∀ j (hj : j < 8), stk[115 + j]'(by rw [hbuf.stkLen]; omega) =
      mWords[j]'(by rw [hmLen]; exact hj))
    (him₀ : KeccakImemLoaded false sh₀.imems)
    (hstk : readBioWords (kcCid false) sh₀ kStkBase 244 = stk) :
    let hWords := laneWords (keccakF1600 st) 0 4
    let stHg8 : KeccakState := (List.range 8).foldl
      (fun acc k => xorLane acc k ((mWords ++ hWords).getD (2 * k) 0#32)
        ((mWords ++ hWords).getD (2 * k + 1) 0#32)) keccakZeroState
    ∃ core₁ sh₁ stk₁ pcs₁,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁ [] [] [] pcs₁ ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = 0x01c0#32 ∧
      HasBiMasksBio core₁.regs ∧ core₁.regs.get .sp = kStkBase ∧
      core₁.regs.get .tp = kStkBase + 64#32 ∧
      KeccakImemLoaded false sh₁.imems ∧
      readBioWords (kcCid false) sh₁ kStkBase 244 = stk₁ ∧
      HasBiBuf stk₁ 8 (encodeCompState stHg8) ∧
      stk₁.getD 0 0#32 = stk[0]'(by rw [hbuf.stkLen]; decide) ∧
      stk₁.getD 7 0#32 = stk[7]'(by rw [hbuf.stkLen]; decide) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro hWords stHg8
  have hlen : stk.length = 244 := hbuf.stkLen
  let rf0 := core₀.toScratchRegFile
  have hsp0 : rf0.get .sp = kStkBase := (core₀.toScratchRegFile_get_lt16 (by decide)).trans hsp
  obtain ⟨c1, sh1, rf1, stk1, pcs1, hPh1, hnt1, hnp1, hpc1, hregs1, _, _, him1, hstk1, _,
      ⟨hm1, hsp1, htp1, hbuf1, h01, h71⟩, hfif1, hev1, hfev1⟩ :=
    keccakStream_of_ct_pred (isC1 := false) (pc₁ := 0x01c0#32)
      (Post := fun rf' stk' =>
        HasBiMasks rf' ∧ rf'.get .sp = kStkBase ∧ rf'.get .tp = kStkBase + 64#32 ∧
        HasBiBuf stk' 8 (encodeCompState stHg8) ∧
        stk'.getD 0 0#32 = stk[0]'(by rw [hlen]; decide) ∧
        stk'.getD 7 0#32 = stk[7]'(by rw [hlen]; decide))
      hlen (by decide) hnt hnp hpc him₀ hstk (fun dm R hdm => by
        -- `[126] 0x18c`: `jal permInit`
        have hf126 : fetchAtOff c0HeadImg 0x18c = some (4, ⟨.JAL .ra (.int64 412)⟩) :=
          fetchAtOff_c0Head 126 (by decide)
        rw [show (0x018c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x18c by decide]
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf126 (by decide) ?_
        let rfJ0 := rf0.set .ra (0#32 + BitVec.ofNat 32 0x18c + 4#32)
        rw [show (0#32 + BitVec.ofNat 32 0x18c + (412 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase false + 0x120#32 by decide]
        have hra0 : rfJ0.get .ra &&& ~~~1#32 = 0x0190#32 := by
          dsimp only [rfJ0]; rw [RegFile.get_set_same rf0 (by decide)]; decide
        refine kc_permInit_ct (isC1 := false) ((RegFile.get_set_of_ne rf0 (by decide) _).trans hsp0)
          (by dsimp only [rfJ0] at hra0; rw [hra0]; decide) hbuf hdm
          fun rfP stkP dmP ΔP hbufP _ hspP _ _ htpP hgpP hpresP hsfP hdmP => ?_
        dsimp only [rfJ0] at hra0
        rw [hra0, show (0x0190#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x190 by decide]
        -- `[127..129] 0x190..0x198`: `t1 := sp+492; t2 := tp+16; jal unpackLanes_ct`
        have hf127 : fetchAtOff c0HeadImg 0x190 = some (4, ⟨.ADDI .t1 .sp (.int64 492)⟩) :=
          fetchAtOff_c0Head 127 (by decide)
        have hf128 : fetchAtOff c0HeadImg 0x194 = some (4, ⟨.ADDI .t2 .tp (.int64 16)⟩) :=
          fetchAtOff_c0Head 128 (by decide)
        let rfU1 := rfP.set .t1 (kStkBase + 492#32)
        let rfU2 := rfU1.set .t2 (kStkBase + 48#32)
        have hEU : evalAluBlock c0HeadImg 0#32 2 0x190 rfP =
            some (0x198, rfU2, [.fetch 0x190#32 4, .fetch 0x194#32 4]) := by
          have hi492 : (492 : Int64).toBitVec.setWidth 32 = 492#32 := by decide
          have hi16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
          have htp1' : rfU1.get .tp = kStkBase + 32#32 :=
            (RegFile.get_set_of_ne rfP (by decide) _).trans htpP
          have hadd : kStkBase + 32#32 + 16#32 = kStkBase + 48#32 := by decide
          simp only [evalAluBlock, c0HeadImg_size, show (0x190 : Nat) < 520 by decide,
            show (0x190 + 4 : Nat) < 520 by decide, ↓reduceIte, hf127, hf128, stepFlatOp,
            ConstExpr.interp!, hi492, hi16, hspP,
            show rfP.set .t1 (kStkBase + 492#32) = rfU1 from rfl, htp1', hadd, BitVec.zero_add,
            List.cons_append, List.nil_append, rfU2]
        refine kc_evalAlu_head (isC1 := false) hEU ?_
        have hf129 : fetchAtOff c0HeadImg 0x198 = some (4, ⟨.JAL .ra (.int64 420)⟩) :=
          fetchAtOff_c0Head 129 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf129 (by decide) ?_
        let rfJU := rfU2.set .ra (0#32 + BitVec.ofNat 32 0x198 + 4#32)
        rw [show (0#32 + BitVec.ofNat 32 0x198 + (420 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase false + 0x134#32 by decide]
        have hraU : rfJU.get .ra &&& ~~~1#32 = 0x019c#32 := by
          dsimp only [rfJU]; rw [RegFile.get_set_same rfU2 (by decide)]; decide
        refine kc_unpackLanes_ct (isC1 := false) (lane0 := 0) (outIdx := 123) (count := 4)
          (by decide) (by decide) (by decide) (by decide)
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfP (by decide) _).trans hspP)))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfP (by decide) _).trans htpP)))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans (RegFile.get_set_same rfP (by decide)
              _)))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans (RegFile.get_set_same rfU1 (by decide)
            _))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfP (by decide) _).trans hgpP)))
          (by dsimp only [rfJU] at hraU; rw [hraU]; decide) hbufP hdmP
          fun rfU stkU dmU ΔU hstkU hbufU _ hspU _ _ _ _ _ hsfU hdmU => ?_
        dsimp only [rfJU] at hraU
        rw [hraU, show (0x019c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x19c by decide]
        -- `[130] 0x19c`: `jal resetState`
        have hf130 : fetchAtOff c0HeadImg 0x19c = some (2, ⟨.JAL .ra (.int64 328)⟩) :=
          fetchAtOff_c0Head 130 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf130 (by decide) ?_
        let rfJR := rfU.set .ra (0#32 + BitVec.ofNat 32 0x19c + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 0x19c + (328 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase false + 0x0dc#32 by decide]
        have hraR : rfJR.get .ra &&& ~~~1#32 = 0x019e#32 := by
          dsimp only [rfJR]; rw [RegFile.get_set_same rfU (by decide)]; decide
        refine resetState_ct (kc_subImage_aux false) (by decide) (by decide) (by decide)
          (by rw [sharedRodataWords_len]; decide)
          ((RegFile.get_set_of_ne rfU (by decide) _).trans hspU) hbufU.stkLen
          (by dsimp only [rfJR] at hraR; rw [hraR]; decide) hdmU fun rfR dmR hbufR hpresR hdmR => ?_
        dsimp only [rfJR] at hraR
        rw [hraR, show (0x019e#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x19e by decide]
        have hspR : rfR.get .sp = kStkBase :=
          (hpresR .sp (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rfU (by decide) _).trans hspU)
        -- `[131] 0x19e`: `jal loadBiMasks`
        have hf131 : fetchAtOff c0HeadImg 0x19e = some (2, ⟨.JAL .ra (.int64 594)⟩) :=
          fetchAtOff_c0Head 131 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf131 (by decide) ?_
        let rfJM := rfR.set .ra (0#32 + BitVec.ofNat 32 0x19e + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 0x19e + (594 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcCoreBase false + 0x000#32 by decide]
        have hraM : rfJM.get .ra &&& ~~~1#32 = 0x01a0#32 := by
          dsimp only [rfJM]; rw [RegFile.get_set_same rfR (by decide)]; decide
        refine kc_loadBiMasks_ct (isC1 := false) (by rw [applyCompZero_length, hbufU.stkLen])
          (by dsimp only [rfJM] at hraM; rw [hraM]; decide) hdmR
          fun dmM rfM ΔM hdmM hmM hpresM hsfM => ?_
        dsimp only [rfJM] at hraM
        rw [hraM, show (0x01a0#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1a0 by decide]
        have hspM : rfM.get .sp = kStkBase :=
          (hpresM .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rfR (by decide) _).trans hspR)
        -- `[132..134] 0x1a0..0x1a8`: `tp := sp+32; t1 := sp+460; t2 := sp+524`
        have hf132 : fetchAtOff c0HeadImg 0x1a0 = some (4, ⟨.ADDI .tp .sp (.int64 32)⟩) :=
          fetchAtOff_c0Head 132 (by decide)
        have hf133 : fetchAtOff c0HeadImg 0x1a4 = some (4, ⟨.ADDI .t1 .sp (.int64 460)⟩) :=
          fetchAtOff_c0Head 133 (by decide)
        have hf134 : fetchAtOff c0HeadImg 0x1a8 = some (4, ⟨.ADDI .t2 .sp (.int64 524)⟩) :=
          fetchAtOff_c0Head 134 (by decide)
        let rfS1 := rfM.set .tp (kStkBase + 32#32)
        let rfS2 := rfS1.set .t1 (kStkBase + 460#32)
        let rfS := rfS2.set .t2 (kStkBase + 524#32)
        have hES : evalAluBlock c0HeadImg 0#32 3 0x1a0 rfM =
            some (0x1ac, rfS, [.fetch 0x1a0#32 4, .fetch 0x1a4#32 4, .fetch 0x1a8#32 4]) := by
          have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
          have hi460 : (460 : Int64).toBitVec.setWidth 32 = 460#32 := by decide
          have hi524 : (524 : Int64).toBitVec.setWidth 32 = 524#32 := by decide
          have hspS1 : rfS1.get .sp = kStkBase :=
            (RegFile.get_set_of_ne rfM (by decide) _).trans hspM
          have hspS2 : rfS2.get .sp = kStkBase :=
            (RegFile.get_set_of_ne rfS1 (by decide) _).trans hspS1
          simp only [evalAluBlock, c0HeadImg_size, show (0x1a0 : Nat) < 520 by decide,
            show (0x1a0 + 4 : Nat) < 520 by decide, show (0x1a0 + 4 + 4 : Nat) < 520 by decide,
            ↓reduceIte, hf132, hf133, hf134, stepFlatOp, ConstExpr.interp!, hi32, hi460, hi524,
            hspM, show rfM.set .tp (kStkBase + 32#32) = rfS1 from rfl, hspS1,
            show rfS1.set .t1 (kStkBase + 460#32) = rfS2 from rfl, hspS2, BitVec.zero_add,
            List.cons_append, List.nil_append, rfS]
        refine kc_evalAlu_head (isC1 := false) hES ?_
        -- 8-lane absorb loop (`0x1ac` → `0x1c0`)
        let stkR := applyCompZero stkU
        have hlenR : stkR.length = 244 := by rw [applyCompZero_length, hbufU.stkLen]
        have hmhR : ∀ j (hj : j < 16), stkR.getD (115 + j) 0#32 = (mWords ++ hWords).getD j 0#32 :=
          by
          intro j hj
          have hhLen : hWords.length = 8 := laneWords_length ..
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenR]; omega),
            Option.getD_some,
            applyCompZero_getElem_outside stkU hbufU.stkLen (115 + j) (by rw [hbufU.stkLen]; omega)
              (Or.inr (by omega)), getElem_eq_of_eq hstkU (by rw [hbufU.stkLen]; omega)]
          by_cases hj8 : j < 8
          · rw [writeStkWords_getElem_outside _ 123 hWords (115 + j)
                (by rw [List.length_set, hbufP.stkLen]; omega) (Or.inl (by omega)),
              List.getElem_set_ne (by omega),
              hpresP (115 + j) (by omega) (Or.inr (by omega)), hmIn j hj8,
              List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hmLen]; exact hj8),
              List.getElem?_eq_getElem (by rw [hmLen]; exact hj8), Option.getD_some]
          · rw [getElem_congr_idx (show 115 + j = 123 + (j - 8) by omega),
              writeStkWords_getElem_inside _ 123 hWords (j - 8) (by rw [hhLen]; omega)
                (by rw [List.length_set, hbufP.stkLen, hhLen]; omega),
              List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hmLen]; omega),
              hmLen, List.getElem?_eq_getElem (by rw [hhLen]; omega), Option.getD_some]
        refine hg_absorb8_loop_ct (rem := 8) (by decide) rfl
          (hasBiMasks_set (hasBiMasks_set (hasBiMasks_set hmM (by decide) (by decide) (by decide)
            (by decide)) (by decide) (by decide) (by decide) (by decide))
            (by decide) (by decide) (by decide) (by decide))
          ((RegFile.get_set_of_ne rfS2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfS1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfM (by decide) _).trans hspM)))
          ((RegFile.get_set_of_ne rfS2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfS1 (by decide) _).trans (RegFile.get_set_same rfM (by decide)
              _)))
          ((RegFile.get_set_of_ne rfS2 (by decide) _).trans (RegFile.get_set_same rfS1 (by decide)
            _))
          (RegFile.get_set_same rfS2 (by decide) _) hbufR hdmM
          fun rf8 stk8 dm8 Δ8 hsf8 hbuf8 hm8 hsp8 htp8 hpres8 hdm8 => ?_
        have hst8Eq : (List.range 8).foldl (fun acc j =>
            xorLane acc (0 + j) (stkR.getD (115 + 2 * (0 + j)) 0#32)
              (stkR.getD (115 + 2 * (0 + j) + 1) 0#32)) keccakZeroState = stHg8 := by
          have hgo : ∀ (xs : List Nat) (acc : KeccakState), (∀ j ∈ xs, j < 8) →
              xs.foldl (fun a j => xorLane a (0 + j) (stkR.getD (115 + 2 * (0 + j)) 0#32)
                (stkR.getD (115 + 2 * (0 + j) + 1) 0#32)) acc =
              xs.foldl (fun a j => xorLane a j ((mWords ++ hWords).getD (2 * j) 0#32)
                ((mWords ++ hWords).getD (2 * j + 1) 0#32)) acc := by
            intro xs
            induction xs with
            | nil => intro _ _; rfl
            | cons j tl iht =>
              intro acc hall
              have hj8 : j < 8 := hall j (List.mem_cons_self ..)
              have h1 := hmhR (2 * j) (by omega)
              have h2 := hmhR (2 * j + 1) (by omega)
              rw [List.foldl_cons, List.foldl_cons, Nat.zero_add,
                show 115 + 2 * j + 1 = 115 + (2 * j + 1) by omega, h1, h2]
              exact iht _ fun x hx => hall x (List.mem_cons_of_mem _ hx)
          exact hgo (List.range 8) keccakZeroState fun j hj => List.mem_range.mp hj
        have hbuf8' : HasBiBuf stk8 8 (encodeCompState stHg8) := by
          rw [Nat.sub_self] at hbuf8
          rw [hst8Eq] at hbuf8
          exact hbuf8
        have hpres07 : ∀ k (hk : k = 0 ∨ k = 7),
            stk8.getD k 0#32 = stk[k]'(by rw [hlen]; rcases hk with rfl | rfl <;> decide) := by
          intro k hk
          have hkLt : k < 244 := by rcases hk with rfl | rfl <;> decide
          have hk8 : k < 8 := by rcases hk with rfl | rfl <;> decide
          have hk6 : k ≠ 6 := by rcases hk with rfl | rfl <;> decide
          have hU0 : stkU.getD k 0#32 = stk[k]'(by rw [hlen]; exact hkLt) := by
            rw [hstkU, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem
                (by rw [writeStkWords_length, List.length_set, hbufP.stkLen]; exact hkLt),
              Option.getD_some,
              writeStkWords_getElem_outside _ 123 hWords k
                (by rw [List.length_set, hbufP.stkLen]; exact hkLt) (Or.inl (by omega)),
              List.getElem_set_ne hk6.symm, hpresP k hkLt (Or.inl ⟨hk8, hk6⟩)]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hbuf8'.stkLen]; exact hkLt),
            Option.getD_some, hpres8 k hkLt (Or.inl hk8),
            applyCompZero_getElem_outside stkU hbufU.stkLen k (by rw [hbufU.stkLen]; exact hkLt)
              (Or.inl hk8)]
          rwa [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hbufU.stkLen]; exact hkLt),
            Option.getD_some] at hU0
        refine .done _ ⟨rf8, stk8, dm8, _, rfl, rfl, ?_, hbuf8'.stkLen,
          ⟨hm8, hsp8, htp8, hbuf8', hpres07 0 (Or.inl rfl), hpres07 7 (Or.inr rfl)⟩, hdm8⟩
        exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
          (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
            (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
                (keccakLeakSafe_nil false)
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfP)
                (keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfU)
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_of_auxCore (auxCoreLeakOk_resetState (kcAuxBase false))))
                (keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfM)
                (keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false))) hsf8)
  exact ⟨c1, sh1, stk1, pcs1, hPh1, hnt1, hnp1, hpc1, hasBiMasksBio_of_regsEq hregs1 hm1,
    (hregs1 .sp (by decide)).trans hsp1, (hregs1 .tp (by decide)).trans htp1, him1, hstk1,
    hbuf1, h01, h71, hfif1, hev1, hfev1⟩

/-- Execute Core 0 fused `H(ek)`-then-`G(m || H(ek))` (`0x018c#32` → `kcFlushBase false`):
unpacks `hWords = laneWords (keccakF1600 st) 0 4` into `OUT_BUF[8..15]`, absorbs
`mWords ++ hWords` into a fresh SHA3-512 sponge, unpacks `gWords = laneWords (keccakF1600
(bioHgAbsorbState (mWords ++ hWords))) 0 8` into `OUT_BUF[0..15]`, caches `gWords[8..15]` into
`K_SEED_BUF`, and sets `stk[4] = 16`. -/
theorem keccak_hThenG_exec {core₀ : BioCoreState} {sh₀ : BioSharedState}
    {stk mWords : List (BitVec 32)} {st : KeccakState}
    (hmLen : mWords.length = 8) (hnt : core₀.trapped = false) (hnp : core₀.pendingWb = none)
    (hpc : core₀.pc = 0x018c#32) (hsp : core₀.regs.get .sp = kStkBase)
    (hbuf : HasBiBuf stk 8 (encodeCompState st))
    (hmIn : ∀ j (hj : j < 8), stk[115 + j]'(by rw [hbuf.stkLen]; omega) =
      mWords[j]'(by rw [hmLen]; exact hj))
    (him₀ : KeccakImemLoaded false sh₀.imems)
    (hstk : readBioWords (kcCid false) sh₀ kStkBase 244 = stk) :
    let hWords := laneWords (keccakF1600 st) 0 4
    let gWords := laneWords (keccakF1600 (bioHgAbsorbState (mWords ++ hWords))) 0 8
    ∃ core₁ sh₁ stk' pcs,
      KeccakStreamExec false core₀ sh₀ core₁ sh₁ [] [] [] pcs ∧
      core₁.trapped = false ∧ core₁.pendingWb = none ∧ core₁.pc = kcFlushBase false ∧
      core₁.regs.get .sp = kStkBase ∧
      KeccakImemLoaded false sh₁.imems ∧
      readBioWords (kcCid false) sh₁ kStkBase 244 = stk' ∧
      ∃ hlen' : stk'.length = 244,
        stk'[0]'(by rw [hlen']; decide) = stk[0]'(by rw [hbuf.stkLen]; decide) ∧
        stk'[4]'(by rw [hlen']; decide) = 16#32 ∧
        stk'[7]'(by rw [hlen']; decide) = stk[7]'(by rw [hbuf.stkLen]; decide) ∧
        (stk'.drop 115).take 16 = gWords ∧
        (∀ j (hj : j < 8), stk'[235 + j]'(by rw [hlen']; omega) =
          gWords[8 + j]'(by simp [gWords, laneWords_length]; omega)) ∧
      sh₁.fifos = sh₀.fifos ∧ sh₁.eventBits = sh₀.eventBits ∧
      sh₁.fifoEvents = sh₀.fifoEvents := by
  intro hWords gWords
  have hlen : stk.length = 244 := hbuf.stkLen
  let stHg8 : KeccakState := (List.range 8).foldl
    (fun acc k => xorLane acc k ((mWords ++ hWords).getD (2 * k) 0#32)
      ((mWords ++ hWords).getD (2 * k + 1) 0#32)) keccakZeroState
  have hstHg8Len : stHg8.length = 25 := by
    have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    dsimp only [stHg8]; rw [hr8]; simp [xorLane_length]; rfl
  obtain ⟨c1, sh1, stk1, pcs1, hPh1, hnt1, hnp1, hpc1, hm1, hsp1, htp1, him1, hstk1, hbuf1,
      h01, h71, hfif1, hev1, hfev1⟩ :=
    keccak_hThenG_phase1 hmLen hnt hnp hpc hsp hbuf hmIn him₀ hstk
  have hlen1 : stk1.length = 244 := hbuf1.stkLen
  -- Phase 2 (`0x01c0` → `kcFlushBase false`)
  let rfA := c1.toScratchRegFile
  have hmA : HasBiMasks rfA := hasBiMasks_of_bio hm1
  have hspA : rfA.get .sp = kStkBase := (c1.toScratchRegFile_get_lt16 (by decide)).trans hsp1
  have htpA : rfA.get .tp = kStkBase + 64#32 :=
    (c1.toScratchRegFile_get_lt16 (by decide)).trans htp1
  obtain ⟨c2, sh2, rf2, stk2, pcs2, hPh2, hnt2, hnp2, hpc2, hregs2, _, _, him2, hstk2, hlen2,
      ⟨hsp2, h02, h42, h72, hgOut2, hseed2⟩, hfif2, hev2, hfev2⟩ :=
    keccakStream_of_ct_pred (isC1 := false) (pc₁ := kcFlushBase false)
      (Post := fun rf' stk' =>
        rf'.get .sp = kStkBase ∧
        stk'.getD 0 0#32 = stk[0]'(by rw [hlen]; decide) ∧
        stk'.getD 4 0#32 = 16#32 ∧
        stk'.getD 7 0#32 = stk[7]'(by rw [hlen]; decide) ∧
        (stk'.drop 115).take 16 = gWords ∧
        ∀ j (hj : j < 8), stk'.getD (235 + j) 0#32 =
          gWords[8 + j]'(by simp [gWords, laneWords_length]; omega))
      hlen1 (by decide) hnt1 hnp1 hpc1 him1 hstk1 (fun dm R hdm => by
        -- `[141..143] 0x1c0..0x1c6`: `a0:=6; a1:=0; jal toBiXorTp` (lane 8)
        have hf141 : fetchAtOff c0HeadImg 0x1c0 = some (4, ⟨.ADDI .a0 .x0 (.int64 6)⟩) :=
          fetchAtOff_c0Head 141 (by decide)
        have hf142 : fetchAtOff c0HeadImg 0x1c4 = some (2, ⟨.ADDI .a1 .x0 (.int64 0)⟩) :=
          fetchAtOff_c0Head 142 (by decide)
        let rP1 := rfA.set .a0 6#32
        let rP2 := rP1.set .a1 0#32
        have hEP : evalAluBlock c0HeadImg 0#32 2 0x1c0 rfA =
            some (0x1c6, rP2, [.fetch 0x1c0#32 4, .fetch 0x1c4#32 2]) := by
          have hi6 : (6 : Int64).toBitVec.setWidth 32 = 6#32 := by decide
          have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
          simp only [evalAluBlock, c0HeadImg_size, show (0x1c0 : Nat) < 520 by decide,
            show (0x1c0 + 4 : Nat) < 520 by decide, ↓reduceIte, hf141, hf142, stepFlatOp,
            ConstExpr.interp!, hi6, hi0, RegFile.get_x0, BitVec.zero_add,
            show rfA.set .a0 6#32 = rP1 from rfl, List.cons_append, List.nil_append, rP2]
        rw [show (0x01c0#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1c0 by decide]
        refine kc_evalAlu_head (isC1 := false) hEP ?_
        have hf143 : fetchAtOff c0HeadImg 0x1c6 = some (2, ⟨.JAL .ra (.int64 750)⟩) :=
          fetchAtOff_c0Head 143 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf143 (by decide) ?_
        let rfJ := rP2.set .ra (0#32 + BitVec.ofNat 32 0x1c6 + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 0x1c6 + (750 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcCoreBase false + 0x0c4#32 by decide]
        have hraJ : rfJ.get .ra &&& ~~~1#32 = 0x01c8#32 := by
          dsimp only [rfJ]; rw [RegFile.get_set_same rP2 (by decide)]; decide
        have ha0J : rfJ.get .a0 = 6#32 :=
          (RegFile.get_set_of_ne rP2 (by decide) _).trans
            ((RegFile.get_set_of_ne rP1 (by decide) _).trans (RegFile.get_set_same rfA (by decide)
              _))
        have ha1J : rfJ.get .a1 = 0#32 :=
          (RegFile.get_set_of_ne rP2 (by decide) _).trans (RegFile.get_set_same rP1 (by decide) _)
        refine kc_toBiXorTp_ct (isC1 := false) (lane := ⟨8, by decide⟩)
          (hasBiMasks_set (hasBiMasks_set (hasBiMasks_set hmA (by decide) (by decide) (by decide)
            (by decide)) (by decide) (by decide) (by decide) (by decide))
            (by decide) (by decide) (by decide) (by decide))
          hlen1
          ((RegFile.get_set_of_ne rP2 (by decide) _).trans
            ((RegFile.get_set_of_ne rP1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfA (by decide) _).trans htpA)))
          (by dsimp only [rfJ] at hraJ; rw [hraJ]; decide) hdm
          fun dmX rfX ΔX hdmX _ hpresX hsfX => ?_
        dsimp only [rfJ] at hraJ
        rw [hraJ, show (0x01c8#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1c8 by decide]
        let stkX := (stk1.set 16 (stk1[16]'(by rw [hlen1]; decide) ^^^
            toBiEven (u64OfWords 6#32 0#32))).set
          41 (stk1[41]'(by rw [hlen1]; decide) ^^^ toBiOdd (u64OfWords 6#32 0#32))
        have hdmX' : (dmX =⋆ Eq (words32Mem kStkBase stkX) ⋆
            Eq (words32Mem (kcRoBase false) sharedRodataWords) ⋆ R) := by
          dsimp only [rfJ] at ha0J ha1J; simpa only [ha0J, ha1J, stkX] using hdmX
        have hbufX : HasBiBuf stkX 8 (encodeCompState (xorLane stHg8 8 6#32 0#32)) :=
          hasBiBuf_xorLane hbuf1 hstHg8Len ⟨8, by decide⟩ 6#32 0#32
        have htpX : rfX.get .tp = kStkBase + 64#32 :=
          (hpresX .tp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rP2 (by decide) _).trans
              ((RegFile.get_set_of_ne rP1 (by decide) _).trans
                ((RegFile.get_set_of_ne rfA (by decide) _).trans htpA)))
        have hspX : rfX.get .sp = kStkBase :=
          (hpresX .sp (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rP2 (by decide) _).trans
              ((RegFile.get_set_of_ne rP1 (by decide) _).trans
                ((RegFile.get_set_of_ne rfA (by decide) _).trans hspA)))
        -- `[144..147] 0x1c8..0x1d4`: high pad at `100(tp)` = `stk[41]`
        have hf144 : fetchAtOff c0HeadImg 0x1c8 = some (4, ⟨.LW .a5 ⟨.tp, .int64 100⟩⟩) :=
          fetchAtOff_c0Head 144 (by decide)
        have hf145 : fetchAtOff c0HeadImg 0x1cc = some (4, ⟨.LUI .t0 (.int64 524288)⟩) :=
          fetchAtOff_c0Head 145 (by decide)
        have hf146 : fetchAtOff c0HeadImg 0x1d0 = some (4, ⟨.XOR .a5 .a5 .t0⟩) :=
          fetchAtOff_c0Head 146 (by decide)
        have hf147 : fetchAtOff c0HeadImg 0x1d4 = some (4, ⟨.SW .a5 ⟨.tp, .int64 100⟩⟩) :=
          fetchAtOff_c0Head 147 (by decide)
        let w41 := stkX[41]'(by rw [hbufX.stkLen]; decide)
        let rfH1 := rfX.set .a5 w41
        let rfH2 := rfH1.set .t0 0x80000000#32
        let rfH := rfH2.set .a5 (w41 ^^^ 0x80000000#32)
        let stkH := stkX.set 41 (w41 ^^^ 0x80000000#32)
        have hEH : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false)
            (fun i _ => match i with | 0 => .stk 41 | 3 => .stk 41 | _ => .none) 4 0 0x1c8
            rfX stkX sharedRodataWords = some (0x1d8, rfH, stkH,
              [.fetch 0x1c8#32 4, .load (kStkBase + 164#32) .W32, .fetch 0x1cc#32 4,
               .fetch 0x1d0#32 4, .fetch 0x1d4#32 4, .store (kStkBase + 164#32) .W32]) := by
          have hi100 : (100 : Int64).toBitVec.setWidth 32 = 100#32 := by decide
          have hiLui : (524288 : Int64).toBitVec.setWidth 32 <<< 12 = 0x80000000#32 := by decide
          have ha164 : kStkBase + 64#32 + 100#32 = kStkBase + 164#32 := by decide
          have ha41 : (kStkBase + 164#32 == kStkBase + BitVec.ofNat 32 (4 * 41)) = true := by decide
          have ha52 : rfH2.get .a5 = w41 :=
            (RegFile.get_set_of_ne rfH1 (by decide) _).trans (RegFile.get_set_same rfX (by decide)
              _)
          have ht02 : rfH2.get .t0 = 0x80000000#32 := RegFile.get_set_same rfH1 (by decide) _
          have htpH : rfH.get .tp = kStkBase + 64#32 :=
            (RegFile.get_set_of_ne rfH2 (by decide) _).trans
              ((RegFile.get_set_of_ne rfH1 (by decide) _).trans
                ((RegFile.get_set_of_ne rfX (by decide) _).trans htpX))
          have ha5H : rfH.get .a5 = w41 ^^^ 0x80000000#32 := RegFile.get_set_same rfH2 (by decide) _
          simp only [evalAutoBlock, c0HeadImg_size, show (0x1c8 : Nat) < 520 by decide,
            show (0x1c8 + 4 : Nat) < 520 by decide, show (0x1c8 + 4 + 4 : Nat) < 520 by decide,
            show (0x1c8 + 4 + 4 + 4 : Nat) < 520 by decide, show (41 : Nat) < 244 by decide,
            hf144, hf145, hf146, hf147, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi100, hiLui,
            htpX, ha164, ha41, hbufX.stkLen, show rfX.set .a5 w41 = rfH1 from rfl,
            show rfH1.set .t0 0x80000000#32 = rfH2 from rfl, ha52, ht02,
            show rfH2.set .a5 (w41 ^^^ 0x80000000#32) = rfH from rfl, htpH, ha5H,
            BitVec.zero_add, ↓reduceIte, ↓reduceDIte, List.cons_append, List.nil_append, w41, stkH]
        have hbufH : HasBiBuf stkH 8 (encodeCompState (bioHgAbsorbState (mWords ++ hWords))) :=
          hasBiBuf_xorHighPad (rateLanes := 9) hbufX (by rw [xorLane_length, hstHg8Len])
            (by decide) (by decide)
        refine kc_evalAuto_head (isC1 := false) hbufX.stkLen hdmX' hEH fun dmH hdmH => ?_
        -- `[148] 0x1d8`: `jal permInit`
        have hf148 : fetchAtOff c0HeadImg 0x1d8 = some (4, ⟨.JAL .ra (.int64 336)⟩) :=
          fetchAtOff_c0Head 148 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf148 (by decide) ?_
        let rfJP := rfH.set .ra (0#32 + BitVec.ofNat 32 0x1d8 + 4#32)
        rw [show (0#32 + BitVec.ofNat 32 0x1d8 + (336 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase false + 0x120#32 by decide]
        have hraP : rfJP.get .ra &&& ~~~1#32 = 0x01dc#32 := by
          dsimp only [rfJP]; rw [RegFile.get_set_same rfH (by decide)]; decide
        have hspH : rfH.get .sp = kStkBase :=
          (RegFile.get_set_of_ne rfH2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfH1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfX (by decide) _).trans hspX))
        refine kc_permInit_ct (isC1 := false) ((RegFile.get_set_of_ne rfH (by decide) _).trans hspH)
          (by dsimp only [rfJP] at hraP; rw [hraP]; decide) hbufH hdmH
          fun rfP stkP dmP ΔP hbufP _ hspP _ _ htpP hgpP hpresP hsfP hdmP => ?_
        dsimp only [rfJP] at hraP
        rw [hraP, show (0x01dc#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1dc by decide]
        -- `[149..151] 0x1dc..0x1e4`: `t1:=sp+460; t2:=tp+32; jal unpackLanes_ct` (8 lanes =
        -- `gWords`)
        have hf149 : fetchAtOff c0HeadImg 0x1dc = some (4, ⟨.ADDI .t1 .sp (.int64 460)⟩) :=
          fetchAtOff_c0Head 149 (by decide)
        have hf150 : fetchAtOff c0HeadImg 0x1e0 = some (4, ⟨.ADDI .t2 .tp (.int64 32)⟩) :=
          fetchAtOff_c0Head 150 (by decide)
        let rfU1 := rfP.set .t1 (kStkBase + 460#32)
        let rfU2 := rfU1.set .t2 (kStkBase + 64#32)
        have hEU : evalAluBlock c0HeadImg 0#32 2 0x1dc rfP =
            some (0x1e4, rfU2, [.fetch 0x1dc#32 4, .fetch 0x1e0#32 4]) := by
          have hi460 : (460 : Int64).toBitVec.setWidth 32 = 460#32 := by decide
          have hi32 : (32 : Int64).toBitVec.setWidth 32 = 32#32 := by decide
          have htp1' : rfU1.get .tp = kStkBase + 32#32 :=
            (RegFile.get_set_of_ne rfP (by decide) _).trans htpP
          have hadd : kStkBase + 32#32 + 32#32 = kStkBase + 64#32 := by decide
          simp only [evalAluBlock, c0HeadImg_size, show (0x1dc : Nat) < 520 by decide,
            show (0x1dc + 4 : Nat) < 520 by decide, ↓reduceIte, hf149, hf150, stepFlatOp,
            ConstExpr.interp!, hi460, hi32, hspP,
            show rfP.set .t1 (kStkBase + 460#32) = rfU1 from rfl, htp1', hadd, BitVec.zero_add,
            List.cons_append, List.nil_append, rfU2]
        refine kc_evalAlu_head (isC1 := false) hEU ?_
        have hf151 : fetchAtOff c0HeadImg 0x1e4 = some (4, ⟨.JAL .ra (.int64 344)⟩) :=
          fetchAtOff_c0Head 151 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf151 (by decide) ?_
        let rfJU := rfU2.set .ra (0#32 + BitVec.ofNat 32 0x1e4 + 4#32)
        rw [show (0#32 + BitVec.ofNat 32 0x1e4 + (344 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase false + 0x134#32 by decide]
        have hraU : rfJU.get .ra &&& ~~~1#32 = 0x01e8#32 := by
          dsimp only [rfJU]; rw [RegFile.get_set_same rfU2 (by decide)]; decide
        refine kc_unpackLanes_ct (isC1 := false) (lane0 := 0) (outIdx := 115) (count := 8)
          (by decide) (by decide) (by decide) (by decide)
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfP (by decide) _).trans hspP)))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfP (by decide) _).trans htpP)))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans (RegFile.get_set_same rfP (by decide)
              _)))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans (RegFile.get_set_same rfU1 (by decide)
            _))
          ((RegFile.get_set_of_ne rfU2 (by decide) _).trans
            ((RegFile.get_set_of_ne rfU1 (by decide) _).trans
              ((RegFile.get_set_of_ne rfP (by decide) _).trans hgpP)))
          (by dsimp only [rfJU] at hraU; rw [hraU]; decide) hbufP hdmP
          fun rfU stkU dmU ΔU hstkU hbufU _ hspU _ _ _ _ _ hsfU hdmU => ?_
        dsimp only [rfJU] at hraU
        rw [hraU, show (0x01e8#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1e8 by decide]
        -- `[152..156] 0x1e8..0x1f2`: `nop; jal saveSeedR; li a0, 16; sw a0, 16(sp); j kcFlushBase`
        have hf152 : fetchAtOff c0HeadImg 0x1e8 = some (4, ⟨.ADDI .x0 .x0 (.int64 0)⟩) :=
          fetchAtOff_c0Head 152 (by decide)
        have hENop : evalAluBlock c0HeadImg 0#32 1 0x1e8 rfU = some (0x1ec, rfU,
          [.fetch 0x1e8#32 4]) := by
          have hi0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := by decide
          simp only [evalAluBlock, c0HeadImg_size, show (0x1e8 : Nat) < 520 by decide, ↓reduceIte,
            hf152, stepFlatOp, ConstExpr.interp!, hi0, RegFile.get_x0, BitVec.zero_add,
            RegFile.set_x0, List.cons_append, List.nil_append]
        refine kc_evalAlu_head (isC1 := false) hENop ?_
        have hf153 : fetchAtOff c0HeadImg 0x1ec = some (2, ⟨.JAL .ra (.int64 292)⟩) :=
          fetchAtOff_c0Head 153 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf153 (by decide) ?_
        let rfJS := rfU.set .ra (0#32 + BitVec.ofNat 32 0x1ec + 2#32)
        rw [show (0#32 + BitVec.ofNat 32 0x1ec + (292 : Int64).toBitVec.setWidth 32 : BitVec 32) =
            kcAuxBase false + 0x108#32 by decide]
        have hraS : rfJS.get .ra &&& ~~~1#32 = 0x01ee#32 := by
          dsimp only [rfJS]; rw [RegFile.get_set_same rfU (by decide)]; decide
        refine saveSeedR_ct (kc_subImage_aux false) (by decide) (by decide) (by decide)
          (by rw [sharedRodataWords_len]; decide)
          ((RegFile.get_set_of_ne rfU (by decide) _).trans hspU) hbufU.stkLen
          (by dsimp only [rfJS] at hraS; rw [hraS]; decide) hdmU fun rfS dmS hpresS hdmS => ?_
        dsimp only [rfJS] at hraS
        rw [hraS, show (0x01ee#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 0x1ee by decide]
        let stkS := copyStkRange stkU 123 235 8
        have hlenS : stkS.length = 244 := by rw [copyStkRange_length, hbufU.stkLen]
        have hspS : rfS.get .sp = kStkBase :=
          (hpresS .sp (by decide) (by decide) (by decide) (by decide)).trans
            ((RegFile.get_set_of_ne rfU (by decide) _).trans hspU)
        have hf154 : fetchAtOff c0HeadImg 0x1ee = some (2, ⟨.ADDI .a0 .x0 (.int64 16)⟩) :=
          fetchAtOff_c0Head 154 (by decide)
        have hf155 : fetchAtOff c0HeadImg 0x1f0 = some (2, ⟨.SW .a0 ⟨.sp, .int64 16⟩⟩) :=
          fetchAtOff_c0Head 155 (by decide)
        let rfF := rfS.set .a0 16#32
        let stkF := stkS.set 4 16#32
        have hEF : evalAutoBlock c0HeadImg 0#32 kStkBase (kcRoBase false)
            (fun i _ => match i with | 1 => .stk 4 | _ => .none) 2 0 0x1ee rfS stkS
            sharedRodataWords = some (0x1f2, rfF, stkF,
              [.fetch 0x1ee#32 2, .fetch 0x1f0#32 2, .store (kStkBase + 16#32) .W32]) := by
          have hi16 : (16 : Int64).toBitVec.setWidth 32 = 16#32 := by decide
          have ha16 : (kStkBase + 16#32 == kStkBase + BitVec.ofNat 32 (4 * 4)) = true := by decide
          have hspF : rfF.get .sp = kStkBase := (RegFile.get_set_of_ne rfS (by decide) _).trans hspS
          have ha0F : rfF.get .a0 = 16#32 := RegFile.get_set_same rfS (by decide) _
          simp only [evalAutoBlock, c0HeadImg_size, show (0x1ee : Nat) < 520 by decide,
            show (0x1ee + 2 : Nat) < 520 by decide, show (4 : Nat) < 244 by decide,
            hf154, hf155, stepFlatOp, MemExpr.eval, ConstExpr.interp!, hi16, RegFile.get_x0,
            BitVec.zero_add, show rfS.set .a0 16#32 = rfF from rfl, hspF, ha0F, ha16, hlenS,
            ↓reduceIte, List.cons_append, List.nil_append, stkF]
        refine kc_evalAuto_head (isC1 := false) hlenS hdmS hEF fun dmF hdmF => ?_
        have hf156 : fetchAtOff c0HeadImg 0x1f2 = some (2, ⟨.JAL .x0 (.int64 382)⟩) :=
          fetchAtOff_c0Head 156 (by decide)
        refine stepSub_jal (kc_subImage_head false) (by decide) (kcHeadImg_fit false)
          (by simp [kcHeadImg, c0HeadImg_size]) hf156 (by decide) ?_
        rw [RegFile.set_x0, show (0#32 + BitVec.ofNat 32 0x1f2 +
            (382 : Int64).toBitVec.setWidth 32 : BitVec 32) = kcFlushBase false by decide]
        have hlenF : stkF.length = 244 := by simp [stkF, hlenS]
        have hgLen : gWords.length = 16 := laneWords_length ..
        have hpresF07 : ∀ k (hk : k = 0 ∨ k = 7),
            stkF.getD k 0#32 = stk[k]'(by rw [hlen]; rcases hk with rfl | rfl <;> decide) := by
          intro k hk
          have hkLt : k < 244 := by rcases hk with rfl | rfl <;> decide
          have hsetLen : (stkP.set 6 (rfJU.get .ra)).length = 244 := by
            rw [List.length_set, hbufP.stkLen]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; exact hkLt),
            Option.getD_some]
          dsimp only [stkF, stkS]
          rw [List.getElem_set_ne (by rcases hk with rfl | rfl <;> decide),
            copyStkRange_getElem_outside stkU 123 235 8 k (by rw [hbufU.stkLen]; exact hkLt)
              (Or.inl (by rcases hk with rfl | rfl <;> decide)),
            getElem_eq_of_eq hstkU,
            writeStkWords_getElem_outside _ 115 gWords k (by rw [hsetLen]; exact hkLt)
              (Or.inl (by rcases hk with rfl | rfl <;> decide)),
            List.getElem_set_ne (by rcases hk with rfl | rfl <;> decide),
            hpresP k hkLt (Or.inl ⟨by rcases hk with rfl | rfl <;> decide,
              by rcases hk with rfl | rfl <;> decide⟩)]
          dsimp only [stkH, stkX]
          rw [List.getElem_set_ne (by rcases hk with rfl | rfl <;> decide),
            List.getElem_set_ne (by rcases hk with rfl | rfl <;> decide),
            List.getElem_set_ne (by rcases hk with rfl | rfl <;> decide)]
          rcases hk with rfl | rfl
          · simpa [List.getD_eq_getElem?_getD, hlen1] using h01
          · simpa [List.getD_eq_getElem?_getD, hlen1] using h71
        refine .done _ ⟨rfF, stkF, dmF, _, rfl, rfl, ?_, hlenF,
          ⟨(RegFile.get_set_of_ne rfS (by decide) _).trans hspS,
           hpresF07 0 (Or.inl rfl),
           by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; decide),
                Option.getD_some]; simp [stkF],
           hpresF07 7 (Or.inr rfl),
           by apply List.ext_getElem
              · simp [hlenF, hgLen]
              · intro j hj1 hj2
                simp only [List.getElem_take, List.getElem_drop]
                dsimp only [stkF, stkS]
                rw [List.getElem_set_ne (by omega),
                  copyStkRange_getElem_outside stkU 123 235 8 (115 + j)
                    (by rw [hbufU.stkLen]; omega) (Or.inl (by omega)),
                  getElem_eq_of_eq hstkU]
                exact writeStkWords_getElem_inside _ 115 gWords j (by rw [hgLen]; omega)
                  (by rw [List.length_set, hbufP.stkLen, hgLen]; omega),
           fun j hj => by
             rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenF]; omega),
               Option.getD_some]
             dsimp only [stkF, stkS]
             rw [List.getElem_set_ne (by omega),
               copyStkRange_getElem_inside stkU 123 235 8 j (Or.inl (by decide))
                 (by rw [hbufU.stkLen]; omega) (by rw [hbufU.stkLen]; omega) hj,
               getElem_eq_of_eq hstkU,
               getElem_congr_idx (show 123 + j = 115 + (8 + j) by omega)]
             exact writeStkWords_getElem_inside _ 115 gWords (8 + j) (by rw [hgLen]; omega)
               (by rw [List.length_set, hbufP.stkLen, hgLen]; omega)⟩, hdmF⟩
        exact keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
          (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
            (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
              (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
                (keccakLeakSafe_append (keccakLeakSafe_append (keccakLeakSafe_append
                  (keccakLeakSafe_nil false)
                  (keccakLeakSafe_cons_off (by decide) <|
                    keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfX)
                (keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_other (by simp) (by simp) <|
                 keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfP)
                (keccakLeakSafe_cons_off (by decide) <|
                  keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false))) hsfU)
                (keccakLeakSafe_cons_off (by decide) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_of_auxCore (auxCoreLeakOk_saveSeedR (kcAuxBase false))))
                (keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_off (by decide) <|
                 keccakLeakSafe_cons_store (by decide) (by decide) (keccakLeakSafe_nil false)))
                (keccakLeakSafe_cons_off0 (by decide) <|
                  keccakLeakSafe_cons_other (by simp) (by simp) (keccakLeakSafe_nil false)))
  have htr := hPh1.trans hPh2
  simp only [List.append_nil] at htr
  refine ⟨c2, sh2, stk2, _, htr, hnt2, hnp2, hpc2, (hregs2 .sp (by decide)).trans hsp2, him2,
    hstk2, hlen2, ?_, ?_, ?_, hgOut2, fun j hj => ?_, hfif2.trans hfif1, hev2.trans hev1,
    hfev2.trans hfev1⟩
  · simpa [List.getD_eq_getElem?_getD, hlen2] using h02
  · simpa [List.getD_eq_getElem?_getD, hlen2] using h42
  · simpa [List.getD_eq_getElem?_getD, hlen2] using h72
  · have := hseed2 j hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen2]; omega),
      Option.getD_some] at this

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
