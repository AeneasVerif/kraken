/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384SubRawProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proofs for P-384 Field & Scalar Reduction (`P384FieldProof`)

Exact machine-code lifting directly over `P384SafeSteps` (zero panic, zero OOB, full
callee-saved register & separation-logic memory framing):
1. `fe_add_spec` & `fe_add_self_spec` (`0x6009_07f4`, 192 B stack = 48 words)
2. `fe_dbl_spec` (`0x6009_084e`, 192 B stack = 48 words)
3. `fe_sub_spec` (`0x6009_0896`, 192 B stack = 48 words)
4. `reduce_mod_n_spec` (`0x6009_0014`, 144 B stack = 36 words)
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 0. Frame Split/Merge & Modular Arithmetic Helpers -/

theorem frame28_split (spB : BitVec 32) (ws : Nat → BitVec 32)
    (hWrap : spB.toNat + 112 ≤ 2 ^ 32) :
    (P384Region.word spB 28 ws).asSep =
      (P384Region.word spB 13 ws).asSep ⋆
      ((P384Region.word (spB + 52#32) 13 (fun i => ws (13 + i))).asSep ⋆
      (P384Region.word (spB + 104#32) 2 (fun i => ws (26 + i))).asSep) := by
  have h1 := wordRegion_split_add spB 13 15 ws hWrap
  have h2 := wordRegion_split_add (spB + 52#32) 13 2 (fun i => ws (13 + i)) (by
    rw [bv32_add_toNat_of_le (by omega)]; omega)
  have hTail : (P384Region.word (spB + 104#32) 2 (fun i => ws (13 + (13 + i)))).asSep =
      (P384Region.word (spB + 104#32) 2 (fun i => ws (26 + i))).asSep :=
    wordRegion_congr (fun i _ => by congr 1; omega)
  change (P384Region.word spB (13 + 15) ws).asSep = _
  rw [h1, show BitVec.ofNat 32 (4 * 13) = 52#32 from rfl]
  change _ ⋆ (P384Region.word (spB + 52#32) (13 + 2) (fun i => ws (13 + i))).asSep = _
  rw [h2, show spB + 52#32 + BitVec.ofNat 32 (4 * 13) = spB + 104#32 by rw [BitVec.add_assoc]; rfl,
    hTail]

theorem frame28_merge_exists {sp : BitVec 32} {wsCal w1 w2 wSv : Nat → BitVec 32}
    {frame : Mem 32 → Prop} {dmem : Mem 32} (hGe : 192 ≤ sp.toNat)
    (hMem : dmem =⋆ stackSep (sp - 112#32) 20 wsCal ⋆
      ((P384Region.word (sp - 112#32) 13 w1).asSep ⋆
      ((P384Region.word (sp - 112#32 + 52#32) 13 w2).asSep ⋆
      ((P384Region.word (sp - 112#32 + 104#32) 2 wSv).asSep ⋆ frame)))) :
    ∃ wsSp', dmem =⋆ stackSep sp 48 wsSp' ⋆ frame := by
  let spB := sp - 112#32
  have hWrap : spB.toNat + 112 ≤ 2 ^ 32 := by
    have hSub : spB.toNat = sp.toNat - 112 := bv32_sub_toNat (by omega)
    have := sp.isLt; omega
  let wFr : Nat → BitVec 32 :=
    fun i => if i < 13 then w1 i else if i < 26 then w2 (i - 13) else wSv (i - 26)
  have hFr : (P384Region.word spB 13 w1).asSep ⋆
      ((P384Region.word (spB + 52#32) 13 w2).asSep ⋆
      (P384Region.word (spB + 104#32) 2 wSv).asSep) = (P384Region.word spB 28 wFr).asSep := by
    rw [frame28_split spB wFr hWrap]
    have hA : (P384Region.word spB 13 wFr).asSep = (P384Region.word spB 13 w1).asSep :=
      wordRegion_congr (fun i hi => by simp [wFr, hi])
    have hB : (P384Region.word (spB + 52#32) 13 (fun i => wFr (13 + i))).asSep =
        (P384Region.word (spB + 52#32) 13 w2).asSep :=
      wordRegion_congr (fun i hi => by
        simp [wFr, show ¬(13 + i < 13) by omega, show 13 + i < 26 by omega])
    have hC : (P384Region.word (spB + 104#32) 2 (fun i => wFr (26 + i))).asSep =
        (P384Region.word (spB + 104#32) 2 wSv).asSep :=
      wordRegion_congr (fun i _ => by
        simp [wFr, show ¬(26 + i < 13) by omega, show ¬(26 + i < 26) by omega])
    rw [hA, hB, hC]
  have hM' : dmem =⋆ stackSep spB 20 wsCal ⋆ ((P384Region.word spB 28 wFr).asSep ⋆ frame) := by
    rw [← hFr]; fperm
  exact stackSep_merge_exists (nCal := 20) (nFrame := 28) (by omega) hM'

theorem word13_of_fe12_word1 (base : BitVec 32) (x : Fe12) (w : BitVec 32)
    (hWrap : base.toNat + 52 ≤ 2 ^ 32) :
    fe12Sep base x ⋆ (P384Region.word (base + 48#32) 1 (fun _ => w)).asSep =
      (P384Region.word base 13 (fun i => if i < 12 then fe12Words x i else w)).asSep := by
  unfold fe12Sep
  have h := wordRegion_merge_add base 12 1 (fe12Words x) (fun _ => w) hWrap
  simpa using h

theorem rodata_pull_P : ∃ R : Mem 32 → Prop, P384RodataSep = fe12Sep RO_P P_FE ⋆ R :=
  ⟨_, by rw [p384RodataSep_split_all]; sep_perm⟩

theorem rodata_pull_N : ∃ R : Mem 32 → Prop, P384RodataSep = fe12Sep RO_N N_FE ⋆ R :=
  ⟨_, p384RodataSep_split_all⟩

private theorem fpAdd_of_addRaw {a b : Nat} (ha : a < p384) (hb : b < p384) :
    ((addRawSpec a b).2 ≠ 0 ∨ p384 ≤ (addRawSpec a b).1 →
      (subRawSpec (addRawSpec a b).1 p384).1 = fpAdd a b) ∧
    ((addRawSpec a b).2 = 0 ∧ (addRawSpec a b).1 < p384 →
      (addRawSpec a b).1 = fpAdd a b) := by
  have hpR := p384_lt_R384
  have hpPos := p384_pos
  obtain ⟨hsLt, hcLe, hSum⟩ := addRawSpec_eq (Nat.lt_trans ha hpR) (Nat.lt_trans hb hpR)
  dsimp only [addRawSpec] at hsLt hcLe hSum ⊢
  have hC01 : (a + b) / R384 = 0 ∨ (a + b) / R384 = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp hcLe
  constructor
  · intro hGe
    have hab : p384 ≤ a + b := by
      rcases hC01 with h0 | h1
      · rw [h0, Nat.zero_mul, Nat.add_zero] at hSum
        rcases hGe with hc | hps
        · exact absurd h0 hc
        · omega
      · rw [h1, Nat.one_mul] at hSum; omega
    have hFp : fpAdd a b = a + b - p384 := by
      unfold fpAdd
      rw [Nat.mod_eq_sub_mod hab, Nat.mod_eq_of_lt (by omega)]
    rw [hFp]; unfold subRawSpec
    rcases hC01 with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero] at hSum
      have hps : p384 ≤ (a + b) % R384 := by
        rcases hGe with hc | hps
        · exact absurd h0 hc
        · exact hps
      simp only [hps, ↓reduceIte]; omega
    · rw [h1, Nat.one_mul] at hSum
      have hsLtP : ¬(p384 ≤ (a + b) % R384) := by omega
      simp only [hsLtP, ↓reduceIte]; omega
  · rintro ⟨hc0, hsP⟩
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hSum
    unfold fpAdd; rw [← hSum, Nat.mod_eq_of_lt hsP, Nat.mod_mod]

theorem fpSub_of_subRaw {a b : Nat} (ha : a < p384) (hb : b < p384) :
    ((subRawSpec a b).2 = 0 → (subRawSpec a b).1 = fpSub a b) ∧
    ((subRawSpec a b).2 ≠ 0 → (addRawSpec (subRawSpec a b).1 p384).1 = fpSub a b) := by
  have hpR := p384_lt_R384
  unfold subRawSpec addRawSpec fpSub
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hle : b ≤ a
  · simp only [hle, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [show a + (p384 - b) = (a - b) + p384 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · simp only [hle, ↓reduceIte]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [show R384 + a - b + p384 = (a + (p384 - b)) + R384 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-! ## 1. `fe_add` (`0x6009_07f4`, 192 B stack = 48 words) -/

private noncomputable abbrev trFeAddPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x600907f4#32, 2, .ADDI .sp .sp (.int64 (-112))),
    (0x600907f6#32, 2, .SW .ra ⟨.sp, .int64 108⟩),
    (0x600907f8#32, 2, .SW .s0 ⟨.sp, .int64 104⟩),
    (0x600907fa#32, 2, .ADD .s0 .x0 .a0),
    (0x600907fc#32, 2, .ADD .a0 .x0 .sp) ]

private noncomputable abbrev trFeAddGe : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009080a#32, 4, .LUI .a1 (.int64 0x60091)),
    (0x6009080e#32, 4, .ADDI .a1 .a1 (.int64 0x154)),
    (0x60090812#32, 2, .ADD .a0 .x0 .sp) ]

private noncomputable abbrev trFeAddSub : List (BitVec 32 × Nat × Operation) :=
  [ (0x6009081e#32, 4, .LUI .a2 (.int64 0x60091)),
    (0x60090822#32, 4, .ADDI .a2 .a2 (.int64 0x154)),
    (0x60090826#32, 2, .ADDI .a0 .sp (.int64 52)),
    (0x60090828#32, 2, .ADD .a1 .x0 .sp) ]

private noncomputable abbrev trFeAddCopy : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090834#32, 4, .ADDI .a2 .x0 (.int64 48)),
    (0x60090838#32, 2, .ADD .a0 .x0 .s0) ]

private noncomputable abbrev trFeAddEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090842#32, 2, .LW .ra ⟨.sp, .int64 108⟩),
    (0x60090844#32, 2, .LW .s0 ⟨.sp, .int64 104⟩),
    (0x60090846#32, 2, .ADDI .sp .sp (.int64 112)) ]

private theorem chk_feAdd_pro : p384CheckTrace trFeAddPro := by decide +kernel
private theorem chk_feAdd_ge : p384CheckTrace trFeAddGe := by decide +kernel
private theorem chk_feAdd_sub : p384CheckTrace trFeAddSub := by decide +kernel
private theorem chk_feAdd_copy : p384CheckTrace trFeAddCopy := by decide +kernel
private theorem chk_feAdd_epi : p384CheckTrace trFeAddEpi := by decide +kernel

private theorem fe_add_finish {st0 stC : MachineState 32} {ra sp pOut pSrc : BitVec 32}
    {old resFe : Fe12} {wsCC w1C w2C wSv : Nat → BitVec 32} {inSep frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hWSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s0) (hWSv1 : wSv 1 = ra)
    (hPcC : stC.pc = p384Pc64 0x60090834#32)
    (hCalC : p384CalleeOfRf stC.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := sp - 112#32, s0 := pOut })
    (hA1C : stC.data.regs.get .a1 = pSrc)
    (hSrcWrap : pSrc.toNat + 48 ≤ 2 ^ 32)
    (hSrcCase :
      (pSrc = sp - 112#32 ∧ (P384Region.word (sp - 112#32) 13 w1C).asSep =
        fe12Sep (sp - 112#32) resFe ⋆
        (P384Region.word ((sp - 112#32) + 48#32) 1 (fun _ => w1C 12)).asSep) ∨
      (pSrc = (sp - 112#32) + 52#32 ∧ (P384Region.word ((sp - 112#32) + 52#32) 13 w2C).asSep =
        fe12Sep ((sp - 112#32) + 52#32) resFe ⋆
        (P384Region.word ((sp - 112#32) + 100#32) 1 (fun _ => w2C 12)).asSep))
    (hMemC : stC.data.dmem =⋆ stackSep (sp - 112#32) 20 wsCC ⋆
      ((P384Region.word (sp - 112#32) 13 w1C).asSep ⋆
      ((P384Region.word ((sp - 112#32) + 52#32) 13 w2C).asSep ⋆
      ((P384Region.word ((sp - 112#32) + 104#32) 2 wSv).asSep ⋆
      (fe12Sep pOut old ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame))))))) :
    ∃ nF stF wsSp', P384SafeSteps nF stC stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut resFe ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame))) := by
  let spB : BitVec 32 := sp - 112#32
  have hSpB : spB + 112#32 = sp := BitVec.sub_add_cancel sp 112#32
  have hSpBToNat : spB.toNat = sp.toNat - 112 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 112 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd8 : (spB + 104#32) + 8#32 = sp := by
    rw [BitVec.add_assoc, show (104#32 : BitVec 32) + 8#32 = 112#32 from rfl, hSpB]
  have hSvSub104 : (spB + 104#32) + (-104#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  obtain ⟨regsD, stDa, hPDa, hPcDa, hRegsDa, hOutDa, hDmemDa⟩ :=
    p384Trace_pure_checkpoint chk_feAdd_copy hPcC
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
      (0#32 + stC.data.regs.X8, stC.data.regs.X11, 0#32 + 48#32,
        p384CalleeOfRf stC.data.regs) rfl
  obtain ⟨stD, hCallCp, hPcD, hRaD, hRegsDb, hDmemDb⟩ :=
    p384Step_call_at 0x6009083a#32 PC_MEMCPY 1 (-2008) hPcDa
  have hCalD : p384CalleeOfRf stD.data.regs = { c0 with sp := spB, s0 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegsDb)]
    have h : p384CalleeOfSym regsD = p384CalleeOfRf stC.data.regs :=
      congrArg (fun x => x.2.2.2) hOutDa
    unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
    rw [hRegsDa .sp, hRegsDa .gp, hRegsDa .tp, hRegsDa .s0, hRegsDa .s1, hRegsDa .s2,
        hRegsDa .s3, hRegsDa .s4, hRegsDa .s5, hRegsDa .s6, hRegsDa .s7, hRegsDa .s8,
        hRegsDa .s9, hRegsDa .s10, hRegsDa .s11, h, hCalC]
  have hA0_D : stD.data.regs.get .a0 = pOut := by
    have h := (hRegsDb .a0 (by decide)).trans ((hRegsDa .a0).trans (congrArg Prod.fst hOutDa))
    have hs0 : stC.data.regs.X8 = pOut := congrArg P384Callee.s0 hCalC
    simpa [hs0] using h
  have hA1_D : stD.data.regs.get .a1 = pSrc := by
    have h := (hRegsDb .a1 (by decide)).trans
      ((hRegsDa .a1).trans (congrArg (fun x => x.2.1) hOutDa))
    have ha1 : stC.data.regs.X11 = pSrc := hA1C
    simpa [ha1] using h
  have hA2_D : stD.data.regs.get .a2 = 48#32 := by
    simpa using (hRegsDb .a2 (by decide)).trans ((hRegsDa .a2).trans
      (congrArg (fun x => x.2.2.1) hOutDa))
  have hCpDone : ∃ nCp stE, P384SafeSteps nCp stD stE ∧
      stE.pc = p384Pc64 0x60090842#32 ∧ P384AbiPreserved stD.data.regs stE.data.regs ∧
      stE.data.dmem =⋆ stackSep spB 20 wsCC ⋆
        ((P384Region.word spB 13 w1C).asSep ⋆
        ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
        ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
        (fe12Sep pOut resFe ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))) := by
    rcases hSrcCase with ⟨rfl, hSp1⟩ | ⟨rfl, hSp2⟩
    · have hMemD : stD.data.dmem =⋆ fe12Sep pOut old ⋆ (fe12Sep spB resFe ⋆
          (stackSep spB 20 wsCC ⋆ ((P384Region.word (spB + 48#32) 1 (fun _ => w1C 12)).asSep ⋆
          ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
          ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
          (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame))))))) := by
        rw [hDmemDb, hDmemDa]; rw [hSp1] at hMemC; fperm
      obtain ⟨nCp, stE, hCp, hPcE, _, _, hAbiE, hMemE⟩ :=
        memcpy_fe12_spec hPcD hRaD (by decide) hA0_D hA1_D hA2_D hOutWrap hSrcWrap hMemD
      refine ⟨nCp, stE, hCp, hPcE, hAbiE, ?_⟩
      rw [hSp1]; fperm
    · have hMemD : stD.data.dmem =⋆ fe12Sep pOut old ⋆ (fe12Sep (spB + 52#32) resFe ⋆
          (stackSep spB 20 wsCC ⋆ ((P384Region.word spB 13 w1C).asSep ⋆
          ((P384Region.word (spB + 100#32) 1 (fun _ => w2C 12)).asSep ⋆
          ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
          (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame))))))) := by
        rw [hDmemDb, hDmemDa]; rw [hSp2] at hMemC; fperm
      obtain ⟨nCp, stE, hCp, hPcE, _, _, hAbiE, hMemE⟩ :=
        memcpy_fe12_spec hPcD hRaD (by decide) hA0_D hA1_D hA2_D hOutWrap hSrcWrap hMemD
      refine ⟨nCp, stE, hCp, hPcE, hAbiE, ?_⟩
      rw [hSp2]; fperm
  obtain ⟨nCp, stE, hCp, hPcE, hAbiE, hMemE⟩ := hCpDone
  have hCalE : p384CalleeOfRf stE.data.regs = { c0 with sp := spB, s0 := pOut } :=
    (p384CalleeOfRf_eq_of_abi hAbiE).trans hCalD
  let frEpi : Mem 32 → Prop :=
    stackSep spB 20 wsCC ⋆
    ((P384Region.word spB 13 w1C).asSep ⋆
    ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
    (fe12Sep pOut resFe ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))
  have hMemE' : stE.data.dmem =⋆ (P384Region.word (spB + 104#32) 2 wSv).asSep ⋆ frEpi := by
    dsimp only [frEpi]; fperm
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 104#32) 2 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 104#32) (-104#32))
  have hSpE : stE.data.regs.get .sp = spB := congrArg P384Callee.sp hCalE
  have hME : (⟨0x60090842#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 104#32) (-104#32)) rfl
      (by rw [hSpE]; exact hSvSub104.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 26) (n := 2) (m := 28) hSpBAl hSpBWrap
        (by decide)) hMemE'⟩
  obtain ⟨regsF, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_feAdd_epi hME
      (fun regs _ => ((regs.get .ra).eval, p384CalleeOfSym regs))
      (wSv 1, { p384CalleeOfRf stE.data.regs with sp := (spB + 104#32) + 8#32, s0 := wSv 0 }) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    ((hAgF .ra).1.trans (congrArg Prod.fst hOutF)).trans hWSv1
  have hCalF : p384CalleeOfRf stF.data.regs = c0 := by
    have hS : p384CalleeOfSym regsF =
        { p384CalleeOfRf stE.data.regs with sp := (spB + 104#32) + 8#32, s0 := wSv 0 } :=
      congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hS, hCalE, hSvAdd8, hWSv0]
    dsimp only [c0, p384CalleeOfRf]; rw [hSp]
  have hRet := p384Step_ret_at 0x60090848#32 2 hPcF hRaF hRaAl
  have hMemF' : stF.data.dmem =⋆ stackSep spB 20 wsCC ⋆
      ((P384Region.word spB 13 w1C).asSep ⋆
      ((P384Region.word (spB + 52#32) 13 w2C).asSep ⋆
      ((P384Region.word (spB + 104#32) 2 wSvF).asSep ⋆
      (fe12Sep pOut resFe ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))) := by
    dsimp only [frEpi] at hMemF; fperm
  obtain ⟨wsSp', hMerged⟩ := frame28_merge_exists hSpGe hMemF'
  exact ⟨2 + 2 + nCp + 3 + 1, _, wsSp',
    (((hPDa.trans hCallCp).trans hCp).trans hPF).trans hRet,
    rfl, hRaF, p384AbiPreserved_of_calleeEq hCalF, hMerged⟩

private theorem fe_add_gen {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {inSep frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hAddCall : ∀ (st : MachineState 32) (spC pB1 : BitVec 32) (wsC wsB1 : Nat → BitVec 32)
        (fr : Mem 32 → Prop),
        st.pc = p384Pc64 PC_ADD_RAW →
        st.data.regs.get .ra = 0x60090806#32 →
        st.data.regs.get .sp = spC → spC.toNat % 4 = 0 → 80 ≤ spC.toNat →
        st.data.regs.get .a0 = pB1 → pB1.toNat % 4 = 0 → pB1.toNat + 52 ≤ 2 ^ 32 →
        st.data.regs.get .a1 = pA → st.data.regs.get .a2 = pB →
        (st.data.dmem =⋆ stackSep spC 20 wsC ⋆
          ((P384Region.word pB1 13 wsB1).asSep ⋆ (inSep ⋆ fr))) →
        ∃ steps st' wsC', P384SafeSteps steps st st' ∧
          st'.pc = p384Pc64 0x60090806#32 ∧
          P384AbiPreserved st.data.regs st'.data.regs ∧
          st'.data.dmem =⋆ stackSep spC 20 wsC' ⋆
            (fe12Sep pB1 (fe12OfNat (addRawSpec (fe12Val a) (fe12Val b)).1) ⋆
            ((P384Region.word (pB1 + 48#32) 1
                (fun _ => BitVec.ofNat 32 (addRawSpec (fe12Val a) (fe12Val b)).2)).asSep ⋆
            (inSep ⋆ fr))))
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) ⋆
        (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame))) := by
  let spB : BitVec 32 := sp - 112#32
  have hSpB : spB + 112#32 = sp := BitVec.sub_add_cancel sp 112#32
  have hSpBToNat : spB.toNat = sp.toNat - 112 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 112 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hB2Al : (spB + 52#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hB2Wrap : (spB + 52#32).toNat + 52 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hSvAdd8 : (spB + 104#32) + 8#32 = sp := by
    rw [BitVec.add_assoc, show (104#32 : BitVec 32) + 8#32 = 112#32 from rfl, hSpB]
  have hSvSub104 : (spB + 104#32) + (-104#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]; simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit : stackSep sp 48 wsSp =
      stackSep spB 20 wsSp ⋆
      ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
      ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
      (P384Region.word (spB + 104#32) 2 (fun i => wsSp (46 + i))).asSep)) := by
    change stackSep sp (20 + 28) wsSp = _
    rw [stackSep_split sp 20 28 wsSp (by omega), show BitVec.ofNat 32 (4 * 28) = 112#32 from rfl,
      frame28_split spB _ hSpBWrap]
    have h2 : (P384Region.word (spB + 52#32) 13 (fun i => wsSp (20 + (13 + i)))).asSep =
        (P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep :=
      wordRegion_congr (fun i _ => by congr 1; omega)
    have h3 : (P384Region.word (spB + 104#32) 2 (fun i => wsSp (20 + (26 + i)))).asSep =
        (P384Region.word (spB + 104#32) 2 (fun i => wsSp (46 + i))).asSep :=
      wordRegion_congr (fun i _ => by congr 1; omega)
    rw [h2, h3]
  rw [hSpSplit] at hMem
  let frPro : Mem 32 → Prop :=
    stackSep spB 20 wsSp ⋆
    ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
    ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
    (fe12Sep pOut old ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))
  have hMem0 : st0.data.dmem =⋆
      (P384Region.word (spB + 104#32) 2 (fun i => wsSp (46 + i))).asSep ⋆ frPro := by
    dsimp only [frPro]; fperm
  let m0 : P384Mem := { P384Mem.empty with r0 := .word (spB + 104#32) 2 (fun i => wsSp (46 + i)) }
  let cr0 := ((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 104#32) 8#32)).set
    .ra (.val ra)).set .a0 (.val pOut)).set .a1 (.val pA) |>.set .a2 (.val pB)
  have hM0 : (⟨PC_FE_ADD, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc,
      p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
        (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 104#32) 8#32) rfl (by rw [hSp]; exact hSvAdd8.symm))
        .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0)
        .a1 (.val pA) trivial hA1) .a2 (.val pB) trivial hA2,
      p384Mem1_matches (bv32_word_valid_of_off (off := 26) (n := 2) (m := 28) hSpBAl hSpBWrap
        (by decide)) hMem0⟩
  let spM104 : BitVec 32 := (spB + 104#32) + (-104#32 : BitVec 32)
  let c1Raw : P384Callee := { c0 with sp := spM104, s0 := 0#32 + pOut }
  obtain ⟨regs1, wSv, st1a, hP1a, hPc1a, hAg1, hMem1a, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_feAdd_pro hM0
      (fun regs w => (w 0, w 1, (regs.get .a0).eval, (regs.get .a1).eval,
        (regs.get .a2).eval, p384CalleeOfSym regs))
      (c0.s0, ra, (spB + 104#32) + ((-104#32 : BitVec 32) + 0#32), pA, pB, c1Raw) rfl
  have hWSv0 : wSv 0 = c0.s0 := congrArg Prod.fst hOut1
  have hWSv1 : wSv 1 = ra := congrArg (fun x => x.2.1) hOut1
  have hA0_1a : (regs1.get .a0).eval = spB := by
    have h := congrArg (fun x => x.2.2.1) hOut1
    rw [BitVec.add_zero, hSvSub104] at h; exact h
  have hA1_1a : (regs1.get .a1).eval = pA := congrArg (fun x => x.2.2.2.1) hOut1
  have hA2_1a : (regs1.get .a2).eval = pB := congrArg (fun x => x.2.2.2.2.1) hOut1
  have hCal1Eq : p384CalleeOfSym regs1 = c1Raw := congrArg (fun x => x.2.2.2.2.2) hOut1
  obtain ⟨st1, hCallAdd, hPc1, hRa1, hRegs1a, hDmem1a⟩ :=
    p384Step_call_at 0x600907fe#32 PC_ADD_RAW 0 0x308 hPc1a
  have hP1 := hP1a.trans hCallAdd
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pOut } := by
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs1a),
      p384CalleeOfRf_eq_of_agree hAg1, hCal1Eq]
    dsimp only [c1Raw, spM104]; rw [hSvSub104]; simp
  have hMem1' : st1.data.dmem =⋆ stackSep spB 20 wsSp ⋆
      ((P384Region.word spB 13 (fun i => wsSp (20 + i))).asSep ⋆
      (inSep ⋆ ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
      ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
      (fe12Sep pOut old ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))) := by
    rw [hDmem1a]; dsimp only [frPro] at hMem1a; fperm
  obtain ⟨nAdd, st2, wsC2, hAdd, hPc2, hAbi2, hMem2⟩ :=
    hAddCall st1 spB spB wsSp (fun i => wsSp (20 + i)) _ hPc1 hRa1
      (congrArg P384Callee.sp hCal1) hSpBAl (by omega)
      ((hRegs1a .a0 (by decide)).trans ((hAg1 .a0).1.trans hA0_1a)) hSpBAl (by omega)
      ((hRegs1a .a1 (by decide)).trans ((hAg1 .a1).1.trans hA1_1a))
      ((hRegs1a .a2 (by decide)).trans ((hAg1 .a2).1.trans hA2_1a)) hMem1'
  have hCal2 : p384CalleeOfRf st2.data.regs = { c0 with sp := spB, s0 := pOut } :=
    (p384CalleeOfRf_eq_of_abi hAbi2).trans hCal1
  let sumFe := fe12OfNat (addRawSpec (fe12Val a) (fe12Val b)).1
  let carryBv : BitVec 32 := BitVec.ofNat 32 (addRawSpec (fe12Val a) (fe12Val b)).2
  let frCarry : Mem 32 → Prop :=
    stackSep spB 20 wsC2 ⋆ (fe12Sep spB sumFe ⋆
    (inSep ⋆ ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
    ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
    (fe12Sep pOut old ⋆ (fe12Sep RO_P P_FE ⋆ frame))))))
  have hMem2C : st2.data.dmem =⋆
      (P384Region.word (spB + 48#32) 1 (fun _ => carryBv)).asSep ⋆ frCarry := by
    dsimp only [frCarry, sumFe, carryBv]; fperm
  let m2 : P384Mem := { P384Mem.empty with r0 := .word (spB + 48#32) 1 (fun _ => carryBv) }
  have hSpPtr48 : (spB + 48#32) + (-48#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let cr2 := (CryptoRegsV2.ofRegFile st2.data.regs).set .sp (.ptr 0 (spB + 48#32) (-48#32))
  have hSp2 : st2.data.regs.get .sp = spB := congrArg P384Callee.sp hCal2
  have hM2 : (⟨0x60090806#32, cr2, m2⟩ : P384SymState).Matches frCarry st2 :=
    ⟨hPc2, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m2 st2.data.regs)
      .sp (.ptr 0 (spB + 48#32) (-48#32)) rfl
      (by rw [hSp2]; exact hSpPtr48.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 12) (n := 1) (m := 28) hSpBAl hSpBWrap
        (by decide)) hMem2C⟩
  have hLwCar : p384SymStep ⟨0x60090806#32, cr2, m2⟩ =
      some ⟨0x60090808#32, cr2.set .a0 (.val carryBv), m2⟩ := by
    rw [p384SymStep_at 0x60090806#32 2 (.LW .a0 ⟨.sp, .int64 48⟩)]
    simp [cr2, m2, p384SymOp, p384SymAlu, p384SymMem, CryptoRegsV2.get_set, P384Mem.get]
  obtain ⟨st3, hP3, hM3⟩ := p384SymStep_sound hM2 hLwCar
  have hA0_3 : st3.data.regs.get .a0 = carryBv := by
    simpa [CryptoRegsV2.get_set, RVal.eval] using (hM3.2.1 .a0).1
  have hCal3 : p384CalleeOfRf st3.data.regs = { c0 with sp := spB, s0 := pOut } := by
    rw [← hCal2, p384CalleeOfRf_eq_of_agree hM3.2.1]
    have hSp3 : ((cr2.set .a0 (.val carryBv)).get .sp).eval = spB := by
      rw [CryptoRegsV2.get_set]
      simp only [ne_eq, reduceCtorEq, false_and, ↓reduceIte, cr2, CryptoRegsV2.get_set,
        not_false_eq_true, and_self, RVal.eval, hSpPtr48]
    have hOth : ∀ r : Reg, r ≠ .sp → r ≠ .a0 →
        ((cr2.set .a0 (.val carryBv)).get r).eval = st2.data.regs.get r := fun r h1 h2 => by
      simp [cr2, CryptoRegsV2.get_set, Ne.symm h1, Ne.symm h2, p384Get_ofRegFile, RVal.eval]
    unfold p384CalleeOfSym p384CalleeOfRf
    rw [hSp3, hSp2,
        hOth .gp (by decide) (by decide), hOth .tp (by decide) (by decide),
        hOth .s0 (by decide) (by decide), hOth .s1 (by decide) (by decide),
        hOth .s2 (by decide) (by decide), hOth .s3 (by decide) (by decide),
        hOth .s4 (by decide) (by decide), hOth .s5 (by decide) (by decide),
        hOth .s6 (by decide) (by decide), hOth .s7 (by decide) (by decide),
        hOth .s8 (by decide) (by decide), hOth .s9 (by decide) (by decide),
        hOth .s10 (by decide) (by decide), hOth .s11 (by decide) (by decide)]
  have hMem3 : st3.data.dmem =⋆
      (P384Region.word (spB + 48#32) 1 (fun _ => carryBv)).asSep ⋆ frCarry :=
    p384Mem1_unmatch hM3.2.2
  have hFinish := fun stC wsCC w1C w2C resFe pSrc hPcC hCalC hA1C hSrcWrap hSrcCase hMemC =>
    fe_add_finish (st0 := st0) (stC := stC) (ra := ra) (sp := sp) (pOut := pOut) (pSrc := pSrc)
      (old := old) (resFe := resFe) (wsCC := wsCC) (w1C := w1C) (w2C := w2C) (wSv := wSv)
      (inSep := inSep) (frame := frame) hSp hSpAl hSpGe hRaAl hOutWrap hWSv0 hWSv1
      hPcC hCalC hA1C hSrcWrap hSrcCase hMemC
  have hSubBranch : ∀ (stS : MachineState 32),
      stS.pc = p384Pc64 0x6009081e#32 →
      p384CalleeOfRf stS.data.regs = { c0 with sp := spB, s0 := pOut } →
      ((addRawSpec (fe12Val a) (fe12Val b)).2 ≠ 0 ∨
        p384 ≤ (addRawSpec (fe12Val a) (fe12Val b)).1) →
      (stS.data.dmem =⋆ (P384Region.word (spB + 48#32) 1 (fun _ => carryBv)).asSep ⋆ frCarry) →
      ∃ nS stF wsSp', P384SafeSteps nS stS stF ∧
        stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
        stF.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
          (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) ⋆
          (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame))) := by
    intro stS hPcS hCalS hCond hMemS
    obtain ⟨regs4, st4a, hP4a, hPc4a, hRegs4a, hOut4a, hDmem4a⟩ :=
      p384Trace_pure_checkpoint chk_feAdd_sub hPcS
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, p384CalleeOfSym r))
        (stS.data.regs.X2 + 52#32, 0#32 + stS.data.regs.X2, RO_P,
          p384CalleeOfRf stS.data.regs) rfl
    obtain ⟨st4, hCallSub, hPc4, hRa4, hRegs4b, hDmem4b⟩ :=
      p384Step_call_at 0x6009082a#32 PC_SUB_RAW 0 0x36c hPc4a
    have hCal4 : p384CalleeOfRf st4.data.regs = { c0 with sp := spB, s0 := pOut } := by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegs4b)]
      have h : p384CalleeOfSym regs4 = p384CalleeOfRf stS.data.regs :=
        congrArg (fun x => x.2.2.2) hOut4a
      unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
      rw [hRegs4a .sp, hRegs4a .gp, hRegs4a .tp, hRegs4a .s0, hRegs4a .s1, hRegs4a .s2,
          hRegs4a .s3, hRegs4a .s4, hRegs4a .s5, hRegs4a .s6, hRegs4a .s7, hRegs4a .s8,
          hRegs4a .s9, hRegs4a .s10, hRegs4a .s11, h, hCalS]
    have hSpS : stS.data.regs.X2 = spB := congrArg P384Callee.sp hCalS
    have hA0_4 : st4.data.regs.get .a0 = spB + 52#32 := by
      simpa [hSpS] using
        (hRegs4b .a0 (by decide)).trans ((hRegs4a .a0).trans (congrArg Prod.fst hOut4a))
    have hA1_4 : st4.data.regs.get .a1 = spB := by
      simpa [hSpS] using (hRegs4b .a1 (by decide)).trans ((hRegs4a .a1).trans
        (congrArg (fun x => x.2.1) hOut4a))
    have hA2_4 : st4.data.regs.get .a2 = RO_P :=
      (hRegs4b .a2 (by decide)).trans ((hRegs4a .a2).trans (congrArg (fun x => x.2.2.1) hOut4a))
    dsimp only [frCarry] at hMemS
    have hMem4' : st4.data.dmem =⋆ stackSep spB 20 wsC2 ⋆
        ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
        (fe12Sep spB sumFe ⋆ (fe12Sep RO_P P_FE ⋆
        ((P384Region.word (spB + 48#32) 1 (fun _ => carryBv)).asSep ⋆
        (inSep ⋆ ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
        (fe12Sep pOut old ⋆ frame))))))) := by
      rw [hDmem4b, hDmem4a]; fperm
    have hSp4 : st4.data.regs.get .sp = spB := congrArg P384Callee.sp hCal4
    obtain ⟨nSub, st5, wsC5, hSub, hPc5, _, hAbi5, hMem5⟩ :=
      sub_raw_spec hPc4 hRa4 (by decide) hSp4 hSpBAl (by omega)
        hA0_4 hA1_4 hA2_4 hB2Al hB2Wrap hSpBAl (by omega) (by decide) (by decide) hMem4'
    have hCal5 : p384CalleeOfRf st5.data.regs = { c0 with sp := spB, s0 := pOut } :=
      (p384CalleeOfRf_eq_of_abi hAbi5).trans hCal4
    obtain ⟨regs6, st6, hP6, hPc6, hRegs6, hOut6, hDmem6⟩ :=
      p384Trace_pure_checkpoint
        (tr := [(0x60090832#32, 2, .ADDI .a1 .sp (.int64 52))]) (by decide +kernel) hPc5
        (fun r => ((r.get .a1).eval, p384CalleeOfSym r))
        (st5.data.regs.X2 + 52#32, p384CalleeOfRf st5.data.regs) rfl
    have hA1_6 : st6.data.regs.get .a1 = spB + 52#32 := by
      have hsp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
      simpa [hsp5] using (hRegs6 .a1).trans (congrArg Prod.fst hOut6)
    have hCal6 : p384CalleeOfRf st6.data.regs = { c0 with sp := spB, s0 := pOut } := by
      have h : p384CalleeOfSym regs6 = p384CalleeOfRf st5.data.regs := congrArg Prod.snd hOut6
      unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
      rw [hRegs6 .sp, hRegs6 .gp, hRegs6 .tp, hRegs6 .s0, hRegs6 .s1, hRegs6 .s2,
          hRegs6 .s3, hRegs6 .s4, hRegs6 .s5, hRegs6 .s6, hRegs6 .s7, hRegs6 .s8,
          hRegs6 .s9, hRegs6 .s10, hRegs6 .s11, h, hCal5]
    have hResEq : fe12OfNat (subRawSpec (fe12Val sumFe) (fe12Val P_FE)).1 =
        fe12OfNat (fpAdd (fe12Val a) (fe12Val b)) := by
      have hSumV : fe12Val sumFe = (addRawSpec (fe12Val a) (fe12Val b)).1 :=
        fe12Val_fe12OfNat_of_lt (Nat.mod_lt _ R384_pos)
      rw [hSumV, fe12Val_P, (fpAdd_of_addRaw hALt hBLt).1 hCond]
    let w1F : Nat → BitVec 32 := fun i => if i < 12 then fe12Words sumFe i else carryBv
    let borBv := BitVec.ofNat 32 (subRawSpec (fe12Val sumFe) (fe12Val P_FE)).2
    let w2F : Nat → BitVec 32 := fun i =>
      if i < 12 then fe12Words (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) i else borBv
    have hW1Eq := word13_of_fe12_word1 spB sumFe carryBv (by omega)
    have hW2Eq := word13_of_fe12_word1 (spB + 52#32)
      (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) borBv hB2Wrap
    have hAdd100 : (spB + 52#32) + 48#32 = spB + 100#32 := by rw [BitVec.add_assoc]; rfl
    rw [hAdd100] at hW2Eq hMem5
    rw [hResEq] at hMem5
    have hMem6 : st6.data.dmem =⋆ stackSep spB 20 wsC5 ⋆
        ((P384Region.word spB 13 w1F).asSep ⋆
        ((P384Region.word (spB + 52#32) 13 w2F).asSep ⋆
        ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
        (fe12Sep pOut old ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))) := by
      rw [hDmem6, ← hW1Eq, ← hW2Eq]; fperm
    obtain ⟨nF, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hFinish st6 wsC5 w1F w2F (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) (spB + 52#32)
        hPc6 hCal6 hA1_6 (by omega) (Or.inr ⟨rfl, by
          have h12 : w2F 12 = borBv := rfl
          simpa [h12] using hW2Eq.symm⟩) hMem6
    exact ⟨4 + 2 + nSub + 1 + nF, stF, wsSp',
      (((hP4a.trans hCallSub).trans hSub).trans hP6).trans hF, hPcF, hRaF, hAbiF, hMemF⟩
  have hBrCar := p384Step_bne_at 0x60090808#32 2 .a0 .x0 22 hM3.1
  rw [hA0_3, RegFile.get_x0] at hBrCar
  have hCarLt : (addRawSpec (fe12Val a) (fe12Val b)).2 < 2 ^ 32 := by
    have h := (addRawSpec_eq (fe12Val_lt a) (fe12Val_lt b)).2.1
    dsimp only [addRawSpec] at h ⊢; omega
  rw [bv32_ofNat_ne_zero_iff hCarLt] at hBrCar
  by_cases hC0 : (addRawSpec (fe12Val a) (fe12Val b)).2 = 0
  · simp only [hC0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hBrCar
    obtain ⟨regsG, stGa, hPGa, hPcGa, hRegsGa, hOutGa, hDmemGa⟩ :=
      p384Trace_pure_checkpoint chk_feAdd_ge
        (show (⟨st3.data, p384Pc64 0x6009080a#32⟩ : MachineState 32).pc =
          p384Pc64 0x6009080a#32 from rfl)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
        (0#32 + st3.data.regs.X2, RO_P, p384CalleeOfRf st3.data.regs) rfl
    obtain ⟨stG, hCallGe, hPcG, hRaG, hRegsGb, hDmemGb⟩ :=
      p384Step_call_at 0x60090814#32 PC_GE 0 (-0x44) hPcGa
    have hCalG : p384CalleeOfRf stG.data.regs = { c0 with sp := spB, s0 := pOut } := by
      rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hRegsGb)]
      have h : p384CalleeOfSym regsG = p384CalleeOfRf st3.data.regs :=
        congrArg (fun x => x.2.2) hOutGa
      unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
      rw [hRegsGa .sp, hRegsGa .gp, hRegsGa .tp, hRegsGa .s0, hRegsGa .s1, hRegsGa .s2,
          hRegsGa .s3, hRegsGa .s4, hRegsGa .s5, hRegsGa .s6, hRegsGa .s7, hRegsGa .s8,
          hRegsGa .s9, hRegsGa .s10, hRegsGa .s11, h, hCal3]
    have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
    have hA0_G : stG.data.regs.get .a0 = spB := by
      simpa [hSp3] using
        (hRegsGb .a0 (by decide)).trans ((hRegsGa .a0).trans (congrArg Prod.fst hOutGa))
    have hA1_G : stG.data.regs.get .a1 = RO_P :=
      (hRegsGb .a1 (by decide)).trans ((hRegsGa .a1).trans (congrArg (fun x => x.2.1) hOutGa))
    have hMemG' : stG.data.dmem =⋆ fe12Sep spB sumFe ⋆ (fe12Sep RO_P P_FE ⋆
        ((P384Region.word (spB + 48#32) 1 (fun _ => carryBv)).asSep ⋆
        (stackSep spB 20 wsC2 ⋆ (inSep ⋆
        ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
        ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆ (fe12Sep pOut old ⋆
        frame))))))) := by
      rw [hDmemGb, hDmemGa]; dsimp only [frCarry] at hMem3; fperm
    obtain ⟨nGe, stH, hGe, hPcH, _, hA0_H, hAbiH, hMemH⟩ :=
      ge_spec hPcG hRaG (by decide) hA0_G hA1_G hSpBAl (by omega) (by decide) (by decide) hMemG'
    have hCalH : p384CalleeOfRf stH.data.regs = { c0 with sp := spB, s0 := pOut } :=
      (p384CalleeOfRf_eq_of_abi hAbiH).trans hCalG
    have hMemH' : stH.data.dmem =⋆
        (P384Region.word (spB + 48#32) 1 (fun _ => carryBv)).asSep ⋆ frCarry := by
      dsimp only [frCarry]; fperm
    have hSumV : fe12Val sumFe = (addRawSpec (fe12Val a) (fe12Val b)).1 :=
      fe12Val_fe12OfNat_of_lt (Nat.mod_lt _ R384_pos)
    rw [hSumV, fe12Val_P] at hA0_H
    have hBrGe := p384Step_beq_at 0x6009081c#32 2 .a0 .x0 46 hPcH
    rw [hA0_H, RegFile.get_x0] at hBrGe
    by_cases hGeP : p384 ≤ (addRawSpec (fe12Val a) (fe12Val b)).1
    · simp only [hGeP, ↓reduceIte, show (1#32 == 0#32) = false by decide] at hBrGe
      obtain ⟨nS, stF, wsSp', hS, hPcF, hRaF, hAbiF, hMemF⟩ :=
        hSubBranch ⟨stH.data, p384Pc64 0x6009081e#32⟩ rfl hCalH (Or.inr hGeP) hMemH'
      exact ⟨5 + 2 + nAdd + 1 + 1 + 3 + 2 + nGe + 1 + nS, stF, wsSp',
        (((((((hP1.trans hAdd).trans hP3).trans hBrCar).trans hPGa).trans hCallGe).trans hGe).trans
          hBrGe).trans hS, hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hGeP, ↓reduceIte, beq_self_eq_true] at hBrGe
      obtain ⟨regsK, stKa, hPKa, hPcKa, hRegsKa, hOutKa, hDmemKa⟩ :=
        p384Trace_pure_checkpoint (tr := [(0x6009084a#32, 2, .ADD .a1 .x0 .sp)]) (by decide +kernel)
          (show (⟨stH.data, p384Pc64 0x6009084a#32⟩ : MachineState 32).pc =
            p384Pc64 0x6009084a#32 from rfl)
          (fun r => ((r.get .a1).eval, p384CalleeOfSym r))
          (0#32 + stH.data.regs.X2, p384CalleeOfRf stH.data.regs) rfl
      obtain ⟨stK, hJmp, hPcK, hRegsKb, hDmemKb⟩ :=
        p384Step_j_at 0x6009084c#32 0x60090834#32 2 (-24) hPcKa
      have hA1_K : stK.data.regs.get .a1 = spB := by
        have hspH : stH.data.regs.X2 = spB := congrArg P384Callee.sp hCalH
        rw [hRegsKb]; simpa [hspH] using (hRegsKa .a1).trans (congrArg Prod.fst hOutKa)
      have hCalK : p384CalleeOfRf stK.data.regs = { c0 with sp := spB, s0 := pOut } := by
        rw [hRegsKb]
        have h : p384CalleeOfSym regsK = p384CalleeOfRf stH.data.regs := congrArg Prod.snd hOutKa
        unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
        rw [hRegsKa .sp, hRegsKa .gp, hRegsKa .tp, hRegsKa .s0, hRegsKa .s1, hRegsKa .s2,
            hRegsKa .s3, hRegsKa .s4, hRegsKa .s5, hRegsKa .s6, hRegsKa .s7, hRegsKa .s8,
            hRegsKa .s9, hRegsKa .s10, hRegsKa .s11, h, hCalH]
      have hSumEq : sumFe = fe12OfNat (fpAdd (fe12Val a) (fe12Val b)) := by
        dsimp only [sumFe]
        rw [(fpAdd_of_addRaw hALt hBLt).2 ⟨hC0, by omega⟩]
      let w1F : Nat → BitVec 32 := fun i => if i < 12 then fe12Words sumFe i else carryBv
      have hW1Eq := word13_of_fe12_word1 spB sumFe carryBv (by omega)
      have hMemK : stK.data.dmem =⋆ stackSep spB 20 wsC2 ⋆
          ((P384Region.word spB 13 w1F).asSep ⋆
          ((P384Region.word (spB + 52#32) 13 (fun i => wsSp (33 + i))).asSep ⋆
          ((P384Region.word (spB + 104#32) 2 wSv).asSep ⋆
          (fe12Sep pOut old ⋆ (inSep ⋆ (fe12Sep RO_P P_FE ⋆ frame)))))) := by
        rw [hDmemKb, hDmemKa, ← hW1Eq]; dsimp only [frCarry] at hMemH'; fperm
      obtain ⟨nF, stF, wsSp', hF, hPcF, hRaF, hAbiF, hMemF⟩ :=
        hFinish stK wsC2 w1F (fun i => wsSp (33 + i))
          (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) spB hPcK hCalK hA1_K (by omega)
          (Or.inl ⟨rfl, by
            have h12 : w1F 12 = carryBv := rfl; rw [← hSumEq]; simpa [h12] using hW1Eq.symm⟩)
          hMemK
      exact ⟨5 + 2 + nAdd + 1 + 1 + 3 + 2 + nGe + 1 + 1 + 1 + nF, stF, wsSp',
        (((((((((hP1.trans hAdd).trans hP3).trans hBrCar).trans hPGa).trans hCallGe).trans
          hGe).trans
          hBrGe).trans hPKa).trans hJmp).trans hF, hPcF, hRaF, hAbiF, hMemF⟩
  · have hNe : ((addRawSpec (fe12Val a) (fe12Val b)).2 != 0) = true := bne_iff_ne.mpr hC0
    rw [hNe] at hBrCar; dsimp only [↓reduceIte] at hBrCar
    obtain ⟨nS, stF, wsSp', hS, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hSubBranch ⟨st3.data, p384Pc64 0x6009081e#32⟩ rfl hCal3 (Or.inl hC0) hMem3
    exact ⟨5 + 2 + nAdd + 1 + 1 + nS, stF, wsSp',
      (((hP1.trans hAdd).trans hP3).trans hBrCar).trans hS, hPcF, hRaF, hAbiF, hMemF⟩

/-- Exact RV32IMAC lifting of `fe_add(out, a, b)` (`0x6009_07f4`, 192 B stack = 48 words)
requiring only `fe12Sep RO_P P_FE` (allowing other `.rodata` constants as inputs). -/
theorem fe_add_p_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (fe12Sep RO_P P_FE ⋆ frame)))) := by
  have hMem' : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ ((fe12Sep pA a ⋆ fe12Sep pB b) ⋆ (fe12Sep RO_P P_FE ⋆ frame))) := by fperm
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_add_gen (inSep := fe12Sep pA a ⋆ fe12Sep pB b) hPc hRa hRaAl hSp hSpAl hSpGe
      hA0 hA1 hA2 hOutWrap hALt hBLt
      (fun st spC pB1 wsC wsB1 fr hp hra hsp hspal hspge ha0 ha0al ha0w ha1 ha2 hm => by
        have hm' : st.data.dmem =⋆ stackSep spC 20 wsC ⋆
            ((P384Region.word pB1 13 wsB1).asSep ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ fr))) := by fperm
        obtain ⟨n, st', w', h1, h2, _, h4, h5⟩ :=
          add_raw_spec hp hra (by decide) hsp hspal hspge ha0 ha1 ha2 ha0al ha0w hAAl hAWrap
            hBAl hBWrap hm'
        exact ⟨n, st', w', h1, h2, h4, by fperm⟩) hMem'
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, by fperm⟩

/-- Exact RV32IMAC lifting of `fe_add(out, a, b)` (`0x6009_07f4`, 192 B stack = 48 words). -/
theorem fe_add_spec {st0 : MachineState 32} {ra sp pOut pA pB : BitVec 32}
    {old a b : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pB)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hBAl : pB.toNat % 4 = 0) (hBWrap : pB.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384) (hBLt : fe12Val b < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val b))) ⋆
        (fe12Sep pA a ⋆ (fe12Sep pB b ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨roRest, hRoP⟩ := rodata_pull_P
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_add_p_spec (wsSp := wsSp) (old := old) (frame := roRest ⋆ frame)
      hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hAAl hAWrap hBAl hBWrap
      hALt hBLt (by rw [hRoP] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, by rw [hRoP]; fperm⟩

/-- Exact RV32IMAC lifting of `fe_add(out, a, a)` (`0x6009_07f4`, 192 B stack = 48 words). -/
theorem fe_add_self_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_ADD)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut)
    (hA1 : st0.data.regs.get .a1 = pA) (hA2 : st0.data.regs.get .a2 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val a))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨roRest, hRoP⟩ := rodata_pull_P
  obtain ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, hMem1⟩ :=
    fe_add_gen (wsSp := wsSp) (old := old) (inSep := fe12Sep pA a) (frame := roRest ⋆ frame)
      hPc hRa hRaAl hSp hSpAl hSpGe hA0 hA1 hA2 hOutWrap hALt hALt
      (fun st spC pB1 wsC wsB1 fr hp hra hsp hspal hspge ha0 ha0al ha0w ha1 ha2 hm => by
        obtain ⟨n, st', w', h1, h2, _, h4, h5⟩ :=
          add_raw_self_spec hp hra (by decide) hsp hspal hspge ha0 ha1 ha2 ha0al ha0w hAAl hAWrap hm
        exact ⟨n, st', w', h1, h2, h4, h5⟩) (by rw [hRoP] at hMem; fperm)
  exact ⟨steps, st1, wsSp', hSt, hPc1, hRa1, hAbi1, by rw [hRoP]; fperm⟩

/-! ## 2. `fe_dbl` (`0x6009_084e`, 192 B stack = 48 words) -/

/-- Exact RV32IMAC lifting of `fe_dbl(out, a)` (`0x6009_084e`, tail-calls `fe_add(out, a, a)`). -/
theorem fe_dbl_spec {st0 : MachineState 32} {ra sp pOut pA : BitVec 32}
    {old a : Fe12} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_FE_DBL)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 192 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pA)
    (hOutWrap : pOut.toNat + 48 ≤ 2 ^ 32)
    (hAAl : pA.toNat % 4 = 0) (hAWrap : pA.toNat + 48 ≤ 2 ^ 32)
    (hALt : fe12Val a < p384)
    (hMem : st0.data.dmem =⋆ stackSep sp 48 wsSp ⋆
      (fe12Sep pOut old ⋆ (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame)))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 48 wsSp' ⋆
        (fe12Sep pOut (fe12OfNat (fpAdd (fe12Val a) (fe12Val a))) ⋆
        (fe12Sep pA a ⋆ (P384RodataSep ⋆ frame))) := by
  obtain ⟨regs1, st1a, hP1a, hPc1a, hRegs1a, hOut1a, hDmem1a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009084e#32, 2, .ADD .a2 .x0 .a1)]) (by decide +kernel)
      hPc (fun r => ((r.get .ra).eval, (r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval,
        p384CalleeOfSym r))
      (st0.data.regs.X1, st0.data.regs.X10, st0.data.regs.X11, 0#32 + st0.data.regs.X11,
        p384CalleeOfRf st0.data.regs) rfl
  obtain ⟨st1, hTail, hPc1, hRegs1b, hDmem1b⟩ :=
    p384Step_tailcall_at 0x60090850#32 PC_FE_ADD 0 (-0x5c) hPc1a
  have hAbi1 : P384AbiPreserved st0.data.regs st1.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_t1 hRegs1b)]
    have h : p384CalleeOfSym regs1 = p384CalleeOfRf st0.data.regs :=
      congrArg (fun x => x.2.2.2.2) hOut1a
    unfold p384CalleeOfSym at h; unfold p384CalleeOfRf
    rw [hRegs1a .sp, hRegs1a .gp, hRegs1a .tp, hRegs1a .s0, hRegs1a .s1, hRegs1a .s2,
        hRegs1a .s3, hRegs1a .s4, hRegs1a .s5, hRegs1a .s6, hRegs1a .s7, hRegs1a .s8,
        hRegs1a .s9, hRegs1a .s10, hRegs1a .s11]
    exact h
  have hRa1 : st1.data.regs.get .ra = ra :=
    (hRegs1b .ra (by decide)).trans ((hRegs1a .ra).trans ((congrArg Prod.fst hOut1a).trans hRa))
  have hA0_1 : st1.data.regs.get .a0 = pOut :=
    (hRegs1b .a0 (by decide)).trans ((hRegs1a .a0).trans
      ((congrArg (fun x => x.2.1) hOut1a).trans hA0))
  have hA1_1 : st1.data.regs.get .a1 = pA :=
    (hRegs1b .a1 (by decide)).trans ((hRegs1a .a1).trans
      ((congrArg (fun x => x.2.2.1) hOut1a).trans hA1))
  have hA2_1 : st1.data.regs.get .a2 = pA := by
    have h :=
      (hRegs1b .a2 (by decide)).trans ((hRegs1a .a2).trans (congrArg (fun x => x.2.2.2.1) hOut1a))
    have ha1 : st0.data.regs.X11 = pA := hA1
    simpa [ha1] using h
  obtain ⟨nAdd, st2, wsSp', hAdd, hPc2, hRa2, hAbi2, hMem2⟩ :=
    fe_add_self_spec hPc1 hRa1 hRaAl ((hAbi1 .sp rfl).trans hSp) hSpAl hSpGe
      hA0_1 hA1_1 hA2_1 hOutWrap hAAl hAWrap hALt (by rw [hDmem1b, hDmem1a]; exact hMem)
  exact ⟨1 + 2 + nAdd, st2, wsSp', (hP1a.trans hTail).trans hAdd, hPc2, hRa2,
    hAbi1.trans hAbi2, hMem2⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
