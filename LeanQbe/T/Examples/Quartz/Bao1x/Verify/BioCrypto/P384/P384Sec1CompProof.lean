/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384DerSigProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384InvRhsProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `parse_sec1_pubkey` (`P384Sec1Proof`)

Exact machine-code lifting directly over `P384SafeSteps` (`0x6009_0336`, 784 B = 196 words stack):
- `parse_sec1_pubkey_spec`: exact strict SEC1 v2.0 public-key decoder matching
  `parseSec1PubkeySpec` across uncompressed (`0x04`, 97 B), compressed (`0x02`/`0x03`, 49 B),
  and all malformed / off-curve / non-canonical inputs!
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Pure Helpers, `.rodata` Pulls, & Traces for `parse_sec1_pubkey` (`0x6009_0336`) -/

noncomputable abbrev trSecPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090336#32, 2, .ADDI .sp .sp (.int64 (-400))),
    (0x60090338#32, 2, .ADDI .a3 .sp (.int64 384)),
    (0x6009033a#32, 4, .SW .ra ⟨.a3, .int64 12⟩),
    (0x6009033e#32, 2, .SW .s0 ⟨.a3, .int64 8⟩),
    (0x60090340#32, 2, .SW .s1 ⟨.a3, .int64 4⟩),
    (0x60090342#32, 4, .SW .s2 ⟨.a3, .int64 0⟩),
    (0x60090346#32, 2, .ADD .s0 .x0 .a0) ]

private noncomputable abbrev trSecEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x600904ce#32, 2, .ADDI .a0 .sp (.int64 384)),
    (0x600904d0#32, 4, .LW .ra ⟨.a0, .int64 12⟩),
    (0x600904d4#32, 2, .LW .s0 ⟨.a0, .int64 8⟩),
    (0x600904d6#32, 2, .LW .s1 ⟨.a0, .int64 4⟩),
    (0x600904d8#32, 4, .LW .s2 ⟨.a0, .int64 0⟩),
    (0x600904dc#32, 2, .ADDI .sp .sp (.int64 400)) ]

theorem chk_secPro : p384CheckTrace trSecPro := by decide +kernel
private theorem chk_secEpi : p384CheckTrace trSecEpi := by decide +kernel

private theorem rodata_pull_sec1_sqrt :
    ∃ rest : Mem 32 → Prop, P384RodataSep =
      fe12Sep RO_P_PLUS_1_DIV_4 P_PLUS_1_DIV_4_FE ⋆
      (fe12Sep RO_P P_FE ⋆ (fe12Sep RO_R_MOD_P R_MOD_P_FE ⋆ rest)) :=
  ⟨_, by rw [p384RodataSep_split_all]; sep_perm⟩

private theorem secSlot_addr (spB : BitVec 32) (j : Nat) :
    spB + BitVec.ofNat 32 (48 * j) = spB + BitVec.ofNat 32 (48 * j) := rfl

private theorem fe12Val_mod2_eq_limb0 (x : Fe12) :
    fe12Val x % 2 = (fe12Words x 0).toNat % 2 := by
  simpa using fe12Val_bit_eq x (w := 0) (b := 0) (by omega) (by omega)

private theorem fe12_limb0_and1_eq_tag_and1 (x : Fe12) (tag : UInt8) :
    ((fe12Words x 0 &&& 1#32) == (tag.toBitVec.zeroExtend 32 &&& 1#32)) =
      decide (fe12Val x % 2 = tag.toNat % 2) := by
  have h1 : (fe12Words x 0 &&& 1#32).toNat = (fe12Words x 0).toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (tag.toBitVec.zeroExtend 32 &&& 1#32).toNat = tag.toNat % 2 := by
    rw [BitVec.toNat_and, u8_zeroExtend_toNat, show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [fe12Val_mod2_eq_limb0]
  by_cases hEq : (fe12Words x 0).toNat % 2 = tag.toNat % 2
  · simp only [hEq, decide_true, beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [h1, h2, hEq])
  · simp only [hEq, decide_false, beq_eq_false_iff_ne]
    intro hBv
    have hN := congrArg BitVec.toNat hBv
    rw [h1, h2] at hN
    exact hEq hN

theorem u8_sec1_tag_comp_check (tag : UInt8) :
    (!((tag.toBitVec.zeroExtend 32 + (-2 : Int64).toBitVec.setWidth 32).ult 2#32)) =
      decide (¬(tag = 0x02 ∨ tag = 0x03)) := by
  have hAll : ∀ k : Fin 256,
      (!(((UInt8.ofNat k.val).toBitVec.zeroExtend 32 +
        (-2 : Int64).toBitVec.setWidth 32).ult 2#32)) =
        decide (¬(UInt8.ofNat k.val = 0x02 ∨ UInt8.ofNat k.val = 0x03)) := by
    decide +kernel
  have hk := hAll ⟨tag.toNat, tag.toBitVec.isLt⟩
  have hEq : tag = UInt8.ofNat (Fin.mk tag.toNat tag.toBitVec.isLt).val :=
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp))
  rwa [← hEq] at hk

private theorem fe12Sep_split_1_11 (base : BitVec 32) (x : Fe12)
    (hWrap : base.toNat + 48 ≤ 2 ^ 32) :
    fe12Sep base x =
      (P384Region.word base 1 (fun _ => fe12Words x 0)).asSep ⋆
      (P384Region.word (base + 4#32) 11 (fun i => fe12Words x (1 + i))).asSep := by
  unfold fe12Sep
  have h1 := wordRegion_split_add base 1 11 (fe12Words x) (by omega)
  rw [show (1 + 11 : Nat) = 12 from rfl, show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at h1
  have hA : (P384Region.word base 1 (fe12Words x)).asSep =
      (P384Region.word base 1 (fun _ => fe12Words x 0)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl)
  rw [h1, hA]


/-- Shared postcondition for `parse_sec1_pubkey` helpers (kept opaque to `isDefEq`!). -/
@[irreducible] def parseSec1Post (sp pOut pSec : BitVec 32) (secLen : Nat) (oldX oldY : Fe12)
    (bs : Nat → UInt8) (wsSp' : Nat → BitVec 32) (frame : Mem 32 → Prop) (dmem : Mem 32) :
    Option (Nat × Nat) → Prop
  | none =>
    dmem =⋆ stackSep sp 196 wsSp' ⋆
      ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))
  | some (xm, ym) =>
    dmem =⋆ stackSep sp 196 wsSp' ⋆
      ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
      (affSep (pOut + 4#32) (fe12OfNat xm) (fe12OfNat ym) ⋆
      ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))

theorem parseSec1Post_none (sp pOut pSec : BitVec 32) (secLen : Nat) (oldX oldY : Fe12)
    (bs : Nat → UInt8) (wsSp' : Nat → BitVec 32) (frame : Mem 32 → Prop) (dmem : Mem 32) :
    parseSec1Post sp pOut pSec secLen oldX oldY bs wsSp' frame dmem none =
      (dmem =⋆ stackSep sp 196 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  unfold parseSec1Post; rfl

theorem parseSec1Post_some (sp pOut pSec : BitVec 32) (secLen : Nat) (oldX oldY : Fe12)
    (bs : Nat → UInt8) (wsSp' : Nat → BitVec 32) (frame : Mem 32 → Prop) (dmem : Mem 32)
    (xm ym : Nat) :
    parseSec1Post sp pOut pSec secLen oldX oldY bs wsSp' frame dmem (some (xm, ym)) =
      (dmem =⋆ stackSep sp 196 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
        (affSep (pOut + 4#32) (fe12OfNat xm) (fe12OfNat ym) ⋆
        ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) := by
  unfold parseSec1Post; rfl

theorem parseSec1Post_to_match {sp pOut pSec : BitVec 32} {secLen : Nat} {oldX oldY : Fe12}
    {bs : Nat → UInt8} {wsSp' : Nat → BitVec 32} {frame : Mem 32 → Prop} {dmem : Mem 32} :
    ∀ (o : Option (Nat × Nat)),
      parseSec1Post sp pOut pSec secLen oldX oldY bs wsSp' frame dmem o →
      match o with
      | none =>
        dmem =⋆ stackSep sp 196 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))
      | some (xm, ym) =>
        dmem =⋆ stackSep sp 196 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
          (affSep (pOut + 4#32) (fe12OfNat xm) (fe12OfNat ym) ⋆
          ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))
  | none, h => (parseSec1Post_none ..).mp h
  | some (_, _), h => (parseSec1Post_some ..).mp h

/-! ## 2. Shared Epilogue & Error/Success Exit Helpers -/

theorem parse_sec1_epilogue {st0 stE : MachineState 32}
    {ra sp : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hPcE : stE.pc = p384Pc64 0x600904ce#32)
    (hSpE : stE.data.regs.get .sp = sp - 400#32)
    (hCalRest : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := stE.data.regs.get .s0,
        s1 := stE.data.regs.get .s1, s2 := stE.data.regs.get .s2 })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 valsE ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆ frame)))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆ frame := by
  let spB : BitVec 32 := sp - 400#32
  have hSpB : spB + 400#32 = sp := BitVec.sub_add_cancel sp 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hSvAdd16 : (spB + 384#32) + 16#32 = sp := by rw [BitVec.add_assoc]; exact hSpB
  have hSvSub384 : (spB + 384#32) + (-384#32 : BitVec 32) = spB := by rw [BitVec.add_assoc]; simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 96 wsCal ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 valsE ⋆ frame))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 384#32) 4 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 384#32) (-384#32))
  have hME : (⟨0x600904ce#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 384#32) (-384#32)) rfl (by rw [hSpE]; exact hSvSub384.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 96) (n := 4) (m := 100) hSpBAl hSpBWrap
        (by decide)) (by dsimp only [frEpi, spB]; fperm)⟩
  let spP16 : BitVec 32 := (spB + 384#32) + ((-384#32 : BitVec 32) + 400#32)
  let cFExp : P384Callee :=
    { p384CalleeOfRf stE.data.regs with sp := spP16, s0 := wSv 2, s1 := wSv 1, s2 := wSv 0 }
  obtain ⟨regsF, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_secEpi hME
      (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r)) (wSv 3, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
    (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv3)
  have hRet := p384Step_ret_at 0x600904de#32 2 hPcF hRaF hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    have hCalF : p384CalleeOfSym regsF = cFExp := congrArg Prod.snd hOutF
    rw [p384CalleeOfRf_eq_of_agree hAgF, hCalF]
    dsimp only [cFExp, spP16]
    rw [hCalRest, hSv0, hSv1, hSv2, show ((-384#32 : BitVec 32) + 400#32) = 16#32 from rfl,
      hSvAdd16]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 96) (nPad := 0) (nSlots := 8) (nSave := 4)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE) (frame := frame)
      (dmem := stF.data.dmem) (by omega)
      (by
        dsimp only [frEpi, spB] at hMemF ⊢
        rw [show BitVec.ofNat 32 (4 * (0 + 12 * 8 + 4)) = 400#32 from rfl,
          show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero,
          show BitVec.ofNat 32 (4 * (0 + 12 * 8)) = 384#32 from rfl]
        fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp', hPF.trans hRet, rfl, hRaF, hAbiF, hMerged⟩

theorem parse_sec1_err {st0 stE : MachineState 32}
    {ra sp pOut oldTag : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hPcE : stE.pc = p384Pc64 0x600904ca#32)
    (hSpE : stE.data.regs.get .sp = sp - 400#32)
    (hS0E : stE.data.regs.get .s0 = pOut)
    (hCalRest : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := pOut,
        s1 := stE.data.regs.get .s1, s2 := stE.data.regs.get .s2 })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 valsE ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame))))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆ frame) := by
  obtain ⟨r1, st1, hP1, hPc1, hR1, hOut1, hDm1⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x600904ca#32, 2, .ADDI .a0 .x0 (.int64 1))])
      (by decide +kernel) hPcE (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (0#32 + 1#32, p384CalleeOfRf stE.data.regs) rfl
  have hCal1 : p384CalleeOfRf st1.data.regs = p384CalleeOfRf stE.data.regs := by
    have hEq := congrArg Prod.snd hOut1
    unfold p384CalleeOfRf
    rw [hR1 .sp, hR1 .gp, hR1 .tp, hR1 .s0, hR1 .s1, hR1 .s2, hR1 .s3, hR1 .s4, hR1 .s5,
        hR1 .s6, hR1 .s7, hR1 .s8, hR1 .s9, hR1 .s10, hR1 .s11]
    exact hEq
  obtain ⟨st2, hSw, hPc2, hR2, hMem2⟩ :=
    p384Step_sw_word (pc := 0x600904cc#32) (base := pOut) (v := 1#32) (sz := 2) (n := 1) (k := 0)
      (rs2 := .a0) (breg := .s0) (imm := 0) (by decide) (by decide +kernel) (by decide)
      hPc1 ((congrArg P384Callee.s0 hCal1).trans hS0E)
      (by simpa using (hR1 .a0).trans (congrArg Prod.fst hOut1))
      hOutAl (by omega) (by decide) (by omega) (by rw [hDm1]; fperm)
  have hTagEq : (P384Region.word pOut 1 (fun j => if j == 0 then 1#32 else oldTag)).asSep =
      (P384Region.word pOut 1 (fun _ => 1#32)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl)
  rw [hTagEq] at hMem2
  have hCal2 : p384CalleeOfRf st2.data.regs = p384CalleeOfRf stE.data.regs := by
    rw [← hCal1]
    unfold p384CalleeOfRf
    rw [hR2 .sp, hR2 .gp, hR2 .tp, hR2 .s0, hR2 .s1, hR2 .s2, hR2 .s3, hR2 .s4, hR2 .s5,
        hR2 .s6, hR2 .s7, hR2 .s8, hR2 .s9, hR2 .s10, hR2 .s11]
  obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_sec1_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 (by simpa using hPc2)
      ((congrArg P384Callee.sp hCal2).trans hSpE)
      (by
        have hS0 : st2.data.regs.get .s0 = pOut := (congrArg P384Callee.s0 hCal2).trans hS0E
        have hS1 : st2.data.regs.get .s1 = stE.data.regs.get .s1 := congrArg P384Callee.s1 hCal2
        have hS2 : st2.data.regs.get .s2 = stE.data.regs.get .s2 := congrArg P384Callee.s2 hCal2
        rw [hCal2, hCalRest, ← hS0, ← hS1, ← hS2])
      (by fperm)
  exact ⟨_, stF, wsSp', (hP1.trans hSw).trans hE, hPcF, hRaF, hAbiF, by fperm⟩

/-- Shared `Ok` tail starting at `0x6009_0518`: copies 48 B from `a1` (slot `srcSlot`) to `a0`
(slot `dstSlot`, either 6 or 7), then copies 96 B `(slot 6, slot 7)` to `pOut + 4`, writes `0#32`
at `pOut + 0`, and exits via `0x6009_04ce`! -/
theorem parse_sec1_ok_518 {st0 stOk : MachineState 32}
    {ra sp pOut oldTag : BitVec 32} {oldX oldY xmFe ymFe : Fe12}
    {dstSlot srcSlot : Nat} {wsCal wPad0 wSv : Nat → BitVec 32} {valsOk : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hDst : dstSlot < 8) (hSrc : srcSlot < 8) (hNe : dstSlot ≠ srcSlot)
    (hFin6 : fe12Upd valsOk dstSlot (valsOk srcSlot) 6 = xmFe)
    (hFin7 : fe12Upd valsOk dstSlot (valsOk srcSlot) 7 = ymFe)
    (hPcOk : stOk.pc = p384Pc64 0x60090518#32)
    (hSpOk : stOk.data.regs.get .sp = sp - 400#32)
    (hS0Ok : stOk.data.regs.get .s0 = pOut)
    (hA0Ok : stOk.data.regs.get .a0 = (sp - 400#32) + BitVec.ofNat 32 (48 * dstSlot))
    (hA1Ok : stOk.data.regs.get .a1 = (sp - 400#32) + BitVec.ofNat 32 (48 * srcSlot))
    (hCalRest : p384CalleeOfRf stOk.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := pOut,
        s1 := stOk.data.regs.get .s1, s2 := stOk.data.regs.get .s2 })
    (hMemOk : stOk.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 valsOk ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆ frame)))))) :
    ∃ n stF wsSp', P384SafeSteps n stOk stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
        (affSep (pOut + 4#32) xmFe ymFe ⋆ frame)) := by
  let spB : BitVec 32 := sp - 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 8 ≤ 2 ^ 32 := by omega
  have hOut4Wrap : (pOut + 4#32).toNat + 96 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  -- Call 1: `memcpy(a0, a1, 48)`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hA2_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call3 (tr := [(0x60090518#32, 4, .ADDI .a2 .x0 (.int64 48))])
      (by decide +kernel) hPcOk (pcCall := 0x6009051c#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1210)
      (vA0 := stOk.data.regs.X10) (vA1 := stOk.data.regs.X11) (vA2 := 0#32 + 48#32) rfl
  obtain ⟨r1, hOp1, hCl1⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := dstSlot) (src := srcSlot) (vals := valsOk)
      hDst hSrc hNe
  obtain ⟨n1, st1, h1, hPc1, _, _, hAbi1, hMem1⟩ :=
    memcpy_fe12_spec (xDst := valsOk dstSlot) (xSrc := valsOk srcSlot)
      (frame := stackSep spB 96 wsCal ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (r1 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ frame))))))
      hPc0c hRa0c (by decide)
      (hA0_1.trans hA0Ok) (hA1_1.trans hA1Ok) (by simpa using hA2_1)
      (fe12Arr_slot_wrap hArrWrap hDst) (fe12Arr_slot_wrap hArrWrap hSrc)
      (by rw [hDm0c]; dsimp only [spB] at hOp1 ⊢; rw [hOp1] at hMemOk; fperm)
  let vals1 := fe12Upd valsOk dstSlot (valsOk srcSlot)
  have hMem1' : st1.data.dmem =⋆ stackSep spB 96 wsCal ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
      (fe12Arr spB 8 vals1 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆ frame))))) := by
    rw [← hCl1 (valsOk srcSlot)]; fperm
  have hCal1 : p384CalleeOfRf st1.data.regs = p384CalleeOfRf stOk.data.regs :=
    p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1)
  -- Call 2: `memcpy(pOut + 4, spB + 288, 96)`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x60090524#32, 4, .ADDI .a0 .s0 (.int64 4)),
        (0x60090528#32, 2, .ADDI .a1 .sp (.int64 288)),
        (0x6009052a#32, 4, .ADDI .a2 .x0 (.int64 96)) ])
      (by decide +kernel) hPc1 (pcCall := 0x6009052e#32) (target := PC_MEMCPY)
      (hi := 1) (lo := -1228)
      (vA0 := st1.data.regs.X8 + 4#32) (vA1 := st1.data.regs.X2 + 288#32)
      (vA2 := 0#32 + 96#32) rfl
  obtain ⟨r2, hOp2, _⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 6) (src := 7) (vals := vals1)
      (by omega) (by omega) (by omega)
  have hAffSrc : fe12Sep (spB + 288#32) xmFe ⋆ fe12Sep (spB + 336#32) ymFe =
      affSep (spB + 288#32) xmFe ymFe := by
    unfold affSep
    rw [show (spB + 288#32) + 48#32 = spB + 336#32 by rw [BitVec.add_assoc]; rfl]
  have hBack : fe12Arr spB 8 vals1 = affSep (spB + 288#32) xmFe ymFe ⋆ r2 := by
    rw [hOp2, show BitVec.ofNat 32 (48 * 6) = 288#32 from rfl,
      show BitVec.ofNat 32 (48 * 7) = 336#32 from rfl]
    dsimp only [vals1]
    rw [hFin6, hFin7, ← Std.ExtHashMap.sep_assoc, hAffSrc]
  have hSp1 : st1.data.regs.X2 = spB := (congrArg P384Callee.sp hCal1).trans hSpOk
  have hS0_1 : st1.data.regs.X8 = pOut := (congrArg P384Callee.s0 hCal1).trans hS0Ok
  obtain ⟨n2, st2, h2, hPc2, _, _, hAbi2, hMem2⟩ :=
    memcpy_aff_spec (oldX := oldX) (oldY := oldY) (x := xmFe) (y := ymFe)
      (frame := stackSep spB 96 wsCal ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (r2 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame)))))
      hPc1c hRa1c (by decide)
      (by simpa [hS0_1] using hA0_2) (by simpa [hSp1] using hA1_2) (by simpa using hA2_2)
      hOut4Wrap (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [hDm1c]; rw [hBack] at hMem1'; fperm)
  have hCal2 : p384CalleeOfRf st2.data.regs = p384CalleeOfRf stOk.data.regs :=
    (p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2)).trans hCal1
  -- `0x6009_0536: sw x0, 0(s0); j 0x6009_04ce`
  obtain ⟨st3, hSw, hPc3, hR3, hMem3⟩ :=
    p384Step_sw_word (pc := 0x60090536#32) (base := pOut) (v := 0#32) (sz := 4) (n := 1) (k := 0)
      (rs2 := .x0) (breg := .s0) (imm := 0) (by decide) (by decide +kernel) (by decide)
      hPc2 ((congrArg P384Callee.s0 hCal2).trans hS0Ok) rfl hOutAl (by omega) (by decide)
      (by omega) (by fperm)
  have hTagEq : (P384Region.word pOut 1 (fun j => if j == 0 then 0#32 else oldTag)).asSep =
      (P384Region.word pOut 1 (fun _ => 0#32)).asSep :=
    wordRegion_congr (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0
      rfl)
  rw [hTagEq] at hMem3
  obtain ⟨st4, hJmp, hPc4, hR4, hDm4⟩ :=
    p384Step_j_at 0x6009053a#32 0x600904ce#32 2 (-108) (by simpa using hPc3)
  have hCal4 : p384CalleeOfRf st4.data.regs = p384CalleeOfRf stOk.data.regs := by
    rw [hR4, ← hCal2]
    unfold p384CalleeOfRf
    rw [hR3 .sp, hR3 .gp, hR3 .tp, hR3 .s0, hR3 .s1, hR3 .s2, hR3 .s3, hR3 .s4, hR3 .s5,
        hR3 .s6, hR3 .s7, hR3 .s8, hR3 .s9, hR3 .s10, hR3 .s11]
  obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_sec1_epilogue (valsE := vals1)
      (frame := (P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
        (affSep (pOut + 4#32) xmFe ymFe ⋆ frame))
      hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hPc4
      ((congrArg P384Callee.sp hCal4).trans hSpOk)
      (by
        have hS0 : st4.data.regs.get .s0 = pOut := (congrArg P384Callee.s0 hCal4).trans hS0Ok
        have hS1 : st4.data.regs.get .s1 = stOk.data.regs.get .s1 := congrArg P384Callee.s1 hCal4
        have hS2 : st4.data.regs.get .s2 = stOk.data.regs.get .s2 := congrArg P384Callee.s2 hCal4
        rw [hCal4, hCalRest, ← hS0, ← hS1, ← hS2])
      (by dsimp only [spB] at hBack; rw [hDm4, hBack]; fperm)
  exact ⟨_, stF, wsSp',
    (((hC1.trans h1).trans (hC2.trans h2)).trans ((hSw.trans hJmp).trans hE)),
    hPcF, hRaF, hAbiF, hMemF⟩

/-! ## 3. Compressed Parity Check (`0x6009_04a0..0x6009_0518`) -/

private theorem parse_sec1_comp_parity {st0 stP : MachineState 32}
    {ra sp pOut oldTag : BitVec 32} {oldX oldY : Fe12} {xmNat ym0Nat : Nat} {tag : UInt8}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsP : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hYm0Lt : ym0Nat < p384)
    (hV2 : valsP 2 = fe12OfNat xmNat) (hV4 : valsP 4 = fe12OfNat ym0Nat)
    (hPcP : stP.pc = p384Pc64 0x600904a0#32)
    (hCalP : p384CalleeOfRf stP.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32, s2 := 1#32 })
    (hMemP : stP.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 valsP ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame))))))) :
    let yNorm := montMul ym0Nat 1
    let wantOdd := tag.toNat % 2
    ∃ n stF wsSp', P384SafeSteps n stP stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      if yNorm % 2 ≠ wantOdd then
        if yNorm = 0 then
          stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
            ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
            (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))
        else
          stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
            ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
            (affSep (pOut + 4#32) (fe12OfNat xmNat) (fe12OfNat (fpSub 0 ym0Nat)) ⋆
            (P384RodataSep ⋆ frame)))
      else
        stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
          (affSep (pOut + 4#32) (fe12OfNat xmNat) (fe12OfNat ym0Nat) ⋆
          (P384RodataSep ⋆ frame))) := by
  dsimp only
  let spB : BitVec 32 := sp - 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 8 ≤ 2 ^ 32 := by omega
  have hSp240Al : (spB + 240#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSp240Wrap : (spB + 240#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]; omega
  have hYm0Val : fe12Val (fe12OfNat ym0Nat) = ym0Nat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hYm0Lt p384_lt_R384)
  -- Call 1: `fe_mul(slot 5, slot 4, RO_ONE)` -> `y_norm`
  obtain ⟨stPc, hC1, hPcPc, hRaPc, hA0_1, hA1_1, hA2_1, hAbiPc, hDmPc⟩ :=
    p384Pure_then_call3 (tr :=
      [ (0x600904a0#32, 4, .LUI .a2 (.int64 393361)),
        (0x600904a4#32, 4, .ADDI .a2 .a2 (.int64 532)),
        (0x600904a8#32, 2, .ADDI .a0 .sp (.int64 240)),
        (0x600904aa#32, 2, .ADDI .a1 .sp (.int64 192)) ])
      (by decide +kernel) hPcP (pcCall := 0x600904ac#32) (target := PC_FE_MUL)
      (hi := 0) (lo := 974)
      (vA0 := stP.data.regs.X2 + 240#32) (vA1 := stP.data.regs.X2 + 192#32) (vA2 := RO_ONE) rfl
  obtain ⟨r54, hOp54, hCl54⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 5) (src := 4) (vals := valsP)
      (by omega) (by omega) (by omega)
  rw [show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl,
    show BitVec.ofNat 32 (48 * 4) = 192#32 from rfl] at hOp54 hCl54
  obtain ⟨roRest1, hRoPOne⟩ := rodata_pull_P_ONE
  have hSpP : stP.data.regs.X2 = spB := congrArg P384Callee.sp hCalP
  have hStk1 := stackSep_borrow spB 40 56 wsCal (by omega)
  obtain ⟨n1, st1, ws1a, h1, hPc1, _, hAbi1, hMem1⟩ :=
    fe_mul_p_spec (wsSp := fun i => wsCal (40 + i)) (old := valsP 5) (a := valsP 4) (b := ONE_FE)
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 40 wsCal ⋆
        ((P384Region.word spB 0 wPad0).asSep ⋆ (r54 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ (roRest1 ⋆ frame)))))))
      hPcPc hRaPc (by decide) ((hAbiPc .sp rfl).trans hSpP) hSpBAl (by omega)
      (by simpa [hSpP] using hA0_1) (by simpa [hSpP] using hA1_1) hA2_1
      hSp240Wrap
      (bv32_add_align4 hSpBAl (by decide) (by omega))
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by decide) (by decide)
      (by rw [hV4, hYm0Val]; exact hYm0Lt) (by rw [fe12Val_ONE]; decide)
      (by
        rw [hDmPc]
        dsimp only [spB] at hStk1 hOp54 hMemP ⊢
        rw [show (96 : Nat) = 40 + 56 from rfl, hStk1, hOp54, hRoPOne] at hMemP
        fperm)
  rw [hV4, hYm0Val, fe12Val_ONE] at hMem1
  rw [hV4] at hCl54
  let yNormFe : Fe12 := fe12OfNat (montMul ym0Nat 1)
  have hYNormVal : fe12Val yNormFe = montMul ym0Nat 1 :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
  let vals1 := fe12Upd valsP 5 yNormFe
  obtain ⟨ws1, hMem1'⟩ := stackSep_return (spB := spB) (nDrop := 40) (nUse := 56) (by omega)
    (dmem := st1.data.dmem)
    (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals1 ⋆
      ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame))))))
    (by
      rw [← hCl54 yNormFe, hRoPOne]
      fperm)
  rw [show (40 + 56 : Nat) = 96 from rfl] at hMem1'
  have hCal1 : p384CalleeOfRf st1.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32, s2 := 1#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbiPc.trans hAbi1), hCalP]
  -- `0x6009_04b4: lw a0, 240(sp); andi s1, s1, 1; andi a0, a0, 1; beq a0, s1, +74` (`0x6009_0504`)
  obtain ⟨r5, hOp5, _⟩ := fe12Arr_open1 (base := spB) (n := 8) (j := 5) (vals := vals1) (by omega)
  have hv1_5 : vals1 5 = yNormFe := by simp [vals1]
  have hSplit5 := fe12Sep_split_1_11 (spB + 240#32) yNormFe hSp240Wrap
  obtain ⟨st2a, hLw, hPc2a, hA0_2a, hR2a, hMem2a⟩ :=
    p384Step_lw_off (pc := 0x600904b4#32) (base := spB) (sz := 2) (rd := .a0) (breg := .sp)
      (imm := 240) (w := fe12Words yNormFe 0)
      (frame := stackSep spB 96 ws1 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        ((P384Region.word ((spB + 240#32) + 4#32) 11 (fun i => fe12Words yNormFe (1 + i))).asSep ⋆
        (r5 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame))))))))
      (by decide) (by decide) (by decide +kernel) (by decide) hPc1
      (congrArg P384Callee.sp hCal1) hSp240Al
      (by change (spB + 240#32).toNat + 4 ≤ 2 ^ 32; omega)
      (by
        rw [hOp5, show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl, hv1_5, hSplit5] at hMem1'
        fperm)
  have hMem2a' : st2a.data.dmem =⋆ stackSep spB 96 ws1 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
      (fe12Arr spB 8 vals1 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))) := by
    rw [hOp5, show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl, hv1_5, hSplit5]
    fperm
  have hCal2a : p384CalleeOfRf st2a.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32, s2 := 1#32 } := by
    rw [← hCal1]
    unfold p384CalleeOfRf
    rw [hR2a .sp (by decide), hR2a .gp (by decide), hR2a .tp (by decide),
        hR2a .s0 (by decide), hR2a .s1 (by decide), hR2a .s2 (by decide),
        hR2a .s3 (by decide), hR2a .s4 (by decide), hR2a .s5 (by decide),
        hR2a .s6 (by decide), hR2a .s7 (by decide), hR2a .s8 (by decide),
        hR2a .s9 (by decide), hR2a .s10 (by decide), hR2a .s11 (by decide)]
  let c2Raw : P384Callee :=
    { p384CalleeOfRf st2a.data.regs with s1 := st2a.data.regs.X9 &&& 1#32 }
  obtain ⟨r2, st2, hP2, hPc2, hR2, hOut2, hDm2⟩ :=
    p384Trace_pure_checkpoint (tr :=
      [ (0x600904b6#32, 2, .ANDI .s1 .s1 (.int64 1)),
        (0x600904b8#32, 2, .ANDI .a0 .a0 (.int64 1)) ])
      (by decide +kernel) (by simpa using hPc2a)
      (fun r => ((r.get .a0).eval, p384CalleeOfSym r))
      (st2a.data.regs.X10 &&& 1#32, c2Raw) rfl
  have hCal2 : p384CalleeOfRf st2.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32 &&& 1#32, s2 := 1#32 } := by
    have hEq : p384CalleeOfSym r2 = c2Raw := congrArg Prod.snd hOut2
    unfold p384CalleeOfRf
    rw [hR2 .sp, hR2 .gp, hR2 .tp, hR2 .s0, hR2 .s1, hR2 .s2, hR2 .s3, hR2 .s4, hR2 .s5,
        hR2 .s6, hR2 .s7, hR2 .s8, hR2 .s9, hR2 .s10, hR2 .s11]
    change p384CalleeOfSym r2 = _
    rw [hEq]
    dsimp only [c2Raw]
    have hS1' : st2a.data.regs.X9 = tag.toBitVec.zeroExtend 32 := congrArg P384Callee.s1 hCal2a
    rw [hCal2a, hS1']
    rfl
  have hA0_2 : st2.data.regs.get .a0 = fe12Words yNormFe 0 &&& 1#32 := by
    have h1 : st2a.data.regs.X10 = fe12Words yNormFe 0 := hA0_2a
    exact ((hR2 .a0).trans (congrArg Prod.fst hOut2)).trans (congrArg (· &&& 1#32) h1)
  have hBrPar := p384Step_beq_at 0x600904ba#32 4 .a0 .s1 74 hPc2
  have hS1_2 : st2.data.regs.get .s1 = tag.toBitVec.zeroExtend 32 &&& 1#32 :=
    congrArg P384Callee.s1 hCal2
  rw [hA0_2, hS1_2, fe12_limb0_and1_eq_tag_and1, hYNormVal] at hBrPar
  -- Helper for `0x6009_0504` (`memcpy(slot 7, slot 4, 48)` + `a0 = slot 6, a1 = slot 2` ->
  -- `0x6009_0518`)
  have hGo504 : ∀ (stM : MachineState 32) (wsM : Nat → BitVec 32) (valsM : Nat → Fe12) (ymF : Fe12),
      stM.pc = p384Pc64 0x60090504#32 →
      p384CalleeOfRf stM.data.regs =
        { p384CalleeOfRf st0.data.regs with
          sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32 &&& 1#32, s2 := 1#32 } →
      valsM 2 = fe12OfNat xmNat →
      valsM 4 = ymF →
      (stM.data.dmem =⋆ stackSep spB 96 wsM ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (fe12Arr spB 8 valsM ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame))))))) →
      ∃ n stF wsSp', P384SafeSteps n stM stF ∧
        stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
        stF.data.dmem =⋆ stackSep sp 196 wsSp' ⋆
          ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
          (affSep (pOut + 4#32) (fe12OfNat xmNat) ymF ⋆ (P384RodataSep ⋆ frame))) := by
    intro stM wsM valsM ymF hPcM hCalM hM2 hM4 hMemM
    obtain ⟨stMc, hCM, hPcMc, hRaMc, hA0M, hA1M, hA2M, hAbiMc, hDmMc⟩ :=
      p384Pure_then_call3 (tr :=
        [ (0x60090504#32, 2, .ADDI .a0 .sp (.int64 336)),
          (0x60090506#32, 2, .ADDI .a1 .sp (.int64 192)),
          (0x60090508#32, 4, .ADDI .a2 .x0 (.int64 48)) ])
        (by decide +kernel) hPcM (pcCall := 0x6009050c#32) (target := PC_MEMCPY)
        (hi := 1) (lo := -1194)
        (vA0 := stM.data.regs.X2 + 336#32) (vA1 := stM.data.regs.X2 + 192#32)
        (vA2 := 0#32 + 48#32) rfl
    obtain ⟨r74, hOp74, hCl74⟩ :=
      fe12Arr_open2 (base := spB) (n := 8) (dst := 7) (src := 4) (vals := valsM)
        (by omega) (by omega) (by omega)
    rw [show BitVec.ofNat 32 (48 * 7) = 336#32 from rfl,
      show BitVec.ofNat 32 (48 * 4) = 192#32 from rfl] at hOp74 hCl74
    have hSpM : stM.data.regs.X2 = spB := congrArg P384Callee.sp hCalM
    obtain ⟨nCp, stM1, hCp, hPcM1, _, _, hAbiM1, hMemM1⟩ :=
      memcpy_fe12_spec (xDst := valsM 7) (xSrc := valsM 4)
        (frame := stackSep spB 96 wsM ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
          (r74 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))))
        hPcMc hRaMc (by decide)
        (by simpa [hSpM] using hA0M) (by simpa [hSpM] using hA1M) (by simpa using hA2M)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [hDmMc]; rw [hOp74] at hMemM; fperm)
    rw [hM4] at hMemM1 hCl74
    let valsM1 := fe12Upd valsM 7 ymF
    have hMemM1' : stM1.data.dmem =⋆ stackSep spB 96 wsM ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (fe12Arr spB 8 valsM1 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))) := by
      rw [← hCl74 ymF]
      fperm
    have hCalM1 : p384CalleeOfRf stM1.data.regs = p384CalleeOfRf stM.data.regs :=
      p384CalleeOfRf_eq_of_abi (hAbiMc.trans hAbiM1)
    obtain ⟨rM2, stM2, hPM2, hPcM2, hRM2, hOutM2, hDmM2⟩ :=
      p384Trace_pure_checkpoint (tr :=
        [ (0x60090514#32, 2, .ADDI .a0 .sp (.int64 288)),
          (0x60090516#32, 2, .ADDI .a1 .sp (.int64 96)) ])
        (by decide +kernel) hPcM1
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
        (stM1.data.regs.X2 + 288#32, stM1.data.regs.X2 + 96#32, p384CalleeOfRf stM1.data.regs) rfl
    have hSpM1 : stM1.data.regs.X2 = spB := (congrArg P384Callee.sp hCalM1).trans hSpM
    have hCalM2 : p384CalleeOfRf stM2.data.regs = p384CalleeOfRf stM.data.regs := by
      rw [← hCalM1]
      have hEq := congrArg (fun q => q.2.2) hOutM2
      unfold p384CalleeOfRf
      rw [hRM2 .sp, hRM2 .gp, hRM2 .tp, hRM2 .s0, hRM2 .s1, hRM2 .s2, hRM2 .s3, hRM2 .s4, hRM2 .s5,
          hRM2 .s6, hRM2 .s7, hRM2 .s8, hRM2 .s9, hRM2 .s10, hRM2 .s11]
      exact hEq
    obtain ⟨nOk, stF, wsSp', hOk, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_ok_518 (stOk := stM2) (dstSlot := 6) (srcSlot := 2) (valsOk := valsM1)
        (xmFe := fe12OfNat xmNat) (ymFe := ymF) (frame := P384RodataSep ⋆ frame)
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3
        (by omega) (by omega) (by omega)
        (by simp [valsM1, hM2, fe12Upd]) (by simp [valsM1, fe12Upd]) hPcM2
        ((congrArg P384Callee.sp hCalM2).trans hSpM)
        ((congrArg P384Callee.s0 hCalM2).trans (congrArg P384Callee.s0 hCalM))
        (by
          have h1 := (hRM2 .a0).trans (congrArg Prod.fst hOutM2)
          simpa [hSpM1, spB] using h1)
        (by
          have h1 := (hRM2 .a1).trans (congrArg (fun q => q.2.1) hOutM2)
          simpa [hSpM1, spB] using h1)
        (by
          have hC := hCalM2.trans hCalM
          have hS1' : stM2.data.regs.get .s1 = tag.toBitVec.zeroExtend 32 &&& 1#32 :=
            congrArg P384Callee.s1 hC
          have hS2' : stM2.data.regs.get .s2 = 1#32 := congrArg P384Callee.s2 hC
          change p384CalleeOfRf stM2.data.regs = _
          rw [hC, hS1', hS2'])
        (by rw [hDmM2]; dsimp only [spB] at hMemM1' ⊢; exact hMemM1')
    exact ⟨_, stF, wsSp', (((hCM.trans hCp).trans hPM2).trans hOk), hPcF, hRaF, hAbiF, hMemF⟩
  by_cases hPar : montMul ym0Nat 1 % 2 = tag.toNat % 2
  · simp only [hPar, ne_eq, not_true_eq_false, decide_true, ↓reduceIte] at hBrPar ⊢
    rw [show 0x600904ba#32 + (74 : Int64).toBitVec.setWidth 32 = 0x60090504#32 by decide] at hBrPar
    obtain ⟨nOk, stF, wsSp', hOk, hPcF, hRaF, hAbiF, hMemF⟩ :=
      hGo504 ⟨st2.data, p384Pc64 0x60090504#32⟩ ws1 vals1 (fe12OfNat ym0Nat) rfl hCal2
        (by simp [vals1, hV2, fe12Upd]) (by simp [vals1, hV4, fe12Upd])
          (by rw [hDm2]; exact hMem2a')
    exact ⟨_, stF, wsSp', ((((hC1.trans h1).trans hLw).trans hP2).trans hBrPar).trans hOk,
      hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hPar, ne_eq, not_false_eq_true, decide_false, Bool.false_eq_true,
    ↓reduceIte] at hBrPar ⊢
    rw [show 0x600904ba#32 + BitVec.ofNat 32 4 = 0x600904be#32 by decide] at hBrPar
    -- `is_zero(slot 5 = y_norm)`
    obtain ⟨st2c, hC2, hPc2c, hRa2c, hA0_2c, hAbi2c, hDm2c⟩ :=
      p384Pure_then_call1 (tr := [(0x600904be#32, 2, .ADDI .a0 .sp (.int64 240))])
        (by decide +kernel)
        (show (⟨st2.data, p384Pc64 0x600904be#32⟩ : MachineState 32).pc =
          p384Pc64 0x600904be#32 from rfl)
        (pcCall := 0x600904c0#32) (target := PC_IS_ZERO) (hi := 0) (lo := 1726)
        (vA0 := st2.data.regs.X2 + 240#32) rfl
    have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
    obtain ⟨nIz, st3, hIz, hPc3, _, hA0_3, hAbi3, hMem3⟩ :=
      is_zero_spec (a := yNormFe)
        (frame := stackSep spB 96 ws1 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
          (r5 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))))
        hPc2c hRa2c (by decide) (by simpa [hSp2] using hA0_2c) hSp240Al hSp240Wrap
        (by
          rw [hDm2c, hDm2]
          rw [hOp5, show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl, hv1_5] at hMem2a'
          fperm)
    rw [hYNormVal] at hA0_3
    have hMem3' : st3.data.dmem =⋆ stackSep spB 96 ws1 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (fe12Arr spB 8 vals1 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))) := by
      rw [hOp5, show BitVec.ofNat 32 (48 * 5) = 240#32 from rfl, hv1_5]
      fperm
    have hCal3 : p384CalleeOfRf st3.data.regs =
        { p384CalleeOfRf st0.data.regs with
          sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32 &&& 1#32, s2 := 1#32 } := by
      rw [p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3), hCal2]
    have hBrZ := p384Step_beq_at 0x600904c8#32 2 .a0 .x0 24 hPc3
    have hX0_3 : st3.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_3, hX0_3] at hBrZ
    by_cases hY0 : montMul ym0Nat 1 = 0
    · simp only [hY0, show (1#32 == 0#32) = false by decide, Bool.false_eq_true,
      ↓reduceIte] at hBrZ ⊢
      rw [show 0x600904c8#32 + BitVec.ofNat 32 2 = 0x600904ca#32 by decide] at hBrZ
      obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_sec1_err (stE := ⟨st3.data, p384Pc64 0x600904ca#32⟩) (valsE := vals1)
          (frame := affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 rfl
          (congrArg P384Callee.sp hCal3) (congrArg P384Callee.s0 hCal3)
          (by
            have hS1' : st3.data.regs.get .s1 = tag.toBitVec.zeroExtend 32 &&& 1#32 :=
              congrArg P384Callee.s1 hCal3
            have hS2' : st3.data.regs.get .s2 = 1#32 := congrArg P384Callee.s2 hCal3
            change p384CalleeOfRf st3.data.regs = _
            rw [hCal3, hS1', hS2'])
          (by dsimp only [spB] at hMem3' ⊢; exact hMem3')
      exact ⟨_, stF, wsSp',
        (((((((hC1.trans h1).trans hLw).trans hP2).trans hBrPar).trans (hC2.trans hIz)).trans
          hBrZ).trans hE),
        hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hY0, beq_self_eq_true, ↓reduceIte] at hBrZ ⊢
      rw [show 0x600904c8#32 + (24 : Int64).toBitVec.setWidth 32 = 0x600904e0#32 by decide] at hBrZ
      -- `fe_sub(slot 6, RO_ZERO, slot 4)` -> `-ym0`
      obtain ⟨st3c, hC3, hPc3c, hRa3c, hA0_3c, hA1_3c, hA2_3c, hAbi3c, hDm3c⟩ :=
        p384Pure_then_call3 (tr :=
          [ (0x600904e0#32, 4, .LUI .a1 (.int64 393361)),
            (0x600904e4#32, 4, .ADDI .a1 .a1 (.int64 292)),
            (0x600904e8#32, 2, .ADDI .a0 .sp (.int64 288)),
            (0x600904ea#32, 2, .ADDI .a2 .sp (.int64 192)) ])
          (by decide +kernel)
          (show (⟨st3.data, p384Pc64 0x600904e0#32⟩ : MachineState 32).pc =
            p384Pc64 0x600904e0#32 from rfl)
          (pcCall := 0x600904ec#32) (target := PC_FE_SUB) (hi := 0) (lo := 938)
          (vA0 := st3.data.regs.X2 + 288#32) (vA1 := RO_ZERO) (vA2 := st3.data.regs.X2 + 192#32) rfl
      obtain ⟨r64, hOp64, hCl64⟩ :=
        fe12Arr_open2 (base := spB) (n := 8) (dst := 6) (src := 4) (vals := vals1)
          (by omega) (by omega) (by omega)
      rw [show BitVec.ofNat 32 (48 * 6) = 288#32 from rfl,
        show BitVec.ofNat 32 (48 * 4) = 192#32 from rfl] at hOp64 hCl64
      obtain ⟨roRest2, hRoPZ⟩ := rodata_pull_P_ZERO
      have hv1_4 : vals1 4 = fe12OfNat ym0Nat := by simp [vals1, hV4, fe12Upd]
      have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp hCal3
      have hStk3 := stackSep_borrow spB 48 48 ws1 (by omega)
      obtain ⟨nSub, st4, ws2a, hSub, hPc4, _, hAbi4, hMem4⟩ :=
        fe_sub_p_spec (wsSp := fun i => ws1 (48 + i)) (old := vals1 6) (a := ZERO_FE) (b := vals1 4)
          (frame := stackSep (spB - BitVec.ofNat 32 (4 * 48)) 48 ws1 ⋆
            ((P384Region.word spB 0 wPad0).asSep ⋆ (r64 ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
            (affSep (pOut + 4#32) oldX oldY ⋆ (roRest2 ⋆ frame)))))))
          hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
          (by simpa [hSp3] using hA0_3c) hA1_3c (by simpa [hSp3] using hA2_3c)
          (by rw [bv32_add_toNat_of_le (by omega)]; omega) (by decide) (by decide)
          (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [fe12Val_ZERO]; exact p384_pos) (by rw [hv1_4, hYm0Val]; exact hYm0Lt)
          (by
            rw [hDm3c]
            rw [show (96 : Nat) = 48 + 48 from rfl, hStk3, hOp64, hRoPZ] at hMem3'
            fperm)
      rw [fe12Val_ZERO, hv1_4, hYm0Val] at hMem4
      rw [hv1_4] at hCl64
      let negYmFe : Fe12 := fe12OfNat (fpSub 0 ym0Nat)
      let vals2 := fe12Upd vals1 6 negYmFe
      obtain ⟨ws2, hMem4'⟩ := stackSep_return (spB := spB) (nDrop := 48) (nUse := 48) (by omega)
        (dmem := st4.data.dmem)
        (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals2 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame))))))
        (by rw [← hCl64 negYmFe, hRoPZ]; fperm)
      rw [show (48 + 48 : Nat) = 96 from rfl] at hMem4'
      have hCal4 : p384CalleeOfRf st4.data.regs =
          { p384CalleeOfRf st0.data.regs with
            sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32 &&& 1#32, s2 := 1#32 } := by
        rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3]
      -- `memcpy(slot 4, slot 6, 48)` -> falls into `0x6009_0504`
      obtain ⟨st4c, hC4, hPc4c, hRa4c, hA0_4c, hA1_4c, hA2_4c, hAbi4c, hDm4c⟩ :=
        p384Pure_then_call3 (tr :=
          [ (0x600904f4#32, 2, .ADDI .a0 .sp (.int64 192)),
            (0x600904f6#32, 2, .ADDI .a1 .sp (.int64 288)),
            (0x600904f8#32, 4, .ADDI .a2 .x0 (.int64 48)) ])
          (by decide +kernel) hPc4 (pcCall := 0x600904fc#32) (target := PC_MEMCPY)
          (hi := 1) (lo := -1178)
          (vA0 := st4.data.regs.X2 + 192#32) (vA1 := st4.data.regs.X2 + 288#32)
          (vA2 := 0#32 + 48#32) rfl
      obtain ⟨r46, hOp46, hCl46⟩ :=
        fe12Arr_open2 (base := spB) (n := 8) (dst := 4) (src := 6) (vals := vals2)
          (by omega) (by omega) (by omega)
      rw [show BitVec.ofNat 32 (48 * 4) = 192#32 from rfl,
        show BitVec.ofNat 32 (48 * 6) = 288#32 from rfl] at hOp46 hCl46
      have hv2_6 : vals2 6 = negYmFe := by simp [vals2]
      have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp hCal4
      obtain ⟨nCp, st5, hCp, hPc5, _, _, hAbi5, hMem5⟩ :=
        memcpy_fe12_spec (xDst := vals2 4) (xSrc := vals2 6)
          (frame := stackSep spB 96 ws2 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
            (r46 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
            (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))))
          hPc4c hRa4c (by decide)
          (by simpa [hSp4] using hA0_4c) (by simpa [hSp4] using hA1_4c) (by simpa using hA2_4c)
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [hDm4c]; rw [hOp46] at hMem4'; fperm)
      rw [hv2_6] at hMem5 hCl46
      let vals3 := fe12Upd vals2 4 negYmFe
      have hMem5' : st5.data.dmem =⋆ stackSep spB 96 ws2 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
          (fe12Arr spB 8 vals3 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆ (P384RodataSep ⋆ frame)))))) := by
        rw [← hCl46 negYmFe]
        fperm
      have hCal5 : p384CalleeOfRf st5.data.regs =
          { p384CalleeOfRf st0.data.regs with
            sp := spB, s0 := pOut, s1 := tag.toBitVec.zeroExtend 32 &&& 1#32, s2 := 1#32 } := by
        rw [p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5), hCal4]
      obtain ⟨nOk, stF, wsSp', hOk, hPcF, hRaF, hAbiF, hMemF⟩ :=
        hGo504 st5 ws2 vals3 negYmFe hPc5 hCal5
          (by simp [vals3, vals2, vals1, hV2, fe12Upd]) (by simp [vals3]) hMem5'
      exact ⟨_, stF, wsSp',
        (((((((((hC1.trans h1).trans hLw).trans hP2).trans hBrPar).trans (hC2.trans hIz)).trans
          hBrZ).trans (hC3.trans hSub)).trans (hC4.trans hCp)).trans hOk),
        hPcF, hRaF, hAbiF, hMemF⟩

/-! ## 4. Compressed SEC1 (`0x02`/`0x03`) Helper (`0x6009_035a..0x6009_03ea`) -/

theorem beBytesVal_lt_R384_of_len48 (bs : Nat → UInt8) :
    beBytesVal ((List.range 48).map bs) < R384 := by
  have h1 := beBytesVal_lt ((List.range 48).map bs)
  simp only [List.length_map, List.length_range] at h1
  have h3 : (256 : Nat) ^ 48 = R384 := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact congrArg (2 ^ ·) (by decide : 8 * 48 = 384)
  exact lt_of_lt_of_eq h1 h3

private theorem have2_comp_beta (x : Nat) (tag : UInt8) :
    (have xm := montMul x p384R2
     have rhs := curveRhsMont xm
     parseSec1CompressedAux xm rhs (montPowSpec montMul rhs p384Plus1Div4 p384RMod) tag) =
    parseSec1CompressedAux (montMul x p384R2) (curveRhsMont (montMul x p384R2))
      (montPowSpec montMul (curveRhsMont (montMul x p384R2)) p384Plus1Div4 p384RMod) tag :=
  let f : Nat → Nat → Nat → Option (Nat × Nat) := fun a b c => parseSec1CompressedAux a b c tag
  let g : Nat → Nat := fun b => montPowSpec montMul b p384Plus1Div4 p384RMod
  (rfl : (have xm := montMul x p384R2; have rhs := curveRhsMont xm; f xm rhs (g rhs)) =
    f (montMul x p384R2) (curveRhsMont (montMul x p384R2))
      (g (curveRhsMont (montMul x p384R2))))

theorem have2_uncomp_beta (x y : Nat) :
    (have xm := montMul x p384R2
     have ym := montMul y p384R2
     if montSqr ym = curveRhsMont xm then some (xm, ym) else none) =
    (if montSqr (montMul y p384R2) = curveRhsMont (montMul x p384R2)
     then some (montMul x p384R2, montMul y p384R2) else none) := rfl

private theorem parseSec1CompAux_eq_if {xm rhs ym0 : Nat} {tag : UInt8} (h : montSqr ym0 = rhs) :
    parseSec1CompressedAux xm rhs ym0 tag =
      (if montMul ym0 1 % 2 ≠ tag.toNat % 2 then
        if montMul ym0 1 = 0 then none else some (xm, fpSub 0 ym0)
      else some (xm, ym0)) := by
  unfold parseSec1CompressedAux
  simp [h]

private theorem parseSec1CompAux_eq_none {xm rhs ym0 : Nat} {tag : UInt8} (h : montSqr ym0 ≠ rhs) :
    parseSec1CompressedAux xm rhs ym0 tag = none := by
  unfold parseSec1CompressedAux
  simp [h]

private theorem parse_sec1_comp_check {st0 st5 : MachineState 32}
    {ra sp pOut pSec oldTag : BitVec 32} {oldX oldY : Fe12} {xmNat rhsNat ym0Nat : Nat}
    {bs : Nat → UInt8} {ws5 wPad0 wSv : Nat → BitVec 32} {vals4 : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hRhsLt : rhsNat < p384) (hYm0Lt : ym0Nat < p384)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hV2 : vals4 2 = fe12OfNat xmNat)
    (hV3 : vals4 3 = fe12OfNat rhsNat)
    (hV4 : vals4 4 = fe12OfNat ym0Nat)
    (hPc5 : st5.pc = p384Pc64 0x600903cc#32)
    (hCal5 : p384CalleeOfRf st5.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32, s2 := 1#32 })
    (hMem5' : st5.data.dmem =⋆ stackSep (sp - 400#32) 96 ws5 ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 vals4 ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n st5 stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      parseSec1Post sp pOut pSec 49 oldX oldY bs wsSp' frame stF.data.dmem
        (parseSec1CompressedAux xmNat rhsNat ym0Nat (bs 0)) := by
  let spB : BitVec 32 := sp - 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 8 ≤ 2 ^ 32 := by omega
  have hRhsVal : fe12Val (fe12OfNat rhsNat) = rhsNat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hRhsLt p384_lt_R384)
  have hYm0Val : fe12Val (fe12OfNat ym0Nat) = ym0Nat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans hYm0Lt p384_lt_R384)
  obtain ⟨st5c2, hC6, hPc5c2, hRa5c2, hA0_6, hA1_6, hAbi5c2, hDm5c2⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600903cc#32, 2, .ADDI .a0 .sp (.int64 288)),
        (0x600903ce#32, 2, .ADDI .a1 .sp (.int64 192)) ])
      (by decide +kernel) hPc5 (pcCall := 0x600903d0#32) (target := PC_FE_SQR)
      (hi := 0) (lo := 1212)
      (vA0 := st5.data.regs.X2 + 288#32) (vA1 := st5.data.regs.X2 + 192#32) rfl
  have hSp5 : st5.data.regs.X2 = spB := congrArg P384Callee.sp hCal5
  obtain ⟨nSq, st6, ws6, hSq, hPc6, hAbi6, hMem6⟩ :=
    arr_fe_sqr_slot (base := spB) (nCal := 96) (n := 8) (dst := 6) (src := 4)
      (vals := vals4) (wsSp := ws5)
      (frame := (P384Region.word spB 0 wPad0).asSep ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 49 bs).asSep ⋆ frame)))))
      (by omega) (by omega) (by omega) (by omega) (by omega) hSpBAl hArrWrap
      hPc5c2 hRa5c2 (by decide) ((hAbi5c2 .sp rfl).trans hSp5) hSpBAl
      (by simpa [hSp5] using hA0_6) (by simpa [hSp5] using hA1_6)
      (by rw [hV4, hYm0Val]; exact hYm0Lt)
      (by rw [hDm5c2]; dsimp only [spB] at hMem5' ⊢; fperm)
  rw [hV4, hYm0Val] at hMem6
  let sqFe : Fe12 := fe12OfNat (montSqr ym0Nat)
  have hSqVal : fe12Val sqFe = montSqr ym0Nat :=
    fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montSqr_lt _) p384_lt_R384)
  let vals5 := fe12Upd vals4 6 sqFe
  have hCal6 : p384CalleeOfRf st6.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32, s2 := 1#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi5c2.trans hAbi6), hCal5]
  obtain ⟨st6c, hC7, hPc6c, hRa6c, hA0_7, hA1_7, hAbi6c, hDm6c⟩ :=
    p384Pure_then_call2 (tr :=
      [ (0x600903d8#32, 2, .ADDI .a0 .sp (.int64 288)),
        (0x600903da#32, 2, .ADDI .a1 .sp (.int64 144)) ])
      (by decide +kernel) hPc6 (pcCall := 0x600903dc#32) (target := PC_FE_NE)
      (hi := 1) (lo := -968)
      (vA0 := st6.data.regs.X2 + 288#32) (vA1 := st6.data.regs.X2 + 144#32) rfl
  obtain ⟨r63, hOp63, _⟩ :=
    fe12Arr_open2 (base := spB) (n := 8) (dst := 6) (src := 3) (vals := vals5)
      (by omega) (by omega) (by omega)
  rw [show BitVec.ofNat 32 (48 * 6) = 288#32 from rfl,
    show BitVec.ofNat 32 (48 * 3) = 144#32 from rfl] at hOp63
  have hv5_6 : vals5 6 = sqFe := by simp [vals5]
  have hv5_3 : vals5 3 = fe12OfNat rhsNat := by simp [vals5, hV3, fe12Upd]
  have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
  have hStk7 := stackSep_borrow spB 92 4 ws6 (by omega)
  obtain ⟨nNe, st7, ws7a, hNe, hPc7, _, hA0_ne, hAbi7, hMem7⟩ :=
    fe_ne_spec (a := sqFe) (b := fe12OfNat rhsNat) (wsSp := fun i => ws6 (92 + i))
      (frame := stackSep (spB - BitVec.ofNat 32 (4 * 4)) 92 ws6 ⋆
        ((P384Region.word spB 0 wPad0).asSep ⋆ (r63 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))))
      hPc6c hRa6c (by decide) ((hAbi6c .sp rfl).trans hSp6) hSpBAl (by omega)
      (by simpa [hSp6] using hA0_7) (by simpa [hSp6] using hA1_7)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by rw [bv32_add_toNat_of_le (by omega)]; omega)
      (by
        rw [hDm6c]
        rw [show (96 : Nat) = 92 + 4 from rfl, hStk7, hOp63, hv5_6, hv5_3] at hMem6
        fperm)
  rw [hSqVal, hRhsVal] at hA0_ne
  obtain ⟨ws7, hMem7'⟩ := stackSep_return (spB := spB) (nDrop := 92) (nUse := 4) (by omega)
    (dmem := st7.data.dmem)
    (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals5 ⋆
      ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
    (by rw [hOp63, hv5_6, hv5_3]; fperm)
  rw [show (92 + 4 : Nat) = 96 from rfl] at hMem7'
  have hCal7 : p384CalleeOfRf st7.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := spB, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32, s2 := 1#32 } := by
    rw [p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7), hCal6]
  have hBrSq := p384Step_beq_at 0x600903e4#32 2 .a0 .x0 188 hPc7
  have hX0_7 : st7.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_ne, hX0_7] at hBrSq
  by_cases hSqrEq : montSqr ym0Nat = rhsNat
  · rw [parseSec1CompAux_eq_if hSqrEq]
    simp only [hSqrEq, ne_eq, not_true_eq_false, beq_self_eq_true, ↓reduceIte] at hBrSq
    rw [show 0x600903e4#32 + (188 : Int64).toBitVec.setWidth 32 = 0x600904a0#32 by decide] at hBrSq
    obtain ⟨nP, stF, wsSp', hP, hPcF, hRaF, hAbiF, hResF⟩ :=
      parse_sec1_comp_parity (stP := ⟨st7.data, p384Pc64 0x600904a0#32⟩)
        (xmNat := xmNat) (ym0Nat := ym0Nat) (tag := bs 0) (valsP := vals5) (wsCal := ws7)
        (frame := (P384Region.byte pSec 49 bs).asSep ⋆ frame)
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 hYm0Lt
        (by simp [vals5, hV2, fe12Upd])
        (by simp [vals5, hV4, fe12Upd]) rfl hCal7 (by dsimp only [spB] at hMem7' ⊢; fperm)
    refine ⟨_, stF, wsSp', (((hC6.trans hSq).trans (hC7.trans hNe)).trans hBrSq).trans hP,
      hPcF, hRaF, hAbiF, ?_⟩
    by_cases hPar : montMul ym0Nat 1 % 2 = (bs 0).toNat % 2
    · simp only [hPar, ne_eq, not_true_eq_false, ↓reduceIte] at hResF ⊢
      rw [parseSec1Post_some]
      fperm
    · simp only [hPar, ne_eq, not_false_eq_true, ↓reduceIte] at hResF ⊢
      by_cases hY0 : montMul ym0Nat 1 = 0
      · simp only [hY0, ↓reduceIte] at hResF ⊢
        rw [parseSec1Post_none]
        fperm
      · simp only [hY0, ↓reduceIte] at hResF ⊢
        rw [parseSec1Post_some]
        fperm
  · rw [parseSec1CompAux_eq_none hSqrEq]
    simp only [hSqrEq, ne_eq, not_false_eq_true, show (1#32 == 0#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hBrSq
    rw [show 0x600903e4#32 + BitVec.ofNat 32 2 = 0x600903e6#32 by decide] at hBrSq
    obtain ⟨st8, hSw, hPc8, hR8, hMem8⟩ :=
      p384Step_sw_word (st0 := ⟨st7.data, p384Pc64 0x600903e6#32⟩) (pc := 0x600903e6#32)
        (base := pOut) (v := 1#32) (sz := 4) (n := 1) (k := 0)
        (rs2 := .s2) (breg := .s0) (imm := 0) (by decide) (by decide +kernel) (by decide) rfl
        (congrArg P384Callee.s0 hCal7) (congrArg P384Callee.s2 hCal7)
        hOutAl (by omega) (by decide) (by omega) (by fperm)
    have hTagEq : (P384Region.word pOut 1 (fun j => if j == 0 then 1#32 else oldTag)).asSep =
        (P384Region.word pOut 1 (fun _ => 1#32)).asSep :=
      wordRegion_congr (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        rfl)
    rw [hTagEq] at hMem8
    obtain ⟨st9, hJmp, hPc9, hR9, hDm9⟩ :=
      p384Step_j_at 0x600903ea#32 0x600904ce#32 2 228 (by simpa using hPc8)
    have hCal9 : p384CalleeOfRf st9.data.regs = p384CalleeOfRf st7.data.regs := by
      rw [hR9]
      unfold p384CalleeOfRf
      rw [hR8 .sp, hR8 .gp, hR8 .tp, hR8 .s0, hR8 .s1, hR8 .s2, hR8 .s3, hR8 .s4, hR8 .s5,
          hR8 .s6, hR8 .s7, hR8 .s8, hR8 .s9, hR8 .s10, hR8 .s11]
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_epilogue (valsE := vals5)
        (frame := (P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame))))
        hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hSv3 hPc9
        (congrArg P384Callee.sp (hCal9.trans hCal7))
        (by
          have hC := hCal9.trans hCal7
          have hS0' : st9.data.regs.get .s0 = pOut := congrArg P384Callee.s0 hC
          have hS1' : st9.data.regs.get .s1 = (bs 0).toBitVec.zeroExtend 32 :=
            congrArg P384Callee.s1 hC
          have hS2' : st9.data.regs.get .s2 = 1#32 := congrArg P384Callee.s2 hC
          change p384CalleeOfRf st9.data.regs = _
          rw [hC, hS0', hS1', hS2'])
        (by rw [hDm9]; fperm)
    exact ⟨_, stF, wsSp',
      (((hC6.trans hSq).trans (hC7.trans hNe)).trans hBrSq).trans ((hSw.trans hJmp).trans hE),
      hPcF, hRaF, hAbiF, (parseSec1Post_none ..).mpr hMemF⟩

theorem parse_sec1_comp {st0 stC : MachineState 32}
    {ra sp pOut pSec oldTag : BitVec 32} {secLen : Nat} {oldX oldY : Fe12}
    {bs : Nat → UInt8} {wsCal wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 784 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSecPos : 0 < secLen) (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hTag23 : bs 0 = 0x02 ∨ bs 0 = 0x03)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s2)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv2 : wSv 2 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv3 : wSv 3 = ra)
    (hPcC : stC.pc = p384Pc64 0x6009035a#32)
    (hCalC : p384CalleeOfRf stC.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 400#32, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32 })
    (hA1C : stC.data.regs.get .a1 = pSec)
    (hA2C : stC.data.regs.get .a2 = BitVec.ofNat 32 secLen)
    (hMemC : stC.data.dmem =⋆ stackSep (sp - 400#32) 96 wsCal ⋆
      ((P384Region.word (sp - 400#32) 0 wPad0).asSep ⋆
      (fe12Arr (sp - 400#32) 8 vals0 ⋆
      ((P384Region.word ((sp - 400#32) + 384#32) 4 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldX oldY ⋆
      ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n stC stF ∧
      stF.pc = p384Pc64 ra ∧
      stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      parseSec1Post sp pOut pSec secLen oldX oldY bs wsSp' frame stF.data.dmem
        (parseSec1PubkeySpec ((List.range secLen).map bs)) := by
  let spB : BitVec 32 := sp - 400#32
  have hSpBToNat : spB.toNat = sp.toNat - 400 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 400 ≤ 2 ^ 32 := by have := sp.isLt; omega
  have hArrWrap : spB.toNat + 48 * 8 ≤ 2 ^ 32 := by omega
  have hCons : (List.range secLen).map bs =
      bs 0 :: (List.range (secLen - 1)).map (fun i => bs (1 + i)) := by
    cases secLen with
    | zero => omega
    | succ m =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp, Nat.add_comm]
  have hNot4 : bs 0 ≠ 0x04 := by rcases hTag23 with h | h <;> rw [h] <;> decide
  rw [hCons]
  unfold parseSec1PubkeySpec
  simp only [hNot4, hTag23, ↓reduceIte, List.length_map, List.length_range]
  -- Check `secLen = 49` (`0x6009_035a: addi a0, a2, -49; bnez a0, +364` -> `0x6009_04ca`)
  obtain ⟨r0, st0a, hP0a, hPc0a, hR0a, hOut0a, hDm0a⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009035a#32, 4, .ADDI .a0 .a2 (.int64 (-49)))])
      (by decide +kernel) hPcC
      (fun r => ((r.get .a0).eval, (r.get .a1).eval, p384CalleeOfSym r))
      (stC.data.regs.X12 + (-49 : Int64).toBitVec.setWidth 32, stC.data.regs.X11,
        p384CalleeOfRf stC.data.regs) rfl
  have hCal0a : p384CalleeOfRf st0a.data.regs = p384CalleeOfRf stC.data.regs := by
    have hEq := congrArg (fun q => q.2.2) hOut0a
    unfold p384CalleeOfRf
    rw [hR0a .sp, hR0a .gp, hR0a .tp, hR0a .s0, hR0a .s1, hR0a .s2, hR0a .s3, hR0a .s4, hR0a .s5,
        hR0a .s6, hR0a .s7, hR0a .s8, hR0a .s9, hR0a .s10, hR0a .s11]
    exact hEq
  have hA0_0a : st0a.data.regs.get .a0 =
      BitVec.ofNat 32 secLen + (-49 : Int64).toBitVec.setWidth 32 :=
    ((hR0a .a0).trans (congrArg Prod.fst hOut0a)).trans (congrArg (· + _) hA2C)
  have hA1_0a : st0a.data.regs.get .a1 = pSec :=
    ((hR0a .a1).trans (congrArg (fun q => q.2.1) hOut0a)).trans hA1C
  have hBr49 := p384Step_bne_at 0x6009035e#32 4 .a0 .x0 364 hPc0a
  have hX0_0a : st0a.data.regs.get .x0 = 0#32 := rfl
  rw [hA0_0a, hX0_0a] at hBr49
  have hNe49 : (BitVec.ofNat 32 secLen + (-49 : Int64).toBitVec.setWidth 32 != 0#32) =
      decide (secLen - 1 ≠ 48) := by
    by_cases h : secLen - 1 = 48
    · have h49 : secLen = 49 := by omega
      rw [h49]; decide
    · simp only [h, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro hEq
      have hEq49 : BitVec.ofNat 32 secLen = 49#32 := by
        have := congrArg (· + 49#32) hEq
        simpa [BitVec.add_assoc] using this
      have hN := congrArg BitVec.toNat hEq49
      have hSecLt : secLen < 2 ^ 32 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSecLt] at hN
      change secLen = 49 at hN
      omega
  rw [hNe49] at hBr49
  by_cases hLen48 : secLen - 1 = 48
  · simp only [hLen48, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
    ↓reduceIte] at hBr49 ⊢
    rw [show 0x6009035e#32 + BitVec.ofNat 32 4 = 0x60090362#32 by decide] at hBr49
    have hSec49 : secLen = 49 := by omega
    subst hSec49
    -- Call 1: `fe_from_be_bytes(slot 1, pSec + 1)`
    obtain ⟨st1c, hC1, hPc1c, hRa1c, hA0_1, hA1_1, hAbi1c, hDm1c⟩ :=
      p384Pure_then_call2 (tr :=
        [ (0x60090362#32, 2, .ADDI .a1 .a1 (.int64 1)),
          (0x60090364#32, 2, .ADDI .a0 .sp (.int64 48)) ])
        (by decide +kernel)
        (show (⟨st0a.data, p384Pc64 0x60090362#32⟩ : MachineState 32).pc =
          p384Pc64 0x60090362#32 from rfl)
        (pcCall := 0x60090366#32) (target := PC_FE_FROM_BE_BYTES) (hi := 0) (lo := -130)
        (vA0 := st0a.data.regs.X2 + 48#32) (vA1 := st0a.data.regs.X11 + 1#32) rfl
    obtain ⟨r1, hOp1, hCl1⟩ :=
      fe12Arr_open1 (base := spB) (n := 8) (j := 1) (vals := vals0) (by omega)
    rw [show BitVec.ofNat 32 (48 * 1) = 48#32 from rfl] at hOp1 hCl1
    have hSecSp := byteRegion_split pSec 49 1 bs (by omega) (by omega)
    rw [show BitVec.ofNat 32 1 = 1#32 from rfl] at hSecSp
    have hSp0a : st0a.data.regs.X2 = spB := congrArg P384Callee.sp (hCal0a.trans hCalC)
    have hStk1 := stackSep_borrow spB 92 4 wsCal (by omega)
    obtain ⟨nBe, st1, ws1a, hBe, hPc1, _, hAbi1, hMem1⟩ :=
      fe_from_be_bytes_spec (old := vals0 1) (bs := fun i => bs (1 + i))
        (wsSp := fun i => wsCal (92 + i))
        (frame := stackSep (spB - BitVec.ofNat 32 (4 * 4)) 92 wsCal ⋆
          ((P384Region.word spB 0 wPad0).asSep ⋆ (r1 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 1 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))))
        hPc1c hRa1c (by decide) ((hAbi1c .sp rfl).trans hSp0a) hSpBAl (by omega)
        (by simpa [hSp0a] using hA0_1)
        (by simpa [show st0a.data.regs.X11 = pSec from hA1_0a] using hA1_1)
        (bv32_add_align4 hSpBAl (by decide) (by omega))
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by rw [bv32_add_toNat_of_le (by change pSec.toNat + 1 < 2 ^ 32; omega)]; omega)
        (by
          rw [hDm1c, hDm0a]
          dsimp only [spB] at hStk1 hOp1 hMemC ⊢
          rw [show (96 : Nat) = 92 + 4 from rfl, hStk1, hOp1, hSecSp] at hMemC
          fperm)
    let xNat := beBytesVal ((List.range 48).map (fun i => bs (1 + i)))
    let xFe : Fe12 := fe12OfNat xNat
    have hXVal : fe12Val xFe = xNat := fe12Val_fe12OfNat_of_lt (beBytesVal_lt_R384_of_len48 _)
    let vals1 := fe12Upd vals0 1 xFe
    obtain ⟨ws1, hMem1'⟩ := stackSep_return (spB := spB) (nDrop := 92) (nUse := 4) (by omega)
      (dmem := st1.data.dmem)
      (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals1 ⋆
        ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
        (affSep (pOut + 4#32) oldX oldY ⋆ ((P384Region.byte pSec 49 bs).asSep ⋆
        (P384RodataSep ⋆ frame)))))))
      (by rw [← hCl1 xFe, hSecSp]; fperm)
    rw [show (92 + 4 : Nat) = 96 from rfl] at hMem1'
    have hCal1 : p384CalleeOfRf st1.data.regs = p384CalleeOfRf stC.data.regs :=
      (p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi1)).trans hCal0a
    -- Call 2: `ge(slot 1, RO_P)`
    obtain ⟨st1c2, hC2, hPc1c2, hRa1c2, hA0_2, hA1_2, hAbi1c2, hDm1c2⟩ :=
      p384Pure_then_call2 (tr :=
        [ (0x6009036e#32, 4, .LUI .a1 (.int64 393361)),
          (0x60090372#32, 4, .ADDI .a1 .a1 (.int64 340)),
          (0x60090376#32, 2, .ADDI .a0 .sp (.int64 48)) ])
        (by decide +kernel) hPc1 (pcCall := 0x60090378#32) (target := PC_GE) (hi := 0) (lo := 1112)
        (vA0 := st1.data.regs.X2 + 48#32) (vA1 := RO_P) rfl
    obtain ⟨r2, hOp2, _⟩ := fe12Arr_open1 (base := spB) (n := 8) (j := 1) (vals := vals1) (by omega)
    rw [show BitVec.ofNat 32 (48 * 1) = 48#32 from rfl] at hOp2
    obtain ⟨roP, hRoP⟩ := rodata_pull_P
    have hv1_1 : vals1 1 = xFe := by simp [vals1]
    have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp (hCal1.trans hCalC)
    obtain ⟨nGe, st2, hGe, hPc2, _, hA0_ge, hAbi2, hMem2⟩ :=
      ge_spec (a := xFe) (b := P_FE)
        (frame := stackSep spB 96 ws1 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆ (r2 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
          (affSep (pOut + 4#32) oldX oldY ⋆ ((P384Region.byte pSec 49 bs).asSep ⋆
          (roP ⋆ frame))))))))
        hPc1c2 hRa1c2 (by decide) (by simpa [hSp1] using hA0_2) hA1_2
        (bv32_add_align4 hSpBAl (by decide) (by omega))
        (by rw [bv32_add_toNat_of_le (by omega)]; omega)
        (by decide) (by decide)
        (by rw [hDm1c2]; rw [hOp2, hv1_1, hRoP] at hMem1'; fperm)
    rw [hXVal, fe12Val_P] at hA0_ge
    have hMem2' : st2.data.dmem =⋆ stackSep spB 96 ws1 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
        (fe12Arr spB 8 vals1 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
        ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))) := by
      rw [hOp2, hv1_1, hRoP]; fperm
    have hCal2 : p384CalleeOfRf st2.data.regs = p384CalleeOfRf stC.data.regs :=
      (p384CalleeOfRf_eq_of_abi (hAbi1c2.trans hAbi2)).trans hCal1
    have hBrGe := p384Step_bne_at 0x60090380#32 4 .a0 .x0 330 hPc2
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_ge, hX0_2] at hBrGe
    by_cases hGeP : p384 ≤ xNat
    · have hGeP' : p384 ≤ beBytesVal ((List.range 48).map (fun i => bs (1 + i))) := hGeP
      simp only [hGeP', ↓reduceIte]
      simp only [hGeP, show (1#32 != 0#32) = true by decide, ↓reduceIte] at hBrGe
      rw [show 0x60090380#32 + (330 : Int64).toBitVec.setWidth 32 =
        0x600904ca#32 by decide] at hBrGe
      obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_sec1_err (stE := ⟨st2.data, p384Pc64 0x600904ca#32⟩) (valsE := vals1)
          (frame := affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame)))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 rfl
          (congrArg P384Callee.sp (hCal2.trans hCalC))
          (congrArg P384Callee.s0 (hCal2.trans hCalC))
          (by
            have hC := hCal2.trans hCalC
            have hS1' : st2.data.regs.get .s1 = (bs 0).toBitVec.zeroExtend 32 :=
              congrArg P384Callee.s1 hC
            have hS2' : st2.data.regs.get .s2 = (p384CalleeOfRf st0.data.regs).s2 :=
              congrArg P384Callee.s2 hC
            change p384CalleeOfRf st2.data.regs = _
            rw [hC, hS1', hS2'])
          (by dsimp only [spB] at hMem2' ⊢; exact hMem2')
      exact ⟨_, stF, wsSp',
        ((((hP0a.trans hBr49).trans (hC1.trans hBe)).trans (hC2.trans hGe)).trans hBrGe).trans hE,
        hPcF, hRaF, hAbiF, (parseSec1Post_none ..).mpr hMemF⟩
    · have hGeP' : ¬(p384 ≤ beBytesVal ((List.range 48).map (fun i => bs (1 + i)))) := hGeP
      simp only [hGeP', ↓reduceIte]
      simp only [hGeP, show (0#32 != 0#32) = false by decide, Bool.false_eq_true,
        ↓reduceIte] at hBrGe
      rw [show 0x60090380#32 + BitVec.ofNat 32 4 = 0x60090384#32 by decide] at hBrGe
      have hXLt : xNat < p384 := by omega
      -- Call 3: `fe_mul(slot 2, slot 1, RO_R2_MOD_P)` -> `xm`
      obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
        p384Pure_then_call3 (tr :=
          [ (0x60090384#32, 4, .LUI .a2 (.int64 393361)),
            (0x60090388#32, 4, .ADDI .a2 .a2 (.int64 388)),
            (0x6009038c#32, 2, .ADDI .a0 .sp (.int64 96)),
            (0x6009038e#32, 2, .ADDI .a1 .sp (.int64 48)) ])
          (by decide +kernel)
          (show (⟨st2.data, p384Pc64 0x60090384#32⟩ : MachineState 32).pc =
            p384Pc64 0x60090384#32 from rfl)
          (pcCall := 0x60090390#32) (target := PC_FE_MUL) (hi := 0) (lo := 1258)
          (vA0 := st2.data.regs.X2 + 96#32) (vA1 := st2.data.regs.X2 + 48#32)
          (vA2 := RO_R2_MOD_P) rfl
      obtain ⟨r21, hOp21, hCl21⟩ :=
        fe12Arr_open2 (base := spB) (n := 8) (dst := 2) (src := 1) (vals := vals1)
          (by omega) (by omega) (by omega)
      rw [show BitVec.ofNat 32 (48 * 2) = 96#32 from rfl,
        show BitVec.ofNat 32 (48 * 1) = 48#32 from rfl] at hOp21 hCl21
      obtain ⟨roPR2, hRoPR2⟩ := rodata_pull_P_R2P
      have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp (hCal2.trans hCalC)
      have hStk3 := stackSep_borrow spB 40 56 ws1 (by omega)
      obtain ⟨nM, st3, ws3a, hM, hPc3, _, hAbi3, hMem3⟩ :=
        fe_mul_p_spec (wsSp := fun i => ws1 (40 + i)) (old := vals1 2) (a := vals1 1)
          (b := R2_MOD_P_FE)
          (frame := stackSep (spB - BitVec.ofNat 32 (4 * 56)) 40 ws1 ⋆
            ((P384Region.word spB 0 wPad0).asSep ⋆ (r21 ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 49 bs).asSep ⋆ (roPR2 ⋆ frame))))))))
          hPc2c hRa2c (by decide) ((hAbi2c .sp rfl).trans hSp2) hSpBAl (by omega)
          (by simpa [hSp2] using hA0_3) (by simpa [hSp2] using hA1_3) hA2_3
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by decide) (by decide)
          (by rw [hv1_1, hXVal]; exact hXLt) (by rw [fe12Val_R2_MOD_P]; exact p384R2_lt)
          (by
            rw [hDm2c]
            rw [show (96 : Nat) = 40 + 56 from rfl, hStk3, hOp21, hRoPR2] at hMem2'
            fperm)
      rw [hv1_1, hXVal, fe12Val_R2_MOD_P] at hMem3
      rw [hv1_1] at hCl21
      let xmNat := montMul xNat p384R2
      let xmFe : Fe12 := fe12OfNat xmNat
      have hXmVal : fe12Val xmFe = xmNat :=
        fe12Val_fe12OfNat_of_lt (Nat.lt_trans (montMul_lt _ _) p384_lt_R384)
      let vals2 := fe12Upd vals1 2 xmFe
      obtain ⟨ws3, hMem3'⟩ := stackSep_return (spB := spB) (nDrop := 40) (nUse := 56) (by omega)
        (dmem := st3.data.dmem)
        (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals2 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
        (by rw [← hCl21 xmFe, hRoPR2]; fperm)
      rw [show (40 + 56 : Nat) = 96 from rfl] at hMem3'
      have hCal3 : p384CalleeOfRf st3.data.regs = p384CalleeOfRf stC.data.regs :=
        (p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3)).trans hCal2
      -- Call 4: `curve_rhs(slot 3, slot 2)` -> `rhs`
      obtain ⟨st3c, hC4, hPc3c, hRa3c, hA0_4, hA1_4, hAbi3c, hDm3c⟩ :=
        p384Pure_then_call2 (tr :=
          [ (0x60090398#32, 2, .ADDI .a0 .sp (.int64 144)),
            (0x6009039a#32, 2, .ADDI .a1 .sp (.int64 96)) ])
          (by decide +kernel) hPc3 (pcCall := 0x6009039c#32) (target := PC_CURVE_RHS)
          (hi := 1) (lo := -1434)
          (vA0 := st3.data.regs.X2 + 144#32) (vA1 := st3.data.regs.X2 + 96#32) rfl
      obtain ⟨r32, hOp32, hCl32⟩ :=
        fe12Arr_open2 (base := spB) (n := 8) (dst := 3) (src := 2) (vals := vals2)
          (by omega) (by omega) (by omega)
      rw [show BitVec.ofNat 32 (48 * 3) = 144#32 from rfl,
        show BitVec.ofNat 32 (48 * 2) = 96#32 from rfl] at hOp32 hCl32
      have hv2_2 : vals2 2 = xmFe := by simp [vals2]
      have hSp3 : st3.data.regs.X2 = spB := congrArg P384Callee.sp (hCal3.trans hCalC)
      obtain ⟨nRhs, st4, ws4, hRhs, hPc4, _, hAbi4, hMem4⟩ :=
        curve_rhs_spec (wsSp := ws3) (old := vals2 3) (x := vals2 2)
          (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (r32 ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 49 bs).asSep ⋆ frame))))))
          hPc3c hRa3c (by decide) ((hAbi3c .sp rfl).trans hSp3) hSpBAl (by omega)
          (by simpa [hSp3] using hA0_4) (by simpa [hSp3] using hA1_4)
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by rw [hv2_2, hXmVal]; exact montMul_lt _ _)
          (by rw [hDm3c]; rw [hOp32] at hMem3'; fperm)
      rw [hv2_2, hXmVal] at hMem4
      rw [hv2_2] at hCl32
      let rhsNat := curveRhsMont xmNat
      let rhsFe : Fe12 := fe12OfNat rhsNat
      have hRhsVal : fe12Val rhsFe = rhsNat :=
        fe12Val_fe12OfNat_of_lt (Nat.lt_trans (curveRhsMont_lt _) p384_lt_R384)
      let vals3 := fe12Upd vals2 3 rhsFe
      have hMem4' : st4.data.dmem =⋆ stackSep spB 96 ws4 ⋆ ((P384Region.word spB 0 wPad0).asSep ⋆
          (fe12Arr spB 8 vals3 ⋆ ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame))))))) := by
        rw [← hCl32 rhsFe]; fperm
      have hCal4 : p384CalleeOfRf st4.data.regs = p384CalleeOfRf stC.data.regs :=
        (p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4)).trans hCal3
      -- Call 5: `mont_pow(slot 4, slot 3, P_PLUS_1_DIV_4, P, 1, R_MOD_P)` (also sets `s2 = 1`)
      let c5Raw : P384Callee := { p384CalleeOfRf st4.data.regs with s2 := 0#32 + 1#32 }
      obtain ⟨r5a, st5a, hP5a, hPc5a, hR5a, hOut5a, hDm5a⟩ :=
        p384Trace_pure_checkpoint (tr :=
          [ (0x600903a4#32, 4, .LUI .a2 (.int64 393361)),
            (0x600903a8#32, 4, .ADDI .a2 .a2 (.int64 436)),
            (0x600903ac#32, 4, .LUI .a3 (.int64 393361)),
            (0x600903b0#32, 4, .ADDI .a3 .a3 (.int64 340)),
            (0x600903b4#32, 4, .LUI .a5 (.int64 393361)),
            (0x600903b8#32, 4, .ADDI .a5 .a5 (.int64 484)),
            (0x600903bc#32, 2, .ADDI .a0 .sp (.int64 192)),
            (0x600903be#32, 2, .ADDI .a1 .sp (.int64 144)),
            (0x600903c0#32, 2, .ADDI .a4 .x0 (.int64 1)),
            (0x600903c2#32, 2, .ADDI .s2 .x0 (.int64 1)) ])
          (by decide +kernel) hPc4
          (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, (r.get .a3).eval,
            (r.get .a4).eval, (r.get .a5).eval, p384CalleeOfSym r))
          (st4.data.regs.X2 + 192#32, st4.data.regs.X2 + 144#32, RO_P_PLUS_1_DIV_4, RO_P,
            0#32 + 1#32, RO_R_MOD_P, c5Raw) rfl
      obtain ⟨st5c, hCallMp, hPc5c, hRa5c, hR5c, hDm5c⟩ :=
        p384Step_call_at 0x600903c4#32 PC_MONT_POW 1 (-1672) hPc5a
      have hCal5c : p384CalleeOfRf st5c.data.regs =
          { p384CalleeOfRf st0.data.regs with
            sp := spB, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32, s2 := 1#32 } := by
        have hEq : p384CalleeOfSym r5a = c5Raw := congrArg (fun q => q.2.2.2.2.2.2) hOut5a
        rw [p384CalleeOfRf_eq_of_abi (p384AbiPreserved_of_ne_ra hR5c)]
        unfold p384CalleeOfRf
        rw [hR5a .sp, hR5a .gp, hR5a .tp, hR5a .s0, hR5a .s1, hR5a .s2, hR5a .s3, hR5a .s4,
          hR5a .s5,
            hR5a .s6, hR5a .s7, hR5a .s8, hR5a .s9, hR5a .s10, hR5a .s11]
        change p384CalleeOfSym r5a = _
        rw [hEq]
        dsimp only [c5Raw]
        rw [hCal4, hCalC]
        simp only [show (0#32 + 1#32 : BitVec 32) = 1#32 from rfl]
        rfl
      obtain ⟨r43, hOp43, hCl43⟩ :=
        fe12Arr_open2 (base := spB) (n := 8) (dst := 4) (src := 3) (vals := vals3)
          (by omega) (by omega) (by omega)
      rw [show BitVec.ofNat 32 (48 * 4) = 192#32 from rfl,
        show BitVec.ofNat 32 (48 * 3) = 144#32 from rfl] at hOp43 hCl43
      obtain ⟨roSq, hRoSq⟩ := rodata_pull_sqrt
      have hv3_3 : vals3 3 = rhsFe := by simp [vals3]
      have hSp4 : st4.data.regs.X2 = spB := congrArg P384Callee.sp (hCal4.trans hCalC)
      have hSp5c : st5c.data.regs.get .sp = spB := congrArg P384Callee.sp hCal5c
      have hStk5 := stackSep_borrow spB 4 92 ws4 (by omega)
      obtain ⟨nMp, st5, ws5a, hMp, hPc5, _, hAbi5, hMem5⟩ :=
        mont_pow_spec (mul := montMul) (wsSp := fun i => ws4 (4 + i))
          (old := vals3 4) (base := vals3 3) (exp := P_PLUS_1_DIV_4_FE) (m := P_FE)
          (oneMont := R_MOD_P_FE) (m0inv := 1#32)
          (pExp := RO_P_PLUS_1_DIV_4) (pM := RO_P) (pOne := RO_R_MOD_P)
          (frame := stackSep (spB - BitVec.ofNat 32 (4 * 92)) 4 ws4 ⋆
            ((P384Region.word spB 0 wPad0).asSep ⋆ (r43 ⋆
            ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
            ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
            ((P384Region.byte pSec 49 bs).asSep ⋆ (roSq ⋆ frame))))))))
          hPc5c hRa5c (by decide) hSp5c hSpBAl (by omega)
          (by
            simpa [hSp4] using ((hR5c .a0 (by decide)).trans
              ((hR5a .a0).trans (congrArg Prod.fst hOut5a))))
          (by
            simpa [hSp4] using ((hR5c .a1 (by decide)).trans
              ((hR5a .a1).trans (congrArg (fun q => q.2.1) hOut5a))))
          ((hR5c .a2 (by decide)).trans ((hR5a .a2).trans (congrArg (fun q => q.2.2.1) hOut5a)))
          ((hR5c .a3 (by decide)).trans ((hR5a .a3).trans (congrArg (fun q => q.2.2.2.1) hOut5a)))
          (by
            simpa using ((hR5c .a4 (by decide)).trans
              ((hR5a .a4).trans (congrArg (fun q => q.2.2.2.2.1) hOut5a))))
          ((hR5c .a5 (by decide)).trans
            ((hR5a .a5).trans (congrArg (fun q => q.2.2.2.2.2.1) hOut5a)))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (bv32_add_align4 hSpBAl (by decide) (by omega))
          (by rw [bv32_add_toNat_of_le (by omega)]; omega)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by rw [fe12Val_P]; exact p384_p0inv)
          (by rw [hv3_3, hRhsVal, fe12Val_P]; exact curveRhsMont_lt _)
          (by rw [fe12Val_P, fe12Val_R_MOD_P]; decide)
          (fun x y hx hy => by
            rw [fe12Val_P] at hx hy ⊢
            exact ⟨ciosMontMul_p384 hx hy, montMul_lt x y⟩)
          (by
            rw [hDm5c, hDm5a]
            rw [show (96 : Nat) = 4 + 92 from rfl, hStk5, hOp43, hRoSq] at hMem4'
            fperm)
      rw [hv3_3, hRhsVal, fe12Val_P_PLUS_1_DIV_4, fe12Val_R_MOD_P] at hMem5
      rw [hv3_3] at hCl43
      let ym0Nat := montPowSpec montMul rhsNat p384Plus1Div4 p384RMod
      have hYm0Lt : ym0Nat < p384 := by
        have h1 := (montPowSpec_fromMont (mul := montMul) p384_pos p384R_mul_RInv
          (fun _ _ _ _ => rfl) (curveRhsMont_lt xmNat) (by decide : p384Plus1Div4 < R384)).1
        rwa [p384R_mod_eq] at h1
      let ym0Fe : Fe12 := fe12OfNat ym0Nat
      have hYm0Val : fe12Val ym0Fe = ym0Nat :=
        fe12Val_fe12OfNat_of_lt (Nat.lt_trans hYm0Lt p384_lt_R384)
      let vals4 := fe12Upd vals3 4 ym0Fe
      obtain ⟨ws5, hMem5'⟩ := stackSep_return (spB := spB) (nDrop := 4) (nUse := 92) (by omega)
        (dmem := st5.data.dmem)
        (frame := (P384Region.word spB 0 wPad0).asSep ⋆ (fe12Arr spB 8 vals4 ⋆
          ((P384Region.word (spB + 384#32) 4 wSv).asSep ⋆
          ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec 49 bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))
        (by rw [← hCl43 ym0Fe, hRoSq]; fperm)
      rw [show (4 + 92 : Nat) = 96 from rfl] at hMem5'
      have hCal5 : p384CalleeOfRf st5.data.regs =
          { p384CalleeOfRf st0.data.regs with
            sp := spB, s0 := pOut, s1 := (bs 0).toBitVec.zeroExtend 32, s2 := 1#32 } := by
        rw [p384CalleeOfRf_eq_of_abi hAbi5, hCal5c]
      obtain ⟨nCk, stF, wsSp', hCk, hPcF, hRaF, hAbiF, hResF⟩ :=
        parse_sec1_comp_check (st5 := st5) (xmNat := xmNat) (rhsNat := rhsNat)
          (ym0Nat := ym0Nat) (ws5 := ws5) (vals4 := vals4)
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap (curveRhsMont_lt xmNat) hYm0Lt
          hSv0 hSv1 hSv2 hSv3
          (by simp [vals4, vals3, hv2_2, fe12Upd]; rfl)
          (by simp [vals4, hv3_3, fe12Upd]; rfl)
          (by simp [vals4]; rfl) hPc5 hCal5 (by dsimp only [spB] at hMem5' ⊢; exact hMem5')
      rw [have2_comp_beta]
      dsimp only [ym0Nat, rhsNat, xmNat, xNat] at hResF
      refine ⟨_, stF, wsSp',
        (((((((hP0a.trans hBr49).trans (hC1.trans hBe)).trans (hC2.trans hGe)).trans
          hBrGe).trans (hC3.trans hM)).trans (hC4.trans hRhs)).trans
          ((hP5a.trans hCallMp).trans hMp)).trans hCk,
        hPcF, hRaF, hAbiF, ?_⟩
      exact hResF
  · simp only [hLen48, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBr49 ⊢
    rw [show 0x6009035e#32 + (364 : Int64).toBitVec.setWidth 32 = 0x600904ca#32 by decide] at hBr49
    obtain ⟨nE, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_sec1_err (stE := ⟨st0a.data, p384Pc64 0x600904ca#32⟩) (valsE := vals0)
        (frame := affSep (pOut + 4#32) oldX oldY ⋆
          ((P384Region.byte pSec secLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hSv3 rfl
        (congrArg P384Callee.sp (hCal0a.trans hCalC))
        (congrArg P384Callee.s0 (hCal0a.trans hCalC))
        (by
          have hC := hCal0a.trans hCalC
          have hS1' : st0a.data.regs.get .s1 = (bs 0).toBitVec.zeroExtend 32 :=
            congrArg P384Callee.s1 hC
          have hS2' : st0a.data.regs.get .s2 = (p384CalleeOfRf st0.data.regs).s2 :=
            congrArg P384Callee.s2 hC
          change p384CalleeOfRf st0a.data.regs = _
          rw [hC, hS1', hS2'])
        (by rw [hDm0a]; exact hMemC)
    exact ⟨_, stF, wsSp', (hP0a.trans hBr49).trans hE, hPcF, hRaF, hAbiF,
      (parseSec1Post_none ..).mpr hMemF⟩


end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
