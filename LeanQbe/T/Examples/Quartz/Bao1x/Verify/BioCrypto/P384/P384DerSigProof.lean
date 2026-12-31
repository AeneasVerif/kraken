/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384DerProof
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384JacAffineProof
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# RV32IMAC Lifting Proof for `parse_der_sig` (`P384DerSigProof`)

Exact machine-code lifting directly over `P384SafeSteps` (`0x6009_0218`, 352 B = 88 words stack):
- `parse_der_sig_spec`: exact strict canonical X.690 / RFC 5480 ASN.1 DER `(r, s)` decoder
  matching `parseDerSigSpec`: writes `tag = 0#32` + `affSep (pOut + 4) (fe12OfNat r) (fe12OfNat s)`
  on `some (r, s)`, and `tag = 1#32` on `none`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
open LeanQbe.T.Examples.FiatCrypto.P384Ecc

@[expose] public section

/-! ## 1. Single-Word Offset Load Helper & Traces for `parse_der_sig` (`0x6009_0218`) -/

private theorem cr_get_set_same' (cr : CryptoRegsV2) {r : Reg} (hr : r ≠ .x0) (v : RVal) :
    (cr.set r v).get r = v := by
      rw [CryptoRegsV2.get_set]
      simp [hr]

private theorem cr_get_set_ne' (cr : CryptoRegsV2) {r r' : Reg} (h : r' ≠ r) (v : RVal) :
    (cr.set r v).get r' = cr.get r' := by
      rw [CryptoRegsV2.get_set]
      simp [Ne.symm h]

/-- Single-step `LW rd, imm(breg)` loading a 1-word region directly at `base + imm` without
splitting adjacent stack regions! Reusable across `parse_der_sig`, `parse_sec1_pubkey`, and
`verify_p384_prehash_der`. -/
theorem p384Step_lw_off {st0 : MachineState 32} {pc base : BitVec 32} {sz : Nat}
    {rd breg : Reg} {imm : Int64} {w : BitVec 32} {frame : Mem 32 → Prop}
    (hRd : rd ≠ .x0) (hBreg : breg ≠ .x0)
    (hDec : p384FetchDecode pc = some (sz, ⟨.LW rd ⟨breg, .int64 imm⟩⟩))
    (hSafe : p384PcSafe pc)
    (hPc : st0.pc = p384Pc64 pc)
    (hBase : st0.data.regs.get breg = base)
    (hAl : (base + imm.toBitVec.setWidth 32).toNat % 4 = 0)
    (hWrap : (base + imm.toBitVec.setWidth 32).toNat + 4 ≤ 2 ^ 32)
    (hMem : st0.data.dmem =⋆
      (P384Region.word (base + imm.toBitVec.setWidth 32) 1 (fun _ => w)).asSep ⋆ frame) :
    ∃ st1, P384SafeSteps 1 st0 st1 ∧
      st1.pc = p384Pc64 (pc + BitVec.ofNat 32 sz) ∧
      st1.data.regs.get rd = w ∧
      (∀ r, r ≠ rd → st1.data.regs.get r = st0.data.regs.get r) ∧
      st1.data.dmem =⋆
        (P384Region.word (base + imm.toBitVec.setWidth 32) 1 (fun _ => w)).asSep ⋆ frame := by
  let imm32 := imm.toBitVec.setWidth 32
  let target := base + imm32
  let m0 : P384Mem := { P384Mem.empty with r0 := .word target 1 (fun _ => w) }
  let cr0 := (CryptoRegsV2.ofRegFile st0.data.regs).set breg (.ptr 0 target (-imm32))
  have hSub : target + (-imm32) = base := by
    dsimp only [target]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg]
    omega
  have hM0 : (⟨pc, cr0, m0⟩ : P384SymState).Matches frame st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
      breg (.ptr 0 target (-imm32)) rfl (by
          rw [hBase]
          exact hSub.symm),
      p384Mem1_matches ⟨hAl, hWrap⟩ hMem⟩
  have hGetB : cr0.get breg = .ptr 0 target (-imm32) := cr_get_set_same' _ hBreg _
  have hEff0 : (-imm32) + imm32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  have hStep : p384SymStep ⟨pc, cr0, m0⟩ = some ⟨pc + BitVec.ofNat 32 sz, cr0.set rd (.val w),
      m0⟩ := by
    rw [p384SymStep_at pc sz (.LW rd ⟨breg, .int64 imm⟩) cr0 m0 hSafe hDec]
    simp only [p384SymOp, p384SymAlu, p384SymMem, hGetB, m0, P384Mem.get]
    change (if ((-imm32 + imm32).toNat % 4 == 0 && ((-imm32 + imm32).toNat + 4).ble (4 * 1)) = true
      then some (⟨pc + BitVec.ofNat 32 sz, cr0.set rd (.val w), m0⟩ : P384SymState) else none) = _
    rw [hEff0]
    rfl
  obtain ⟨st1, hS1, hM1⟩ := p384SymStep_sound hM0 hStep
  refine ⟨st1, hS1, hM1.1, ?_, ?_, p384Mem1_unmatch hM1.2.2⟩
  · have h := (hM1.2.1 rd).1
    rw [cr_get_set_same' _ hRd] at h
    exact h
  · intro r hr
    have h := (hM1.2.1 r).1
    rw [cr_get_set_ne' _ hr] at h
    by_cases hb : r = breg
    · subst hb
      rw [hGetB] at h
      simpa [RVal.eval, hSub, hBase] using h
    · rw [cr_get_set_ne' _ hb, p384Get_ofRegFile] at h
      exact h

private theorem callee_eq_sym {r1 r2 : RegFile 32} {sr : CryptoRegsV2} {c : P384Callee}
    (hAbi : P384AbiPreserved r1 r2) (hR : ∀ reg, r1.get reg = (sr.get reg).eval)
    (hOut : p384CalleeOfSym sr = c) : p384CalleeOfRf r2 = c := by
  rw [p384CalleeOfRf_eq_of_abi hAbi]
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]
  exact hOut

private theorem callee_eq_of_eq {r1 r2 : RegFile 32} (hR : ∀ r, r2.get r = r1.get r) :
    p384CalleeOfRf r2 = p384CalleeOfRf r1 := by
  unfold p384CalleeOfRf
  rw [hR .sp, hR .gp, hR .tp, hR .s0, hR .s1, hR .s2, hR .s3, hR .s4, hR .s5,
      hR .s6, hR .s7, hR .s8, hR .s9, hR .s10, hR .s11]

private theorem callee_eq_of_ne {r1 r2 : RegFile 32} {rd : Reg}
    (hRd : p384IsCalleeSaved rd = false) (hR : ∀ r, r ≠ rd → r2.get r = r1.get r) :
    p384CalleeOfRf r2 = p384CalleeOfRf r1 :=
  p384CalleeOfRf_eq_of_abi fun r hr => hR r fun heq => by
    subst heq
    rw [hRd] at hr
    cases hr

private theorem callee_upd_s1 {r1 r2 : RegFile 32} {v : BitVec 32}
    (hS1 : r2.get .s1 = v) (hR : ∀ r, r ≠ .s1 → r2.get r = r1.get r) :
    p384CalleeOfRf r2 = { p384CalleeOfRf r1 with s1 := v } := by
  unfold p384CalleeOfRf
  rw [hR .sp (by decide), hR .gp (by decide), hR .tp (by decide), hR .s0 (by decide), hS1,
      hR .s2 (by decide), hR .s3 (by decide), hR .s4 (by decide), hR .s5 (by decide),
      hR .s6 (by decide), hR .s7 (by decide), hR .s8 (by decide), hR .s9 (by decide),
      hR .s10 (by decide), hR .s11 (by decide)]

private theorem word1_upd (base v old : BitVec 32) :
    (P384Region.word base 1 (fun j => if j == 0 then v else old)).asSep =
      (P384Region.word base 1 (fun _ => v)).asSep :=
  wordRegion_congr (fun i hi => by
    rw [show i = 0 by omega]
    rfl)

private theorem fe12Arr4_eq (base : BitVec 32) (vals : Nat → Fe12) :
    fe12Arr base 4 vals =
      fe12Sep base (vals 0) ⋆ (fe12Sep (base + 48#32) (vals 1) ⋆
      (fe12Sep (base + 96#32) (vals 2) ⋆ (fe12Sep (base + 144#32) (vals 3) ⋆
      (P384Region.word 0#32 0 (fun _ => 0#32)).asSep))) := by
  change fe12Sep base (vals 0) ⋆ (fe12Sep (base + 48#32) (vals 1) ⋆
    (fe12Sep ((base + 48#32) + 48#32) (vals 2) ⋆
    (fe12Sep (((base + 48#32) + 48#32) + 48#32) (vals 3) ⋆
    (P384Region.word 0#32 0 (fun _ => 0#32)).asSep))) = _
  rw [show (base + 48#32) + 48#32 = base + 96#32 from (BitVec.add_assoc ..).trans rfl,
    show (base + 96#32) + 48#32 = base + 144#32 by
      rw [BitVec.add_assoc]
      rfl]

private noncomputable abbrev trDsPro : List (BitVec 32 × Nat × Operation) :=
  [ (0x60090218#32, 2, .ADDI .sp .sp (.int64 (-208))),
    (0x6009021a#32, 2, .SW .ra ⟨.sp, .int64 204⟩),
    (0x6009021c#32, 2, .SW .s0 ⟨.sp, .int64 200⟩),
    (0x6009021e#32, 2, .SW .s1 ⟨.sp, .int64 196⟩),
    (0x60090220#32, 2, .ADDI .a3 .x0 (.int64 1)),
    (0x60090222#32, 2, .ADD .s0 .x0 .a0) ]

private noncomputable abbrev trDsEpi : List (BitVec 32 × Nat × Operation) :=
  [ (0x600902a2#32, 2, .LW .ra ⟨.sp, .int64 204⟩),
    (0x600902a4#32, 2, .LW .s0 ⟨.sp, .int64 200⟩),
    (0x600902a6#32, 2, .LW .s1 ⟨.sp, .int64 196⟩),
    (0x600902a8#32, 2, .ADDI .sp .sp (.int64 208)) ]

private theorem chk_dsPro : p384CheckTrace trDsPro := by decide +kernel
private theorem chk_dsEpi : p384CheckTrace trDsEpi := by decide +kernel

private theorem fe12Sep_split_1_1_10 (base : BitVec 32) (x : Fe12)
    (hWrap : base.toNat + 48 ≤ 2 ^ 32) :
    fe12Sep base x =
      (P384Region.word base 1 (fun _ => fe12Words x 0)).asSep ⋆
      ((P384Region.word (base + 4#32) 1 (fun _ => fe12Words x 1)).asSep ⋆
      (P384Region.word (base + 8#32) 10 (fun i => fe12Words x (2 + i))).asSep) := by
  unfold fe12Sep
  have h1 := wordRegion_split_add base 1 11 (fe12Words x) (by omega)
  have h2 := wordRegion_split_add (base + 4#32) 1 10 (fun i => fe12Words x (1 + i))
    (by
      rw [bv32_add_toNat_of_le (by omega)]
      omega)
  rw [show (1 + 11 : Nat) = 12 from rfl, show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl] at h1
  rw [show (1 + 10 : Nat) = 11 from rfl, show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
    show (base + 4#32) + 4#32 = base + 8#32 by
      rw [BitVec.add_assoc]
      rfl] at h2
  rw [h1, h2,
    wordRegion_congr (base := base) (n := 1) (ws2 := fun _ => fe12Words x 0) (fun i hi => by
        rw [show i = 0 by omega]),
    wordRegion_congr (base := base + 4#32) (n := 1) (ws2 := fun _ => fe12Words x 1) (fun i hi => by
        rw [show i = 0 by omega]),
    wordRegion_congr (base := base + 8#32) (n := 10) (ws2 := fun i =>
      fe12Words x (2 + i)) (fun i _ => by
          congr 1
          omega)]

private theorem fe12Arr4_merge_slots (spB : BitVec 32) (f0 f2 f3 : Fe12) (w0 w1 : BitVec 32)
    (wRest : Nat → BitVec 32) (hWrap : (spB + 52#32).toNat + 48 ≤ 2 ^ 32) :
    ∃ vals : Nat → Fe12, vals 2 = f2 ∧ vals 3 = f3 ∧
      fe12Sep (spB + 4#32) f0 ⋆ ((P384Region.word (spB + 52#32) 1 (fun _ => w0)).asSep ⋆
      ((P384Region.word (spB + 56#32) 1 (fun _ => w1)).asSep ⋆
      ((P384Region.word (spB + 60#32) 10 wRest).asSep ⋆ (fe12Sep (spB + 100#32) f2 ⋆
      (fe12Sep (spB + 148#32) f3 ⋆ (P384Region.word 0#32 0 (fun _ => 0#32)).asSep))))) =
        fe12Arr (spB + 4#32) 4 vals := by
  let ws : Nat → BitVec 32 := fun i => if i = 0 then w0 else if i = 1 then w1 else wRest (i - 2)
  let f1 := wordsToFe12 ws
  let vals : Nat → Fe12 := fun i => if i = 0 then f0 else if i = 1 then f1 else if i =
      2 then f2 else f3
  refine ⟨vals, rfl, rfl, ?_⟩
  have hW : ∀ i, i < 12 → fe12Words f1 i = ws i := fun i hi => by simp [f1, fe12Words,
      wordsToFe12, hi]
  have hM1 : (P384Region.word (spB + 52#32) 1 (fun _ => w0)).asSep ⋆
      ((P384Region.word (spB + 56#32) 1 (fun _ => w1)).asSep ⋆
      (P384Region.word (spB + 60#32) 10 wRest).asSep) = fe12Sep (spB + 52#32) f1 := by
    rw [fe12Sep_split_1_1_10 (spB + 52#32) f1 hWrap,
      show (spB + 52#32) + 4#32 = spB + 56#32 by
        rw [BitVec.add_assoc]
        rfl,
      show (spB + 52#32) + 8#32 = spB + 60#32 by
        rw [BitVec.add_assoc]
        rfl]
    rw [wordRegion_congr (base := spB + 52#32) (n := 1) (ws2 := fun _ => fe12Words f1 0) (fun _ _ =>
      by
        rw [hW 0 (by omega)]
        rfl),
      wordRegion_congr (base := spB + 56#32) (n := 1) (ws2 := fun _ => fe12Words f1 1) (fun _ _ =>
        by
          rw [hW 1 (by omega)]
          rfl),
      wordRegion_congr (base := spB + 60#32) (n := 10) (ws2 := fun i => fe12Words f1 (2 + i))
        (fun i hi => by
          rw [hW (2 + i) (by omega)]
          simp [ws, show 2 + i ≠ 1 by omega])]
  rw [fe12Arr4_eq, show (spB + 4#32) + 48#32 = spB + 52#32 from (BitVec.add_assoc ..).trans rfl,
    show (spB + 4#32) + 96#32 = spB + 100#32 by
      rw [BitVec.add_assoc]
      rfl,
    show (spB + 4#32) + 144#32 = spB + 148#32 by
      rw [BitVec.add_assoc]
      rfl]
  change _ = fe12Sep (spB + 4#32) f0 ⋆ (fe12Sep (spB + 52#32) f1 ⋆ (fe12Sep (spB + 100#32) f2 ⋆
    (fe12Sep (spB + 148#32) f3 ⋆ (P384Region.word 0#32 0 (fun _ => 0#32)).asSep)))
  rw [← hM1]
  sep_perm

private theorem list_range_map_two {n : Nat} {f : Nat → UInt8} (h2 : 2 ≤ n) :
    (List.range n).map f = f 0 :: f 1 :: (List.range (n - 2)).map (fun i => f (2 + i)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 2 = k by omega, show k + 2 = 1 + (1 + k) by omega,
    list_range_map_add, list_range_map_add]
  simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append, Nat.add_zero]
  congr 2
  exact List.map_congr_left (fun i _ => by
      congr 1
      omega)

private theorem parseDerSigSpec_lt2 {derLen : Nat} {bs : Nat → UInt8} (h : derLen < 2) :
    parseDerSigSpec ((List.range derLen).map bs) = none := by
  cases derLen with
  | zero => rfl
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    rfl

private theorem parseDerSigSpec_header_bad {derLen : Nat} {bs : Nat → UInt8} (h2 : 2 ≤ derLen)
    (hBad : bs 0 ≠ 0x30 ∨ (bs 1).toNat ≥ 0x80 ∨ derLen - 2 ≠ (bs 1).toNat) :
    parseDerSigSpec ((List.range derLen).map bs) = none := by
  rw [list_range_map_two h2]
  unfold parseDerSigSpec
  simp [hBad]

private theorem parseDerSigSpec_body {derLen : Nat} {bs : Nat → UInt8}
    (h2 : 2 ≤ derLen) (hTag : bs 0 = 0x30) (hShort : (bs 1).toNat < 0x80)
    (hLenEq : derLen - 2 = (bs 1).toNat) :
    parseDerSigSpec ((List.range derLen).map bs) =
      match parseDerIntSpec ((List.range (derLen - 2)).map (fun i => bs (2 + i))) with
      | none => none
      | some (r, rest) =>
        match parseDerIntSpec rest with
        | none => none
        | some (s, tail) => if tail.isEmpty then some (r, s) else none := by
  rw [list_range_map_two h2]
  unfold parseDerSigSpec
  dsimp only
  simp only [show ¬(bs 0 ≠ 0x30 ∨ (bs 1).toNat ≥ 0x80 ∨
      ((List.range (derLen - 2)).map (fun i => bs (2 + i))).length ≠ (bs 1).toNat) by
        simp [hTag, hLenEq]
        omega, ↓reduceIte]
  rfl

/-! ## 2. Shared Epilogue & Error/Success Exit Helpers -/

private theorem parse_der_sig_epilogue {st0 stE : MachineState 32}
    {ra sp : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s0)
    (hSv2 : wSv 2 = ra)
    (hPcE : stE.pc = p384Pc64 0x600902a2#32)
    (hSpE : stE.data.regs.get .sp = sp - 208#32)
    (hCalRest : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 208#32, s0 := stE.data.regs.get .s0, s1 := stE.data.regs.get .s1 })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 208#32) 36 wsCal ⋆
      ((P384Region.word (sp - 208#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 208#32) + 4#32) 4 valsE ⋆
      ((P384Region.word ((sp - 208#32) + 196#32) 3 wSv).asSep ⋆ frame)))) :
    ∃ n stF wsSp', P384SafeSteps n stE stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ frame := by
  let spB : BitVec 32 := sp - 208#32
  have hSpB : spB + 208#32 = sp := BitVec.sub_add_cancel sp 208#32
  have hSpBToNat : spB.toNat = sp.toNat - 208 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 208 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd12 : (spB + 196#32) + 12#32 = sp := by
    rw [BitVec.add_assoc]
    exact hSpB
  have hSvSub196 : (spB + 196#32) + (-196#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let frEpi : Mem 32 → Prop :=
    stackSep spB 36 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 4 valsE ⋆
      frame))
  let mE : P384Mem := { P384Mem.empty with r0 := .word (spB + 196#32) 3 wSv }
  let crE := (CryptoRegsV2.ofRegFile stE.data.regs).set .sp (.ptr 0 (spB + 196#32) (-196#32))
  have hME : (⟨0x600902a2#32, crE, mE⟩ : P384SymState).Matches frEpi stE :=
    ⟨hPcE, p384RegsAgree_eq_set (p384RegsAgree_ofRegFile mE stE.data.regs)
      .sp (.ptr 0 (spB + 196#32) (-196#32)) rfl (by
          rw [hSpE]
          exact hSvSub196.symm),
      p384Mem1_matches (bv32_word_valid_of_off (off := 49) (n := 3) (m := 52) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frEpi, spB]
          fperm)⟩
  let spP12 : BitVec 32 := (spB + 196#32) + ((-196#32 : BitVec 32) + 208#32)
  let cFExp : P384Callee :=
      { p384CalleeOfRf stE.data.regs with
        sp := spP12, s0 := wSv 1,
        s1 := wSv 0 }
  obtain ⟨_, wSvF, stF, hPF, hPcF, hAgF, hMemF, hOutF⟩ :=
    p384Trace_mem1_checkpoint chk_dsEpi hME (fun r _ => ((r.get .ra).eval, p384CalleeOfSym r))
      (wSv 2, cFExp) rfl
  have hRaF : stF.data.regs.get .ra = ra :=
      (hAgF .ra).1.trans ((congrArg Prod.fst hOutF).trans hSv2)
  have hRet := p384Step_ret_at 0x600902aa#32 2 hPcF hRaF hRaAl
  have hAbiF : P384AbiPreserved st0.data.regs stF.data.regs := by
    apply p384AbiPreserved_of_calleeEq
    rw [p384CalleeOfRf_eq_of_agree hAgF,
      show p384CalleeOfSym _ = cFExp from congrArg Prod.snd hOutF]
    dsimp only [cFExp, spP12]
    rw [hCalRest, hSv0, hSv1, show ((-196#32 : BitVec 32) + 208#32) = 12#32 from rfl, hSvAdd12]
    simp [p384CalleeOfRf, hSp]
  obtain ⟨wsSp', hMerged⟩ :=
    frameFe12Arr_merge_exists (sp := sp) (nCal := 36) (nPad := 1) (nSlots := 4) (nSave := 3)
      (wsCal := wsCal) (wPad := wPad0) (wSv := wSvF) (vals := valsE) (frame := frame)
      (dmem := stF.data.dmem) (by omega)
      (by dsimp only [frEpi, spB] at hMemF ⊢
          rw [show BitVec.ofNat 32 (4 * (1 + 12 * 4 + 3)) = 208#32 from rfl,
            show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
            show BitVec.ofNat 32 (4 * (1 + 12 * 4)) = 196#32 from rfl]
          fperm)
  exact ⟨_, ⟨stF.data, p384Pc64 ra⟩, wsSp', hPF.trans hRet, rfl, hRaF, hAbiF, hMerged⟩

private theorem parse_der_sig_err_a3 {st0 stE : MachineState 32}
    {ra sp pOut oldTag s1v : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s0) (hSv2 : wSv 2 = ra)
    (hA3E : stE.data.regs.get .a3 = 1#32)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := sp - 208#32, s0 := pOut, s1 := s1v })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 208#32) 36 wsCal ⋆
      ((P384Region.word (sp - 208#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 208#32) + 4#32) 4 valsE ⋆
      ((P384Region.word ((sp - 208#32) + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame))))) :
    ∃ n stF wsSp', P384SafeSteps n ⟨stE.data, p384Pc64 0x600902a0#32⟩ stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
        frame) := by
  obtain ⟨st1, hSw, hPc1, hR1, hMem1⟩ :=
    p384Step_sw_word (st0 := ⟨stE.data, p384Pc64 0x600902a0#32⟩) (pc := 0x600902a0#32)
      (base := pOut) (v := 1#32) (sz := 2) (n := 1) (k := 0) (rs2 := .a3) (breg := .s0) (imm := 0)
      (by decide) (by decide +kernel) (by decide) rfl (congrArg P384Callee.s0 hCalE) hA3E
      hOutAl (by omega) (by decide) (by omega) (by fperm)
  rw [word1_upd] at hMem1
  have hCal1 := (callee_eq_of_eq hR1).trans hCalE
  obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_der_sig_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 (by simpa using hPc1)
      (congrArg P384Callee.sp hCal1)
      (by change p384CalleeOfRf st1.data.regs = _
          rw [hCal1, show st1.data.regs.get .s0 = pOut from congrArg P384Callee.s0 hCal1,
            show st1.data.regs.get .s1 = s1v from congrArg P384Callee.s1 hCal1]) (by fperm)
  exact ⟨_, stF, wsSp', hSw.trans hE, hPcF, hRaF, hAbiF, by fperm⟩

private theorem parse_der_sig_err_9a {st0 stE : MachineState 32}
    {ra sp pOut oldTag s1v : BitVec 32} {wsCal wPad0 wSv : Nat → BitVec 32} {valsE : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s0) (hSv2 : wSv 2 = ra)
    (hCalE : p384CalleeOfRf stE.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := sp - 208#32, s0 := pOut, s1 := s1v })
    (hMemE : stE.data.dmem =⋆ stackSep (sp - 208#32) 36 wsCal ⋆
      ((P384Region.word (sp - 208#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 208#32) + 4#32) 4 valsE ⋆
      ((P384Region.word ((sp - 208#32) + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame))))) :
    ∃ n stF wsSp', P384SafeSteps n ⟨stE.data, p384Pc64 0x6009029a#32⟩ stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
        frame) := by
  obtain ⟨_, st1, hP1, hPc1, hR1, hOut1, hDm1⟩ :=
    p384Trace_pure_checkpoint (tr := [(0x6009029a#32, 2, .ADDI .a0 .x0 (.int64 1))])
      (by decide +kernel) (st0 := ⟨stE.data, p384Pc64 0x6009029a#32⟩) rfl
      (fun r => ((r.get .a0).eval, p384CalleeOfSym r)) (0#32 + 1#32,
        p384CalleeOfRf stE.data.regs) rfl
  have hCal1 := (callee_eq_sym (fun _ _ => rfl) hR1 (congrArg Prod.snd hOut1)).trans hCalE
  obtain ⟨st2, hSw, hPc2, hR2, hMem2⟩ :=
    p384Step_sw_word (pc := 0x6009029c#32) (base := pOut) (v := 1#32) (sz := 2) (n := 1) (k := 0)
      (rs2 := .a0) (breg := .s0) (imm := 0) (by decide) (by decide +kernel) (by decide)
      hPc1 (congrArg P384Callee.s0 hCal1)
      (by simpa using (hR1 .a0).trans (congrArg Prod.fst hOut1))
      hOutAl (by omega) (by decide) (by omega) (by
          rw [hDm1]
          fperm)
  rw [word1_upd] at hMem2
  obtain ⟨st3, hJmp, hPc3, hR3, hDm3⟩ :=
      p384Step_j_at 0x6009029e#32 0x600902a2#32 2 4 (by simpa using hPc2)
  have hCal3 : p384CalleeOfRf st3.data.regs = p384CalleeOfRf st1.data.regs := by
    rw [hR3]
    exact callee_eq_of_eq hR2
  have hCal3' := hCal3.trans hCal1
  obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_der_sig_epilogue hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hPc3
      (congrArg P384Callee.sp hCal3')
      (by change p384CalleeOfRf st3.data.regs = _
          rw [hCal3', show st3.data.regs.get .s0 = pOut from congrArg P384Callee.s0 hCal3',
            show st3.data.regs.get .s1 = s1v from congrArg P384Callee.s1 hCal3'])
      (by
        rw [hDm3]
        fperm)
  exact ⟨_, stF, wsSp', ((hP1.trans hSw).trans hJmp).trans hE, hPcF, hRaF, hAbiF, by fperm⟩

private theorem parse_der_sig_ok_tail {st0 stOk : MachineState 32}
    {ra sp pOut oldTag s1v : BitVec 32} {oldR oldS rFe sFe : Fe12}
    {wsCal wPad0 wSv : Nat → BitVec 32} {valsOk : Nat → Fe12} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s0) (hSv2 : wSv 2 = ra)
    (hCalOk : p384CalleeOfRf stOk.data.regs =
      { p384CalleeOfRf st0.data.regs with sp := sp - 208#32, s0 := pOut, s1 := s1v })
    (hV2 : valsOk 2 = rFe) (hV3 : valsOk 3 = sFe)
    (hMemOk : stOk.data.dmem =⋆ stackSep (sp - 208#32) 36 wsCal ⋆
      ((P384Region.word (sp - 208#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 208#32) + 4#32) 4 valsOk ⋆
      ((P384Region.word ((sp - 208#32) + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldR oldS ⋆
        frame)))))) :
    ∃ n stF wsSp', P384SafeSteps n ⟨stOk.data, p384Pc64 0x600902ac#32⟩ stF ∧
      stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
        P384AbiPreserved st0.data.regs stF.data.regs ∧
      stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆
        ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆ (affSep (pOut + 4#32) rFe sFe ⋆
          frame)) := by
  let spB : BitVec 32 := sp - 208#32
  have hSpBToNat : spB.toNat = sp.toNat - 208 := bv32_sub_toNat (by omega)
  have hSpBWrap : spB.toNat + 208 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hArrWrap : (spB + 4#32).toNat + 48 * 4 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hOut4Wrap : (pOut + 4#32).toNat + 96 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS0 : (spB + 4#32) + BitVec.ofNat 32 (48 * 0) = spB + 4#32 := by simp
  have hS1 : (spB + 4#32) + BitVec.ofNat 32 (48 * 1) = spB + 52#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hS2 : (spB + 4#32) + BitVec.ofNat 32 (48 * 2) = spB + 100#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hS3 : (spB + 4#32) + BitVec.ofNat 32 (48 * 3) = spB + 148#32 := by
    rw [BitVec.add_assoc]
    rfl
  let tailF : Mem 32 → Prop :=
    (P384Region.word (spB + 196#32) 3 wSv).asSep ⋆
    ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldR oldS ⋆ frame))
  -- Call 1: `memcpy(spB + 4, spB + 100, 48)`
  obtain ⟨st0c, hC1, hPc0c, hRa0c, hA0_1, hA1_1, hA2_1, hAbi0c, hDm0c⟩ :=
    p384Pure_then_call3 (tr := [(0x600902ac#32, 2, .ADDI .a0 .sp (.int64 4)),
      (0x600902ae#32, 2, .ADDI .a1 .sp (.int64 100)), (0x600902b0#32, 4,
        .ADDI .a2 .x0 (.int64 48))])
      (by decide +kernel) (st0 := ⟨stOk.data, p384Pc64 0x600902ac#32⟩) rfl
      (pcCall := 0x600902b4#32) (target := PC_MEMCPY) (hi := 1) (lo := -594)
      (vA0 := stOk.data.regs.X2 + 4#32) (vA1 := stOk.data.regs.X2 + 100#32) (vA2 :=
        0#32 + 48#32) rfl
  obtain ⟨r1, hOp1, hCl1⟩ := fe12Arr_open2 (base := spB + 4#32) (n := 4) (dst := 0) (src := 2)
    (vals := valsOk) (by omega) (by omega) (by omega)
  rw [hS0, hS2] at hOp1 hCl1
  have hSpOk : stOk.data.regs.X2 = spB := congrArg P384Callee.sp hCalOk
  obtain ⟨_, st1, h1, hPc1, _, _, hAbi1, hMem1⟩ :=
    memcpy_fe12_spec (xDst := valsOk 0) (xSrc := valsOk 2)
      (frame := stackSep spB 36 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (r1 ⋆ tailF)))
      hPc0c hRa0c (by decide) (by simpa [hSpOk] using hA0_1) (by simpa [hSpOk] using hA1_1)
      (by simpa using hA2_1) (by
        rw [← hS0]
        exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by
        rw [← hS2]
        exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by
        rw [hDm0c]
        dsimp only [spB, tailF] at hOp1 ⊢
        rw [hOp1] at hMemOk
        fperm)
  rw [hV2] at hMem1 hCl1
  let vals1 := fe12Upd valsOk 0 rFe
  have hMem1' : st1.data.dmem =⋆ stackSep spB 36 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
      (fe12Arr (spB + 4#32) 4 vals1 ⋆ tailF)) := by
        rw [← hCl1 rFe]
        fperm
  have hCal1 := (p384CalleeOfRf_eq_of_abi (hAbi0c.trans hAbi1)).trans hCalOk
  -- Call 2: `memcpy(spB + 52, spB + 148, 48)`
  obtain ⟨st1c, hC2, hPc1c, hRa1c, hA0_2, hA1_2, hA2_2, hAbi1c, hDm1c⟩ :=
    p384Pure_then_call3 (tr := [(0x600902bc#32, 2, .ADDI .a0 .sp (.int64 52)),
      (0x600902be#32, 2, .ADDI .a1 .sp (.int64 148)), (0x600902c0#32, 4,
        .ADDI .a2 .x0 (.int64 48))])
      (by decide +kernel) hPc1 (pcCall := 0x600902c4#32) (target := PC_MEMCPY) (hi := 1) (lo :=
        -610)
      (vA0 := st1.data.regs.X2 + 52#32) (vA1 := st1.data.regs.X2 + 148#32) (vA2 := 0#32 + 48#32) rfl
  obtain ⟨r2, hOp2, hCl2⟩ := fe12Arr_open2 (base := spB + 4#32) (n := 4) (dst := 1) (src := 3)
    (vals := vals1) (by omega) (by omega) (by omega)
  rw [hS1, hS3] at hOp2 hCl2
  have hv1_3 : vals1 3 = sFe := by simp [vals1, hV3, fe12Upd]
  have hSp1 : st1.data.regs.X2 = spB := congrArg P384Callee.sp hCal1
  obtain ⟨_, st2, h2, hPc2, _, _, hAbi2, hMem2⟩ :=
    memcpy_fe12_spec (xDst := vals1 1) (xSrc := vals1 3)
      (frame := stackSep spB 36 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (r2 ⋆ tailF)))
      hPc1c hRa1c (by decide) (by simpa [hSp1] using hA0_2) (by simpa [hSp1] using hA1_2)
      (by simpa using hA2_2) (by
        rw [← hS1]
        exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by
        rw [← hS3]
        exact fe12Arr_slot_wrap hArrWrap (by omega))
      (by
        rw [hDm1c]
        rw [hOp2] at hMem1'
        fperm)
  rw [hv1_3] at hMem2 hCl2
  let vals2 := fe12Upd vals1 1 sFe
  have hMem2' : st2.data.dmem =⋆ stackSep spB 36 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
      (fe12Arr (spB + 4#32) 4 vals2 ⋆ tailF)) := by
        rw [← hCl2 sFe]
        fperm
  have hCal2 := (p384CalleeOfRf_eq_of_abi (hAbi1c.trans hAbi2)).trans hCal1
  -- Call 3: `memcpy(pOut + 4, spB + 4, 96)`
  obtain ⟨st2c, hC3, hPc2c, hRa2c, hA0_3, hA1_3, hA2_3, hAbi2c, hDm2c⟩ :=
    p384Pure_then_call3 (tr := [(0x600902cc#32, 4, .ADDI .a0 .s0 (.int64 4)),
      (0x600902d0#32, 2, .ADDI .a1 .sp (.int64 4)), (0x600902d2#32, 4, .ADDI .a2 .x0 (.int64 96))])
      (by decide +kernel) hPc2 (pcCall := 0x600902d6#32) (target := PC_MEMCPY) (hi := 1) (lo :=
        -628)
      (vA0 := st2.data.regs.X8 + 4#32) (vA1 := st2.data.regs.X2 + 4#32) (vA2 := 0#32 + 96#32) rfl
  obtain ⟨r3, hOp3, _⟩ := fe12Arr_open2 (base := spB + 4#32) (n := 4) (dst := 0) (src := 1)
    (vals := vals2) (by omega) (by omega) (by omega)
  rw [hS0, hS1] at hOp3
  have hBack : fe12Arr (spB + 4#32) 4 vals2 = affSep (spB + 4#32) rFe sFe ⋆ r3 := by
    rw [hOp3, show vals2 0 = rFe by simp [vals2, vals1, fe12Upd],
      show vals2 1 = sFe by simp [vals2],
      ← Std.ExtHashMap.sep_assoc]
    unfold affSep
    rw [show (spB + 4#32) + 48#32 = spB + 52#32 from (BitVec.add_assoc ..).trans rfl]
  have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
  have hS0_2 : st2.data.regs.X8 = pOut := congrArg P384Callee.s0 hCal2
  obtain ⟨_, st3, h3, hPc3, _, _, hAbi3, hMem3⟩ :=
    memcpy_aff_spec (oldX := oldR) (oldY := oldS) (x := rFe) (y := sFe)
      (frame := stackSep spB 36 wsCal ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (r3 ⋆
        ((P384Region.word (spB + 196#32) 3 wSv).asSep ⋆
        ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ frame)))))
      hPc2c hRa2c (by decide) (by simpa [hS0_2] using hA0_3) (by simpa [hSp2] using hA1_3)
      (by simpa using hA2_3) hOut4Wrap (by
        rw [bv32_add_toNat_of_le (by omega)]
        omega)
      (by
        rw [hDm2c]
        rw [hBack] at hMem2'
        dsimp only [tailF] at hMem2'
        fperm)
  have hCal3 := (p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3)).trans hCal2
  -- `0x6009_02de: sw x0, 0(s0); j 0x6009_02a2`
  obtain ⟨st4, hSw, hPc4, hR4, hMem4⟩ :=
    p384Step_sw_word (pc := 0x600902de#32) (base := pOut) (v := 0#32) (sz := 4) (n := 1) (k := 0)
      (rs2 := .x0) (breg := .s0) (imm := 0) (by decide) (by decide +kernel) (by decide)
      hPc3 (congrArg P384Callee.s0 hCal3) rfl hOutAl (by omega) (by decide) (by omega) (by fperm)
  rw [word1_upd] at hMem4
  obtain ⟨st5, hJmp, hPc5, hR5, hDm5⟩ :=
      p384Step_j_at 0x600902e2#32 0x600902a2#32 2 (-64) (by simpa using hPc4)
  have hCal5 : p384CalleeOfRf st5.data.regs = p384CalleeOfRf st3.data.regs := by
    rw [hR5]
    exact callee_eq_of_eq hR4
  have hCal5' := hCal5.trans hCal3
  obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
    parse_der_sig_epilogue (valsE := vals2)
      (frame := (P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆ (affSep (pOut + 4#32) rFe sFe ⋆
        frame))
      hSp hSpAl hSpGe hRaAl hSv0 hSv1 hSv2 hPc5 (congrArg P384Callee.sp hCal5')
      (by change p384CalleeOfRf st5.data.regs = _
          rw [hCal5', show st5.data.regs.get .s0 = pOut from congrArg P384Callee.s0 hCal5',
            show st5.data.regs.get .s1 = s1v from congrArg P384Callee.s1 hCal5'])
      (by
        dsimp only [spB] at hBack
        rw [hDm5, hBack]
        fperm)
  exact ⟨_, stF, wsSp',
    ((((hC1.trans h1).trans (hC2.trans h2)).trans (hC3.trans h3)).trans ((hSw.trans hJmp).trans
      hE)),
    hPcF, hRaF, hAbiF, hMemF⟩

/-! ## 3. Body Helper (`0x6009_0250..0x6009_02ac`): Two `parse_der_int` Calls -/

private theorem bv32_add_ne_zero {a : BitVec 32} {k : Nat}
    (ha : 0 < a.toNat) (hWrap : a.toNat + k < 2 ^ 32) : a + BitVec.ofNat 32 k ≠ 0#32 := by
  intro h0
  have hN := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hN
  change a.toNat + k = 0 at hN
  omega

private theorem parse_der_sig_s_part {st0 st3 : MachineState 32}
    {ra sp pOut pDer oldTag : BitVec 32} {derLen k1 rNat : Nat}
    {oldR oldS v3 : Fe12} {bs : Nat → UInt8}
    {ws1 wPad0 wSv wTail10 : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32) (hDer2 : 2 ≤ derLen)
    (hk1 : k1 ≤ derLen - 2)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s0) (hSv2 : wSv 2 = ra)
    (hPc3 : st3.pc = p384Pc64 0x60090274#32)
    (hCal3 : p384CalleeOfRf st3.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 208#32, s0 := pOut, s1 := (pDer + 2#32) + BitVec.ofNat 32 k1 })
    (hMem3 : st3.data.dmem =⋆
      fe12Sep ((sp - 208#32) + 100#32) (fe12OfNat rNat) ⋆
      (fe12Sep ((sp - 208#32) + 4#32) (fe12OfNat rNat) ⋆
      (stackSep (sp - 208#32) 36 ws1 ⋆
      ((P384Region.word ((sp - 208#32) + 52#32) 1
          (fun _ => (pDer + 2#32) + BitVec.ofNat 32 k1)).asSep ⋆
      ((P384Region.word ((sp - 208#32) + 56#32) 1
          (fun _ => BitVec.ofNat 32 (derLen - 2 - k1))).asSep ⋆
      ((P384Region.word ((sp - 208#32) + 60#32) 10 wTail10).asSep ⋆
      (fe12Sep ((sp - 208#32) + 148#32) v3 ⋆
      ((P384Region.byte (pDer + 2#32) (derLen - 2) (fun i => bs (2 + i))).asSep ⋆
      (P384RodataSep ⋆ ((P384Region.word (sp - 208#32) 1 wPad0).asSep ⋆
      ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
      ((P384Region.word ((sp - 208#32) + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer 2 bs).asSep ⋆ frame))))))))))))))) :
    ∃ n stF wsSp', P384SafeSteps n st3 stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      match parseDerIntSpec ((List.range (derLen - 2 - k1)).map (fun i => bs (2 + (k1 + i)))) with
      | none =>
        stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
            (P384RodataSep ⋆ frame))))
      | some (s, tail) =>
        if tail.isEmpty then
          stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
            (affSep (pOut + 4#32) (fe12OfNat rNat) (fe12OfNat s) ⋆
            ((P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))
        else
          stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
            (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
              (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 208#32
  have hSpBToNat : spB.toNat = sp.toNat - 208 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 208 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hS0Al : (spB + 4#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hS0Wrap : (spB + 4#32).toNat + 56 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS1Wrap : (spB + 52#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS3Wrap : (spB + 148#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS0_48 : (spB + 4#32) + 48#32 = spB + 52#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hS0_52 : (spB + 4#32) + 52#32 = spB + 56#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hSp52Al : (spB + 52#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSp52Wrap : (spB + 52#32).toNat + 4 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hSp56Al : (spB + 56#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSp56Wrap : (spB + 56#32).toNat + 4 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hBodyNz : 0 < (pDer + 2#32).toNat := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hBodyWrap : (pDer + 2#32).toNat + (derLen - 2) < 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hDerSp := byteRegion_split pDer derLen 2 bs hDer2 (by omega)
  let restPtr1 := (pDer + 2#32) + BitVec.ofNat 32 k1
  let restLen1 := derLen - 2 - k1
  let restTail : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
    ((P384Region.word (spB + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
    (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer 2 bs).asSep ⋆ frame)))))
  let fullTail : Mem 32 → Prop :=
    (P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆
    ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
      ((P384Region.word (spB + 196#32) 3 wSv).asSep ⋆
    ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldR oldS ⋆
      frame))))))
  obtain ⟨st4a, hLwLen1, hPc4a, hA2_4a, hR4a, hMem4a⟩ :=
    p384Step_lw_off (pc := 0x60090274#32) (base := spB) (sz := 2) (rd := .a2) (breg := .sp)
      (imm := 56) (w := BitVec.ofNat 32 restLen1)
      (frame := stackSep spB 36 ws1 ⋆ (fe12Sep (spB + 4#32) (fe12OfNat rNat) ⋆
        ((P384Region.word (spB + 52#32) 1 (fun _ => restPtr1)).asSep ⋆
        ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
        (fe12Sep (spB + 100#32) (fe12OfNat rNat) ⋆ (fe12Sep (spB + 148#32) v3 ⋆
        ((P384Region.byte (pDer + 2#32) (derLen - 2) (fun i => bs (2 + i))).asSep ⋆
        (P384RodataSep ⋆ restTail))))))))
      (by decide) (by decide) (by decide +kernel) (by decide) hPc3
      (congrArg P384Callee.sp hCal3) hSp56Al hSp56Wrap
      (by
        dsimp only [spB, restPtr1, restLen1, restTail] at hMem3 ⊢
        fperm)
  have hCal4a := (callee_eq_of_ne rfl hR4a).trans hCal3
  obtain ⟨st4c, hC3, hPc4c, hRa4c, hA0_3, hA1_3, hA2_3, hAbi4c, hDm4c⟩ :=
    p384Pure_then_call3 (tr := [(0x60090276#32, 2, .ADDI .a0 .sp (.int64 4)),
      (0x60090278#32, 2, .ADD .a1 .x0 .s1)]) (by decide +kernel) (by simpa using hPc4a)
      (pcCall := 0x6009027a#32) (target := PC_PARSE_DER_INT) (hi := 0) (lo := -374)
      (vA0 := st4a.data.regs.X2 + 4#32) (vA1 := 0#32 + st4a.data.regs.X9) (vA2 :=
        st4a.data.regs.X12) rfl
  have hSp4a : st4a.data.regs.X2 = spB := congrArg P384Callee.sp hCal4a
  have hS1_4a : st4a.data.regs.X9 = restPtr1 := congrArg P384Callee.s1 hCal4a
  have hBodySp := byteRegion_split (pDer + 2#32) (derLen - 2) k1 (fun i =>
      bs (2 + i)) hk1 (by omega)
  have hRest1ToNat : restPtr1.toNat = (pDer + 2#32).toNat + k1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨_, st5, ws2, h2, hPc5, _, hAbi5, hRes2⟩ :=
    parse_der_int_spec (pOut := spB + 4#32) (pIn := restPtr1) (inLen := restLen1)
      (oldV := fe12OfNat rNat) (oldPtr := restPtr1) (oldLen := BitVec.ofNat 32 restLen1)
      (bs := fun i => bs (2 + (k1 + i))) (wsSp := ws1)
      (frame := (P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
        (fe12Sep (spB + 100#32) (fe12OfNat rNat) ⋆ (fe12Sep (spB + 148#32) v3 ⋆
        ((P384Region.byte (pDer + 2#32) k1 (fun i => bs (2 + i))).asSep ⋆ restTail))))
      hPc4c hRa4c (by decide) ((hAbi4c .sp rfl).trans hSp4a) hSpBAl (by omega)
      (by simpa [hSp4a] using hA0_3) (by simpa [hS1_4a] using hA1_3) (hA2_3.trans hA2_4a)
      hS0Al hS0Wrap (by omega) (by omega)
      (by
        rw [hDm4c, hS0_48, hS0_52]
        rw [hBodySp] at hMem4a
        fperm)
  have hCal5 := (p384CalleeOfRf_eq_of_abi (hAbi4c.trans hAbi5)).trans hCal4a
  have hSp5 : st5.data.regs.get .sp = spB := congrArg P384Callee.sp hCal5
  cases hDi2 : parseDerIntSpec ((List.range restLen1).map (fun i => bs (2 + (k1 + i)))) with
  | none =>
    rw [hDi2] at hRes2
    rcases hRes2 with ⟨vOut2, lenOut2, hMem5⟩
    rw [hS0_48, hS0_52] at hMem5
    obtain ⟨st6, hLw2, hPc6, hA0_6, hR6, hMem6⟩ :=
      p384Step_lw_off (pc := 0x60090282#32) (base := spB) (sz := 2) (rd := .a0) (breg := .sp)
        (imm := 52) (w := 0#32)
        (frame := stackSep spB 36 ws2 ⋆ (fe12Sep (spB + 4#32) vOut2 ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => lenOut2)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
          (fe12Sep (spB + 100#32) (fe12OfNat rNat) ⋆ (fe12Sep (spB + 148#32) v3 ⋆ fullTail))))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc5 hSp5 hSp52Al hSp52Wrap
        (by
          dsimp only [fullTail]
          rw [hDerSp, hBodySp]
          dsimp only [restTail] at hMem5
          fperm)
    have hBr2 := p384Step_beq_at 0x60090284#32 2 .a0 .x0 22 (by simpa using hPc6)
    have hX0_6 : st6.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_6, hX0_6] at hBr2
    simp only [show (0#32 == 0#32) = true by decide, ↓reduceIte] at hBr2
    rw [show 0x60090284#32 + (22 : Int64).toBitVec.setWidth 32 = 0x6009029a#32 by decide] at hBr2
    obtain ⟨vals2, _, _,
        hArr2⟩ := fe12Arr4_merge_slots spB vOut2 (fe12OfNat rNat) v3 0#32 lenOut2 wTail10 hS1Wrap
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_sig_err_9a (stE := st6) (valsE := vals2)
        (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
          (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 ((callee_eq_of_ne rfl hR6).trans hCal5)
        (by
          dsimp only [spB, fullTail] at hMem6 ⊢
          rw [← hArr2]
          fperm)
    exact ⟨_, stF, wsSp', (((hLwLen1.trans (hC3.trans h2)).trans hLw2).trans hBr2).trans hE,
      hPcF, hRaF, hAbiF, hMemF⟩
  | some ps =>
    rcases ps with ⟨sNat, tail⟩
    rw [hDi2] at hRes2
    rcases hRes2 with ⟨k2, hk2, hTailEq, hMem5⟩
    rw [hS0_48, hS0_52] at hMem5
    let restPtr2 := restPtr1 + BitVec.ofNat 32 k2
    let restLen2 := restLen1 - k2
    obtain ⟨st6, hLw2, hPc6, hA0_6, hR6, hMem6⟩ :=
      p384Step_lw_off (pc := 0x60090282#32) (base := spB) (sz := 2) (rd := .a0) (breg := .sp)
        (imm := 52) (w := restPtr2)
        (frame := stackSep spB 36 ws2 ⋆ (fe12Sep (spB + 4#32) (fe12OfNat sNat) ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => BitVec.ofNat 32 restLen2)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
          (fe12Sep (spB + 100#32) (fe12OfNat rNat) ⋆ (fe12Sep (spB + 148#32) v3 ⋆ fullTail))))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc5 hSp5 hSp52Al hSp52Wrap
        (by
          dsimp only [fullTail]
          rw [hDerSp, hBodySp]
          dsimp only [restTail] at hMem5
          fperm)
    have hBr2 := p384Step_beq_at 0x60090284#32 2 .a0 .x0 22 (by simpa using hPc6)
    have hX0_6 : st6.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_6, hX0_6, beq_false_of_ne (bv32_add_ne_zero (by omega) (by omega))] at hBr2
    simp only [Bool.false_eq_true, ↓reduceIte] at hBr2
    rw [show 0x60090284#32 + BitVec.ofNat 32 2 = 0x60090286#32 by decide] at hBr2
    have hCal6 := (callee_eq_of_ne rfl hR6).trans hCal5
    obtain ⟨st6c, hC4, hPc6c, hRa6c, hA0_4, hA1_4, hA2_4, hAbi6c, hDm6c⟩ :=
      p384Pure_then_call3 (tr := [(0x60090286#32, 2, .ADDI .a0 .sp (.int64 148)),
        (0x60090288#32, 2, .ADDI .a1 .sp (.int64 4)), (0x6009028a#32, 4,
          .ADDI .a2 .x0 (.int64 48))])
        (by decide +kernel) (st0 := ⟨st6.data, p384Pc64 0x60090286#32⟩) rfl
        (pcCall := 0x6009028e#32) (target := PC_MEMCPY) (hi := 1) (lo := -556)
        (vA0 := st6.data.regs.X2 + 148#32) (vA1 := st6.data.regs.X2 + 4#32) (vA2 :=
          0#32 + 48#32) rfl
    have hSp6 : st6.data.regs.X2 = spB := congrArg P384Callee.sp hCal6
    obtain ⟨_, st7, hCpS, hPc7, _, _, hAbi7, hMem7⟩ :=
      memcpy_fe12_spec (xDst := v3) (xSrc := fe12OfNat sNat)
        (frame := stackSep spB 36 ws2 ⋆ ((P384Region.word (spB + 52#32) 1 (fun _ =>
          restPtr2)).asSep ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => BitVec.ofNat 32 restLen2)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
          (fe12Sep (spB + 100#32) (fe12OfNat rNat) ⋆ fullTail)))))
        hPc6c hRa6c (by decide) (by simpa [hSp6] using hA0_4) (by simpa [hSp6] using hA1_4)
        (by simpa using hA2_4) hS3Wrap (by omega) (by
          rw [hDm6c]
          fperm)
    have hCal7 := (p384CalleeOfRf_eq_of_abi (hAbi6c.trans hAbi7)).trans hCal6
    obtain ⟨st8, hLwTail, hPc8, hA0_8, hR8, hMem8⟩ :=
      p384Step_lw_off (pc := 0x60090296#32) (base := spB) (sz := 2) (rd := .a0) (breg := .sp)
        (imm := 56) (w := BitVec.ofNat 32 restLen2)
        (frame := stackSep spB 36 ws2 ⋆ (fe12Sep (spB + 4#32) (fe12OfNat sNat) ⋆
          ((P384Region.word (spB + 52#32) 1 (fun _ => restPtr2)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
          (fe12Sep (spB + 100#32) (fe12OfNat rNat) ⋆ (fe12Sep (spB + 148#32) (fe12OfNat sNat) ⋆
            fullTail))))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc7
        (congrArg P384Callee.sp hCal7) hSp56Al hSp56Wrap (by fperm)
    have hCal8 := (callee_eq_of_ne rfl hR8).trans hCal7
    obtain ⟨vals3, hV3_2, hV3_3, hArr3⟩ :=
      fe12Arr4_merge_slots spB (fe12OfNat sNat) (fe12OfNat rNat) (fe12OfNat sNat) restPtr2
        (BitVec.ofNat 32 restLen2) wTail10 hS1Wrap
    have hBrTail := p384Step_beq_at 0x60090298#32 2 .a0 .x0 20 (by simpa using hPc8)
    have hX0_8 : st8.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_8, hX0_8, bv32_ofNat_eq_zero_iff (by omega : restLen2 < 2 ^ 32)] at hBrTail
    have hIsEmpty : tail.isEmpty = decide (restLen2 = 0) := by
      rw [hTailEq]
      by_cases hZ : restLen2 = 0
      · simp [hZ, show restLen1 - k2 = 0 from hZ]
      · rw [show restLen1 - k2 = (restLen1 - k2 - 1) + 1 by omega, List.range_succ_eq_map,
          List.map_cons]
        simp [hZ]
    dsimp only
    rw [hIsEmpty]
    by_cases hEmpty : restLen2 = 0
    · simp only [hEmpty, decide_true, beq_self_eq_true, ↓reduceIte] at hBrTail ⊢
      rw [show 0x60090298#32 + (20 : Int64).toBitVec.setWidth 32 = 0x600902ac#32 by
        decide] at hBrTail
      obtain ⟨_, stF, wsSp', hOk, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_der_sig_ok_tail (stOk := st8) (valsOk := vals3)
          (frame := (P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hCal8 hV3_2 hV3_3
          (by
            dsimp only [spB, fullTail] at hMem8 ⊢
            rw [← hArr3]
            fperm)
      exact ⟨_, stF, wsSp',
        ((((hLwLen1.trans (hC3.trans h2)).trans hLw2).trans hBr2).trans
          ((hC4.trans hCpS).trans (hLwTail.trans hBrTail))).trans hOk, hPcF, hRaF, hAbiF, hMemF⟩
    · simp only [hEmpty, decide_false, beq_false_of_ne hEmpty, Bool.false_eq_true,
        ↓reduceIte] at hBrTail ⊢
      rw [show 0x60090298#32 + BitVec.ofNat 32 2 = 0x6009029a#32 by decide] at hBrTail
      obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_der_sig_err_9a (stE := st8) (valsE := vals3)
          (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
            (P384RodataSep ⋆ frame)))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hCal8
          (by
            dsimp only [spB, fullTail] at hMem8 ⊢
            rw [← hArr3]
            fperm)
      exact ⟨_, stF, wsSp',
        ((((hLwLen1.trans (hC3.trans h2)).trans hLw2).trans hBr2).trans
          ((hC4.trans hCpS).trans (hLwTail.trans hBrTail))).trans hE, hPcF, hRaF, hAbiF, hMemF⟩

private theorem parse_der_sig_body {st0 stB : MachineState 32}
    {ra sp pOut pDer oldTag : BitVec 32} {derLen : Nat} {oldR oldS : Fe12}
    {bs : Nat → UInt8} {wsCal wPad0 wSv : Nat → BitVec 32} {vals0 : Nat → Fe12}
    {frame : Mem 32 → Prop}
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hRaAl : ra.toNat % 2 = 0) (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32) (hDer2 : 2 ≤ derLen)
    (hSv0 : wSv 0 = (p384CalleeOfRf st0.data.regs).s1)
    (hSv1 : wSv 1 = (p384CalleeOfRf st0.data.regs).s0) (hSv2 : wSv 2 = ra)
    (hPcB : stB.pc = p384Pc64 0x60090250#32)
    (hCalB : p384CalleeOfRf stB.data.regs =
      { p384CalleeOfRf st0.data.regs with
        sp := sp - 208#32, s0 := pOut,
        s1 := BitVec.ofNat 32 (derLen - 2) })
    (hA0B : stB.data.regs.get .a0 = pDer + 2#32)
    (hMemB : stB.data.dmem =⋆ stackSep (sp - 208#32) 36 wsCal ⋆
      ((P384Region.word (sp - 208#32) 1 wPad0).asSep ⋆ (fe12Arr ((sp - 208#32) + 4#32) 4 vals0 ⋆
      ((P384Region.word ((sp - 208#32) + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldR oldS ⋆
      ((P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))))))) :
    ∃ n stF wsSp', P384SafeSteps n stB stF ∧ stF.pc = p384Pc64 ra ∧ stF.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs stF.data.regs ∧
      match parseDerIntSpec ((List.range (derLen - 2)).map (fun i => bs (2 + i))) with
      | none =>
        stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
            (P384RodataSep ⋆ frame))))
      | some (r, rest) =>
        match parseDerIntSpec rest with
        | none =>
          stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
            (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
              (P384RodataSep ⋆ frame))))
        | some (s, tail) =>
          if tail.isEmpty then
            stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆
              ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
              (affSep (pOut + 4#32) (fe12OfNat r) (fe12OfNat s) ⋆
              ((P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))
          else
            stF.data.dmem =⋆ stackSep sp 88 wsSp' ⋆
              ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
              (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
                (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 208#32
  have hSpBToNat : spB.toNat = sp.toNat - 208 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 208 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hS0Al : (spB + 4#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hS0Wrap : (spB + 4#32).toNat + 56 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS1Wrap : (spB + 52#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS2Wrap : (spB + 100#32).toNat + 48 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hS0_48 : (spB + 4#32) + 48#32 = spB + 52#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hS0_52 : (spB + 4#32) + 52#32 = spB + 56#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hS0_96 : (spB + 4#32) + 96#32 = spB + 100#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hS0_144 : (spB + 4#32) + 144#32 = spB + 148#32 := by
    rw [BitVec.add_assoc]
    rfl
  have hSp52Al : (spB + 52#32).toNat % 4 = 0 := bv32_add_align4 hSpBAl (by decide) (by omega)
  have hSp52Wrap : (spB + 52#32).toNat + 4 ≤ 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hBodyNz : 0 < (pDer + 2#32).toNat := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hBodyWrap : (pDer + 2#32).toNat + (derLen - 2) < 2 ^ 32 := by
    rw [bv32_add_toNat_of_le (by omega)]
    omega
  have hDerSp := byteRegion_split pDer derLen 2 bs hDer2 (by omega)
  -- Call 1: `parse_der_int(spB + 4, pDer + 2, derLen - 2)`
  obtain ⟨stBc, hC1, hPcBc, hRaBc, hA0_1, hA1_1, hA2_1, hAbiBc, hDmBc⟩ :=
    p384Pure_then_call3 (tr := [(0x60090250#32, 2, .ADD .a2 .x0 .a0),
      (0x60090252#32, 2, .ADDI .a0 .sp (.int64 4)), (0x60090254#32, 2, .ADD .a1 .x0 .a2),
      (0x60090256#32, 2, .ADD .a2 .x0 .s1)]) (by decide +kernel) hPcB
      (pcCall := 0x60090258#32) (target := PC_PARSE_DER_INT) (hi := 0) (lo := -340)
      (vA0 := stB.data.regs.X2 + 4#32) (vA1 := 0#32 + (0#32 + stB.data.regs.X10))
      (vA2 := 0#32 + stB.data.regs.X9) rfl
  have hS1Sp := fe12Sep_split_1_1_10 (spB + 52#32) (vals0 1) hS1Wrap
  rw [show (spB + 52#32) + 4#32 = spB + 56#32 from (BitVec.add_assoc ..).trans rfl,
    show (spB + 52#32) + 8#32 = spB + 60#32 by
      rw [BitVec.add_assoc]
      rfl] at hS1Sp
  have hSpB : stB.data.regs.X2 = spB := congrArg P384Callee.sp hCalB
  have hS1B : stB.data.regs.X9 = BitVec.ofNat 32 (derLen - 2) := congrArg P384Callee.s1 hCalB
  let wTail10 : Nat → BitVec 32 := fun i => fe12Words (vals0 1) (2 + i)
  let restTail : Mem 32 → Prop :=
    (P384Region.word spB 1 wPad0).asSep ⋆ ((P384Region.word 0#32 0 (fun _ => 0#32)).asSep ⋆
    ((P384Region.word (spB + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
    (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer 2 bs).asSep ⋆ frame)))))
  obtain ⟨_, st1, ws1, h1, hPc1, _, hAbi1, hRes1⟩ :=
    parse_der_int_spec (pOut := spB + 4#32) (pIn := pDer + 2#32) (inLen := derLen - 2)
      (oldV := vals0 0) (oldPtr := fe12Words (vals0 1) 0) (oldLen := fe12Words (vals0 1) 1)
      (bs := fun i => bs (2 + i)) (wsSp := wsCal)
      (frame := (P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
        (fe12Sep (spB + 100#32) (vals0 2) ⋆ (fe12Sep (spB + 148#32) (vals0 3) ⋆ restTail)))
      hPcBc hRaBc (by decide) ((hAbiBc .sp rfl).trans hSpB) hSpBAl (by omega)
      (by simpa [hSpB] using hA0_1) (by simpa [show stB.data.regs.X10 = pDer + 2#32 from hA0B] using
        hA1_1)
      (by simpa [hS1B] using hA2_1) hS0Al hS0Wrap hBodyNz hBodyWrap
      (by
          rw [hDmBc, hS0_48, hS0_52]
          dsimp only [spB] at hMemB ⊢
          rw [fe12Arr4_eq, hS0_48, hS0_96, hS0_144, hS1Sp, hDerSp] at hMemB
          dsimp only [restTail, wTail10]
          fperm)
  have hCal1 := (p384CalleeOfRf_eq_of_abi (hAbiBc.trans hAbi1)).trans hCalB
  have hSp1 : st1.data.regs.get .sp = spB := congrArg P384Callee.sp hCal1
  cases hDi1 : parseDerIntSpec ((List.range (derLen - 2)).map (fun i => bs (2 + i))) with
  | none =>
    rw [hDi1] at hRes1
    rcases hRes1 with ⟨vOut1, lenOut1, hMem1⟩
    rw [hS0_48, hS0_52] at hMem1
    obtain ⟨st2, hLw1, hPc2, hS1_2, hR2, hMem2⟩ :=
      p384Step_lw_off (pc := 0x60090260#32) (base := spB) (sz := 2) (rd := .s1) (breg := .sp)
        (imm := 52) (w := 0#32)
        (frame := stackSep spB 36 ws1 ⋆ (fe12Sep (spB + 4#32) vOut1 ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => lenOut1)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
          (fe12Sep (spB + 100#32) (vals0 2) ⋆ (fe12Sep (spB + 148#32) (vals0 3) ⋆
          ((P384Region.byte (pDer + 2#32) (derLen - 2) (fun i => bs (2 + i))).asSep ⋆
          (P384RodataSep ⋆ restTail))))))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc1 hSp1 hSp52Al hSp52Wrap
          (by fperm)
    have hBr1 := p384Step_beq_at 0x60090262#32 2 .s1 .x0 56 (by simpa using hPc2)
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hS1_2, hX0_2] at hBr1
    simp only [show (0#32 == 0#32) = true by decide, ↓reduceIte] at hBr1
    rw [show 0x60090262#32 + (56 : Int64).toBitVec.setWidth 32 = 0x6009029a#32 by decide] at hBr1
    obtain ⟨vals1, _, _,
        hArr1⟩ := fe12Arr4_merge_slots spB vOut1 (vals0 2) (vals0 3) 0#32 lenOut1 wTail10 hS1Wrap
    have hCal2 : p384CalleeOfRf st2.data.regs =
        { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := 0#32 } := by
      rw [callee_upd_s1 hS1_2 hR2, hCal1]
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_sig_err_9a (stE := st2) (valsE := vals1)
        (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
          (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hCal2
        (by
          dsimp only [spB, restTail] at hMem2 ⊢
          rw [← hArr1, hDerSp]
          fperm)
    exact ⟨_, stF, wsSp', (((hC1.trans h1).trans hLw1).trans hBr1).trans hE, hPcF, hRaF, hAbiF,
      hMemF⟩
  | some pr =>
    rcases pr with ⟨rNat, rest⟩
    rw [hDi1] at hRes1
    rcases hRes1 with ⟨k1, hk1, hRestEq, hMem1⟩
    rw [hS0_48, hS0_52] at hMem1
    let restPtr1 := (pDer + 2#32) + BitVec.ofNat 32 k1
    let restLen1 := derLen - 2 - k1
    obtain ⟨st2, hLw1, hPc2, hS1_2, hR2, hMem2⟩ :=
      p384Step_lw_off (pc := 0x60090260#32) (base := spB) (sz := 2) (rd := .s1) (breg := .sp)
        (imm := 52) (w := restPtr1)
        (frame := stackSep spB 36 ws1 ⋆ (fe12Sep (spB + 4#32) (fe12OfNat rNat) ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => BitVec.ofNat 32 restLen1)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆
          (fe12Sep (spB + 100#32) (vals0 2) ⋆ (fe12Sep (spB + 148#32) (vals0 3) ⋆
          ((P384Region.byte (pDer + 2#32) (derLen - 2) (fun i => bs (2 + i))).asSep ⋆
          (P384RodataSep ⋆ restTail))))))))
        (by decide) (by decide) (by decide +kernel) (by decide) hPc1 hSp1 hSp52Al hSp52Wrap
          (by fperm)
    have hBr1 := p384Step_beq_at 0x60090262#32 2 .s1 .x0 56 (by simpa using hPc2)
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hS1_2, hX0_2, beq_false_of_ne (bv32_add_ne_zero hBodyNz (by omega))] at hBr1
    simp only [Bool.false_eq_true, ↓reduceIte] at hBr1
    rw [show 0x60090262#32 + BitVec.ofNat 32 2 = 0x60090264#32 by decide] at hBr1
    have hCal2 : p384CalleeOfRf st2.data.regs =
        { p384CalleeOfRf st0.data.regs with sp := spB, s0 := pOut, s1 := restPtr1 } := by
      rw [callee_upd_s1 hS1_2 hR2, hCal1]
    -- `memcpy(spB + 100, spB + 4, 48)`
    obtain ⟨st2c, hC2, hPc2c, hRa2c, hA0_2, hA1_2, hA2_2, hAbi2c, hDm2c⟩ :=
      p384Pure_then_call3 (tr := [(0x60090264#32, 2, .ADDI .a0 .sp (.int64 100)),
        (0x60090266#32, 2, .ADDI .a1 .sp (.int64 4)), (0x60090268#32, 4,
          .ADDI .a2 .x0 (.int64 48))])
        (by decide +kernel) (st0 := ⟨st2.data, p384Pc64 0x60090264#32⟩) rfl
        (pcCall := 0x6009026c#32) (target := PC_MEMCPY) (hi := 1) (lo := -522)
        (vA0 := st2.data.regs.X2 + 100#32) (vA1 := st2.data.regs.X2 + 4#32) (vA2 :=
          0#32 + 48#32) rfl
    have hSp2 : st2.data.regs.X2 = spB := congrArg P384Callee.sp hCal2
    obtain ⟨_, st3, hCpR, hPc3, _, _, hAbi3, hMem3⟩ :=
      memcpy_fe12_spec (xDst := vals0 2) (xSrc := fe12OfNat rNat)
        (frame := stackSep spB 36 ws1 ⋆ ((P384Region.word (spB + 52#32) 1 (fun _ =>
          restPtr1)).asSep ⋆
          ((P384Region.word (spB + 56#32) 1 (fun _ => BitVec.ofNat 32 restLen1)).asSep ⋆
          ((P384Region.word (spB + 60#32) 10 wTail10).asSep ⋆ (fe12Sep (spB + 148#32) (vals0 3) ⋆
          ((P384Region.byte (pDer + 2#32) (derLen - 2) (fun i => bs (2 + i))).asSep ⋆
          (P384RodataSep ⋆ restTail)))))))
        hPc2c hRa2c (by decide) (by simpa [hSp2] using hA0_2) (by simpa [hSp2] using hA1_2)
        (by simpa using hA2_2) hS2Wrap (by omega) (by
          rw [hDm2c]
          fperm)
    have hCal3 := (p384CalleeOfRf_eq_of_abi (hAbi2c.trans hAbi3)).trans hCal2
    dsimp only
    rw [hRestEq]
    obtain ⟨_, stF, wsSp', hS, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_sig_s_part (st0 := st0) (st3 := st3) (ra := ra) (sp := sp) (pOut := pOut)
        (pDer := pDer) (oldTag := oldTag) (derLen := derLen) (k1 := k1) (rNat := rNat)
        (oldR := oldR) (oldS := oldS) (v3 := vals0 3) (bs := bs) (ws1 := ws1)
        (wPad0 := wPad0) (wSv := wSv) (wTail10 := wTail10) (frame := frame)
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hDerNz hDerWrap hDer2 hk1
        hSv0 hSv1 hSv2 hPc3 hCal3 (by
            dsimp only [spB, restPtr1, restLen1, restTail] at hMem3 ⊢
            exact hMem3)
    exact ⟨_, stF, wsSp',
      ((((hC1.trans h1).trans hLw1).trans hBr1).trans (hC2.trans hCpR)).trans hS, hPcF, hRaF, hAbiF,
        hMemF⟩

/-! ## 4. Main Lifting Theorem: `parse_der_sig_spec` (`0x6009_0218`, 352 B = 88 words) -/

/-- Exact RV32IMAC lifting of `parse_der_sig(out, der_ptr, der_len)` (`0x6009_0218`,
352 B = 88 words stack) matching `parseDerSigSpec` bit-for-bit across all inputs! -/
theorem parse_der_sig_spec {st0 : MachineState 32} {ra sp pOut pDer : BitVec 32}
    {derLen : Nat} {oldTag : BitVec 32} {oldR oldS : Fe12}
    {bs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_PARSE_DER_SIG)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 352 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pOut) (hA1 : st0.data.regs.get .a1 = pDer)
    (hA2 : st0.data.regs.get .a2 = BitVec.ofNat 32 derLen)
    (hOutAl : pOut.toNat % 4 = 0) (hOutWrap : pOut.toNat + 100 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 88 wsSp ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
      (affSep (pOut + 4#32) oldR oldS ⋆
      ((P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧ st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      match parseDerSigSpec ((List.range derLen).map bs) with
      | none =>
        st1.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 1#32)).asSep ⋆
          (affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
            (P384RodataSep ⋆ frame))))
      | some (r, s) =>
        st1.data.dmem =⋆ stackSep sp 88 wsSp' ⋆ ((P384Region.word pOut 1 (fun _ => 0#32)).asSep ⋆
          (affSep (pOut + 4#32) (fe12OfNat r) (fe12OfNat s) ⋆
          ((P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  let spB : BitVec 32 := sp - 208#32
  have hSpB : spB + 208#32 = sp := BitVec.sub_add_cancel sp 208#32
  have hSpBToNat : spB.toNat = sp.toNat - 208 := bv32_sub_toNat (by omega)
  have hSpBAl : spB.toNat % 4 = 0 := bv32_sub_align4 hSpAl (by decide) (by omega)
  have hSpBWrap : spB.toNat + 208 ≤ 2 ^ 32 := by
    have := sp.isLt
    omega
  have hSvAdd12 : (spB + 196#32) + 12#32 = sp := by
    rw [BitVec.add_assoc]
    exact hSpB
  have hSvSub196 : (spB + 196#32) + (-196#32 : BitVec 32) = spB := by
    rw [BitVec.add_assoc]
    simp
  let c0 := p384CalleeOfRf st0.data.regs
  have hSpSplit := frameFe12Arr_split sp 36 1 4 3 wsSp (by omega)
  dsimp only at hSpSplit
  rw [show (36 + (1 + 12 * 4 + 3)) = 88 from rfl,
    show BitVec.ofNat 32 (4 * (1 + 12 * 4 + 3)) = 208#32 from rfl,
    show BitVec.ofNat 32 (4 * 1) = 4#32 from rfl,
      show BitVec.ofNat 32 (4 * (1 + 12 * 4)) = 196#32 from rfl] at hSpSplit
  rw [hSpSplit] at hMem
  let vals0 : Nat → Fe12 := fun j => wordsToFe12 (fun i => wsSp (36 + 1 + 12 * j + i))
  let wPad0 : Nat → BitVec 32 := fun i => wsSp (36 + i)
  let frPro : Mem 32 → Prop :=
    stackSep spB 36 wsSp ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 4 vals0 ⋆
    ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆ (affSep (pOut + 4#32) oldR oldS ⋆
    ((P384Region.byte pDer derLen bs).asSep ⋆ (P384RodataSep ⋆ frame))))))
  let m0 : P384Mem :=
      { P384Mem.empty with
        r0 := .word (spB + 196#32) 3 (fun i =>
        wsSp (36 + 1 + 12 * 4 + i)) }
  let cr0 := ((((CryptoRegsV2.ofRegFile st0.data.regs).set .sp (.ptr 0 (spB + 196#32) 12#32)).set
    .ra (.val ra)).set .a0 (.val pOut)).set .a1 (.val pDer) |>.set .a2 (.val
      (BitVec.ofNat 32 derLen))
  have hM0 : (⟨PC_PARSE_DER_SIG, cr0, m0⟩ : P384SymState).Matches frPro st0 :=
    ⟨hPc, p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_eq_set
      (p384RegsAgree_eq_set (p384RegsAgree_eq_set (p384RegsAgree_ofRegFile m0 st0.data.regs)
        .sp (.ptr 0 (spB + 196#32) 12#32) rfl (by
            rw [hSp]
            exact hSvAdd12.symm))
      .ra (.val ra) trivial hRa) .a0 (.val pOut) trivial hA0) .a1 (.val pDer) trivial hA1)
      .a2 (.val (BitVec.ofNat 32 derLen)) trivial hA2,
      p384Mem1_matches (bv32_word_valid_of_off (off := 49) (n := 3) (m := 52) hSpBAl hSpBWrap
        (by decide)) (by
          dsimp only [frPro, vals0, wPad0, spB]
          fperm)⟩
  let spM196 : BitVec 32 := (spB + 196#32) + (-196#32 : BitVec 32)
  let c1Raw : P384Callee := { c0 with sp := spM196, s0 := 0#32 + pOut }
  obtain ⟨_, wSv, st1, hP1, hPc1, hAg1, hMem1, hOut1⟩ :=
    p384Trace_mem1_checkpoint chk_dsPro hM0
      (fun r w => (w 0, w 1, w 2, (r.get .a1).eval, (r.get .a2).eval, (r.get .a3).eval,
        p384CalleeOfSym r))
      (c0.s1, c0.s0, ra, pDer, BitVec.ofNat 32 derLen, 0#32 + 1#32, c1Raw) rfl
  have hSv0 : wSv 0 = c0.s1 := congrArg Prod.fst hOut1
  have hSv1 : wSv 1 = c0.s0 := congrArg (fun q => q.2.1) hOut1
  have hSv2 : wSv 2 = ra := congrArg (fun q => q.2.2.1) hOut1
  have hA1_1 : st1.data.regs.get .a1 = pDer := (hAg1 .a1).1.trans (congrArg (fun q =>
      q.2.2.2.1) hOut1)
  have hA2_1 : st1.data.regs.get .a2 = BitVec.ofNat 32 derLen :=
    (hAg1 .a2).1.trans (congrArg (fun q => q.2.2.2.2.1) hOut1)
  have hA3_1 : st1.data.regs.get .a3 = 1#32 := by
    simpa using (hAg1 .a3).1.trans (congrArg (fun q => q.2.2.2.2.2.1) hOut1)
  have hCal1 : p384CalleeOfRf st1.data.regs = { c0 with sp := spB, s0 := pOut } := by
    rw [p384CalleeOfRf_eq_of_agree hAg1,
      show p384CalleeOfSym _ = c1Raw from congrArg (fun q => q.2.2.2.2.2.2) hOut1]
    dsimp only [c1Raw, spM196]
    rw [hSvSub196]
    simp
  let frByte : Mem 32 → Prop :=
    stackSep spB 36 wsSp ⋆ ((P384Region.word spB 1 wPad0).asSep ⋆ (fe12Arr (spB + 4#32) 4 vals0 ⋆
    ((P384Region.word (spB + 196#32) 3 wSv).asSep ⋆
      ((P384Region.word pOut 1 (fun _ => oldTag)).asSep ⋆
    (affSep (pOut + 4#32) oldR oldS ⋆ (P384RodataSep ⋆ frame))))))
  -- Check 1: `derLen < 2`
  have hBr2 := p384Step_bgeu_at 0x60090224#32 4 .a3 .a2 124 hPc1
  rw [hA3_1, hA2_1] at hBr2
  have hUge1 : (!((1#32 : BitVec 32).ult (BitVec.ofNat 32 derLen))) = decide (derLen < 2) := by
    have hN : (BitVec.ofNat 32 derLen).toNat = derLen := by rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.ult, hN]
    by_cases h : derLen < 2
    · simp only [h, decide_true, Bool.not_eq_true', decide_eq_false_iff_not]
      change ¬(1 < derLen)
      omega
    · simp only [h, decide_false, Bool.not_eq_false', decide_eq_true_eq]
      change 1 < derLen
      omega
  rw [hUge1] at hBr2
  by_cases hLt2 : derLen < 2
  · rw [parseDerSigSpec_lt2 hLt2]
    simp only [hLt2, decide_true, ↓reduceIte] at hBr2
    rw [show 0x60090224#32 + (124 : Int64).toBitVec.setWidth 32 = 0x600902a0#32 by decide] at hBr2
    obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
      parse_der_sig_err_a3 (stE := st1) (valsE := vals0) (s1v := c0.s1)
        (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
          (P384RodataSep ⋆ frame)))
        hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hA3_1 hCal1 (by
            dsimp only [frPro, spB] at hMem1 ⊢
            fperm)
    exact ⟨_, stF, wsSp', (hP1.trans hBr2).trans hE, hPcF, hRaF, hAbiF, hMemF⟩
  · simp only [hLt2, decide_false, Bool.false_eq_true, ↓reduceIte] at hBr2
    rw [show 0x60090224#32 + BitVec.ofNat 32 4 = 0x60090228#32 by decide] at hBr2
    -- Check 2: `LBU a0, 0(a1)` (`bs 0 == 0x30`)
    obtain ⟨st2a, hLd0, hPc2a, hA0_2a, hR2a, hMem2a⟩ :=
      p384Step_lbu_byte (st0 := ⟨st1.data, p384Pc64 0x60090228#32⟩) (pc := 0x60090228#32)
        (base := pDer) (sz := 4) (n := derLen) (rd := .a0) (breg := .a1) (imm := 0) (bs := bs)
        (frame := frByte) (by decide) (by decide) (by decide +kernel) (by decide) rfl hA1_1
        (by omega) (by
          simp
          omega) (by
              dsimp only [frPro, frByte] at hMem1 ⊢
              fperm)
    obtain ⟨_, st2, hP2b, hPc2, hR2, hOut2, hDm2⟩ :=
      p384Trace_pure_checkpoint (tr := [(0x6009022c#32, 4, .ADDI .a0 .a0 (.int64 (-48)))])
        (by decide +kernel) (by simpa using hPc2a)
        (fun r => ((r.get .a0).eval, (r.get .a1).eval, (r.get .a2).eval, (r.get .a3).eval,
          p384CalleeOfSym r))
        (st2a.data.regs.X10 + (-48 : Int64).toBitVec.setWidth 32,
          st2a.data.regs.X11, st2a.data.regs.X12, st2a.data.regs.X13,
            p384CalleeOfRf st2a.data.regs) rfl
    have hCal2 := (callee_eq_sym (fun _ _ => rfl) hR2 (congrArg (fun q => q.2.2.2.2) hOut2)).trans
      ((callee_eq_of_ne rfl hR2a).trans hCal1)
    have hA0_2 : st2.data.regs.get .a0 = (bs 0).toBitVec.zeroExtend 32 +
        (-48 : Int64).toBitVec.setWidth 32 :=
      ((hR2 .a0).trans (congrArg Prod.fst hOut2)).trans (congrArg (· + _) hA0_2a)
    have hA1_2 : st2.data.regs.get .a1 = pDer :=
      ((hR2 .a1).trans (congrArg (fun q => q.2.1) hOut2)).trans ((hR2a .a1 (by decide)).trans hA1_1)
    have hA2_2 : st2.data.regs.get .a2 = BitVec.ofNat 32 derLen :=
      ((hR2 .a2).trans (congrArg (fun q =>
        q.2.2.1) hOut2)).trans ((hR2a .a2 (by decide)).trans hA2_1)
    have hA3_2 : st2.data.regs.get .a3 = 1#32 :=
      ((hR2 .a3).trans (congrArg (fun q =>
        q.2.2.2.1) hOut2)).trans ((hR2a .a3 (by decide)).trans hA3_1)
    have hBrTag := p384Step_bne_at 0x60090230#32 2 .a0 .x0 112 hPc2
    have hX0_2 : st2.data.regs.get .x0 = 0#32 := rfl
    rw [hA0_2, hX0_2] at hBrTag
    have hTagNe : ((bs 0).toBitVec.zeroExtend 32 + (-48 : Int64).toBitVec.setWidth 32 != 0#32) =
        decide (bs 0 ≠ 0x30) := by
      by_cases hT : bs 0 = 0x30
      · rw [hT]
        decide
      · simp only [hT, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro hEq
        have hEq' : (bs 0).toBitVec.zeroExtend 32 = 48#32 := by
          simpa [BitVec.add_assoc] using congrArg (· + 48#32) hEq
        have hN := congrArg BitVec.toNat hEq'
        rw [u8_zeroExtend_toNat] at hN
        exact hT (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hN))
    rw [hTagNe] at hBrTag
    by_cases hTag : bs 0 = 0x30
    · simp only [hTag, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hBrTag
      rw [show 0x60090230#32 + BitVec.ofNat 32 2 = 0x60090232#32 by decide] at hBrTag
      -- Check 3: `LB s1, 1(a1)` (`bs 1 < 0x80`)
      obtain ⟨st3, hLd1, hPc3, hS1_3, hR3, hMem3⟩ :=
        p384Step_lb_byte (st0 := ⟨st2.data, p384Pc64 0x60090232#32⟩) (pc := 0x60090232#32)
          (base := pDer) (sz := 4) (n := derLen) (rd := .s1) (breg := .a1) (imm := 1) (bs := bs)
          (frame := frByte) (by decide) (by decide) (by decide +kernel) (by decide) rfl hA1_2
          (by omega) (by
            simp
            omega) (by
                rw [hDm2]
                exact hMem2a)
      have hS1_3' : st3.data.regs.get .s1 = (bs 1).toBitVec.signExtend 32 := by simpa using hS1_3
      have hCal3 : p384CalleeOfRf st3.data.regs =
          { c0 with sp := spB, s0 := pOut, s1 := (bs 1).toBitVec.signExtend 32 } := by
        rw [callee_upd_s1 hS1_3' hR3, hCal2]
      have hBrShort := p384Step_blt_at 0x60090236#32 4 .s1 .x0 106 (by simpa using hPc3)
      have hX0_3 : st3.data.regs.get .x0 = 0#32 := rfl
      rw [hS1_3', hX0_3, u8_signExtend_slt_zero] at hBrShort
      by_cases hLong : (bs 1 &&& 0x80) ≠ 0
      · have hGe80 : (bs 1).toNat ≥ 0x80 :=
          Nat.le_of_not_lt fun hLt => hLong ((u8_and128_eq_zero_iff (bs 1)).mpr hLt)
        rw [parseDerSigSpec_header_bad (by omega) (Or.inr (Or.inl hGe80))]
        rw [decide_eq_true hLong] at hBrShort
        simp only [↓reduceIte] at hBrShort
        rw [show 0x60090236#32 + (106 : Int64).toBitVec.setWidth 32 = 0x600902a0#32 by
          decide] at hBrShort
        obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
          parse_der_sig_err_a3 (stE := st3) (valsE := vals0)
            (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
              (P384RodataSep ⋆ frame)))
            hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 ((hR3 .a3
              (by decide)).trans hA3_2) hCal3
            (by
              dsimp only [spB, frByte] at hMem3 ⊢
              fperm)
        exact ⟨_, stF, wsSp',
          (((((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans (hLd1.trans
            hBrShort)).trans hE),
          hPcF, hRaF, hAbiF, hMemF⟩
      · have hMsb0 : (bs 1 &&& 0x80) = 0 := Classical.not_not.mp hLong
        have hLt80 : (bs 1).toNat < 0x80 := (u8_and128_eq_zero_iff (bs 1)).mp hMsb0
        rw [decide_eq_false hLong] at hBrShort
        simp only [Bool.false_eq_true, ↓reduceIte] at hBrShort
        rw [show 0x60090236#32 + BitVec.ofNat 32 4 = 0x6009023a#32 by decide] at hBrShort
        -- Call `slice_range_from_index(a0 = 2, a1 = pDer, a2 = derLen)`
        obtain ⟨st3c, hCSl, hPc3c, hRa3c, hA0_3c, hA1_3c, hA2_3c, hAbi3c, hDm3c⟩ :=
          p384Pure_then_call3 (tr := [(0x6009023a#32, 4, .LUI .a3 (.int64 393361)),
            (0x6009023e#32, 4, .ADDI .a3 .a3 (.int64 276)), (0x60090242#32, 2,
              .ADDI .a0 .x0 (.int64 2))])
            (by decide +kernel) (st0 := ⟨st3.data, p384Pc64 0x6009023a#32⟩) rfl
            (pcCall := 0x60090244#32) (target := PC_SLICE_RANGE_FROM_INDEX) (hi := 1) (lo := -534)
            (vA0 := 0#32 + 2#32) (vA1 := st3.data.regs.X11) (vA2 := st3.data.regs.X12) rfl
        obtain ⟨_, st4, hSl, hPc4, _, hA0_4, hA1_4, _, hAbi4, hDm4⟩ :=
          slice_range_from_index_spec hPc3c hRa3c (by decide) (by simpa using hA0_3c)
            (hA1_3c.trans ((hR3 .a1 (by decide)).trans hA1_2))
            (hA2_3c.trans ((hR3 .a2 (by decide)).trans hA2_2))
            (by
              have hN : (BitVec.ofNat 32 derLen).toNat = derLen := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              rw [hN]
              change 2 ≤ derLen
              omega)
        have hS1Bv : (bs 1).toBitVec.signExtend 32 = BitVec.ofNat 32 (bs 1).toNat := by
          rw [u8_signExtend_eq_zeroExtend hMsb0]
          exact BitVec.eq_of_toNat_eq (by rw [u8_zeroExtend_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)])
        have hCal4 : p384CalleeOfRf st4.data.regs =
            { c0 with sp := spB, s0 := pOut, s1 := BitVec.ofNat 32 (bs 1).toNat } := by
          rw [p384CalleeOfRf_eq_of_abi (hAbi3c.trans hAbi4), hCal3, hS1Bv]
        have hA1_4' : st4.data.regs.get .a1 = BitVec.ofNat 32 (derLen - 2) := by
          rw [hA1_4]
          apply BitVec.eq_of_toNat_eq
          have hN : (BitVec.ofNat 32 derLen).toNat = derLen := by rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]
          rw [bv32_sub_toNat (by
              rw [hN]
              change 2 ≤ derLen
              omega), hN]
          simp [Nat.mod_eq_of_lt (by omega : derLen - 2 < 2 ^ 32)]
        -- Check 4: `bne a1, s1, +78`
        have hBrLen := p384Step_bne_at 0x6009024c#32 4 .a1 .s1 78 hPc4
        rw [hA1_4', show st4.data.regs.get .s1 = _ from congrArg P384Callee.s1 hCal4] at hBrLen
        have hNeLen : (BitVec.ofNat 32 (derLen - 2) != BitVec.ofNat 32 (bs 1).toNat) =
            decide (derLen - 2 ≠ (bs 1).toNat) := by
          by_cases hEq : derLen - 2 = (bs 1).toNat
          · rw [hEq]
            simp
          · simp only [hEq, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
            intro hBv
            have hN := congrArg BitVec.toNat hBv
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)] at hN
            exact hEq hN
        rw [hNeLen] at hBrLen
        by_cases hLenEq : derLen - 2 = (bs 1).toNat
        · rw [parseDerSigSpec_body (by omega) hTag hLt80 hLenEq]
          simp only [hLenEq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte] at hBrLen
          rw [show 0x6009024c#32 + BitVec.ofNat 32 4 = 0x60090250#32 by decide] at hBrLen
          rw [← hLenEq] at hCal4
          obtain ⟨_, stF, wsSp', hB, hPcF, hRaF, hAbiF, hResF⟩ :=
            parse_der_sig_body (stB := ⟨st4.data, p384Pc64 0x60090250#32⟩)
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hDerNz hDerWrap (by omega)
              hSv0 hSv1 hSv2 rfl hCal4 hA0_4 (by
                  rw [hDm4, hDm3c]
                  dsimp only [spB, frByte] at hMem3 ⊢
                  fperm)
          refine ⟨_, stF, wsSp',
            (((((((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans
              (hLd1.trans hBrShort)).trans (hCSl.trans hSl)).trans hBrLen).trans hB), hPcF, hRaF,
                hAbiF, ?_⟩
          cases h1 : parseDerIntSpec ((List.range (derLen - 2)).map (fun i => bs (2 + i))) with
          | none => simpa [h1] using hResF
          | some pr =>
            cases h2 : parseDerIntSpec pr.2 with
            | none => simpa [h1, h2] using hResF
            | some ps => cases hE : ps.2.isEmpty <;> simpa [h1, h2, hE] using hResF
        · rw [parseDerSigSpec_header_bad (by omega) (Or.inr (Or.inr hLenEq))]
          simp only [hLenEq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBrLen
          rw [show 0x6009024c#32 + (78 : Int64).toBitVec.setWidth 32 = 0x6009029a#32 by
            decide] at hBrLen
          obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
            parse_der_sig_err_9a (stE := st4) (valsE := vals0)
              (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
                (P384RodataSep ⋆ frame)))
              hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hCal4
              (by
                rw [hDm4, hDm3c]
                dsimp only [spB, frByte] at hMem3 ⊢
                fperm)
          exact ⟨_, stF, wsSp',
            (((((((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans
              (hLd1.trans hBrShort)).trans (hCSl.trans hSl)).trans hBrLen).trans hE),
            hPcF, hRaF, hAbiF, hMemF⟩
    · rw [parseDerSigSpec_header_bad (by omega) (Or.inl hTag)]
      simp only [hTag, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hBrTag
      rw [show 0x60090230#32 + (112 : Int64).toBitVec.setWidth 32 = 0x600902a0#32 by
        decide] at hBrTag
      obtain ⟨_, stF, wsSp', hE, hPcF, hRaF, hAbiF, hMemF⟩ :=
        parse_der_sig_err_a3 (stE := st2) (valsE := vals0) (s1v := c0.s1)
          (frame := affSep (pOut + 4#32) oldR oldS ⋆ ((P384Region.byte pDer derLen bs).asSep ⋆
            (P384RodataSep ⋆ frame)))
          hSp hSpAl hSpGe hRaAl hOutAl hOutWrap hSv0 hSv1 hSv2 hA3_2 hCal2
          (by
            rw [hDm2]
            dsimp only [spB, frByte] at hMem2a ⊢
            fperm)
      exact ⟨_, stF, wsSp', (((hP1.trans hBr2).trans (hLd0.trans hP2b)).trans hBrTag).trans hE,
        hPcF, hRaF, hAbiF, hMemF⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
