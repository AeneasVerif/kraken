/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0EarlyInitKit
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgStepCases
import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0WordTree4
import LeanQbe.T.OpsLemmas

/-!
# Hardware Hash Engine Initialization Proof (`HashEngineInit`) on `bao1x-boot0.img`
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0HashAndKatProof`)

Strictly `<= std3`, zero-`sorry` machine-code verification of `init_hash`
(`0x6000_3b16..0x6000_3eb4`): all `13` constant tables (`428` words = `1,712` bytes matching
`combohashConstTables`) copied from `bao1x-boot0.img` `.rodata` into `HW_SEG_LKEY_MEM`,
plus `COMBOHASH Init` and `MFSM_DONE` polling establishing `HashEngineInit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

noncomputable section

/-! ## 1. Universal Log-Extension Framing & Affine Symbolic Executor for `init_hash` -/

/-- Every `Boot0Step` extends `mmioLog` monotonically (append-only newest-at-head). -/
theorem boot0Step_mmioLogExtends {env : MmioEnv 32} {s s' : MmioState 32}
    (h : Boot0Step env s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  MmioByteStep.log_extends h

/-- Every `Boot0Steps` trace extends `mmioLog` monotonically. -/
public theorem boot0Steps_mmioLogExtends {env : MmioEnv 32} {n : Nat} {s s' : MmioState 32}
    (h : Boot0Steps env n s s') : MmioLogExtends s.mmioLog s'.mmioLog :=
  MmioByteSteps.log_extends h

/-- Affine symbolic value parameterized by loop index `j < limit` (stride `4 * j`):
`none` = unknown, `some (0, v)` = const, `some (1, b)` = `b + 4*j`,
`some (ro + 2, 0#32)` = `boot0U32At (ro + 4*j)`. -/
private abbrev AVal := Option (Nat × BitVec 32)
private abbrev avUnknown : AVal := none
private abbrev avConst (v : BitVec 32) : AVal := some (0, v)
private abbrev avPlus (b : BitVec 32) : AVal := some (1, b)
private abbrev avRom (ro : Nat) : AVal := some (ro + 2, 0#32)

private def aValEval (j : Nat) : AVal → Option (BitVec 32)
  | none              => none
  | some (0, v)       => some v
  | some (1, b)       => some (b + BitVec.ofNat 32 (4 * j))
  | some (ro + 2, _)  => some (boot0U32At (ro + 4 * j))

private def aValShift4 : AVal → AVal
  | some (1, b) => avPlus (b + 4#32)
  | v           => v

private def aValEvalAt (j : Nat) : AVal → AVal
  | some (1, b) => avConst (b + BitVec.ofNat 32 (4 * j))
  | v           => v

private def aValNoRom : AVal → Bool
  | some (_ + 2, _) => false
  | _               => true

private def aValAddConst (v : AVal) (c : BitVec 32) : AVal :=
  match v with
  | some (0, a) => avConst (a + c)
  | some (1, a) => avPlus (a + c)
  | _           => avUnknown

private def aValAdd (v1 v2 : AVal) : AVal :=
  match v1, v2 with
  | some (0, a), some (0, b) => avConst (a + b)
  | some (1, a), some (0, b) => avPlus (a + b)
  | some (0, a), some (1, b) => avPlus (a + b)
  | _, _                     => avUnknown

private def aValEqDec (limit : Nat) (v1 v2 : AVal) : Option Bool :=
  match v1, v2 with
  | some (0, a), some (0, b) => some (a == b)
  | some (1, a), some (0, b) =>
    let hi := a.toNat + 4 * limit
    match Nat.blt hi 4294967296 && (Nat.blt b.toNat a.toNat || Nat.ble hi b.toNat) with
    | true => some false | false => none
  | some (0, b), some (1, a) =>
    let hi := a.toNat + 4 * limit
    match Nat.blt hi 4294967296 && (Nat.blt b.toNat a.toNat || Nat.ble hi b.toNat) with
    | true => some false | false => none
  | _, _ => none

private theorem aValEval_shift4_noRom (j : Nat) {v : AVal} (h : aValNoRom v = true) :
    aValEval j (aValShift4 v) = aValEval (j + 1) v := by
  match v with
  | none => rfl
  | some (0, _) => rfl
  | some (1, b) =>
    change some (b + 4#32 + BitVec.ofNat 32 (4 * j)) = some (b + BitVec.ofNat 32 (4 * (j + 1)))
    rw [BitVec.add_assoc, show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 4 (4 * j), ← Nat.mul_succ]
  | some (_ + 2, _) => cases h

private theorem aValEval_evalAt_noRom (j : Nat) {v : AVal} (h : aValNoRom v = true) :
    aValEval 0 (aValEvalAt j v) = aValEval j v := by
  match v with
  | none | some (0, _) | some (1, _) => rfl
  | some (_ + 2, _) => cases h

private theorem aValEqDec_ne {limit j : Nat} (hj : j < limit) {a c : BitVec 32}
    (hNW : a.toNat + 4 * limit < 2 ^ 32)
    (hOut : c.toNat < a.toNat ∨ a.toNat + 4 * limit ≤ c.toNat) :
    a + BitVec.ofNat 32 (4 * j) ≠ c := by
  intro hEq
  have hTo := congrArg BitVec.toNat hEq
  have h4j : 4 * j < 4 * limit := Nat.mul_lt_mul_of_pos_left hj (by decide)
  have hNWj : a.toNat + 4 * j < 2 ^ 32 := Nat.lt_trans (Nat.add_lt_add_left h4j a.toNat) hNW
  rw [bv32_add_ofNat_toNat hNWj] at hTo
  rcases hOut with hLo | hHi
  · exact Nat.not_le.mpr hLo (hTo ▸ Nat.le_add_right a.toNat (4 * j))
  · exact Nat.not_le.mpr (Nat.add_lt_add_left h4j a.toNat) (hTo ▸ hHi)

private theorem aValEqDec_sound {limit j : Nat} (hj : j < limit) {v1 v2 : AVal} {b : Bool}
    (hDec : aValEqDec limit v1 v2 = some b) :
    ∃ x1 x2, aValEval j v1 = some x1 ∧ aValEval j v2 = some x2 ∧ (x1 == x2) = b := by
  match v1, v2 with
  | some (0, a), some (0, c) =>
    change some (a == c) = some b at hDec; injection hDec with hb
    exact ⟨a, c, rfl, rfl, hb⟩
  | some (0, a), some (1, c) =>
    change (match Nat.blt (c.toNat + 4 * limit) 4294967296 &&
        (Nat.blt a.toNat c.toNat || Nat.ble (c.toNat + 4 * limit) a.toNat) with
      | true => some false | false => none) = some b at hDec
    cases hC : Nat.blt (c.toNat + 4 * limit) 4294967296 &&
        (Nat.blt a.toNat c.toNat || Nat.ble (c.toNat + 4 * limit) a.toNat) with
    | false => rw [hC] at hDec; cases hDec
    | true =>
      rw [hC] at hDec; injection hDec with hb; subst hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hC
      exact ⟨a, c + BitVec.ofNat 32 (4 * j), rfl, rfl,
        beq_false_of_ne (Ne.symm (aValEqDec_ne hj hC.1 hC.2))⟩
  | some (1, a), some (0, c) =>
    change (match Nat.blt (a.toNat + 4 * limit) 4294967296 &&
        (Nat.blt c.toNat a.toNat || Nat.ble (a.toNat + 4 * limit) c.toNat) with
      | true => some false | false => none) = some b at hDec
    cases hC : Nat.blt (a.toNat + 4 * limit) 4294967296 &&
        (Nat.blt c.toNat a.toNat || Nat.ble (a.toNat + 4 * limit) c.toNat) with
    | false => rw [hC] at hDec; cases hDec
    | true =>
      rw [hC] at hDec; injection hDec with hb; subst hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hC
      exact ⟨a + BitVec.ofNat 32 (4 * j), c, rfl, rfl,
        beq_false_of_ne (aValEqDec_ne hj hC.1 hC.2)⟩
  | none, _ | some (_ + 2, _), _ | some (0, _), none | some (0, _), some (_ + 2, _)
  | some (1, _), none | some (1, _), some (1, _) | some (1, _), some (_ + 2, _) =>
    cases hDec

/-- O(3) strict-CPS `Tree4`-backed affine register file (zero closure accumulation!). -/
private abbrev ARegs := Tree4 AVal
private def aRegsEmpty : ARegs := .leaf avUnknown

private def aRegsGet (ar : ARegs) (r : Reg) : AVal :=
  if r.toFin.val == 0 then avConst 0#32 else ar.get 3 r.toFin.val

private def aRegsSet (ar : ARegs) (r : Reg) (v : AVal) : ARegs :=
  if r.toFin.val == 0 then ar else ar.set 3 r.toFin.val v

private def aRegsAgrees (j : Nat) (ar : ARegs) (rf : RegFile 32) : Prop :=
  ∀ (r : Reg) (x : BitVec 32), aValEval j (aRegsGet ar r) = some x → rf.get r = x

private theorem reg_ofFin_toFin (r : Reg) : Reg.ofFin r.toFin = r := by cases r <;> rfl
private theorem reg_toFin_lt64 (r : Reg) : r.toFin.val < 4 ^ 3 :=
  Nat.lt_trans r.toFin.isLt (by decide)
private theorem reg_toFin_eq_zero_iff (r : Reg) : r.toFin.val = 0 ↔ r = .x0 :=
  ⟨fun h => Reg.toFin_inj.mp (Fin.ext h), fun h => by subst h; rfl⟩

private theorem aRegsSet_agrees {j : Nat} {ar : ARegs} {rf : RegFile 32}
    (hA : aRegsAgrees j ar rf) (r : Reg) (v : BitVec 32) (av : AVal)
    (hv : ∀ x, aValEval j av = some x → x = v) :
    aRegsAgrees j (aRegsSet ar r av) (rf.set r v) := by
  intro r' x hx
  by_cases h0 : r' = .x0
  · subst h0; unfold aRegsGet at hx
    have hz : (Reg.x0.toFin.val == 0) = true := rfl
    simp only [hz, ↓reduceIte, aValEval, Option.some.injEq] at hx; subst hx
    by_cases hr : r = .x0
    · subst hr; rfl
    · rw [regFile_get_set_ne rf r .x0 hr]; rfl
  · have h0b : (r'.toFin.val == 0) = false :=
      beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r').mp e))
    by_cases he : r' = r
    · subst he; unfold aRegsGet aRegsSet at hx
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, Tree4.get_set_same] at hx
      rw [regFile_get_set_eq rf r' h0, ← hv x hx]
    · have hOld : aRegsGet (aRegsSet ar r av) r' = aRegsGet ar r' := by
        unfold aRegsGet aRegsSet
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        by_cases hr0 : r = .x0
        · subst hr0; rfl
        · have hr0b : (r.toFin.val == 0) = false :=
            beq_false_of_ne (fun e => hr0 ((reg_toFin_eq_zero_iff r).mp e))
          simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
          exact Tree4.get_set_ne 3 ar r.toFin.val r'.toFin.val av
            (reg_toFin_lt64 r) (reg_toFin_lt64 r')
            (fun h => he (Reg.toFin_inj.mp (Fin.ext h)).symm)
      rw [hOld] at hx
      rw [regFile_get_set_ne rf r r' (Ne.symm he)]
      exact hA r' x hx

/-- Flat tuple state `(pc, limit, regs, slot20, slot24, emittedCopy)` (zero pub `.olean` leak!). -/
private abbrev AffineSymState :=
  BitVec 32 × Nat × ARegs × AVal × AVal × Option (Nat × Nat)

private def affineMatches (sp : BitVec 32) (j : Nat) (sym : AffineSymState)
    (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 sym.1 ∧
  st.mach.data.regs.get .sp = sp ∧
  aRegsAgrees j sym.2.2.1 st.mach.data.regs ∧
  (∀ v, aValEval j sym.2.2.2.1 = some v →
    ∃ raw : Int, Mem.loadInt st.mach.data.dmem (sp + 20#32) 4 = some raw ∧
      BitVec.ofInt 32 raw = v) ∧
  (∀ v, aValEval j sym.2.2.2.2.1 = some v →
    ∃ raw : Int, Mem.loadInt st.mach.data.dmem (sp + 24#32) 4 = some raw ∧
      BitVec.ofInt 32 raw = v)

private theorem hw_seg_lkey_m0 {addr : BitVec 32}
    (hLo : HW_SEG_LKEY_MEM.toNat ≤ addr.toNat)
    (hHi : addr.toNat < HW_SEG_LKEY_MEM.toNat + 0x2800) :
    boot0Aperture addr = .m0 := by
  have hHi4 : addr.extractLsb' 28 4 = 0x4#4 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    change (addr.toNat / 2 ^ 28) % 16 = 4
    have hGe4 : 4 * 2 ^ 28 ≤ addr.toNat :=
      Nat.le_trans (by decide : 4 * 2 ^ 28 ≤ HW_SEG_LKEY_MEM.toNat) hLo
    have hLt5 : addr.toNat < 5 * 2 ^ 28 := Nat.lt_trans hHi (by decide)
    have hDiv4 : addr.toNat / 2 ^ 28 = 4 :=
      Nat.le_antisymm (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact hLt5)))
        ((Nat.le_div_iff_mul_le (by decide)).mpr hGe4)
    rw [hDiv4]
  unfold boot0Aperture; rw [hHi4]; decide

/-- Single affine symbolic step covering all 8 opcodes of the `init_hash` 13-table copy loop. -/
private noncomputable def affineSymExecOp (sz : Nat) (op : Operation) (sym : AffineSymState) :
    Option AffineSymState :=
  let (pc, lim, r, s20, s24, em) := sym
  let nextPc := pc + BitVec.ofNat 32 sz
  match op with
  | .LUI rd (.int64 imm) =>
    if rd == .sp then none
    else
      some (nextPc, lim, aRegsSet r rd (avConst ((imm.toBitVec.setWidth 32) <<< 12)), s20, s24, em)
  | .ADDI rd rs1 (.int64 imm) =>
    if rd == .sp then none
    else some (nextPc, lim, aRegsSet r rd (aValAddConst (aRegsGet r rs1)
      (imm.toBitVec.setWidth 32)), s20, s24, em)
  | .ADD rd rs1 rs2 =>
    if rd == .sp then none
    else some (nextPc, lim, aRegsSet r rd (aValAdd (aRegsGet r rs1) (aRegsGet r rs2)), s20, s24, em)
  | .JAL rd (.int64 imm) =>
    if rd == .sp then none
    else
      let dst := pc + imm.toBitVec.setWidth 32
      match Nat.beq (dst.toNat % 2) 0 with
      | true => some (dst, lim, aRegsSet r rd (avConst nextPc), s20, s24, em)
      | false => none
  | .BEQ r1 r2 (.int64 imm) =>
    match aValEqDec lim (aRegsGet r r1) (aRegsGet r r2) with
    | some true =>
      let dst := pc + imm.toBitVec.setWidth 32
      match Nat.beq (dst.toNat % 2) 0 with
      | true => some (dst, lim, r, s20, s24, em) | false => none
    | some false => some (nextPc, lim, r, s20, s24, em)
    | none => none
  | .BNE r1 r2 (.int64 imm) =>
    match aValEqDec lim (aRegsGet r r1) (aRegsGet r r2) with
    | some false =>
      let dst := pc + imm.toBitVec.setWidth 32
      match Nat.beq (dst.toNat % 2) 0 with
      | true => some (dst, lim, r, s20, s24, em) | false => none
    | some true => some (nextPc, lim, r, s20, s24, em)
    | none => none
  | .LW rd { base := breg, offset := .int64 imm } =>
    if rd == .sp then none
    else if breg == .sp && imm == (20 : Int64) then
      some (nextPc, lim, aRegsSet r rd s20, s20, s24, em)
    else if breg == .sp && imm == (24 : Int64) then
      some (nextPc, lim, aRegsSet r rd s24, s20, s24, em)
    else if imm == (0 : Int64) then
      match aRegsGet r breg with
      | some (1, a) =>
        match Nat.beq (a.toNat % 4) 0 && Nat.ble BOOT0_START.toNat a.toNat &&
              Nat.ble (a.toNat + 4 * lim) (BOOT0_START.toNat + bao1xBoot0Size) with
        | true =>
          some (nextPc, lim, aRegsSet r rd (avRom (a.toNat - BOOT0_START.toNat)), s20, s24, em)
        | false => none
      | _ => none
    else none
  | .SW rs2 { base := breg, offset := .int64 imm } =>
    if breg == .sp && imm == (24 : Int64) then
      some (nextPc, lim, r, s20, aRegsGet r rs2, em)
    else if breg == .sp && imm == (20 : Int64) then
      some (nextPc, lim, r, aRegsGet r rs2, s24, em)
    else if imm == (0 : Int64) then
      match aRegsGet r breg, aRegsGet r rs2 with
      | some (1, a), some (roOff + 2, _) =>
        match Nat.beq (a.toNat % 4) 0 && Nat.ble HW_SEG_LKEY_MEM.toNat a.toNat &&
              Nat.ble (a.toNat + 4 * lim) (HW_SEG_LKEY_MEM.toNat + 0x2800) with
        | true => some (nextPc, lim, r, s20, s24, some (a.toNat - HW_SEG_LKEY_MEM.toNat, roOff))
        | false => none
      | _, _ => none
    else none
  | _ => none

private def decodeOfWord32 (w : Nat) : Option (Nat × Kraken.RISCV.Instr) :=
  match Nat.beq (w % 4) 3 with
  | true => (Kraken.RISCV.decode32 .RV32 (BitVec.ofNat 32 w)).map (4, ·)
  | false => (Kraken.RISCV.decode16 .RV32 (BitVec.ofNat 16 (w % 65536))).map (2, ·)

private theorem decodeOfWord32_eq (w : Nat) :
    (if (BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2 == 3#2 then
      (Kraken.RISCV.decode32 .RV32 (BitVec.ofNat 32 w)).map (4, ·)
    else (Kraken.RISCV.decode16 .RV32 (BitVec.ofNat 16 (w % 65536))).map (2, ·)) =
    decodeOfWord32 w := by
  have hv : ((BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2).toNat = w % 4 := by
    rw [bv_extractLsb'_toNat, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_mod_of_dvd _ (by decide)]
  unfold decodeOfWord32
  cases hb : Nat.beq (w % 4) 3 with
  | true =>
    have hEq : ((BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2 == 3#2) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (hv.trans (Nat.eq_of_beq_eq_true hb)))
    simp only [hEq, ↓reduceIte]
  | false =>
    have hNe : ((BitVec.ofNat 16 (w % 65536)).extractLsb' 0 2 == 3#2) = false :=
      beq_false_of_ne (fun hEq => by
        have h3 := congrArg BitVec.toNat hEq; rw [hv] at h3; rw [h3] at hb; cases hb)
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]

/-- Pure-`Bool` single-read GMP fetch-decode on `[0x6000_0000, 0x6001_4004)`. -/
private def fetchNatB (p : Nat) : Option (Nat × Kraken.RISCV.Instr) :=
  match Nat.ble BOOT0_START.toNat p && Nat.blt (p - BOOT0_START.toNat) 0x14004 && (p % 2 == 0) with
  | true => decodeOfWord32 (rawU32Fast (p - BOOT0_START.toNat))
  | false => none

private theorem fetchNatB_sound {pc : BitVec 32} {res : Nat × Kraken.RISCV.Instr}
    (h : fetchNatB pc.toNat = some res) : boot0FetchDecode pc = some res := by
  unfold fetchNatB at h
  cases hc : Nat.ble BOOT0_START.toNat pc.toNat &&
      Nat.blt (pc.toNat - BOOT0_START.toNat) 0x14004 && (pc.toNat % 2 == 0) with
  | false => rw [hc] at h; cases h
  | true =>
    rw [hc] at h; dsimp only at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨hLo, hLt⟩, hEven⟩
    apply boot0FetchDecode_of_fast hLo hLt hEven
    unfold boot0FetchDecodeFast fetchDecodeFast
    have hSz : pc.toNat < BOOT0_START.toNat + bao1xBoot0Size := by
      rw [← Nat.add_sub_of_le hLo]
      exact Nat.add_lt_add_left (Nat.lt_trans hLt (by decide)) _
    have h2 : pc.toNat - BOOT0_START.toNat + 2 ≤ bao1xBoot0Size :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hLt) 2) (by decide)
    have h4 : pc.toNat - BOOT0_START.toNat + 4 ≤ bao1xBoot0Size :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hLt) 4) (by decide)
    simp only [hLo, hSz, hEven, h2, h4, and_self, ↓reduceIte]
    rw [decodeOfWord32_eq]
    exact h

/-- Direct-mapped depth-5 `Tree4` instruction decode cache (decodes each loop PC once!). -/
private abbrev DecodeCache := Tree4 (Option (BitVec 32 × Nat × Kraken.RISCV.Instr))

private def withRoot {α β : Type} : Tree4 α → (Tree4 α → β) → β
  | .leaf v, k => k (.leaf v)
  | .node c0 c1 c2 c3, k => k (.node c0 c1 c2 c3)

private theorem withRoot_eq {α β : Type} (t : Tree4 α) (k : Tree4 α → β) :
    withRoot t k = k t := by cases t <;> rfl

private def CacheOk (t : DecodeCache) : Prop :=
  ∀ (idx : Nat) (pc : BitVec 32) (res : Nat × Kraken.RISCV.Instr),
    idx < 1024 → t.get 5 idx = some (pc, res) → boot0FetchDecode pc = some res

private def cacheFetch (cache : DecodeCache) (pc : BitVec 32) : Option (Nat × Kraken.RISCV.Instr) :=
  match cache.get 5 ((pc.toNat / 2) % 1024) with
  | some (pc', res) => match pc' == pc with | true => some res | false => fetchNatB pc.toNat
  | none => fetchNatB pc.toNat

private theorem cacheFetch_sound {cache : DecodeCache} (hOk : CacheOk cache) {pc : BitVec 32}
    {res : Nat × Kraken.RISCV.Instr} (h : cacheFetch cache pc = some res) :
    boot0FetchDecode pc = some res := by
  unfold cacheFetch at h
  cases hg : cache.get 5 ((pc.toNat / 2) % 1024) with
  | none => rw [hg] at h; exact fetchNatB_sound h
  | some entry =>
    rcases entry with ⟨pc', r'⟩; rw [hg] at h; dsimp only at h
    cases heq : (pc' == pc) with
    | false => rw [heq] at h; exact fetchNatB_sound h
    | true =>
      rw [heq] at h; injection h with hR; subst hR
      have hPc : pc' = pc := beq_iff_eq.mp heq; subst hPc
      exact hOk _ pc' r' (Nat.mod_lt _ (by decide)) hg

private theorem cacheOk_set {t : DecodeCache} (hOk : CacheOk t) {idx : Nat} (hIdx : idx < 1024)
    {pc : BitVec 32} {res : Nat × Kraken.RISCV.Instr} (hDec : boot0FetchDecode pc = some res) :
    CacheOk (t.set 5 idx (some (pc, res))) := by
  intro j pc' res' hj hg
  by_cases he : j = idx
  · subst he; rw [Tree4.get_set_same] at hg
    injection hg with hPair
    have h1 : pc = pc' := congrArg Prod.fst hPair
    have h2 : res = res' := congrArg Prod.snd hPair
    rw [← h1, ← h2]; exact hDec
  · rw [Tree4.get_set_ne 5 t idx j _ hIdx hj (Ne.symm he)] at hg
    exact hOk j pc' res' hj hg

private def forceReg {α : Type} (r : Reg) (k : Reg → α) : α :=
  match r with
  | .x0 => k .x0 | .x1 => k .x1 | .x2 => k .x2 | .x3 => k .x3
  | .x4 => k .x4 | .x5 => k .x5 | .x6 => k .x6 | .x7 => k .x7
  | .x8 => k .x8 | .x9 => k .x9 | .x10 => k .x10 | .x11 => k .x11
  | .x12 => k .x12 | .x13 => k .x13 | .x14 => k .x14 | .x15 => k .x15
  | .x16 => k .x16 | .x17 => k .x17 | .x18 => k .x18 | .x19 => k .x19
  | .x20 => k .x20 | .x21 => k .x21 | .x22 => k .x22 | .x23 => k .x23
  | .x24 => k .x24 | .x25 => k .x25 | .x26 => k .x26 | .x27 => k .x27
  | .x28 => k .x28 | .x29 => k .x29 | .x30 => k .x30 | .x31 => k .x31

private theorem forceReg_eq {α : Type} (r : Reg) (k : Reg → α) : forceReg r k = k r := by
  cases r <;> rfl

private def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

private def forceInt64 {α : Type} (i : Int64) (k : Int64 → α) : α :=
  forceNat i.toBitVec.toNat fun n => k (Int64.ofBitVec (BitVec.ofNat 64 n))

private theorem forceInt64_eq {α : Type} (i : Int64) (k : Int64 → α) : forceInt64 i k = k i := by
  unfold forceInt64
  rw [forceNat_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]

private def forceConstExpr {α : Type} (e : ConstExpr) (k : ConstExpr → α) : α :=
  match e with
  | .int64 i => forceInt64 i fun i' => k (.int64 i')
  | _ => k e

private theorem forceConstExpr_eq {α : Type} (e : ConstExpr) (k : ConstExpr → α) :
    forceConstExpr e k = k e := by
  unfold forceConstExpr; cases e with
  | int64 i => exact forceInt64_eq i _
  | _ => rfl

private def forceMemExpr {α : Type} (m : MemExpr) (k : MemExpr → α) : α :=
  forceReg m.base fun b' => forceConstExpr m.offset fun o' => k { base := b', offset := o' }

private theorem forceMemExpr_eq {α : Type} (m : MemExpr) (k : MemExpr → α) :
    forceMemExpr m k = k m := by
  rcases m with ⟨b, o⟩; unfold forceMemExpr; rw [forceReg_eq, forceConstExpr_eq]

private def forceOp {α : Type} (op : Operation) (k : Operation → α) : α :=
  match op with
  | .LUI rd e => forceReg rd fun rd' => forceConstExpr e fun e' => k (.LUI rd' e')
  | .ADDI rd rs1 e =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceConstExpr e fun e' =>
      k (.ADDI rd' rs1' e')
  | .ADD rd rs1 rs2 =>
    forceReg rd fun rd' => forceReg rs1 fun rs1' => forceReg rs2 fun rs2' =>
      k (.ADD rd' rs1' rs2')
  | .JAL rd e => forceReg rd fun rd' => forceConstExpr e fun e' => k (.JAL rd' e')
  | .BEQ r1 r2 e =>
    forceReg r1 fun r1' => forceReg r2 fun r2' => forceConstExpr e fun e' => k (.BEQ r1' r2' e')
  | .BNE r1 r2 e =>
    forceReg r1 fun r1' => forceReg r2 fun r2' => forceConstExpr e fun e' => k (.BNE r1' r2' e')
  | .LW rd m => forceReg rd fun rd' => forceMemExpr m fun m' => k (.LW rd' m')
  | .SW rs2 m => forceReg rs2 fun rs2' => forceMemExpr m fun m' => k (.SW rs2' m')
  | op => k op

private theorem forceOp_eq {α : Type} (op : Operation) (k : Operation → α) :
    forceOp op k = k op := by
  unfold forceOp; cases op with
  | LUI _ _ | JAL _ _ => dsimp only; rw [forceReg_eq, forceConstExpr_eq]
  | ADDI _ _ _ | BEQ _ _ _ | BNE _ _ _ =>
    dsimp only; rw [forceReg_eq, forceReg_eq, forceConstExpr_eq]
  | ADD _ _ _ => dsimp only; rw [forceReg_eq, forceReg_eq, forceReg_eq]
  | LW _ _ | SW _ _ => dsimp only; rw [forceReg_eq, forceMemExpr_eq]
  | _ => rfl

private def buildRangeChunk : Nat → Nat → DecodeCache → Nat × DecodeCache
  | 0, off, t => (off, t)
  | fuel + 1, off, t =>
    let p := BOOT0_START.toNat + off
    match fetchNatB p with
    | none => (off, t)
    | some (sz, ⟨op⟩) =>
      forceNat p fun p' =>
      forceNat sz fun sz' =>
      forceOp op fun op' =>
        let pc := BitVec.ofNat 32 p'
        buildRangeChunk fuel (off + sz') (t.set 5 ((p' / 2) % 1024) (some (pc, sz', ⟨op'⟩)))

private def buildRangeLoop : Nat → Nat → DecodeCache → DecodeCache
  | 0, _, t => t
  | n + 1, off, t =>
    let (off', t') := buildRangeChunk 16 off t
    withRoot t' fun t'' => buildRangeLoop n off' t''

private theorem fetchNatB_lt_pow32 {p : Nat} {res : Nat × Kraken.RISCV.Instr}
    (h : fetchNatB p = some res) : p < 2 ^ 32 := by
  unfold fetchNatB at h
  cases hc : Nat.ble BOOT0_START.toNat p && Nat.blt (p - BOOT0_START.toNat) 0x14004 &&
      (p % 2 == 0) with
  | false => rw [hc] at h; cases h
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hc
    rw [← Nat.add_sub_of_le hc.1.1]
    exact Nat.lt_trans (Nat.add_lt_add_left hc.1.2 _) (by decide)

private theorem buildRangeChunk_ok : ∀ (fuel off : Nat) (t : DecodeCache),
    CacheOk t → CacheOk (buildRangeChunk fuel off t).2
  | 0, _, _, hOk => hOk
  | fuel + 1, off, t, hOk => by
    unfold buildRangeChunk; dsimp only
    cases hf : fetchNatB (BOOT0_START.toNat + off) with
    | none => exact hOk
    | some pair =>
      rcases pair with ⟨sz, ⟨op⟩⟩; dsimp only
      rw [forceNat_eq, forceNat_eq, forceOp_eq]
      have hLt := fetchNatB_lt_pow32 hf
      have hPcTo : (BitVec.ofNat 32 (BOOT0_START.toNat + off)).toNat = BOOT0_START.toNat + off := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
      have hDec : boot0FetchDecode (BitVec.ofNat 32 (BOOT0_START.toNat + off)) = some (sz, ⟨op⟩) :=
        fetchNatB_sound (by rw [hPcTo]; exact hf)
      exact buildRangeChunk_ok fuel (off + sz) _
        (cacheOk_set hOk (Nat.mod_lt ((BOOT0_START.toNat + off) / 2) (by decide)) hDec)

private theorem buildRangeLoop_ok : ∀ (n off : Nat) (t : DecodeCache),
    CacheOk t → CacheOk (buildRangeLoop n off t)
  | 0, _, _, hOk => hOk
  | n + 1, off, t, hOk => by
    unfold buildRangeLoop; dsimp only; rw [withRoot_eq]
    exact buildRangeLoop_ok n _ _ (buildRangeChunk_ok 16 off t hOk)

private def affineSymStep (cache : DecodeCache) (sym : AffineSymState) : Option AffineSymState :=
  match cacheFetch cache sym.1 with
  | none => none
  | some (sz, ⟨op⟩) => affineSymExecOp sz op sym

private def affineSymSteps (cache : DecodeCache) : Nat → AffineSymState → Option AffineSymState
  | 0, sym     => some sym
  | n + 1, sym =>
    match affineSymStep cache sym with
    | none      => none
    | some sym' => affineSymSteps cache n sym'

private theorem sp_ne_of_beq_false {r : Reg} (h : (r == .sp) = false) : r ≠ .sp :=
  fun he => by rw [he] at h; cases h

private theorem reg_eq_sp_of_beq_true {r : Reg} (h : (r == .sp) = true) : r = .sp := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem isAligned32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned; simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq; rw [bv_extractLsb'_toNat]
  change (a.toNat / 1) % 4 = 0; rw [Nat.div_one, h]

public theorem bv32_bne_true {a b : BitVec 32} (h : a ≠ b) : (a != b) = true := by
  unfold bne; rw [beq_false_of_ne h]; rfl

theorem bv32_bne_false (a : BitVec 32) : (a != a) = false := by
  unfold bne; rw [beq_self_eq_true]; rfl

public theorem bv32_sub_ne_zero {a b : BitVec 32} (h : a ≠ b) : a - b ≠ 0#32 := by
  intro hs; apply h
  have := congrArg (· + b) hs
  simpa [BitVec.sub_add_cancel] using this

private theorem sp_add_toNat {sp : BitVec 32} {off : Nat}
    (hSpan : InSramSpan sp 32) (hLe : off ≤ 32) :
    (sp + BitVec.ofNat 32 off).toNat = sp.toNat + off :=
  bv32_add_ofNat_toNat (Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.add_le_add_left hLe sp.toNat) hSpan.2) sram_top_lt_pow32)

private theorem sp_sub_span4 {sp : BitVec 32} {off : Nat}
    (hSpan : InSramSpan sp 32) (hBnd : off + 4 ≤ 32) :
    InSramSpan (sp + BitVec.ofNat 32 off) 4 := by
  have hA := sp_add_toNat hSpan (Nat.le_trans (Nat.le_add_right off 4) hBnd)
  exact ⟨by rw [hA]; exact Nat.le_trans hSpan.1 (Nat.le_add_right _ _),
    by rw [hA, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hBnd sp.toNat) hSpan.2⟩

private theorem sp_sub_al4 {sp : BitVec 32} {off : Nat}
    (hAl : sp.toNat % 4 = 0) (hSpan : InSramSpan sp 32) (hLe : off ≤ 32) (hO4 : off % 4 = 0) :
    isAligned .W32 (sp + BitVec.ofNat 32 off) = true := by
  apply isAligned32_of_mod4
  rw [sp_add_toNat hSpan hLe, Nat.add_mod, hAl, hO4]

private theorem loadInt_storeInt_sp_disj {dmem : Mem 32} {sp : BitVec 32}
    {o1 o2 : Nat} (hSpan : InSramSpan sp 32) (ho1 : o1 + 4 ≤ 32) (ho2 : o2 + 4 ≤ 32)
    (hSep : o1 + 4 ≤ o2 ∨ o2 + 4 ≤ o1) (v : Int) :
    Mem.loadInt (Mem.storeInt dmem (sp + BitVec.ofNat 32 o2) 4 v) (sp + BitVec.ofNat 32 o1) 4 =
      Mem.loadInt dmem (sp + BitVec.ofNat 32 o1) 4 := by
  have hA1 := sp_add_toNat hSpan (Nat.le_trans (Nat.le_add_right o1 4) ho1)
  have hA2 := sp_add_toNat hSpan (Nat.le_trans (Nat.le_add_right o2 4) ho2)
  have hDisj : ∀ (i j : Nat), i < 4 → j < 4 →
      (sp + BitVec.ofNat 32 o1) + BitVec.ofNat 32 i ≠
      (sp + BitVec.ofNat 32 o2) + BitVec.ofNat 32 j := by
    intro i j hi hj hEq
    have hTo := congrArg BitVec.toNat hEq
    have hNW1 : (sp + BitVec.ofNat 32 o1).toNat + i < 2 ^ 32 := by
      rw [hA1, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hi) o1) ho1) sp.toNat) hSpan.2)
        sram_top_lt_pow32
    have hNW2 : (sp + BitVec.ofNat 32 o2).toNat + j < 2 ^ 32 := by
      rw [hA2, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) o2) ho2) sp.toNat) hSpan.2)
        sram_top_lt_pow32
    rw [bv32_add_ofNat_toNat hNW1, bv32_add_ofNat_toNat hNW2, hA1, hA2,
        Nat.add_assoc, Nat.add_assoc] at hTo
    have hEqO : o1 + i = o2 + j := Nat.add_left_cancel hTo
    rcases hSep with h12 | h21
    · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o1) h12)
        (hEqO ▸ Nat.le_add_right o2 j)
    · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj o2) h21)
        (hEqO.symm ▸ Nat.le_add_right o1 i)
  rw [LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_loadInt_def, LeanQbe.T.mem_storeInt_def,
      LeanQbe.T.mem_loadBytes_def, LeanQbe.T.mem_loadBytes_def]
  congr 1; congr 1
  apply List.map_congr_left
  intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  have hlen : (Int.toBytes 4 v).length ≤ 2 ^ 32 := by rw [Int.toBytes_length]; decide
  exact storeBytes_get?_outside hlen (fun k hk => by
    rw [Int.toBytes_length] at hk; exact hDisj i k hi4 hk)

private theorem bv32_ofInt_ofBytes_toBytes (v : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 v.toInt)) = v := by
  simpa using BitVec.ofInt_ofBytes_toBytes 32 4 rfl v

private def AffinePost (env : MmioEnv 32) (sp : BitVec 32) (j : Nat)
    (sym sym' : AffineSymState) (st : MmioState 32) : Prop :=
  sym'.2.1 = sym.2.1 ∧
  ∃ st', Boot0Step env st st' ∧
    Bao1xMmioMemLayout st'.mach.data.dmem ∧
    SramMapped st'.mach.data.dmem ∧
    IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
    affineMatches sp j sym' st' ∧
    MmioLogExtends st.mmioLog st'.mmioLog ∧
    (∀ d ro, sym'.2.2.2.2.2 = some (d, ro) →
      HasMmioEvent st'.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j))
                (boot0U32At (ro + 4 * j)) 32))

private theorem affinePost_reg_step {env : MmioEnv 32} {sp : BitVec 32} {j : Nat}
    {pc : BitVec 32} {lim : Nat} {r : ARegs} {s20 s24 : AVal} {em : Option (Nat × Nat)}
    {st st' : MmioState 32} {pc' : BitVec 32} {rd : Reg} {v : BitVec 32} {av : AVal}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : affineMatches sp j (pc, lim, r, s20, s24, em) st)
    (hEm : ∀ d ro, em = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32))
    (hNeSp : (rd == .sp) = false)
    (hS : Boot0Step env st st') (hPc' : st'.mach.pc = pc64 pc')
    (hD' : st'.mach.data.dmem = st.mach.data.dmem)
    (hR' : st'.mach.data.regs = st.mach.data.regs.set rd v)
    (hC' : st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick })
    (hL' : st'.mmioLog = st.mmioLog)
    (hv : ∀ x, aValEval j av = some x → x = v) :
    AffinePost env sp j (pc, lim, r, s20, s24, em) (pc', lim, aRegsSet r rd av, s20, s24, em) st :=
  ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
    by rw [hC']; exact IrqCsrsEq.refl _,
    ⟨hPc', by rw [hR', regFile_get_set_ne _ rd .sp (sp_ne_of_beq_false hNeSp), hMatch.2.1],
     by rw [hR']; exact aRegsSet_agrees hMatch.2.2.1 rd v av hv,
     hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
    by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩

private theorem affinePost_pc_step {env : MmioEnv 32} {sp : BitVec 32} {j : Nat}
    {pc : BitVec 32} {lim : Nat} {r : ARegs} {s20 s24 : AVal} {em : Option (Nat × Nat)}
    {st st' : MmioState 32} {pc' : BitVec 32}
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem)
    (hSram : SramMapped st.mach.data.dmem)
    (hMatch : affineMatches sp j (pc, lim, r, s20, s24, em) st)
    (hEm : ∀ d ro, em = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32))
    (hS : Boot0Step env st st') (hPc' : st'.mach.pc = pc64 pc')
    (hD' : st'.mach.data.dmem = st.mach.data.dmem)
    (hR' : st'.mach.data.regs = st.mach.data.regs)
    (hC' : st'.mach.data.csrs = { st.mach.data.csrs with mip := env.extMip st.tick })
    (hL' : st'.mmioLog = st.mmioLog) :
    AffinePost env sp j (pc, lim, r, s20, s24, em) (pc', lim, r, s20, s24, em) st :=
  ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
    by rw [hC']; exact IrqCsrsEq.refl _,
    ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
     hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
    by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩

private theorem aValEval_avRom (j ro : Nat) :
    aValEval j (avRom ro) = some (boot0U32At (ro + 4 * j)) := rfl

private theorem affineSym_lw_sound (env : MmioEnv 32) {sp : BitVec 32} {j sz : Nat}
    {pc : BitVec 32} {lim : Nat} {r : ARegs} {s20 s24 : AVal} {em : Option (Nat × Nat)}
    {sym' : AffineSymState} {st : MmioState 32} {rd : Reg} {src : MemExpr}
    (hj : j < lim) (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : affineMatches sp j (pc, lim, r, s20, s24, em) st)
    (hEm : ∀ d ro, em = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨.LW rd src⟩))
    (hStep : affineSymExecOp sz (.LW rd src) (pc, lim, r, s20, s24, em) = some sym') :
    AffinePost env sp j (pc, lim, r, s20, s24, em) sym' st := by
  rcases src with ⟨breg, off⟩; cases off with
  | int64 imm =>
    unfold affineSymExecOp at hStep; dsimp only at hStep
    cases hsp : (rd == .sp)
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
      split at hStep
      · rename_i h20; injection hStep with hEq; subst hEq
        have hbSp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h20).1
        have hi20 : imm = (20 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h20).2
        subst hbSp; subst hi20
        rcases sram_loadInt_isSome hSram (sp_sub_span4 hSpanSp (by decide : 20 + 4 ≤ 32))
          with ⟨raw, hRaw⟩
        rcases boot0Step_mem_lw_ex (env := env) hMatch.1 hd
            (addr := sp + 20#32) (by rw [hMatch.2.1]; rfl)
            (sp_sub_al4 hSpAl hSpanSp (by decide) (by decide)) hRaw
          with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
        exact affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
          (fun x hx => by
            rcases hMatch.2.2.2.1 x hx with ⟨raw', hRaw', hEqX⟩
            rw [hRaw] at hRaw'; injection hRaw' with hrr; rw [← hEqX, hrr])
      · split at hStep
        · rename_i h24; injection hStep with hEq; subst hEq
          have hbSp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h24).1
          have hi24 : imm = (24 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h24).2
          subst hbSp; subst hi24
          rcases sram_loadInt_isSome hSram (sp_sub_span4 hSpanSp (by decide : 24 + 4 ≤ 32))
            with ⟨raw, hRaw⟩
          rcases boot0Step_mem_lw_ex (env := env) hMatch.1 hd
              (addr := sp + 24#32) (by rw [hMatch.2.1]; rfl)
              (sp_sub_al4 hSpAl hSpanSp (by decide) (by decide)) hRaw
            with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
          exact affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
            (fun x hx => by
              rcases hMatch.2.2.2.2 x hx with ⟨raw', hRaw', hEqX⟩
              rw [hRaw] at hRaw'; injection hRaw' with hrr; rw [← hEqX, hrr])
        · split at hStep
          · rename_i hi0
            have hImm0 : imm = (0 : Int64) := beq_iff_eq.mp hi0; subst hImm0
            match hB : aRegsGet r breg with
            | some (1, a) =>
              rw [hB] at hStep
              change (match Nat.beq (a.toNat % 4) 0 && Nat.ble BOOT0_START.toNat a.toNat &&
                  Nat.ble (a.toNat + 4 * lim) (BOOT0_START.toNat + bao1xBoot0Size) with
                | true => some (pc + BitVec.ofNat 32 sz, lim,
                    aRegsSet r rd (avRom (a.toNat - BOOT0_START.toNat)), s20, s24, em)
                | false => none) = some sym' at hStep
              cases hRom : Nat.beq (a.toNat % 4) 0 && Nat.ble BOOT0_START.toNat a.toNat &&
                  Nat.ble (a.toNat + 4 * lim) (BOOT0_START.toNat + bao1xBoot0Size) with
              | false => rw [hRom] at hStep; cases hStep
              | true =>
                rw [hRom] at hStep; injection hStep with hEq; subst hEq
                simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hRom
                let addr := a + BitVec.ofNat 32 (4 * j)
                have hBase := hMatch.2.2.1 breg addr (by rw [hB]; rfl)
                have h4j : 4 * j + 4 ≤ 4 * lim := by
                  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hj
                have hHi : a.toNat + 4 * j + 4 ≤ BOOT0_START.toNat + bao1xBoot0Size := by
                  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left h4j a.toNat) hRom.2
                have hNW : a.toNat + 4 * j < 2 ^ 32 :=
                  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hHi) (by decide)
                have hAddrTo : addr.toNat = a.toNat + 4 * j := bv32_add_ofNat_toNat hNW
                have hAl : isAligned .W32 addr = true := isAligned32_of_mod4 (by
                  rw [hAddrTo, Nat.add_mod, hRom.1.1, Nat.mul_mod_right])
                have hOffEq : addr.toNat - BOOT0_START.toNat =
                    (a.toNat - BOOT0_START.toNat) + 4 * j := by
                  rw [hAddrTo, Nat.sub_add_comm hRom.1.2]
                rcases boot0Step_rom_lw_ex (env := env) hLayout hMatch.1 hd
                    (addr := addr) (by rw [hBase]; exact BitVec.add_zero addr) hAl
                    (by rw [hAddrTo]; exact Nat.le_trans hRom.1.2 (Nat.le_add_right _ _))
                    (by rw [hAddrTo]; exact hHi)
                  with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
                exact affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
                  (fun x hx => by
                    rw [aValEval_avRom] at hx
                    exact (Option.some.inj hx).symm.trans (congrArg boot0U32At hOffEq.symm))
            | none | some (0, _) | some (_ + 2, _) => rw [hB] at hStep; cases hStep
          · cases hStep
    · simp only [hsp, ↓reduceIte] at hStep; cases hStep
  | _ => cases hStep

private theorem affineSym_sw_sound (env : MmioEnv 32) {sp : BitVec 32} {j sz : Nat}
    {pc : BitVec 32} {lim : Nat} {r : ARegs} {s20 s24 : AVal} {em : Option (Nat × Nat)}
    {sym' : AffineSymState} {st : MmioState 32} {rs2 : Reg} {dst : MemExpr}
    (hj : j < lim) (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : affineMatches sp j (pc, lim, r, s20, s24, em) st)
    (hEm : ∀ d ro, em = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32))
    (hd : boot0FetchDecode pc = some (sz, ⟨.SW rs2 dst⟩))
    (hStep : affineSymExecOp sz (.SW rs2 dst) (pc, lim, r, s20, s24, em) = some sym') :
    AffinePost env sp j (pc, lim, r, s20, s24, em) sym' st := by
  rcases dst with ⟨breg, off⟩; cases off with
  | int64 imm =>
    unfold affineSymExecOp at hStep; dsimp only at hStep
    split at hStep
    · rename_i h24; injection hStep with hEq; subst hEq
      have hbSp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h24).1
      have hi24 : imm = (24 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h24).2
      subst hbSp; subst hi24
      have hSpan24 := sp_sub_span4 hSpanSp (by decide : 24 + 4 ≤ 32)
      rcases boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd
          (addr := sp + 24#32) (by rw [hMatch.2.1]; rfl) rfl
          (sp_sub_al4 hSpAl hSpanSp (by decide) (by decide)) hSpan24
        with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
      refine ⟨rfl, st', hS,
        hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpan24 _,
        hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram _ 4 (by decide) _,
        by rw [hC']; exact IrqCsrsEq.refl _,
        ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1, ?_, ?_⟩,
        by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
      · intro v hv
        rw [hD', loadInt_storeInt_sp_disj hSpanSp (by decide) (by decide) (Or.inl (by decide))]
        exact hMatch.2.2.2.1 v hv
      · intro v hv
        have hVal := hMatch.2.2.1 rs2 v hv
        refine ⟨Int.ofBytes (Int.toBytes 4 (st.mach.data.regs.get rs2).toInt), ?_, ?_⟩
        · rw [hD']; exact mem_loadInt_storeInt_self (n := 4) (by decide) _
        · rw [bv32_ofInt_ofBytes_toBytes, hVal]
    · split at hStep
      · rename_i h20; injection hStep with hEq; subst hEq
        have hbSp := reg_eq_sp_of_beq_true (Bool.and_eq_true_iff.mp h20).1
        have hi20 : imm = (20 : Int64) := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h20).2
        subst hbSp; subst hi20
        have hSpan20 := sp_sub_span4 hSpanSp (by decide : 20 + 4 ≤ 32)
        rcases boot0Step_sram_sw_ex (env := env) hSram hMatch.1 hd
            (addr := sp + 20#32) (by rw [hMatch.2.1]; rfl) rfl
            (sp_sub_al4 hSpAl hSpanSp (by decide) (by decide)) hSpan20
          with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
        refine ⟨rfl, st', hS,
          hD'.symm ▸ sram_storeInt_preserves_layout hLayout hSpan20 _,
          hD'.symm ▸ sram_storeInt_preserves_sramMapped hSram _ 4 (by decide) _,
          by rw [hC']; exact IrqCsrsEq.refl _,
          ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1, ?_, ?_⟩,
          by rw [hL']; exact MmioLogExtends.refl _, by rw [hL']; exact hEm⟩
        · intro v hv
          have hVal := hMatch.2.2.1 rs2 v hv
          refine ⟨Int.ofBytes (Int.toBytes 4 (st.mach.data.regs.get rs2).toInt), ?_, ?_⟩
          · rw [hD']; exact mem_loadInt_storeInt_self (n := 4) (by decide) _
          · rw [bv32_ofInt_ofBytes_toBytes, hVal]
        · intro v hv
          rw [hD', loadInt_storeInt_sp_disj hSpanSp (by decide) (by decide) (Or.inr (by decide))]
          exact hMatch.2.2.2.2 v hv
      · split at hStep
        · rename_i hi0
          have hImm0 : imm = (0 : Int64) := beq_iff_eq.mp hi0; subst hImm0
          match hB : aRegsGet r breg, hV : aRegsGet r rs2 with
          | some (1, a), some (roOff + 2, _) =>
            rw [hB, hV] at hStep
            change (match Nat.beq (a.toNat % 4) 0 && Nat.ble HW_SEG_LKEY_MEM.toNat a.toNat &&
                Nat.ble (a.toNat + 4 * lim) (HW_SEG_LKEY_MEM.toNat + 0x2800) with
              | true => some (pc + BitVec.ofNat 32 sz, lim, r, s20, s24,
                  some (a.toNat - HW_SEG_LKEY_MEM.toNat, roOff))
              | false => none) = some sym' at hStep
            cases hDst : Nat.beq (a.toNat % 4) 0 && Nat.ble HW_SEG_LKEY_MEM.toNat a.toNat &&
                Nat.ble (a.toNat + 4 * lim) (HW_SEG_LKEY_MEM.toNat + 0x2800) with
            | false => rw [hDst] at hStep; cases hStep
            | true =>
              rw [hDst] at hStep; injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hDst
              let addr := a + BitVec.ofNat 32 (4 * j)
              have hBase := hMatch.2.2.1 breg addr (by rw [hB]; rfl)
              have hVal := hMatch.2.2.1 rs2 (boot0U32At (roOff + 4 * j)) (by rw [hV]; rfl)
              have h4j : 4 * j < 4 * lim := Nat.mul_lt_mul_of_pos_left hj (by decide)
              have hHi : a.toNat + 4 * j < HW_SEG_LKEY_MEM.toNat + 0x2800 :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left h4j a.toNat) hDst.2
              have hNW : a.toNat + 4 * j < 2 ^ 32 := Nat.lt_trans hHi (by decide)
              have hAddrTo : addr.toNat = a.toNat + 4 * j := bv32_add_ofNat_toNat hNW
              have hAl : isAligned .W32 addr = true := isAligned32_of_mod4 (by
                rw [hAddrTo, Nat.add_mod, hDst.1.1, Nat.mul_mod_right])
              have hAp : boot0Aperture addr = .m0 := hw_seg_lkey_m0
                (by rw [hAddrTo]; exact Nat.le_trans hDst.1.2 (Nat.le_add_right _ _))
                (by rw [hAddrTo]; exact hHi)
              rcases boot0Step_mmio_sw_ex (env := env) hLayout hMatch.1 hd
                  (addr := addr) (by rw [hBase]; exact BitVec.add_zero addr) hVal hAl
                  (Or.inl hAp)
                with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
              have hSumEq : HW_SEG_LKEY_MEM.toNat +
                  ((a.toNat - HW_SEG_LKEY_MEM.toNat) + 4 * j) = a.toNat + 4 * j := by
                rw [← Nat.add_assoc, Nat.add_sub_of_le hDst.1.2]
              have hNW2 : HW_SEG_LKEY_MEM.toNat +
                  ((a.toNat - HW_SEG_LKEY_MEM.toNat) + 4 * j) < 2 ^ 32 := by
                rw [hSumEq]; exact hNW
              have hAddrKey : HW_SEG_LKEY_MEM +
                  BitVec.ofNat 32 ((a.toNat - HW_SEG_LKEY_MEM.toNat) + 4 * j) = addr := by
                apply BitVec.eq_of_toNat_eq
                rw [bv32_add_ofNat_toNat hNW2, hAddrTo, hSumEq]
              refine ⟨rfl, st', hS, hD'.symm ▸ hLayout, hD'.symm ▸ hSram,
                by rw [hC']; exact IrqCsrsEq.refl _,
                ⟨hPc', by rw [hR']; exact hMatch.2.1, by rw [hR']; exact hMatch.2.2.1,
                 hD'.symm ▸ hMatch.2.2.2.1, hD'.symm ▸ hMatch.2.2.2.2⟩,
                ⟨[_], hL'⟩, fun d ro hOpt => ?_⟩
              injection hOpt with hPair
              have hdEq : d = a.toNat - HW_SEG_LKEY_MEM.toNat := (congrArg Prod.fst hPair).symm
              have hroEq : ro = roOff := (congrArg Prod.snd hPair).symm
              rw [hdEq, hroEq, hL', hAddrKey]; exact .head _
          | none, _ | some (0, _), _ | some (_ + 2, _), _
          | some (1, _), none | some (1, _), some (0, _) | some (1, _), some (1, _) =>
            rw [hB, hV] at hStep; cases hStep
        · cases hStep
  | _ => cases hStep

private theorem affineSymStep_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) {sp : BitVec 32} {j : Nat}
    {sym sym' : AffineSymState} {st : MmioState 32}
    (hj : j < sym.2.1) (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hLayout : Bao1xMmioMemLayout st.mach.data.dmem) (hSram : SramMapped st.mach.data.dmem)
    (hMatch : affineMatches sp j sym st)
    (hEm : ∀ d ro, sym.2.2.2.2.2 = some (d, ro) →
      HasMmioEvent st.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32))
    (hStep : affineSymStep cache sym = some sym') :
    AffinePost env sp j sym sym' st := by
  rcases sym with ⟨pc, lim, r, s20, s24, em⟩
  unfold affineSymStep at hStep
  cases hf : cacheFetch cache pc with
  | none => rw [hf] at hStep; cases hStep
  | some pair =>
    rcases pair with ⟨sz, ⟨op⟩⟩
    rw [hf] at hStep
    have hd : boot0FetchDecode pc = some (sz, ⟨op⟩) := cacheFetch_sound hCache hf
    unfold affineSymExecOp at hStep
    cases op with
    | LUI rd imm =>
      cases imm with
      | int64 i =>
        dsimp only at hStep
        cases hsp : (rd == .sp)
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          rcases boot0Step_lui_ex (env := env) hMatch.1 hd
            with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
          exact affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
            (fun _ hx => (Option.some.inj hx).symm)
        · simp only [hsp, ↓reduceIte] at hStep; cases hStep
      | _ => cases hStep
    | ADDI rd rs1 imm =>
      cases imm with
      | int64 i =>
        dsimp only at hStep
        cases hsp : (rd == .sp)
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
          subst hStep
          rcases boot0Step_addi_ex (env := env) hMatch.1 hd
            with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
          refine affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
            (fun x hx => ?_)
          match h1 : aRegsGet r rs1 with
          | some (0, a) =>
            have hr := hMatch.2.2.1 rs1 a (by rw [h1]; rfl)
            rw [h1] at hx; change some (a + i.toBitVec.setWidth 32) = some x at hx
            rw [← Option.some.inj hx, hr]
          | some (1, a) =>
            have hr := hMatch.2.2.1 rs1 (a + BitVec.ofNat 32 (4 * j)) (by rw [h1]; rfl)
            rw [h1] at hx
            change some (a + i.toBitVec.setWidth 32 + BitVec.ofNat 32 (4 * j)) = some x at hx
            rw [← Option.some.inj hx, hr, BitVec.add_assoc,
                BitVec.add_comm (i.toBitVec.setWidth 32),
                ← BitVec.add_assoc]
          | none | some (_ + 2, _) => rw [h1] at hx; cases hx
        · simp only [hsp, ↓reduceIte] at hStep; cases hStep
      | _ => cases hStep
    | ADD rd rs1 rs2 =>
      dsimp only at hStep
      cases hsp : (rd == .sp)
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
        subst hStep
        rcases boot0Step_add_ex (env := env) hMatch.1 hd
          with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
        refine affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
          (fun x hx => ?_)
        match h1 : aRegsGet r rs1, h2 : aRegsGet r rs2 with
        | some (0, a), some (0, b) =>
          have hr1 := hMatch.2.2.1 rs1 a (by rw [h1]; rfl)
          have hr2 := hMatch.2.2.1 rs2 b (by rw [h2]; rfl)
          rw [h1, h2] at hx; change some (a + b) = some x at hx
          rw [← Option.some.inj hx, hr1, hr2]
        | some (0, a), some (1, b) =>
          have hr1 := hMatch.2.2.1 rs1 a (by rw [h1]; rfl)
          have hr2 := hMatch.2.2.1 rs2 (b + BitVec.ofNat 32 (4 * j)) (by rw [h2]; rfl)
          rw [h1, h2] at hx; change some (a + b + BitVec.ofNat 32 (4 * j)) = some x at hx
          rw [← Option.some.inj hx, hr1, hr2, BitVec.add_assoc]
        | some (1, a), some (0, b) =>
          have hr1 := hMatch.2.2.1 rs1 (a + BitVec.ofNat 32 (4 * j)) (by rw [h1]; rfl)
          have hr2 := hMatch.2.2.1 rs2 b (by rw [h2]; rfl)
          rw [h1, h2] at hx; change some (a + b + BitVec.ofNat 32 (4 * j)) = some x at hx
          rw [← Option.some.inj hx, hr1, hr2, BitVec.add_assoc,
              BitVec.add_comm _ (BitVec.ofNat 32 (4 * j)), ← BitVec.add_assoc]
        | none, _ | some (_ + 2, _), _ | some (0, _), none | some (0, _), some (_ + 2, _)
        | some (1, _), none | some (1, _), some (1, _) | some (1, _), some (_ + 2, _) =>
          rw [h1, h2] at hx; cases hx
      · simp only [hsp, ↓reduceIte] at hStep; cases hStep
    | JAL rd target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hsp : (rd == .sp)
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hStep
          cases hAl : Nat.beq ((pc + imm.toBitVec.setWidth 32).toNat % 2) 0 with
          | false => rw [hAl] at hStep; cases hStep
          | true =>
            rw [hAl] at hStep; injection hStep with hEq; subst hEq
            rcases boot0Step_jal_ex (env := env) hMatch.1 hd
                (tgt := pc + imm.toBitVec.setWidth 32) rfl (Nat.eq_of_beq_eq_true hAl)
              with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
            exact affinePost_reg_step hLayout hSram hMatch hEm hsp hS hPc' hD' hR' hC' hL'
              (fun _ hx => (Option.some.inj hx).symm)
        · simp only [hsp, ↓reduceIte] at hStep; cases hStep
      | _ => cases hStep
    | BEQ r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hCmp : aValEqDec lim (aRegsGet r r1) (aRegsGet r r2) with
        | none => rw [hCmp] at hStep; cases hStep
        | some b =>
          rw [hCmp] at hStep
          rcases aValEqDec_sound hj hCmp with ⟨x1, x2, hx1, hx2, hC⟩
          have hr1 := hMatch.2.2.1 r1 x1 hx1; have hr2 := hMatch.2.2.1 r2 x2 hx2
          cases b with
          | true =>
            dsimp only at hStep
            cases hAl : Nat.beq ((pc + imm.toBitVec.setWidth 32).toNat % 2) 0 with
            | false => rw [hAl] at hStep; cases hStep
            | true =>
              rw [hAl] at hStep; injection hStep with hEq; subst hEq
              rcases boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true)
                  (tgt := pc + imm.toBitVec.setWidth 32) ⟨by rw [hr1, hr2, hC], rfl⟩
                  (fun _ => Nat.eq_of_beq_eq_true hAl)
                with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
              exact affinePost_pc_step hLayout hSram hMatch hEm hS hPc' hD' hR' hC' hL'
          | false =>
            injection hStep with hEq; subst hEq
            rcases boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false)
                (tgt := pc + imm.toBitVec.setWidth 32) ⟨by rw [hr1, hr2, hC], rfl⟩
                (fun h => by cases h)
              with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
            exact affinePost_pc_step hLayout hSram hMatch hEm hS hPc' hD' hR' hC' hL'
      | _ => cases hStep
    | BNE r1 r2 target =>
      cases target with
      | int64 imm =>
        dsimp only at hStep
        cases hCmp : aValEqDec lim (aRegsGet r r1) (aRegsGet r r2) with
        | none => rw [hCmp] at hStep; cases hStep
        | some b =>
          rw [hCmp] at hStep
          rcases aValEqDec_sound hj hCmp with ⟨x1, x2, hx1, hx2, hC⟩
          have hr1 := hMatch.2.2.1 r1 x1 hx1; have hr2 := hMatch.2.2.1 r2 x2 hx2
          cases b with
          | false =>
            dsimp only at hStep
            cases hAl : Nat.beq ((pc + imm.toBitVec.setWidth 32).toNat % 2) 0 with
            | false => rw [hAl] at hStep; cases hStep
            | true =>
              rw [hAl] at hStep; injection hStep with hEq; subst hEq
              have hNeq : true = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) := by
                rw [hr1, hr2,
                  bv32_bne_true (fun hEq => by rw [hEq, beq_self_eq_true] at hC; cases hC)]
              rcases boot0Step_branch_ex (env := env) hMatch.1 hd (cond := true)
                  (tgt := pc + imm.toBitVec.setWidth 32) ⟨hNeq, rfl⟩
                  (fun _ => Nat.eq_of_beq_eq_true hAl)
                with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
              exact affinePost_pc_step hLayout hSram hMatch hEm hS hPc' hD' hR' hC' hL'
          | true =>
            injection hStep with hEq; subst hEq
            have hEqb : false = (st.mach.data.regs.get r1 != st.mach.data.regs.get r2) := by
              rw [hr1, hr2, beq_iff_eq.mp hC, bv32_bne_false]
            rcases boot0Step_branch_ex (env := env) hMatch.1 hd (cond := false)
                (tgt := pc + imm.toBitVec.setWidth 32) ⟨hEqb, rfl⟩ (fun h => by cases h)
              with ⟨st', hS, hPc', hD', hR', hC', hL', _⟩
            exact affinePost_pc_step hLayout hSram hMatch hEm hS hPc' hD' hR' hC' hL'
      | _ => cases hStep
    | LW _ _ =>
      exact affineSym_lw_sound env hj hSpAl hSpanSp hLayout hSram hMatch hEm hd hStep
    | SW _ _ =>
      exact affineSym_sw_sound env hj hSpAl hSpanSp hLayout hSram hMatch hEm hd hStep
    | _ => cases hStep

private theorem affineSymSteps_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) {sp : BitVec 32} {j : Nat} :
    ∀ (n : Nat) {sym sym' : AffineSymState} {st : MmioState 32},
      j < sym.2.1 → sp.toNat % 4 = 0 → InSramSpan sp 32 →
      Bao1xMmioMemLayout st.mach.data.dmem → SramMapped st.mach.data.dmem →
      affineMatches sp j sym st →
      (∀ d ro, sym.2.2.2.2.2 = some (d, ro) →
        HasMmioEvent st.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32)) →
      affineSymSteps cache n sym = some sym' →
      sym'.2.1 = sym.2.1 ∧
      ∃ st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        affineMatches sp j sym' st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        (∀ d ro, sym'.2.2.2.2.2 = some (d, ro) →
          HasMmioEvent st'.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (d + 4 * j)) (boot0U32At (ro + 4 * j)) 32))
  | 0, _, _, st, _, _, _, hLayout, hSram, hMatch, hEm, hSteps => by
    injection hSteps with hEq; subst hEq
    exact ⟨rfl, st, .refl (cfg := bao1xCfg) st, hLayout, hSram, IrqCsrsEq.refl _, hMatch,
      MmioLogExtends.refl _, hEm⟩
  | n + 1, sym, sym', st, hj, hSpAl, hSpanSp, hLayout, hSram, hMatch, hEm, hSteps => by
    change (match affineSymStep cache sym with
      | none => none | some sym1 => affineSymSteps cache n sym1) = some sym' at hSteps
    cases h1 : affineSymStep cache sym with
    | none => rw [h1] at hSteps; cases hSteps
    | some sym1 =>
      rw [h1] at hSteps
      rcases affineSymStep_sound env hCache hj hSpAl hSpanSp hLayout hSram hMatch hEm h1
        with ⟨hLim1, st1, hS1, hL1, hSr1, hIrq1, hM1, hExt1, hEm1⟩
      rcases affineSymSteps_sound env hCache n (hLim1.symm ▸ hj) hSpAl hSpanSp hL1 hSr1 hM1 hEm1
          hSteps
        with ⟨hLim2, st2, hS2, hL2, hSr2, hIrq2, hM2, hExt2, hEm2⟩
      exact ⟨hLim2.trans hLim1, st2, .step hS1 hS2, hL2, hSr2, hIrq1.trans hIrq2, hM2,
        hExt1.trans hExt2, hEm2⟩

/-! ## 2. Theorem 8: `init_hash` (`HashEngineInit`) & SHA-512 KAT Gate (`0x6000_415e`) -/

/-- Exact snapshot of all 14 live pointer registers + `*(sp+24)` at `0x6000_3bc2`
as a balanced tuple `((s11,ra,a1,a2), (a3,a0,a5,s0), (s2,t1,a6,s6), (s10,s8,s24))`. -/
private abbrev AVal4 := AVal × AVal × AVal × AVal
private abbrev HashLoopSnap := AVal4 × AVal4 × AVal4 × (AVal × AVal × AVal)

private def snapRegVal (s : HashLoopSnap) : Reg → AVal
  | .s11 => s.1.1       | .ra => s.1.2.1     | .a1 => s.1.2.2.1   | .a2 => s.1.2.2.2
  | .a3  => s.2.1.1     | .a0 => s.2.1.2.1   | .a5 => s.2.1.2.2.1 | .s0 => s.2.1.2.2.2
  | .s2  => s.2.2.1.1   | .t1 => s.2.2.1.2.1 | .a6 => s.2.2.1.2.2.1 | .s6 => s.2.2.1.2.2.2
  | .s10 => s.2.2.2.1   | .s8 => s.2.2.2.2.1
  | _    => avUnknown

private def snapS24 (s : HashLoopSnap) : AVal := s.2.2.2.2.2

private def snapToARegs (s : HashLoopSnap) : ARegs :=
  Tree4.ofFn 3 fun i => if h : i < 32 then snapRegVal s (Reg.ofFin ⟨i, h⟩) else avUnknown

private theorem snapToARegs_get (s : HashLoopSnap) (r : Reg) :
    aRegsGet (snapToARegs s) r = if r.toFin.val == 0 then avConst 0#32 else snapRegVal s r := by
  unfold aRegsGet snapToARegs
  rw [Tree4.get_ofFn 3 _ r.toFin.val (reg_toFin_lt64 r)]
  simp only [r.toFin.isLt, ↓reduceDIte, Fin.eta, reg_ofFin_toFin]

private def aVal4Eq (a b : AVal4) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2

private def snapEq (a b : HashLoopSnap) : Bool :=
  aVal4Eq a.1 b.1 && aVal4Eq a.2.1 b.2.1 && aVal4Eq a.2.2.1 b.2.2.1 &&
  a.2.2.2.1 == b.2.2.2.1 && a.2.2.2.2.1 == b.2.2.2.2.1 && a.2.2.2.2.2 == b.2.2.2.2.2

private theorem aVal4Eq_iff {a b : AVal4} : aVal4Eq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  simp only [aVal4Eq, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, and_assoc]

private theorem snapEq_iff {a b : HashLoopSnap} : snapEq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6⟩; rcases b with ⟨b1, b2, b3, b4, b5, b6⟩
  simp only [snapEq, Bool.and_eq_true, aVal4Eq_iff, beq_iff_eq, Prod.mk.injEq, and_assoc]

private def snapToSym (limit : Nat) (s : HashLoopSnap) : AffineSymState :=
  (0x6000_3bc2#32, limit, snapToARegs s, avConst 0x4002_2800#32, snapS24 s, none)

private def snapOfSym (sym : AffineSymState) : HashLoopSnap :=
  let r := sym.2.2.1
  ((aRegsGet r .s11, aRegsGet r .ra, aRegsGet r .a1, aRegsGet r .a2),
   (aRegsGet r .a3,  aRegsGet r .a0, aRegsGet r .a5, aRegsGet r .s0),
   (aRegsGet r .s2,  aRegsGet r .t1, aRegsGet r .a6, aRegsGet r .s6),
   (aRegsGet r .s10, aRegsGet r .s8, sym.2.2.2.2.1))

private def snapMap (f : AVal → AVal) (s : HashLoopSnap) : HashLoopSnap :=
  ((f s.1.1, f s.1.2.1, f s.1.2.2.1, f s.1.2.2.2),
   (f s.2.1.1, f s.2.1.2.1, f s.2.1.2.2.1, f s.2.1.2.2.2),
   (f s.2.2.1.1, f s.2.2.1.2.1, f s.2.2.1.2.2.1, f s.2.2.1.2.2.2),
   (f s.2.2.2.1, f s.2.2.2.2.1, f s.2.2.2.2.2))

private def snapShift4 (s : HashLoopSnap) : HashLoopSnap := snapMap aValShift4 s
private def snapEvalAt (j : Nat) (s : HashLoopSnap) : HashLoopSnap := snapMap (aValEvalAt j) s

private def snapNoRom (s : HashLoopSnap) : Bool :=
  aValNoRom s.1.1 && aValNoRom s.1.2.1 && aValNoRom s.1.2.2.1 && aValNoRom s.1.2.2.2 &&
  aValNoRom s.2.1.1 && aValNoRom s.2.1.2.1 && aValNoRom s.2.1.2.2.1 && aValNoRom s.2.1.2.2.2 &&
  aValNoRom s.2.2.1.1 && aValNoRom s.2.2.1.2.1 && aValNoRom s.2.2.1.2.2.1 &&
  aValNoRom s.2.2.1.2.2.2 && aValNoRom s.2.2.2.1 && aValNoRom s.2.2.2.2.1 &&
  aValNoRom s.2.2.2.2.2

private theorem snapRegVal_map (f : AVal → AVal) (hf : f avUnknown = avUnknown)
    (s : HashLoopSnap) (r : Reg) : snapRegVal (snapMap f s) r = f (snapRegVal s r) := by
  cases r <;> first | rfl | exact hf.symm

private theorem snapNoRom_reg {s : HashLoopSnap} (h : snapNoRom s = true) (r : Reg) :
    aValNoRom (snapRegVal s r) = true := by
  unfold snapNoRom at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, _⟩
  cases r <;> first | rfl | assumption

private theorem snapNoRom_s24 {s : HashLoopSnap} (h : snapNoRom s = true) :
    aValNoRom (snapS24 s) = true := by
  unfold snapNoRom at h; exact (Bool.and_eq_true _ _).mp h |>.2

private theorem snapRegVal_ofSym_eq {sym : AffineSymState} {r : Reg} {x : BitVec 32} {j : Nat}
    (h : aValEval j (snapRegVal (snapOfSym sym) r) = some x) :
    aValEval j (aRegsGet sym.2.2.1 r) = some x := by
  cases r <;> first | exact h | cases h

private theorem hashSnap_matches_of_sym {sp : BitVec 32} {j lim : Nat} {sym : AffineSymState}
    {st : MmioState 32} (hPc : sym.1 = 0x6000_3bc2#32)
    (hS20 : sym.2.2.2.1 = avConst 0x4002_2800#32)
    (hM : affineMatches sp j sym st) :
    affineMatches sp j (snapToSym lim (snapOfSym sym)) st := by
  refine ⟨by change st.mach.pc = pc64 0x6000_3bc2#32; rw [← hPc]; exact hM.1, hM.2.1, ?_, ?_,
    hM.2.2.2.2⟩
  · intro r x hx
    change aValEval j (aRegsGet (snapToARegs (snapOfSym sym)) r) = some x at hx
    rw [snapToARegs_get] at hx
    by_cases h0 : r = .x0
    · subst h0
      simp only [show (Reg.x0.toFin.val == 0) = true from rfl, ↓reduceIte, aValEval,
        Option.some.injEq] at hx
      subst hx; rfl
    · have h0b : (r.toFin.val == 0) = false :=
        beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r).mp e))
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hx
      exact hM.2.2.1 r x (snapRegVal_ofSym_eq hx)
  · change ∀ v, aValEval j (avConst 0x4002_2800#32) = some v → _
    rw [← hS20]; exact hM.2.2.2.1

private theorem hashSnap_map_matches {sp : BitVec 32} {j1 j2 lim1 lim2 : Nat}
    {f : AVal → AVal} (hf0 : f avUnknown = avUnknown)
    {s : HashLoopSnap} {st : MmioState 32}
    (hEv : ∀ v, aValNoRom v = true → aValEval j1 (f v) = aValEval j2 v)
    (hNo : snapNoRom s = true)
    (hM : affineMatches sp j1 (snapToSym lim1 (snapMap f s)) st) :
    affineMatches sp j2 (snapToSym lim2 s) st := by
  refine ⟨hM.1, hM.2.1, ?_, hM.2.2.2.1, ?_⟩
  · intro r x hx
    change aValEval j2 (aRegsGet (snapToARegs s) r) = some x at hx
    rw [snapToARegs_get] at hx
    by_cases h0 : r = .x0
    · subst h0
      simp only [show (Reg.x0.toFin.val == 0) = true from rfl, ↓reduceIte, aValEval,
        Option.some.injEq] at hx
      subst hx; rfl
    · have h0b : (r.toFin.val == 0) = false :=
        beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r).mp e))
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hx
      apply hM.2.2.1 r x
      change aValEval j1 (aRegsGet (snapToARegs (snapMap f s)) r) = some x
      rw [snapToARegs_get, h0b]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [snapRegVal_map f hf0 s r, hEv _ (snapNoRom_reg hNo r)]; exact hx
  · intro v hv
    apply hM.2.2.2.2 v
    change aValEval j1 (f (snapS24 s)) = some v
    rw [hEv _ (snapNoRom_s24 hNo)]; exact hv

private theorem hashSnap_matches_shift4 {sp : BitVec 32} {j lim1 lim2 : Nat}
    {s : HashLoopSnap} {st : MmioState 32} (hNo : snapNoRom s = true)
    (hM : affineMatches sp j (snapToSym lim1 (snapShift4 s)) st) :
    affineMatches sp (j + 1) (snapToSym lim2 s) st :=
  hashSnap_map_matches rfl (fun _ hv => aValEval_shift4_noRom j hv) hNo hM

private theorem hashSnap_matches_evalAt {sp : BitVec 32} {j lim1 lim2 : Nat}
    {s : HashLoopSnap} {st : MmioState 32} (hNo : snapNoRom s = true)
    (hM : affineMatches sp j (snapToSym lim1 s) st) :
    affineMatches sp 0 (snapToSym lim2 (snapEvalAt j s)) st := by
  refine ⟨hM.1, hM.2.1, ?_, hM.2.2.2.1, ?_⟩
  · intro r x hx
    change aValEval 0 (aRegsGet (snapToARegs (snapEvalAt j s)) r) = some x at hx
    rw [snapToARegs_get] at hx
    by_cases h0 : r = .x0
    · subst h0
      simp only [show (Reg.x0.toFin.val == 0) = true from rfl, ↓reduceIte, aValEval,
        Option.some.injEq] at hx
      subst hx; rfl
    · have h0b : (r.toFin.val == 0) = false :=
        beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r).mp e))
      simp only [h0b, Bool.false_eq_true, ↓reduceIte] at hx
      unfold snapEvalAt at hx
      rw [snapRegVal_map (aValEvalAt j) rfl s r,
          aValEval_evalAt_noRom j (snapNoRom_reg hNo r)] at hx
      apply hM.2.2.1 r x
      change aValEval j (aRegsGet (snapToARegs s) r) = some x
      rw [snapToARegs_get, h0b]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hx
  · intro v hv
    change aValEval 0 (aValEvalAt j (snapS24 s)) = some v at hv
    rw [aValEval_evalAt_noRom j (snapNoRom_s24 hNo)] at hv
    exact hM.2.2.2.2 v hv

private theorem hashSnap_matches_evalAt_rev {sp : BitVec 32} {lim1 lim2 : Nat}
    {s : HashLoopSnap} {st : MmioState 32} (hNo : snapNoRom s = true)
    (hM : affineMatches sp 0 (snapToSym lim1 (snapEvalAt 0 s)) st) :
    affineMatches sp 0 (snapToSym lim2 s) st :=
  hashSnap_map_matches rfl (fun _ hv => aValEval_evalAt_noRom 0 hv) hNo hM

/-- Specification of one constant table in the `init_hash` 13-table copy loop:
`(desc, nFirst, nRest, snapFirst, snapRest)`. -/
private abbrev HashTablePlan :=
  HashConstTableDesc × Nat × Nat × HashLoopSnap × HashLoopSnap

/-- Check `j = 0` (`nFirst` steps) AND the parametric `j ∈ 0..wordCount-2` loop body
(`nRest` steps) for one `HashTablePlan`! -/
private def checkTablePlan (cache : DecodeCache) (p : HashTablePlan)
    (snapNext : HashLoopSnap) : Bool :=
  let (desc, nFirst, nRest, snapFirst, snapRest) := p
  desc.wordCount ≥ 1 &&
  snapNoRom snapFirst &&
  snapNoRom snapRest &&
  (match affineSymSteps cache nFirst (snapToSym 1 snapFirst) with
   | some s1 =>
     s1.1 == 0x6000_3bc2#32 &&
     s1.2.2.2.1 == avConst 0x4002_2800#32 &&
     s1.2.2.2.2.2 == some (desc.dstOff, desc.rodataOff) &&
     snapNoRom (snapOfSym s1) &&
     snapEq (snapEvalAt 0 (snapOfSym s1)) (snapEvalAt 0 snapRest)
   | none => false) &&
  (match affineSymSteps cache nRest (snapToSym (desc.wordCount - 1) snapRest) with
   | some s2 =>
     s2.1 == 0x6000_3bc2#32 &&
     s2.2.2.2.1 == avConst 0x4002_2800#32 &&
     s2.2.2.2.2.2 == some (desc.dstOff + 4, desc.rodataOff + 4) &&
     snapEq (snapOfSym s2) (snapShift4 snapRest)
   | none => false) &&
  snapEq (snapEvalAt (desc.wordCount - 1) snapRest) snapNext

/-- Generic parametric loop soundness for `m` remaining iterations of `snapRest`. -/
private theorem hashTable_rest_loop (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) {sp : BitVec 32}
    (desc : HashConstTableDesc) (nRest : Nat) (snapRest : HashLoopSnap)
    (hNo : snapNoRom snapRest = true)
    (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hStepCheck : ∃ s2, affineSymSteps cache nRest (snapToSym (desc.wordCount - 1) snapRest) =
      some s2 ∧
      s2.1 = 0x6000_3bc2#32 ∧ s2.2.2.2.1 = avConst 0x4002_2800#32 ∧
      s2.2.2.2.2.2 = some (desc.dstOff + 4, desc.rodataOff + 4) ∧
      snapOfSym s2 = snapShift4 snapRest) :
    ∀ (m k : Nat) (st : MmioState 32),
      k + m ≤ desc.wordCount - 1 →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      affineMatches sp k (snapToSym (desc.wordCount - 1) snapRest) st →
      ∃ st', Boot0Steps env (m * nRest) st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        affineMatches sp (k + m) (snapToSym (desc.wordCount - 1) snapRest) st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        (∀ i, k ≤ i → i < k + m →
          HasMmioEvent st'.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (desc.dstOff + 4 * (i + 1)))
                    (boot0U32At (desc.rodataOff + 4 * (i + 1))) 32))
  | 0, k, st, _, hL, hSr, hM => by
    have h0 : 0 * nRest = 0 := Nat.zero_mul _
    exact ⟨st, h0.symm ▸ .refl (cfg := bao1xCfg) st, hL, hSr, IrqCsrsEq.refl _, hM,
      MmioLogExtends.refl _, fun _ h1 h2 => absurd h1 (Nat.not_le.mpr h2)⟩
  | m + 1, k, st, hKm, hL, hSr, hM => by
    rcases hStepCheck with ⟨s2, hExec, hPc2, hS20, hEm2, hSnap2⟩
    have hKlt : k < (snapToSym (desc.wordCount - 1) snapRest).2.1 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m)) hKm
    rcases affineSymSteps_sound env hCache nRest hKlt hSpAl hSpanSp hL hSr hM
        (fun _ _ h => by cases h) hExec
      with ⟨_, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hEv1⟩
    have hM1Snap : affineMatches sp (k + 1) (snapToSym (desc.wordCount - 1) snapRest) st1 := by
      have h1 := hashSnap_matches_of_sym (lim := desc.wordCount - 1) hPc2 hS20 hM1
      rw [hSnap2] at h1
      exact hashSnap_matches_shift4 hNo h1
    have hEvK : HasMmioEvent st1.mmioLog
        (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (desc.dstOff + 4 * (k + 1)))
                (boot0U32At (desc.rodataOff + 4 * (k + 1))) 32) := by
      have h0 := hEv1 _ _ hEm2
      have hEq1 : (desc.dstOff + 4) + 4 * k = desc.dstOff + 4 * (k + 1) := by
        rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4 (4 * k)]
      have hEq2 : (desc.rodataOff + 4) + 4 * k = desc.rodataOff + 4 * (k + 1) := by
        rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4 (4 * k)]
      rwa [hEq1, hEq2] at h0
    have hSumK : (k + 1) + m = k + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]
    rcases hashTable_rest_loop env hCache desc nRest snapRest hNo hSpAl hSpanSp
        ⟨s2, hExec, hPc2, hS20, hEm2, hSnap2⟩ m (k + 1) st1 (hSumK.symm ▸ hKm) hL1 hSr1 hM1Snap
      with ⟨st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hEvRest⟩
    have hSumSteps : nRest + m * nRest = (m + 1) * nRest := by rw [Nat.succ_mul, Nat.add_comm]
    refine ⟨st2, hSumSteps ▸ boot0Steps_trans hSteps1 hSteps2, hL2, hSr2,
      hIrq1.trans hIrq2, hSumK ▸ hM2, hExt1.trans hExt2, fun i hi1 hi2 => ?_⟩
    by_cases heq : i = k
    · subst heq; exact hasMmioEvent_of_extends hExt2 hEvK
    · exact hEvRest i (Nat.lt_of_le_of_ne hi1 (Ne.symm heq)) (hSumK.symm ▸ hi2)

/-- Soundness of `checkTablePlan`: proves ALL `p.1.wordCount` words are copied! -/
private theorem checkTablePlan_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) {sp : BitVec 32}
    (p : HashTablePlan) (snapNext : HashLoopSnap) (st : MmioState 32)
    (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32)
    (hL : Bao1xMmioMemLayout st.mach.data.dmem) (hSr : SramMapped st.mach.data.dmem)
    (hM : affineMatches sp 0 (snapToSym 1 p.2.2.2.1) st)
    (hChk : checkTablePlan cache p snapNext = true) :
    ∃ n st', Boot0Steps env n st st' ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
      affineMatches sp 0 (snapToSym 1 snapNext) st' ∧
      MmioLogExtends st.mmioLog st'.mmioLog ∧
      (∀ i < p.1.wordCount,
        HasMmioEvent st'.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (p.1.dstOff + 4 * i))
                  (boot0U32At (p.1.rodataOff + 4 * i)) 32)) := by
  rcases p with ⟨desc, nFirst, nRest, snapFirst, snapRest⟩
  unfold checkTablePlan at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, snapEq_iff] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hGe1, _⟩, hNoRest⟩, hM1Chk⟩, hM2Chk⟩, hNextEq⟩
  cases hEx1 : affineSymSteps cache nFirst (snapToSym 1 snapFirst) with
  | none => rw [hEx1] at hM1Chk; cases hM1Chk
  | some s1 =>
    rw [hEx1] at hM1Chk
    simp only [Bool.and_eq_true, beq_iff_eq, snapEq_iff] at hM1Chk
    rcases hM1Chk with ⟨⟨⟨⟨hPc1, hS20_1⟩, hEm1⟩, hNoS1⟩, hSnap1⟩
    cases hEx2 : affineSymSteps cache nRest (snapToSym (desc.wordCount - 1) snapRest) with
    | none => rw [hEx2] at hM2Chk; cases hM2Chk
    | some s2 =>
      rw [hEx2] at hM2Chk
      simp only [Bool.and_eq_true, beq_iff_eq, snapEq_iff] at hM2Chk
      rcases hM2Chk with ⟨⟨⟨hPc2, hS20_2⟩, hEm2⟩, hSnap2⟩
      rcases affineSymSteps_sound env hCache nFirst (by decide : 0 < 1) hSpAl hSpanSp hL hSr hM
          (fun _ _ h => by cases h) hEx1
        with ⟨_, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hEv1⟩
      have hEv0 : HasMmioEvent st1.mmioLog
          (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (desc.dstOff + 4 * 0))
                  (boot0U32At (desc.rodataOff + 4 * 0)) 32) := by
        simpa only [Nat.mul_zero, Nat.add_zero] using hEv1 _ _ hEm1
      have hM1Rest : affineMatches sp 0 (snapToSym (desc.wordCount - 1) snapRest) st1 := by
        have h1 := hashSnap_matches_of_sym (lim := 1) hPc1 hS20_1 hM1
        have h2 := hashSnap_matches_evalAt (lim2 := 1) hNoS1 h1
        rw [hSnap1] at h2
        exact hashSnap_matches_evalAt_rev hNoRest h2
      rcases hashTable_rest_loop env hCache desc nRest snapRest hNoRest hSpAl hSpanSp
          ⟨s2, hEx2, hPc2, hS20_2, hEm2, hSnap2⟩
          (desc.wordCount - 1) 0 st1 (by rw [Nat.zero_add]; exact Nat.le_refl _) hL1 hSr1 hM1Rest
        with ⟨st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hEvRest⟩
      have hM2Next : affineMatches sp 0 (snapToSym 1 snapNext) st2 := by
        rw [← hNextEq]
        exact hashSnap_matches_evalAt hNoRest (by rw [Nat.zero_add] at hM2; exact hM2)
      refine ⟨nFirst + (desc.wordCount - 1) * nRest, st2,
        boot0Steps_trans hSteps1 hSteps2, hL2, hSr2, hIrq1.trans hIrq2, hM2Next,
        hExt1.trans hExt2, fun i hi => ?_⟩
      cases i with
      | zero => exact hasMmioEvent_of_extends hExt2 hEv0
      | succ k =>
        have hkLt : k < 0 + (desc.wordCount - 1) := by
          rw [Nat.zero_add]; exact Nat.lt_sub_of_add_lt (Nat.add_comm 1 k ▸ hi)
        exact hEvRest k (Nat.zero_le k) hkLt

/-- Exact 13-table plan matching `combohashConstTables` in `Boot0Header.lean`. -/
private def initHashSnaps : List (HashTablePlan × HashLoopSnap) :=
  let c := avConst
  let p := avPlus
  let r0 := 0x6001_45c4#32; let e0 := 0x6001_45e4#32
  let r1 := 0x6001_4664#32; let e1 := 0x6001_4764#32
  let r2 := 0x6001_4764#32; let e2 := 0x6001_47a4#32
  let r3 := 0x6001_47a4#32; let e3 := 0x6001_4a24#32
  let r4 := 0x6001_45c4#32; let e4 := 0x6001_45e4#32
  let r5 := 0x6001_4764#32; let e5 := 0x6001_47a4#32
  let r6 := 0x6001_4a24#32; let e6 := 0x6001_4a74#32
  let r7 := 0x6001_45c4#32; let e7 := 0x6001_45e4#32
  let r8 := 0x6001_4a74#32; let e8 := 0x6001_4aac#32
  let r9 := 0x6001_4aac#32; let e9 := 0x6001_4ac4#32
  let r10 := 0x6001_4ac4#32; let e10 := 0x6001_4aec#32
  let r11 := 0x6001_4aec#32; let e11 := 0x6001_4b8c#32
  let r12 := 0x6001_4b8c#32; let e12 := 0x6001_4c74#32
  let b := HW_SEG_LKEY_MEM
  let mk (s11 ra a1 a2 a3 a0 a5 s0 s2 t1 a6 s6 s10 s8 s24 : AVal) : HashLoopSnap :=
    ((s11, ra, a1, a2), (a3, a0, a5, s0), (s2, t1, a6, s6), (s10, s8, s24))
  let s0f  :=
    mk (p r0)  (c r1)  (c r2)  (c r3)  (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x000#32)) (c r12) (c 0#32)
  let s0r  :=
    mk (p (r0+4#32)) (c r1) (c r2) (c r3) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10) (c r11)
      (p (b+0x004#32)) (c r12) (c 0#32)
  let s1f  :=
    mk (c e0)  (p r1)  (c r2)  (c r3)  (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x020#32)) (c r12) (c 0#32)
  let s1r  :=
    mk (c 0#32) (p (r1+4#32)) (c r2) (c r3) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x024#32)) (c r12) (c 0#32)
  let s2f  :=
    mk (c 0#32) (c e1) (p r2)  (c r3)  (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x120#32)) (c r12) (c 0#32)
  let s2r  :=
    mk (c 0#32) (c 0#32) (p (r2+4#32)) (c r3) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x124#32)) (c r12) (c 0#32)
  let s3f  :=
    mk (c 0#32) (c 0#32) (c e2) (p r3) (c r4)  (c r5)  (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x160#32)) (c r12) (c 0#32)
  let s3r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (p (r3+4#32)) (c r4) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x164#32)) (c r12) (c 0#32)
  let s4f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c e3) (p r4) (c r5) (c r6)  (c r7)  (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x3e0#32)) (c r12) (c 0#32)
  let s4r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r4+4#32)) (c r5) (c r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x3e4#32)) (c r12) (c 0#32)
  let s5f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e4) (p r5) (c r6) (c r7) (c r8)  (c r9)  (c r10)
      (c r11) (p (b+0x400#32)) (c r12) (c 0#32)
  let s5r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r5+4#32)) (c r6) (c r7) (c r8) (c r9)
      (c r10) (c r11) (p (b+0x404#32)) (c r12) (c 0#32)
  let s6f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e5) (p r6) (c r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x440#32)) (c r12) (c 0#32)
  let s6r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r6+4#32)) (c r7) (c r8) (c r9)
      (c r10) (c r11) (p (b+0x444#32)) (c r12) (c 0#32)
  let s7f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e6) (p r7) (c r8) (c r9) (c r10)
      (c r11) (p (b+0x490#32)) (c r12) (c 0#32)
  let s7r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r7+4#32)) (c r8) (c r9)
      (c r10) (c r11) (p (b+0x494#32)) (c r12) (c 0#32)
  let s8f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e7) (p r8) (c r9) (c r10)
      (c r11) (p (b+0x4b0#32)) (c r12) (c 0#32)
  let s8r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (p (r8+4#32)) (c r9)
      (c r10) (c r11) (p (b+0x4b4#32)) (c r12) (c 0#32)
  let s9f  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e8) (p r9) (c r10)
      (c r11) (p (b+0x4e8#32)) (c r12) (c 0#32)
  let s9r  :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (p (r9+4#32)) (c r10) (c r11) (p (b+0x4ec#32)) (c r12) (c 0#32)
  let s10f :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c e9)
      (p r10) (c r11) (p (b+0x500#32)) (c r12) (c 0#32)
  let s10r :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (p (r10+4#32)) (c r11) (p (b+0x504#32)) (c r12) (c 0#32)
  let s11f :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c e10) (p r11) (p (b+0x528#32)) (c r12) (c 0#32)
  let s11r :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (p (r11+4#32)) (p (b+0x52c#32)) (c r12) (c 0#32)
  let s12f :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (c e11) (p (b+0x5c8#32)) (p r12) (p 0#32)
  let s12r :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (c 0#32) (p (b+0x5cc#32)) (p (r12+4#32)) (p 4#32)
  let sEnd :=
    mk (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32) (c 0#32)
      (c 0#32) (c 0#32) (c (b+0x6b0#32)) (c e12) (c 232#32)
  let t (i : Nat) : HashConstTableDesc :=
    combohashConstTables.getD i ⟨"", 0, 0, 0, 0#32, 0#32⟩
  [ ((t 0,  40, 40, s0f,  s0r),  snapEvalAt 0 s1f)
  , ((t 1,  46, 42, s1f,  s1r),  snapEvalAt 0 s2f)
  , ((t 2,  47, 43, s2f,  s2r),  snapEvalAt 0 s3f)
  , ((t 3,  48, 44, s3f,  s3r),  snapEvalAt 0 s4f)
  , ((t 4,  49, 45, s4f,  s4r),  snapEvalAt 0 s5f)
  , ((t 5,  50, 46, s5f,  s5r),  snapEvalAt 0 s6f)
  , ((t 6,  51, 47, s6f,  s6r),  snapEvalAt 0 s7f)
  , ((t 7,  52, 48, s7f,  s7r),  snapEvalAt 0 s8f)
  , ((t 8,  53, 49, s8f,  s8r),  snapEvalAt 0 s9f)
  , ((t 9,  54, 50, s9f,  s9r),  snapEvalAt 0 s10f)
  , ((t 10, 55, 51, s10f, s10r), snapEvalAt 0 s11f)
  , ((t 11, 56, 52, s11f, s11r), snapEvalAt 0 s12f)
  , ((t 12, 57, 53, s12f, s12r), sEnd) ]

private def initHashEndSnap : HashLoopSnap :=
  let c := avConst
  ((c 0#32, c 0#32, c 0#32, c 0#32),
   (c 0#32, c 0#32, c 0#32, c 0#32),
   (c 0#32, c 0#32, c 0#32, c 0#32),
   (c (HW_SEG_LKEY_MEM + 0x6b0#32), c 0x6001_4c74#32, c 232#32))

private theorem initHash_descs_eq :
    initHashSnaps.map (fun x => x.1.1) = combohashConstTables := by
  decide

private def initHashCache : DecodeCache :=
  buildRangeLoop 17 0x3bc2 (.leaf none)

private theorem initHash_all13_ok :
    withRoot initHashCache (fun c => initHashSnaps.all (fun x => checkTablePlan c x.1 x.2)) =
      true := rfl

private theorem initHash_chain_ok :
    ∀ k : Fin 12,
      snapEq
        (initHashSnaps.getD k.val ((⟨"", 0, 0, 0, 0#32, 0#32⟩, 0, 0, initHashEndSnap,
          initHashEndSnap), initHashEndSnap)).2
        (snapEvalAt 0 ((initHashSnaps.getD (k.val + 1)
          ((⟨"", 0, 0, 0, 0#32, 0#32⟩, 0, 0, initHashEndSnap, initHashEndSnap),
            initHashEndSnap)).1.2.2.2.1)) = true := by
  decide

private theorem initHash_exit_exec :
    (affineSymSteps (.leaf none) 15 (snapToSym 1 initHashEndSnap)).map (fun s => s.1) =
      some 0x6000_3e6c#32 := rfl

private def initHashPrologueStart : AffineSymState :=
  (0x6000_3b16#32, 1, aRegsEmpty, avUnknown, avUnknown, none)

private theorem initHash_prologue_exec :
    (affineSymSteps (.leaf none) 31 initHashPrologueStart).map
      (fun s => (s.1, s.2.2.2.1, snapOfSym s)) =
      some (0x6000_3bc2#32, avConst 0x4002_2800#32,
        snapEvalAt 0 (initHashSnaps.head (by decide)).1.2.2.2.1) := rfl

private def combohash_init_spec : List (MmioEvent 32) :=
  [ .write (HW_COMBOHASH_BASE + 0x018#32) 0#32 32
  , .write (HW_COMBOHASH_BASE + 0x000#32) 0xff#32 32
  , .write (HW_COMBOHASH_BASE + 0x00c#32) 0xf#32 32
  , .write (HW_COMBOHASH_BASE + 0x004#32) 0x5a#32 32 ]

private theorem combohash_init_exec :
    (symExecSteps 9 { pc := 0x6000_3e6c#32, regs := SymRegs.empty }).map
      (fun s => (s.pc, s.regs.get .a0, s.emitted)) =
      some (0x6000_3ea6#32, some HW_COMBOHASH_BASE, combohash_init_spec) := rfl

private theorem combohash_init_noCsr :
    symNoCsrSteps 9 { pc := 0x6000_3e6c#32, regs := SymRegs.empty } = true := by
  decide

private theorem combohash_poll_dec :
    boot0FetchDecode 0x6000_3ea6#32 =
      some (2, ⟨.LW .a1 { base := .a0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6000_3ea8#32 = some (2, ⟨.ANDI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_3eaa#32 = some (2, ⟨.BEQ .a1 .x0 (.int64 (-4))⟩) ∧
    boot0FetchDecode 0x6000_3eac#32 =
      some (2, ⟨.LW .a1 { base := .a0, offset := .int64 12 }⟩) ∧
    boot0FetchDecode 0x6000_3eae#32 = some (4, ⟨.ORI .a1 .a1 (.int64 1)⟩) ∧
    boot0FetchDecode 0x6000_3eb2#32 =
      some (2, ⟨.SW .a1 { base := .a0, offset := .int64 12 }⟩) :=
  ⟨boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide),
   boot0FetchDecode_of_fast (by decide) (by decide) (by decide) (by decide)⟩

/-- Hardware liveness for `COMBOHASH.SFR_FR.MFSM_DONE` (bit 0 = 1) during `init_hash` poll. -/
@[expose] public def CombohashDoneLiveness (env : MmioEnv 32) : Prop :=
  ∀ t : Nat, ∃ k : Nat,
    env.mmioRead (t + 3 * k) (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32

private theorem combohash_poll_loop (env : MmioEnv 32) :
    ∀ (k : Nat) (st : MmioState 32),
      st.mach.pc = pc64 0x6000_3ea6#32 →
      st.mach.data.regs.get .a0 = HW_COMBOHASH_BASE →
      Bao1xMmioMemLayout st.mach.data.dmem →
      env.mmioRead (st.tick + 3 * k) (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32 →
      ∃ n st' v, Boot0Steps env n st st' ∧
        st'.mach.pc = pc64 0x6000_3eac#32 ∧
        st'.mach.data.regs.get .a0 = HW_COMBOHASH_BASE ∧
        st'.mach.data.dmem = st.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        v &&& 1#32 = 1#32 ∧
        HasMmioEvent st'.mmioLog (.read (HW_COMBOHASH_BASE + 0x00c#32) v 32)
  | 0, st, hPc, hA0, hL, hDone => by
    have hD0 : env.mmioRead st.tick (HW_COMBOHASH_BASE + 0x00c#32) 32 &&& 1#32 = 1#32 := by
      simpa only [Nat.mul_zero, Nat.add_zero] using hDone
    rcases boot0Step_mmio_lw_ex (env := env) hL hPc combohash_poll_dec.1
        (addr := HW_COMBOHASH_BASE + 0x00c#32) (by rw [hA0]; rfl) (by decide) (Or.inl (by decide))
      with ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, _⟩
    rcases boot0Step_andi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) combohash_poll_dec.2.1
      with ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, _⟩
    have hA1_2 : st2.mach.data.regs.get .a1 = 1#32 := by
      rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_eq _ .a1 (by decide)]
      exact hD0
    have hA0_2 : st2.mach.data.regs.get .a0 = HW_COMBOHASH_BASE := by
      rw [hR2, regFile_get_set_ne _ .a1 .a0 (by decide),
          hR1, regFile_get_set_ne _ .a1 .a0 (by decide), hA0]
    rcases boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl) combohash_poll_dec.2.2.1
        (cond := false) (tgt := 0x6000_3ea6#32)
        ⟨by rw [hA1_2]; rfl, by decide⟩ (fun h => by cases h)
      with ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, _⟩
    refine ⟨3, st3, env.mmioRead st.tick (HW_COMBOHASH_BASE + 0x00c#32) 32,
      .step hS1 (.step hS2 (.step hS3 (.refl (cfg := bao1xCfg) st3))),
      by rw [hPc3]; rfl, by rw [hR3, hA0_2], (hD3.trans hD2).trans hD1,
      by rw [hC3, hC2, hC1]; exact IrqCsrsEq.refl _,
      by rw [hLog3, hLog2, hLog1]; exact ⟨[_], rfl⟩, hD0,
      by rw [hLog3, hLog2, hLog1]; exact List.mem_cons_self ..⟩
  | k + 1, st, hPc, hA0, hL, hDone => by
    let rv := env.mmioRead st.tick (HW_COMBOHASH_BASE + 0x00c#32) 32
    by_cases hNow : rv &&& 1#32 = 1#32
    · exact combohash_poll_loop env 0 st hPc hA0 hL
        (by simpa only [Nat.mul_zero, Nat.add_zero] using hNow)
    · have hZero : rv &&& 1#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        have hLt : (rv &&& 1#32).toNat < 2 := by
          rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt rv.toNat (by decide)
        have hNe1 : (rv &&& 1#32).toNat ≠ 1 := fun h => hNow (BitVec.eq_of_toNat_eq h)
        exact Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hLt) hNe1))
      rcases boot0Step_mmio_lw_ex (env := env) hL hPc combohash_poll_dec.1
          (addr := HW_COMBOHASH_BASE + 0x00c#32) (by rw [hA0]; rfl) (by decide) (Or.inl (by decide))
        with ⟨st1, hS1, hPc1, hD1, hR1, hC1, hLog1, hT1⟩
      rcases boot0Step_andi_ex (env := env) (st := st1) (by rw [hPc1]; rfl) combohash_poll_dec.2.1
        with ⟨st2, hS2, hPc2, hD2, hR2, hC2, hLog2, hT2⟩
      have hA1_2 : st2.mach.data.regs.get .a1 = 0#32 := by
        rw [hR2, regFile_get_set_eq _ .a1 (by decide), hR1, regFile_get_set_eq _ .a1 (by decide)]
        exact hZero
      have hA0_2 : st2.mach.data.regs.get .a0 = HW_COMBOHASH_BASE := by
        rw [hR2, regFile_get_set_ne _ .a1 .a0 (by decide),
            hR1, regFile_get_set_ne _ .a1 .a0 (by decide), hA0]
      rcases boot0Step_branch_ex (env := env) (st := st2) (by rw [hPc2]; rfl)
          combohash_poll_dec.2.2.1
          (cond := true) (tgt := 0x6000_3ea6#32)
          ⟨by rw [hA1_2]; rfl, by decide⟩ (fun _ => by decide)
        with ⟨st3, hS3, hPc3, hD3, hR3, hC3, hLog3, hT3⟩
      have hTick3 : st3.tick + 3 * k = st.tick + 3 * (k + 1) := by
        rw [hT3, hT2, hT1, Nat.mul_succ, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
            show (3 : Nat) = 1 + (1 + 1) from rfl]
        ac_rfl
      rcases combohash_poll_loop env k st3 hPc3 (by rw [hR3, hA0_2])
          (hD3.symm ▸ hD2.symm ▸ hD1.symm ▸ hL) (by rw [hTick3]; exact hDone)
        with ⟨nRest, stEnd, v, hRest, hPcE, hA0E, hDE, hIrqE, hExtE, hBit, hEv⟩
      exact ⟨3 + nRest, stEnd, v,
        boot0Steps_trans (.step hS1 (.step hS2 (.step hS3 (.refl (cfg := bao1xCfg) st3)))) hRest,
        hPcE, hA0E, hDE.trans ((hD3.trans hD2).trans hD1),
        (by rw [hC3, hC2, hC1]
            exact IrqCsrsEq.refl _ : IrqCsrsEq _ st3.mach.data.csrs).trans hIrqE,
        (by rw [hLog3, hLog2, hLog1]; exact ⟨[_],
          rfl⟩ : MmioLogExtends st.mmioLog st3.mmioLog).trans hExtE,
        hBit, hEv⟩

/-- List-level composition of `checkTablePlan_sound` across any contiguous sublist of plans. -/
private theorem checkPlans_chain_sound (env : MmioEnv 32) {cache : DecodeCache}
    (hCache : CacheOk cache) {sp : BitVec 32}
    (hSpAl : sp.toNat % 4 = 0) (hSpanSp : InSramSpan sp 32) :
    ∀ (ps : List (HashTablePlan × HashLoopSnap)) (endSnap : HashLoopSnap) (st : MmioState 32),
      ps.all (fun x => checkTablePlan cache x.1 x.2) = true →
      (match ps with
       | [] => affineMatches sp 0 (snapToSym 1 endSnap) st
       | (p0, _) :: _ => affineMatches sp 0 (snapToSym 1 p0.2.2.2.1) st) →
      (∀ (i : Nat) (hi : i + 1 < ps.length),
        (ps[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)).2 =
          snapEvalAt 0 (ps[i + 1]'hi).1.2.2.2.1) →
      (∀ (hNe : ps ≠ []), (ps.getLast hNe).2 = endSnap) →
      Bao1xMmioMemLayout st.mach.data.dmem →
      SramMapped st.mach.data.dmem →
      ∃ n st', Boot0Steps env n st st' ∧
        Bao1xMmioMemLayout st'.mach.data.dmem ∧
        SramMapped st'.mach.data.dmem ∧
        IrqCsrsEq st.mach.data.csrs st'.mach.data.csrs ∧
        affineMatches sp 0 (snapToSym 1 endSnap) st' ∧
        MmioLogExtends st.mmioLog st'.mmioLog ∧
        (∀ x ∈ ps, ∀ i < x.1.1.wordCount,
          HasMmioEvent st'.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (x.1.1.dstOff + 4 * i))
                    (boot0U32At (x.1.1.rodataOff + 4 * i)) 32))
  | [], endSnap, st, _, hM0, _, _, hL, hSr =>
    ⟨0, st, .refl (cfg := bao1xCfg) st, hL, hSr, IrqCsrsEq.refl _, hM0, MmioLogExtends.refl _,
      fun _ h => by cases h⟩
  | (p0, nxt0) :: rest, endSnap, st, hAll, hM0, hChain, hLast, hL, hSr => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases checkTablePlan_sound env hCache p0 nxt0 st hSpAl hSpanSp hL hSr hM0 hAll.1
      with ⟨n1, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, hEv1⟩
    cases rest with
    | nil =>
      have hEndEq : nxt0 = endSnap := hLast (List.cons_ne_nil _ _)
      subst hEndEq
      refine ⟨n1, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, fun x hx => ?_⟩
      rcases List.mem_singleton.mp hx with rfl
      exact hEv1
    | cons hd tl =>
      have hLink : nxt0 = snapEvalAt 0 hd.1.2.2.2.1 :=
        hChain 0 (Nat.succ_lt_succ (Nat.succ_pos _))
      have hNoHd : snapNoRom hd.1.2.2.2.1 = true := by
        have hHdChk : checkTablePlan cache hd.1 hd.2 = true :=
          (Bool.and_eq_true _ _).mp (List.all_cons ▸ hAll.2) |>.1
        unfold checkTablePlan at hHdChk
        simp only [Bool.and_eq_true] at hHdChk
        exact hHdChk.1.1.1.1.2
      have hM1Hd : affineMatches sp 0 (snapToSym 1 hd.1.2.2.2.1) st1 := by
        rw [hLink] at hM1
        exact hashSnap_matches_evalAt_rev hNoHd hM1
      rcases checkPlans_chain_sound env hCache hSpAl hSpanSp (hd :: tl) endSnap st1 hAll.2 hM1Hd
          (fun i hi => hChain (i + 1) (Nat.succ_lt_succ hi))
          (fun _ => hLast (List.cons_ne_nil _ _)) hL1 hSr1
        with ⟨n2, st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hEv2⟩
      refine ⟨n1 + n2, st2, boot0Steps_trans hSteps1 hSteps2, hL2, hSr2,
        hIrq1.trans hIrq2, hM2, hExt1.trans hExt2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hInRest
      · intro i hi; exact hasMmioEvent_of_extends hExt2 (hEv1 i hi)
      · exact hEv2 x hInRest

/-- Part A of Theorem 8: Complete machine-code verification of `init_hash`
(`0x6000_3b16..0x6000_3eb4`) establishing **`HashEngineInit`**! -/
public theorem bao1xBoot0_init_hash (env : MmioEnv 32) (st0 : MmioState 32)
    (hLive : CombohashDoneLiveness env)
    (hPc0 : st0.mach.pc = pc64 0x6000_3b16#32)
    (hSpAl : (st0.mach.data.regs.get .sp).toNat % 4 = 0)
    (hSpanSp : InSramSpan (st0.mach.data.regs.get .sp) 32)
    (hLayout : Bao1xMmioMemLayout st0.mach.data.dmem)
    (hSram : SramMapped st0.mach.data.dmem) :
    ∃ n st', Boot0Steps env n st0 st' ∧
      st'.mach.pc = pc64 0x6000_3eb4#32 ∧
      Bao1xMmioMemLayout st'.mach.data.dmem ∧
      SramMapped st'.mach.data.dmem ∧
      IrqCsrsEq st0.mach.data.csrs st'.mach.data.csrs ∧
      MmioLogExtends st0.mmioLog st'.mmioLog ∧
      HashEngineInit st'.mmioLog := by
  let sp := st0.mach.data.regs.get .sp
  have hM0 : affineMatches sp 0 initHashPrologueStart st0 := by
    refine ⟨hPc0, rfl, ?_,
      (fun _ h => by unfold initHashPrologueStart aValEval at h; cases h),
      (fun _ h => by unfold initHashPrologueStart aValEval at h; cases h)⟩
    intro r x hx
    unfold initHashPrologueStart aRegsGet aRegsEmpty at hx
    dsimp only at hx
    by_cases h0 : r = .x0
    · subst h0
      simp only [show (Reg.x0.toFin.val == 0) = true from rfl, ↓reduceIte, aValEval,
        Option.some.injEq] at hx
      subst hx; rfl
    · have h0b : (r.toFin.val == 0) = false :=
        beq_false_of_ne (fun e => h0 ((reg_toFin_eq_zero_iff r).mp e))
      simp only [h0b, Bool.false_eq_true, ↓reduceIte, Tree4.get, aValEval] at hx
      cases hx
  -- 1. Prologue (`31` steps: `0x6000_3b16 → 0x6000_3bc2`)
  have hEmptyCache : CacheOk (.leaf none) := fun _ _ _ _ h => by cases h
  cases hPro : affineSymSteps (.leaf none) 31 initHashPrologueStart with
  | none => have hc := initHash_prologue_exec; rw [hPro] at hc; cases hc
  | some sym1 =>
    have hObsPro : (sym1.1, sym1.2.2.2.1, snapOfSym sym1) =
        (0x6000_3bc2#32, avConst 0x4002_2800#32,
          snapEvalAt 0 (initHashSnaps.head (by decide)).1.2.2.2.1) := by
      have hc := initHash_prologue_exec; rw [hPro] at hc; exact Option.some.inj hc
    rcases affineSymSteps_sound env hEmptyCache 31 (by decide : 0 < initHashPrologueStart.2.1)
        hSpAl hSpanSp hLayout hSram hM0 (fun _ _ h => by cases h) hPro
      with ⟨_, st1, hSteps1, hL1, hSr1, hIrq1, hM1, hExt1, _⟩
    have hM1Snap0 : (match initHashSnaps with
        | [] => affineMatches sp 0 (snapToSym 1 initHashEndSnap) st1
        | (p0, _) :: _ => affineMatches sp 0 (snapToSym 1 p0.2.2.2.1) st1) := by
      have h0 := hashSnap_matches_of_sym (lim := 1)
        (congrArg Prod.fst hObsPro) (congrArg (fun x => x.2.1) hObsPro) hM1
      have hSnEq : snapOfSym sym1 =
          snapEvalAt 0 (initHashSnaps.head (by decide)).1.2.2.2.1 :=
        congrArg (fun x => x.2.2) hObsPro
      have hNo0 : snapNoRom (initHashSnaps.head (by decide)).1.2.2.2.1 = true := by decide
      rw [hSnEq] at h0
      exact hashSnap_matches_evalAt_rev hNo0 h0
    -- 2. All 13 constant tables (`428` words copied into `HW_SEG_LKEY_MEM`)
    have hChainAll : ∀ (i : Nat) (hi : i + 1 < initHashSnaps.length),
        (initHashSnaps[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)).2 =
          snapEvalAt 0 (initHashSnaps[i + 1]'hi).1.2.2.2.1 := by
      intro i hi
      have hLen : initHashSnaps.length = 13 := rfl
      have hi13 : i + 1 < 13 := by rw [← hLen]; exact hi
      have hi12 : i < 12 := Nat.lt_of_succ_lt_succ hi13
      have h := snapEq_iff.mp (initHash_chain_ok ⟨i, hi12⟩)
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (Nat.lt_trans (Nat.lt_succ_self i) hi),
        List.getElem?_eq_getElem hi, Option.getD_some] using h
    have hLastEq : ∀ (hNe : initHashSnaps ≠ []),
        (initHashSnaps.getLast hNe).2 = initHashEndSnap := fun _ => rfl
    have hCacheOk : CacheOk initHashCache := buildRangeLoop_ok 17 0x3bc2 _ hEmptyCache
    have hAll13 : initHashSnaps.all (fun x => checkTablePlan initHashCache x.1 x.2) = true := by
      rw [← withRoot_eq initHashCache
        (fun c => initHashSnaps.all (fun x => checkTablePlan c x.1 x.2))]
      exact initHash_all13_ok
    rcases checkPlans_chain_sound env hCacheOk hSpAl hSpanSp initHashSnaps initHashEndSnap st1
        hAll13 hM1Snap0 hChainAll hLastEq hL1 hSr1
      with ⟨nTab, st2, hSteps2, hL2, hSr2, hIrq2, hM2, hExt2, hAllWords⟩
    -- 3. Loop exit (`15` steps: `0x6000_3bc2 → 0x6000_3e6c`)
    cases hExit : affineSymSteps (.leaf none) 15 (snapToSym 1 initHashEndSnap) with
    | none => have hc := initHash_exit_exec; rw [hExit] at hc; cases hc
    | some sym3 =>
      have hPc3Sym : sym3.1 = 0x6000_3e6c#32 := by
        have hc := initHash_exit_exec; rw [hExit] at hc; exact Option.some.inj hc
      rcases affineSymSteps_sound env hEmptyCache 15
          (by decide : 0 < (snapToSym 1 initHashEndSnap).2.1)
          hSpAl hSpanSp hL2 hSr2 hM2 (fun _ _ h => by cases h) hExit
        with ⟨_, st3, hSteps3, hL3, hSr3, hIrq3, hM3, hExt3, _⟩
      have hPc3 : st3.mach.pc = pc64 0x6000_3e6c#32 := by rw [hM3.1, hPc3Sym]
      -- 4. `COMBOHASH Init` (`9` steps: `0x6000_3e6c → 0x6000_3ea6`)
      rcases symRun_pfx env 9 { pc := 0x6000_3e6c#32, regs := SymRegs.empty } _ _
          rfl hL3 (fun _ h => by cases h)
          ⟨hPc3, SymRegs.empty_agrees _, fun _ h => by cases h⟩ combohash_init_exec
        with ⟨sym4, st4, pfx4, hEx4, hObs4, hSteps4, hL4, hD4, hM4, hLog4, hOrd4⟩
      have hIrq4 : IrqCsrsEq st3.mach.data.csrs st4.mach.data.csrs :=
        symExecSteps_preserves_irqCsrs env 9 (sym :=
          { pc := 0x6000_3e6c#32, regs := SymRegs.empty })
          (st := st3) hL3 (fun _ h => by cases h)
          ⟨hPc3, SymRegs.empty_agrees _, fun _ h => by cases h⟩ trivial hEx4
          combohash_init_noCsr hSteps4
      have hPc4 : st4.mach.pc = pc64 0x6000_3ea6#32 := by
        have hp : sym4.pc = 0x6000_3ea6#32 := congrArg Prod.fst hObs4; rw [hM4.1, hp]
      have hA0_4 : st4.mach.data.regs.get .a0 = HW_COMBOHASH_BASE :=
        hM4.2.1 .a0 _ (congrArg (fun x => x.2.1) hObs4)
      have hEm4 : sym4.emitted = combohash_init_spec := congrArg (fun x => x.2.2) hObs4
      -- 5. `MFSM_DONE` poll (`0x6000_3ea6 → 0x6000_3eac`)
      rcases hLive st4.tick with ⟨kPoll, hDoneK⟩
      rcases combohash_poll_loop env kPoll st4 hPc4 hA0_4 hL4 hDoneK
        with ⟨nPoll, st5, rvDone, hSteps5, hPc5, hA0_5, hD5, hIrq5, hExt5, hDoneBit, hDoneEv⟩
      -- 6. Clear `MFSM_DONE` (`3` steps: `0x6000_3eac → 0x6000_3eb4`)
      rcases boot0Step_mmio_lw_ex (env := env) (hD5.symm ▸ hL4) hPc5 combohash_poll_dec.2.2.2.1
          (addr := HW_COMBOHASH_BASE + 0x00c#32) (by rw [hA0_5]; rfl) (by decide)
          (Or.inl (by decide))
        with ⟨st6, hS6, hPc6, hD6, hR6, hC6, hLog6, _⟩
      rcases boot0Step_ori_ex (env := env) (st := st6) (by rw [hPc6]; rfl)
          combohash_poll_dec.2.2.2.2.1
        with ⟨st7, hS7, hPc7, hD7, hR7, hC7, hLog7, _⟩
      have hA0_7 : st7.mach.data.regs.get .a0 = HW_COMBOHASH_BASE := by
        rw [hR7, regFile_get_set_ne _ .a1 .a0 (by decide),
            hR6, regFile_get_set_ne _ .a1 .a0 (by decide), hA0_5]
      rcases boot0Step_mmio_sw_ex (env := env) (hD7.symm ▸ hD6.symm ▸ hD5.symm ▸ hL4)
          (by rw [hPc7]; rfl) combohash_poll_dec.2.2.2.2.2
          (addr := HW_COMBOHASH_BASE + 0x00c#32) (val := st7.mach.data.regs.get .a1)
          (by rw [hA0_7]; rfl) rfl (by decide) (Or.inl (by decide))
        with ⟨st8, hS8, hPc8, hD8, _, hC8, hLog8, _⟩
      have hStepsAll : Boot0Steps env _ st0 st8 :=
        boot0Steps_trans hSteps1 (boot0Steps_trans hSteps2 (boot0Steps_trans hSteps3
          (boot0Steps_trans hSteps4 (boot0Steps_trans hSteps5
            (.step hS6 (.step hS7 (.step hS8 (.refl (cfg := bao1xCfg) st8))))))))
      have hExt28 : MmioLogExtends st2.mmioLog st8.mmioLog :=
        boot0Steps_mmioLogExtends (boot0Steps_trans hSteps3 (boot0Steps_trans hSteps4
          (boot0Steps_trans hSteps5 (.step hS6 (.step hS7 (.step hS8 (.refl (cfg :=
            bao1xCfg) st8)))))))
      have hExt48 : MmioLogExtends st4.mmioLog st8.mmioLog :=
        boot0Steps_mmioLogExtends (boot0Steps_trans hSteps5
          (.step hS6 (.step hS7 (.step hS8 (.refl (cfg := bao1xCfg) st8)))))
      have hExt58 : MmioLogExtends st5.mmioLog st8.mmioLog :=
        boot0Steps_mmioLogExtends (.step hS6 (.step hS7 (.step hS8 (.refl (cfg := bao1xCfg) st8))))
      have hWords8 : ∀ t ∈ combohashConstTables, ∀ i < t.wordCount,
          HasMmioEvent st8.mmioLog
            (.write (HW_SEG_LKEY_MEM + BitVec.ofNat 32 (t.dstOff + 4 * i))
                    (boot0U32At (t.rodataOff + 4 * i)) 32) := by
        intro t ht i hi
        rw [← initHash_descs_eq] at ht
        rcases List.mem_map.mp ht with ⟨x, hxMem, rfl⟩
        exact hasMmioEvent_of_extends hExt28 (hAllWords x hxMem i hi)
      have hInit8 : HasOrderedMmio st8.mmioLog combohash_init_spec := by
        rw [hEm4] at hOrd4
        exact hasOrderedMmio_of_extends hExt48
          (by rw [hLog4]
              exact hasOrderedMmio_concat (l1 := st3.mmioLog) (evs1 := []) trivial hOrd4)
      have hDone8 : ∃ v, v &&& 1#32 = 1#32 ∧
          HasMmioEvent st8.mmioLog (.read (HW_COMBOHASH_BASE + 0x00c#32) v 32) :=
        ⟨rvDone, hDoneBit, hasMmioEvent_of_extends hExt58 hDoneEv⟩
      have hD83 : st8.mach.data.dmem = st3.mach.data.dmem :=
        (((hD8.trans hD7).trans hD6).trans hD5).trans hD4
      have hIrq58 : IrqCsrsEq st5.mach.data.csrs st8.mach.data.csrs := by
        rw [hC8, hC7, hC6]; exact IrqCsrsEq.refl _
      exact ⟨_, st8, hStepsAll, by rw [hPc8]; rfl,
        hD83.symm ▸ hL3, hD83.symm ▸ hSr3,
        ((((hIrq1.trans hIrq2).trans hIrq3).trans hIrq4).trans hIrq5).trans hIrq58,
        boot0Steps_mmioLogExtends hStepsAll,
        ⟨hWords8, hInit8, hDone8⟩⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
