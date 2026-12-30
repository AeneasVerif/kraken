/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Phase0C

/-!
# Core 0 Epilogue & Phase 2 Verification (`P256.Verify4Bio.Core0Phase2`)

Complete `CoreIoExec 0` proof of `p256_verify_mega_c0.S` from reset (`pc = 0x0000`) through
Phase 0A/0B/0C (on-curve check + Co-Z table construction), Phase 1 Pair-A Master loop,
and Phase 2 `cmp_x_coordinate` to clean halt (`pc = 0x0d7e`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length readWords_getElem imemAgreeOutside readWords_eq_of_agreeOutside)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Pure Core 0 Run Data & Communication Specification -/

theorem c0d_getSReg_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl

theorem c0Slot_agree_fetch {im0 im1 : Imem} {d k : Nat} (hd : d ≤ 8) (hk : k ≤ 8)
    (hne : k ≠ d)
    (hag : ∀ idx : BitVec 10, idx.toNat ≠ 1016 →
      (idx.toNat < (c0Slot d).toNat / 4 ∨ (c0Slot d).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx) :
    readWords im1 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 := by
  have hkN := c0Slot_toNat (k := k) (by omega)
  have hdN := c0Slot_toNat (k := d) (by omega)
  refine List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by omega), readWords_getElem im0 _ 8 i hi (by omega)]
  have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]; omega
  exact hag _ (by omega) (by omega)

def c0BcStepMask (m : Fin 8 → Bool) (hw : BitVec 16) : Fin 8 → Bool :=
  let op := (hw.toNat / 4096) % 16
  if op = 15 then m
  else
    let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
    fun i => if i = d then true else m i

def c0BcProgMask : List (BitVec 16) → (Fin 8 → Bool) → Fin 8 → Bool
  | [], m => m
  | hw :: rest, m =>
    if (hw.toNat / 4096) % 16 = 15 then m
    else c0BcProgMask rest (c0BcStepMask m hw)

def c0BcReadsCovered : List (BitVec 16) → (Fin 8 → Bool) → Bool
  | [], _ => true
  | hw :: rest, m =>
    let op := (hw.toNat / 4096) % 16
    if op = 15 then true
    else
      let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
      let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
      (m s1 && (op == 1 || m s2)) && c0BcReadsCovered rest (c0BcStepMask m hw)

theorem c0BcProgSpec_agree_mask {prog : List (BitVec 16)} {s1 s2 : C0Slots}
    {m : Fin 8 → Bool} (hcov : c0BcReadsCovered prog m = true)
    (hag : ∀ i : Fin 8, m i = true → s1 i = s2 i) :
    (c0BcProgSpec prog s1).1 = (c0BcProgSpec prog s2).1 ∧
    (∀ i : Fin 8, c0BcProgMask prog m i = true →
      (c0BcProgSpec prog s1).2 i = (c0BcProgSpec prog s2).2 i) := by
  induction prog generalizing s1 s2 m with
  | nil => exact ⟨rfl, hag⟩
  | cons hw rest ih =>
    dsimp only [c0BcProgSpec, c0BcInstrSpec, c0BcProgMask]
    dsimp only [c0BcReadsCovered] at hcov
    by_cases h15 : (hw.toNat / 4096) % 16 = 15
    · simp only [h15, ↓reduceIte]; exact ⟨trivial, hag⟩
    · simp only [h15, ↓reduceIte, Bool.and_eq_true] at hcov ⊢
      have hm1 : m ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩ = true := hcov.1.1
      have hrest := hcov.2
      let d : Fin 8 := ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩
      have hupd : ∀ (v : L32) (i : Fin 8), c0BcStepMask m hw i = true →
          setC0Slot s1 d v i = setC0Slot s2 d v i := by
        intro v i hi
        dsimp only [c0BcStepMask, setC0Slot] at hi ⊢
        simp only [h15, ↓reduceIte] at hi
        by_cases hd : i = d
        · simp only [hd, ↓reduceIte]
        · simp only [d, hd, ↓reduceIte] at hi ⊢; exact hag i hi
      by_cases h0 : (hw.toNat / 4096) % 16 = 0
      · simp only [h0, ↓reduceIte]
        have hm2 : m ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩ = true := by
          have := hcov.1.2
          simp only [Bool.or_eq_true, beq_iff_eq] at this
          exact this.resolve_left (by omega)
        rw [hag _ hm1, hag _ hm2]
        have hr := ih hrest (hupd (natToWords32 8 (montMul
          (words32Nat (s2 ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩))
          (words32Nat (s2 ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩)))))
        exact ⟨congrArg _ hr.1, hr.2⟩
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (hw.toNat / 4096) % 16 = 1
        · simp only [h1, ↓reduceIte, hag _ hm1]
          have hr := ih hrest (hupd (natToWords32 8 (montMul
            (words32Nat (s2 ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩))
            (words32Nat (s2 ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩)))))
          exact ⟨congrArg _ hr.1, hr.2⟩
        · simp only [h1, ↓reduceIte]
          have hm2 : m ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩ = true := by
            have := hcov.1.2; simp only [Bool.or_eq_true, beq_iff_eq] at this
            exact this.resolve_left h1
          by_cases h2 : (hw.toNat / 4096) % 16 = 2
          · simp only [h2, ↓reduceIte, hag _ hm1, hag _ hm2]
            have hr := ih hrest (hupd (natToWords32 8 (fpAdd
              (words32Nat (s2 ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩))
              (words32Nat (s2 ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩)))))
            exact ⟨congrArg _ hr.1, hr.2⟩
          · simp only [h2, ↓reduceIte, hag _ hm1, hag _ hm2]
            have hr := ih hrest (hupd (natToWords32 8 (fpSub
              (words32Nat (s2 ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩))
              (words32Nat (s2 ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩)))))
            exact ⟨congrArg _ hr.1, hr.2⟩

def c0BcUnwritten (d : Fin 8) : List (BitVec 16) → Bool
  | [] => true
  | hw :: rest =>
    if (hw.toNat / 4096) % 16 = 15 then true
    else decide (hw.toNat % 8 ≠ d.val) && c0BcUnwritten d rest

theorem c0BcProgSpec_unwritten {prog : List (BitVec 16)} {s : C0Slots} {d : Fin 8}
    (hu : c0BcUnwritten d prog = true) : (c0BcProgSpec prog s).2 d = s d := by
  induction prog generalizing s with
  | nil => rfl
  | cons hw rest ih =>
    dsimp only [c0BcProgSpec, c0BcInstrSpec]
    dsimp only [c0BcUnwritten] at hu
    by_cases h15 : (hw.toNat / 4096) % 16 = 15
    · simp only [h15, ↓reduceIte]
    · simp only [h15, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
      have hne : d ≠ ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩ := fun h =>
        hu.1 (congrArg Fin.val h).symm
      have hstep : ∀ v, (setC0Slot s ⟨hw.toNat % 8, Nat.mod_lt _ (by decide)⟩ v) d = s d := fun v =>
        by
        dsimp only [setC0Slot]; simp only [hne, ↓reduceIte]
      by_cases h0 : (hw.toNat / 4096) % 16 = 0
      · simp only [h0, ↓reduceIte]; rw [ih hu.2, hstep]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (hw.toNat / 4096) % 16 = 1
        · simp only [h1, ↓reduceIte]; rw [ih hu.2, hstep]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (hw.toNat / 4096) % 16 = 2
          · simp only [h2, ↓reduceIte]; rw [ih hu.2, hstep]
          · simp only [h2, ↓reduceIte]; rw [ih hu.2, hstep]

theorem c0d_natToWords_lt {x : Nat} (hx : x < p256) :
    (natToWords32 8 x).length = 8 ∧ words32Nat (natToWords32 8 x) < p256 := by
  refine ⟨natToWords32_length .., ?_⟩
  rw [words32Nat_natToWords32 8 x, Nat.mod_eq_of_lt (Nat.lt_trans hx p256_lt_pow256)]
  exact hx

structure C0RunData where
  s : L32
  r : L32
  z : L32
  okBasic : W32
  qx : L32
  qy : L32
  dP : L32
  u1 : L32
  u2 : L32
  cmds : List C0P1Cmd

def C0RunData.valid (d : C0RunData) : Prop :=
  d.s.length = 8 ∧ d.r.length = 8 ∧ d.z.length = 8 ∧
  (d.okBasic = 0#32 ∨ d.okBasic = 1#32) ∧
  d.qx.length = 8 ∧ words32Nat d.qx < p256 ∧
  d.qy.length = 8 ∧ words32Nat d.qy < p256 ∧
  d.dP.length = 8 ∧ words32Nat d.dP < p256 ∧
  d.u1.length = 8 ∧ words32Nat d.u1 < p256 ∧
  d.u2.length = 8 ∧ words32Nat d.u2 < p256 ∧
  (∀ c ∈ d.cmds, c.valid)

noncomputable def c0EpiComm (verdict : W32) : List BioIoOp :=
  [.evWait 0x8#32, .evWait 0x10#32, .evWait 0x20#32,
   .fifoPush 2 verdict, .fifoPushAny 3, .halt]

/-- Exact Phase-2 `cmp_x_coordinate` communication and verdict (`0#32` or `1#32`). -/
noncomputable def c0Phase2Spec (r x1 z1 : L32) (isInf : Bool) : List BioIoOp × W32 :=
  if isInf then
    ([.fifoPush 0 0#32] ++ c0EpiComm 0#32, 0#32)
  else if words32Nat z1 = 0 then
    ([.fifoPush 0 0#32] ++ c0EpiComm 0#32, 0#32)
  else
    let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
    let rM := natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords))
    let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
    let pre :=
      c0P0MulComm z1 z1 ++
      c0FetchComm 4#32 2#32 constR2PWords ++
      c0P0MulComm r constR2PWords ++
      c0P0MulComm rM zsq
    if rZ2 = x1 then
      (pre ++ [.fifoPush 0 0#32] ++ c0EpiComm 1#32, 1#32)
    else
      let rPlusN := natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)
      if words32Nat r + n256 ≥ 2 ^ 256 then
        (pre ++ [.fifoPush 0 0#32] ++ c0EpiComm 0#32, 0#32)
      else
        let mid := pre ++ c0FetchComm 4#32 0#32 constPWords
        if words32Nat rPlusN < p256 then
          let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
          let r2Z2 := natToWords32 8 (montMul (words32Nat r2M) (words32Nat zsq))
          let post := mid ++ c0P0MulComm rPlusN constR2PWords ++ c0P0MulComm r2M zsq
          if r2Z2 = x1 then
            (post ++ [.fifoPush 0 0#32] ++ c0EpiComm 1#32, 1#32)
          else
            (post ++ [.fifoPush 0 0#32] ++ c0EpiComm 0#32, 0#32)
        else
          (mid ++ [.fifoPush 0 0#32] ++ c0EpiComm 0#32, 0#32)

/-- Full Core 0 end-to-end communication trace & verdict from reset to halt. -/
noncomputable def c0OnBSlots (qxM qyM : L32) : C0Slots := fun i =>
  match i.val with
  | 0 => qxM | 1 => qyM | 2 => constBMontWords | _ => constR2PWords

noncomputable def c0MainSpecOk (d : C0RunData) (qxM qyM : L32)
    (rOn : List BioIoOp × C0Slots) : List BioIoOp × W32 :=
  let okS : W32 := if 1 ≤ words32Nat d.s ∧ words32Nat d.s < n256 then 1#32 else 0#32
  let okR : W32 := if 1 ≤ words32Nat d.r ∧ words32Nat d.r < n256 then 1#32 else 0#32
  let okRs : W32 := okS &&& okR
  let zMod := if words32Nat d.z < n256 then d.z else natToWords32 8 (words32Nat d.z - n256)
  let p0a :=
    d.s.map (.fifoPop 0) ++ d.r.map (.fifoPop 0) ++ d.z.map (.fifoPop 0) ++
    [.evSet 2#24, .fifoPush 2 okRs, .fifoPop 3 d.okBasic, .fifoPush 0 d.okBasic]
  let okCurve : W32 := if rOn.2 ⟨3, by decide⟩ = rOn.2 ⟨4, by decide⟩ then 1#32 else 0#32
  let p0b :=
    d.s.map (.fifoPush 2) ++ d.r.map (.fifoPush 2) ++ zMod.map (.fifoPush 2) ++
    d.qx.map (.fifoPop 3) ++ d.qy.map (.fifoPop 3) ++
    c0FetchComm 4#32 2#32 constR2PWords ++
    c0P0MulComm d.qx constR2PWords ++ c0P0MulComm d.qy constR2PWords ++
    c0FetchComm 4#32 3#32 constBMontWords ++ rOn.1 ++ [.fifoPush 2 okCurve]
  if okCurve = 0#32 then
    (p0a ++ p0b ++ [.fifoPush 0 0#32, .fifoPush 0 0#32] ++ c0EpiComm 0#32, 0#32)
  else
    let r0c := c0Phase0CSpec qxM qyM d.dP d.u1 d.u2 rOn.2
    let rP1 := c0P1LoopSpec d.u1 d.u2 r0c.2.2.2.2.2.2.1 true d.cmds
    let rP2 := c0Phase2Spec d.r rP1.2.1 rP1.2.2.2.1 rP1.2.2.2.2
    (p0a ++ p0b ++ r0c.1 ++ rP1.1 ++ rP2.1, rP2.2)

noncomputable def c0MainSpec (d : C0RunData) : List BioIoOp × W32 :=
  let okS : W32 := if 1 ≤ words32Nat d.s ∧ words32Nat d.s < n256 then 1#32 else 0#32
  let okR : W32 := if 1 ≤ words32Nat d.r ∧ words32Nat d.r < n256 then 1#32 else 0#32
  let okRs : W32 := okS &&& okR
  let p0a :=
    d.s.map (.fifoPop 0) ++ d.r.map (.fifoPop 0) ++ d.z.map (.fifoPop 0) ++
    [.evSet 2#24, .fifoPush 2 okRs, .fifoPop 3 d.okBasic, .fifoPush 0 d.okBasic]
  if d.okBasic = 0#32 then
    (p0a ++ c0EpiComm 0#32, 0#32)
  else
    let qxM := natToWords32 8 (montMul (words32Nat d.qx) (words32Nat constR2PWords))
    let qyM := natToWords32 8 (montMul (words32Nat d.qy) (words32Nat constR2PWords))
    c0MainSpecOk d qxM qyM (c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM))

theorem c0MainSpec_eq_ok (d : C0RunData) (hB0 : d.okBasic ≠ 0#32) (qxM qyM : L32)
    (rOn : List BioIoOp × C0Slots)
    (hqxM : qxM = natToWords32 8 (montMul (words32Nat d.qx) (words32Nat constR2PWords)))
    (hqyM : qyM = natToWords32 8 (montMul (words32Nat d.qy) (words32Nat constR2PWords)))
    (hrOn : rOn = c0BcProgSpec c0BcOncurve (c0OnBSlots qxM qyM)) :
    c0MainSpec d = c0MainSpecOk d qxM qyM rOn := by
  subst hqxM hqyM hrOn
  unfold c0MainSpec
  rw [ite_eq_right hB0]

/-! ## 2. Epilogue (`0xd58..0xd7e`) & Phase 2 (`0xcfa..0xd7e`) -/

private noncomputable def c0EpiSet0Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd5a, .imm .addi .x9 .x0 0, 2)]
private noncomputable def c0EpiSet1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd5e, .fifoPushZero 0, 2), (0xd60, .imm .addi .x9 .x0 1, 2)]
private noncomputable def c0EpiW1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd62, .imm .addi .x27 .x0 8, 2)]
private noncomputable def c0EpiW2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd66, .imm .addi .x27 .x0 16, 2)]
private noncomputable def c0EpiW3Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd6a, .imm .addi .x27 .x0 32, 4)]
private noncomputable def c0EpiSubPushOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd72, .lw .x12 .x2 0x128, 4), (0xd76, .bin .sub .x11 .x11 .x12, 2),
   (0xd78, .fifoPush 2 .x9, 2)]
private noncomputable def c0EpiPushCycOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd7a, .fifoPush 3 .x11, 2)]
private noncomputable def c0EpiSpOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd7c, .imm .addi .x2 .x2 0x140, 2)]

private theorem cert_epiP0 : decodeMegaBlock 0 0xd58 1 = some [(0xd58, .fifoPushZero 0, 2)] := by
  decide
private theorem cert_epiSet0 : decodeMegaBlock 0 0xd5a 1 = some c0EpiSet0Ops := by decide
private theorem cert_epiJ0 : checkJalAt 0 0xd5c .x0 (c0RelI64 0xd62 0xd5c) 2 = true := by decide
private theorem cert_epiSet1 : decodeMegaBlock 0 0xd5e 2 = some c0EpiSet1Ops := by decide
private theorem cert_epiW1 : decodeMegaBlock 0 0xd62 1 = some c0EpiW1Ops := by decide
private theorem cert_epiEv1 : checkEvWaitAt 0 0xd64 .x13 2 = true := by decide
private theorem cert_epiW2 : decodeMegaBlock 0 0xd66 1 = some c0EpiW2Ops := by decide
private theorem cert_epiEv2 : checkEvWaitAt 0 0xd68 .x13 2 = true := by decide
private theorem cert_epiW3 : decodeMegaBlock 0 0xd6a 1 = some c0EpiW3Ops := by decide
private theorem cert_epiEv3 : checkEvWaitAt 0 0xd6e .x13 2 = true := by decide
private theorem cert_epiClk : checkReadClkAt 0 0xd70 .x11 2 = true := by decide
private theorem cert_epiSubPush : decodeMegaBlock 0 0xd72 3 = some c0EpiSubPushOps := by decide
private theorem cert_epiPushCyc : decodeMegaBlock 0 0xd7a 1 = some c0EpiPushCycOps := by decide
private theorem cert_epiSp : decodeMegaBlock 0 0xd7c 1 = some c0EpiSpOps := by decide
private theorem cert_epiHalt : checkHaltAt 0 0xd7e = true := by decide

def c0MiniCommFree : MegaMiniOp → Bool
  | .nop | .bin .. | .imm .. | .lw .. | .lhu .. | .sw .. | .sh .. => true
  | _ => false

theorem c0_commProj_evalMegaBlock_free (ops : List (Nat × MegaMiniOp × Nat))
    (h : ops.all (fun x => c0MiniCommFree x.2.1) = true) (c : CSt) (im : Imem) :
    commProj (evalMegaBlock ops c im []).2.2.2 = [] := by
  induction ops generalizing c im with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩
    have hio : (execMegaMini op sz c im []).2.2.2.isComm = false := by
      cases op <;> first | rfl | cases h1
    have hpop : (execMegaMini op sz c im []).2.2.1 = [] := by
      cases op <;> first | rfl | cases h1
    dsimp only [evalMegaBlock]
    rw [hpop]
    simp only [commProj, hio, Bool.false_eq_true, ↓reduceIte]
    exact ih h2 _ _

private theorem c0_epi_push_cyc_noWb (c : CSt) (sh : SSt)
    (hpc : c.pc = 0xd7a#32) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hld : MegaImemLoaded 0 (sh.imems.get 0))
    (hnw : (sh.fifos.get 3).writable = false) (env : BioCoreEnv) :
    stepCore 0 c sh env = (c, sh, .blocked (.fifoFull 3)) := by
  have hhw : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = 0x89ae#16 := by
    rw [hpc, bioFetchHalf_mega 0 hld (by decide) (by decide)]; decide
  have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some {
        size := 2, instr := { op := .ADD .x19 .x0 .x11 },
        raddr1 := .x0, raddr2 := .x11, ren1 := true, ren2 := true, rd := some .x19 } := by
    rw [hhw]; unfold bioDecode; rfl
  rw [stepCore_eq_clean_of_wellFormed 0 c sh env hnt hnp hdec (by decide)]
  have hfp := stepCoreCleanOp_fifoPush_add 0 c sh env 3 .x11 2 (by decide)
  simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hfp
  exact hfp

private theorem c0_epilogue_at_d70_exec (c0 : CSt) (im0 : Imem) (verdict : W32)
    (hpc : c0.pc = 0xd70#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (h9 : getSReg c0 .x9 = verdict) :
    CoreIoExec 0
      [(0xd70#32, .readClk), (0xd72#32, .pure), (0xd76#32, .pure),
       (0xd78#32, .fifoPush 2 verdict), (0xd7a#32, .fifoPushAny 3),
       (0xd7c#32, .pure), (0xd7e#32, .halt)]
      (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
      (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  have hw2 : isWritableSReg .x2 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hloc128 : isLocalWordAddr (c0Sp + 0x128#32) := by refine ⟨?_, ?_⟩ <;> decide
  apply CoreIoExec.elim_x13; intro v13
  let cv := setSReg c0 .x13 v13
  have hclk := coreIoExec_readClk 0 0xd70 .x11 2 0xd72#32 cert_epiClk (by decide) cv im0
    (by simp only [cv, setSReg_pc, hpc]) (by simp only [cv, setSReg_trapped, hnt])
    (by simp only [cv, setSReg_pendingWb, hnp]) hld
  have hrest : CoreIoExec 0
      [(0xd72#32, .pure), (0xd76#32, .pure), (0xd78#32, .fifoPush 2 verdict),
       (0xd7a#32, .fifoPushAny 3), (0xd7c#32, .pure), (0xd7e#32, .halt)]
      (fun c im => ∃ v : W32, c = { setSReg cv .x11 v with pc := 0xd72#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im)
      (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
    apply CoreIoExec.exists_elim; intro tEnd
    let c1 := { setSReg cv .x11 tEnd with pc := 0xd72#32 }
    have h2_1 : getSReg c1 .x2 = c0Sp := by
      simp only [c1, cv, getSReg_with_pc, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, hsp]
    have h9_1 : getSReg c1 .x9 = verdict := by
      simp only [c1, cv, getSReg_with_pc, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw13,
        reduceCtorEq, ↓reduceIte, h9]
    have hnt1 : c1.trapped = false := by simp only [c1, cv, setSReg_trapped, hnt]
    have hnp1 : c1.pendingWb = none := by simp only [c1, cv, setSReg_pendingWb, hnp]
    let rS := evalMegaBlock c0EpiSubPushOps c1 im0 []
    have hblkS := coreIoExec_of_megaBlock 0 3 0xd72 c0EpiSubPushOps cert_epiSubPush c1 im0 []
      rfl hnt1 hnp1 hld (by simp only [c0EpiSubPushOps, MegaBlockPre, MegaMiniPre, h2_1,
        i64w (0x128 : Int64) 0x128#32, hloc128, and_self])
    dsimp only at hblkS
    have htrS : rS.2.2.2 = [(0xd72#32, .pure), (0xd76#32, .pure), (0xd78#32,
      .fifoPush 2 verdict)] := by
      dsimp only [rS, c0EpiSubPushOps, evalMegaBlock, execMegaMini]
      simp only [getSReg_with_pc, getSReg_setSReg_ite _ hw11, getSReg_setSReg_ite _ hw12,
        reduceCtorEq, ↓reduceIte, h9_1, c1]
    have hpcS : rS.1.pc = 0xd7a#32 := by rw [evalMegaBlock_pc]; dsimp [c1]; decide
    have hntS : rS.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt1
    have hnpS : rS.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1
    let rP := evalMegaBlock c0EpiPushCycOps rS.1 im0 []
    have hblkP := coreIoExec_of_megaBlock 0 1 0xd7a c0EpiPushCycOps cert_epiPushCyc rS.1 im0 []
      hpcS hntS hnpS hld (by simp [c0EpiPushCycOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkP
    have htrP : rP.2.2.2 = [(0xd7a#32, .fifoPush 3 (getSReg rS.1 .x11))] := by
      dsimp only [rP, c0EpiPushCycOps, evalMegaBlock, execMegaMini]
    have hblkPAny : CoreIoExec 0 [(0xd7a#32, .fifoPushAny 3)]
        (fun c im => c = rS.1 ∧ im = im0) (fun c im => c = rP.1 ∧ im = im0) := by
      rw [htrP] at hblkP
      exact coreIoExec_fifoPush_to_any (hblkP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
        (fun c im sh ⟨hc, him0⟩ him hnw env =>
          hc ▸ c0_epi_push_cyc_noWb rS.1 sh hpcS hntS hnpS ((him.trans him0) ▸ hld) hnw env)
    have hpcP : rP.1.pc = 0xd7c#32 := by rw [evalMegaBlock_pc, hpcS]; decide
    have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntS
    have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpS
    let rSp := evalMegaBlock c0EpiSpOps rP.1 im0 []
    have hblkSp := coreIoExec_of_megaBlock 0 1 0xd7c c0EpiSpOps cert_epiSp rP.1 im0 []
      hpcP hntP hnpP hld (by simp [c0EpiSpOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkSp
    have htrSp : rSp.2.2.2 = [(0xd7c#32, .pure)] := by
      dsimp only [rSp, c0EpiSpOps, evalMegaBlock, execMegaMini]
    have hpcSp : rSp.1.pc = 0xd7e#32 := by rw [evalMegaBlock_pc, hpcP]; decide
    have hntSp : rSp.1.trapped = false := (evalMegaBlock_trapped ..).trans hntP
    have hnpSp : rSp.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpP
    have hhalt := coreIoExec_halt 0 0xd7e cert_epiHalt rSp.1 im0 hpcSp hntSp hnpSp hld
    rw [htrS] at hblkS; rw [htrSp] at hblkSp
    exact (((hblkS.conseq (fun c im h => ⟨h.1, h.2.1⟩) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      hblkPAny).trans (hblkSp.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hhalt.conseq (fun _ _ h => h) (fun c im h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))
  exact hclk.trans hrest

private theorem c0_epilogue_at_d62_exec (c0 : CSt) (im0 : Imem) (verdict : W32)
    (hpc : c0.pc = 0xd62#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (h9 : getSReg c0 .x9 = verdict) :
    CoreIoExec 0
      [(0xd62#32, .pure), (0xd64#32, .evWait 0x8#32),
       (0xd66#32, .pure), (0xd68#32, .evWait 0x10#32),
       (0xd6a#32, .pure), (0xd6e#32, .evWait 0x20#32),
       (0xd70#32, .readClk), (0xd72#32, .pure), (0xd76#32, .pure),
       (0xd78#32, .fifoPush 2 verdict), (0xd7a#32, .fifoPushAny 3),
       (0xd7c#32, .pure), (0xd7e#32, .halt)]
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  have hw27 : isWritableSReg .x27 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  let r1 := evalMegaBlock c0EpiW1Ops c0 im0 []
  have hblk1 := coreIoExec_of_megaBlock 0 1 0xd62 c0EpiW1Ops cert_epiW1 c0 im0 []
    hpc hnt hnp hld (by simp [c0EpiW1Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk1
  have htr1 : r1.2.2.2 = [(0xd62#32, .pure)] := by
    dsimp only [r1, c0EpiW1Ops, evalMegaBlock, execMegaMini]
  have hpc1 : r1.1.pc = 0xd64#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt1 : r1.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp1 : r1.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h27_1 : getSReg r1.1 .x27 = 8#32 := by
    simp only [r1, c0EpiW1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw27, c0d_getSReg_x0, BitVec.zero_add, i64w (8 : Int64) 8#32]
  have h2_1 : getSReg r1.1 .x2 = c0Sp := by
    simp only [r1, c0EpiW1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, hsp]
  have h9_1 : getSReg r1.1 .x9 = verdict := by
    simp only [r1, c0EpiW1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, h9]
  have hev1 := coreIoExec_evWait 0 0xd64 .x13 2 0xd66#32 cert_epiEv1 (by decide) r1.1 im0
    hpc1 hnt1 hnp1 hld (by change getSReg r1.1 .x27 ≠ 0#32; rw [h27_1]; decide)
  rw [show r1.1.eventMask = 8#32 from h27_1] at hev1
  let c1W := { r1.1 with pc := 0xd66#32 }
  have h1W : CoreIoExec 0 [(0xd64#32, .evWait 8#32)] (fun c im => c = r1.1 ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c1W .x13 v) ∧ im = im0) :=
    hev1.conseq (fun _ _ h => h) (fun c im ⟨v, hc, him, _⟩ => ⟨⟨v,
      by rw [hc]; dsimp only [c1W]; rfl⟩, him⟩)
  let r2 := evalMegaBlock c0EpiW2Ops c1W im0 []
  have hblk2 := coreIoExec_of_megaBlock_x13 0 1 0xd66 c0EpiW2Ops cert_epiW2
    (by unfold c0EpiW2Ops; decide) c1W im0 [] rfl hnt1 hnp1 hld
    (by simp [c0EpiW2Ops, MegaBlockPre, MegaMiniPre])
  have htr2 : r2.2.2.2 = [(0xd66#32, .pure)] := rfl
  have hpc2 : r2.1.pc = 0xd68#32 := by rw [evalMegaBlock_pc]; dsimp [c1W]; decide
  have hnt2 : r2.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt1
  have hnp2 : r2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1
  have h27_2 : getSReg r2.1 .x27 = 16#32 := by
    simp only [r2, c0EpiW2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw27, c0d_getSReg_x0, BitVec.zero_add, i64w (16 : Int64) 16#32]
  let c2W := { r2.1 with pc := 0xd6a#32 }
  have h2W : CoreIoExec 0 [(0xd68#32, .evWait 16#32)]
      (fun c im => (∃ v, c = setSReg r2.1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c2W .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13; intro v
    have h27v : (setSReg r2.1 .x13 v).eventMask = 16#32 := by
      change getSReg (setSReg r2.1 .x13 v) .x27 = 16#32
      simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h27_2]
    have h1 := coreIoExec_evWait 0 0xd68 .x13 2 0xd6a#32 cert_epiEv2 (by decide)
      (setSReg r2.1 .x13 v) im0 (by simp only [setSReg_pc, hpc2])
      (by simp only [setSReg_trapped, hnt2]) (by simp only [setSReg_pendingWb, hnp2]) hld
      (by rw [h27v]; decide)
    rw [h27v] at h1
    exact h1.conseq (fun _ _ h => h)
      (fun c im ⟨v', hc, him, _⟩ => ⟨⟨v', by
        rw [hc]; dsimp only [c2W]; simp only [setSReg]; rw [regFile_set_x13_ow]⟩, him⟩)
  let r3 := evalMegaBlock c0EpiW3Ops c2W im0 []
  have hblk3 := coreIoExec_of_megaBlock_x13 0 1 0xd6a c0EpiW3Ops cert_epiW3
    (by unfold c0EpiW3Ops; decide) c2W im0 [] rfl hnt2 hnp2 hld
    (by simp [c0EpiW3Ops, MegaBlockPre, MegaMiniPre])
  have htr3 : r3.2.2.2 = [(0xd6a#32, .pure)] := rfl
  have hpc3 : r3.1.pc = 0xd6e#32 := by rw [evalMegaBlock_pc]; dsimp [c2W]; decide
  have hnt3 : r3.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt2
  have hnp3 : r3.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp2
  have h27_3 : getSReg r3.1 .x27 = 32#32 := by
    simp only [r3, c0EpiW3Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw27, c0d_getSReg_x0, BitVec.zero_add, i64w (32 : Int64) 32#32]
  let c3W := { r3.1 with pc := 0xd70#32 }
  have h3W : CoreIoExec 0 [(0xd6e#32, .evWait 32#32)]
      (fun c im => (∃ v, c = setSReg r3.1 .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c3W .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13; intro v
    have h27v : (setSReg r3.1 .x13 v).eventMask = 32#32 := by
      change getSReg (setSReg r3.1 .x13 v) .x27 = 32#32
      simp only [getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, h27_3]
    have h1 := coreIoExec_evWait 0 0xd6e .x13 2 0xd70#32 cert_epiEv3 (by decide)
      (setSReg r3.1 .x13 v) im0 (by simp only [setSReg_pc, hpc3])
      (by simp only [setSReg_trapped, hnt3]) (by simp only [setSReg_pendingWb, hnp3]) hld
      (by rw [h27v]; decide)
    rw [h27v] at h1
    exact h1.conseq (fun _ _ h => h)
      (fun c im ⟨v', hc, him, _⟩ => ⟨⟨v', by
        rw [hc]; dsimp only [c3W]; simp only [setSReg]; rw [regFile_set_x13_ow]⟩, him⟩)
  have h2_3W : getSReg c3W .x2 = c0Sp := by
    simp only [c3W, r3, c0EpiW3Ops, c2W, r2, c0EpiW2Ops, c1W, evalMegaBlock, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, h2_1]
  have h9_3W : getSReg c3W .x9 = verdict := by
    simp only [c3W, r3, c0EpiW3Ops, c2W, r2, c0EpiW2Ops, c1W, evalMegaBlock, execMegaMini,
      getSReg_with_pc, getSReg_setSReg_ite _ hw27, reduceCtorEq, ↓reduceIte, h9_1]
  have htail := c0_epilogue_at_d70_exec c3W im0 verdict rfl hnt3 hnp3 hld h2_3W h9_3W
  have hblk2' : CoreIoExec 0 [(0xd66#32, .pure)]
      (fun c im => (∃ v, c = setSReg c1W .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg r2.1 .x13 v) ∧ im = im0) := by
    change CoreIoExec 0 r2.2.2.2 _ _ at hblk2; rw [htr2] at hblk2; exact hblk2
  have hblk3' : CoreIoExec 0 [(0xd6a#32, .pure)]
      (fun c im => (∃ v, c = setSReg c2W .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg r3.1 .x13 v) ∧ im = im0) := by
    change CoreIoExec 0 r3.2.2.2 _ _ at hblk3; rw [htr3] at hblk3; exact hblk3
  rw [htr1] at hblk1
  exact (((((hblk1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans h1W).trans
    hblk2').trans h2W).trans hblk3').trans h3W |>.trans htail

theorem c0_epilogue_at_d5a_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0xd5a#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    CoreIoExec 0
      ((0xd5a#32, .pure) :: (0xd5c#32, .pure) ::
       [(0xd62#32, .pure), (0xd64#32, .evWait 0x8#32),
        (0xd66#32, .pure), (0xd68#32, .evWait 0x10#32),
        (0xd6a#32, .pure), (0xd6e#32, .evWait 0x20#32),
        (0xd70#32, .readClk), (0xd72#32, .pure), (0xd76#32, .pure),
        (0xd78#32, .fifoPush 2 0#32), (0xd7a#32, .fifoPushAny 3),
        (0xd7c#32, .pure), (0xd7e#32, .halt)])
      (fun c im => c = c0 ∧ im = im0)
      (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  have hw9 : isWritableSReg .x9 = true := by decide
  let r0 := evalMegaBlock c0EpiSet0Ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 1 0xd5a c0EpiSet0Ops cert_epiSet0 c0 im0 []
    hpc hnt hnp hld (by simp [c0EpiSet0Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have htr0 : r0.2.2.2 = [(0xd5a#32, .pure)] := by
    dsimp only [r0, c0EpiSet0Ops, evalMegaBlock, execMegaMini]
  have hpc0 : r0.1.pc = 0xd5c#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have hj := coreIoExec_jal_tgt 0 0xd5c .x0 (c0RelI64 0xd62 0xd5c) 2 0xd62#32 0xd5e#32
    cert_epiJ0 (by decide) (by decide) (by decide) r0.1 im0 hpc0 hnt0 hnp0 hld
  let cJ := { r0.1 with pc := 0xd62#32 }
  have h2J : getSReg cJ .x2 = c0Sp := by
    simp only [cJ, r0, c0EpiSet0Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hsp]
  have h9J : getSReg cJ .x9 = 0#32 := by
    simp only [cJ, r0, c0EpiSet0Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw9, c0d_getSReg_x0, BitVec.zero_add, i64w (0 : Int64) 0#32]
  have hrest := c0_epilogue_at_d62_exec cJ im0 0#32 rfl hnt0 hnp0 hld h2J h9J
  rw [htr0] at hblk0
  exact ((hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
    (hj.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hrest

theorem c0_epilogue_at_d58_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0xd58#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr,
      commProj tr = [.fifoPush 0 0#32] ++ c0EpiComm 0#32 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  let ops : List (Nat × MegaMiniOp × Nat) := [(0xd58, .fifoPushZero 0, 2)]
  let r0 := evalMegaBlock ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 1 0xd58 ops cert_epiP0 c0 im0 []
    hpc hnt hnp hld (by simp [ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0xd5a#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h2_0 : getSReg r0.1 .x2 = c0Sp := by
    simp only [r0, ops, evalMegaBlock, execMegaMini, getSReg_with_pc, hsp]
  have hrest := c0_epilogue_at_d5a_exec r0.1 im0 hpc0 hnt0 hnp0 hld h2_0
  refine ⟨_, ?_, (hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hrest⟩
  simp only [ops, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
    c0EpiComm, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append]

theorem c0_epilogue_at_d5e_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0xd5e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr,
      commProj tr = [.fifoPush 0 0#32] ++ c0EpiComm 1#32 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  have hw9 : isWritableSReg .x9 = true := by decide
  let r0 := evalMegaBlock c0EpiSet1Ops c0 im0 []
  have hblk0 := coreIoExec_of_megaBlock 0 2 0xd5e c0EpiSet1Ops cert_epiSet1 c0 im0 []
    hpc hnt hnp hld (by simp [c0EpiSet1Ops, MegaBlockPre, MegaMiniPre])
  dsimp only at hblk0
  have hpc0 : r0.1.pc = 0xd62#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hnt0 : r0.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnp0 : r0.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h2_0 : getSReg r0.1 .x2 = c0Sp := by
    simp only [r0, c0EpiSet1Ops, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw9, reduceCtorEq, ↓reduceIte, hsp]
  have h9_0 : getSReg r0.1 .x9 = 1#32 := by
    simp only [r0, c0EpiSet1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp, getSReg_with_pc,
      getSReg_setSReg_same _ hw9, c0d_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32]
  have hrest := c0_epilogue_at_d62_exec r0.1 im0 1#32 hpc0 hnt0 hnp0 hld h2_0 h9_0
  refine ⟨_, ?_, (hblk0.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans hrest⟩
  simp only [c0EpiSet1Ops, evalMegaBlock, execMegaMini, commProj, BioIoOp.isComm,
    c0EpiComm, ↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append]

private noncomputable def c0P2LwInfOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xcfa, .lw .x14 .x2 0x130, 4)]
private noncomputable def c0P2SqrOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd06, .imm .addi .x10 .x2 0x60, 2), (0xd08, .imm .addi .x11 .x2 0x40, 2)]
private noncomputable def c0P2FetchR2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd0c, .imm .addi .x10 .x2 0x80, 2), (0xd0e, .imm .addi .x11 .x0 2, 2)]
private noncomputable def c0P2SetRetryOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd12, .imm .addi .x13 .x0 1, 2), (0xd14, .sw .x13 .x2 0x12c, 4)]
private noncomputable def c0P2Mul1Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd18, .imm .addi .x10 .x2 0xa0, 2), (0xd1a, .imm .addi .x11 .x2 0x100, 2),
   (0xd1c, .imm .addi .x12 .x2 0x80, 2)]
private noncomputable def c0P2Mul2Ops : List (Nat × MegaMiniOp × Nat) :=
  [(0xd20, .imm .addi .x10 .x2 0xa0, 2), (0xd22, .imm .addi .x11 .x2 0xa0, 2),
   (0xd24, .imm .addi .x12 .x2 0x60, 2)]
private noncomputable def c0P2EqOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd28, .imm .addi .x10 .x2 0xa0, 2), (0xd2a, .bin .add .x11 .x0 .x2, 2)]
private noncomputable def c0P2LwRetryOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd30, .lw .x13 .x2 0x12c, 4)]
private noncomputable def c0P2AddNOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd36, .sw .x0 .x2 0x12c, 4), (0xd3a, .imm .addi .x10 .x2 0x100, 2),
   (0xd3c, .imm .addi .x11 .x2 0x100, 2), (0xd3e, .imm .auipc .x12 .x0 0, 4),
   (0xd42, .imm .addi .x12 .x12 154, 4)]
private noncomputable def c0P2FetchPOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd4a, .imm .addi .x10 .x2 0xc0, 2), (0xd4c, .imm .addi .x11 .x0 0, 2)]
private noncomputable def c0P2LtOps : List (Nat × MegaMiniOp × Nat) :=
  [(0xd50, .imm .addi .x10 .x2 0x100, 2), (0xd52, .imm .addi .x11 .x2 0xc0, 2)]

private theorem cert_p2LwInf : decodeMegaBlock 0 0xcfa 1 = some c0P2LwInfOps := by decide
private theorem cert_p2BrInf : checkBranchAt 0 0xcfe 1 .x14 .x0 90 2 = true := by decide
private theorem cert_p2IsZS :
    decodeMegaBlock 0 0xd00 1 = some [(0xd00, .imm .addi .x10 .x2 0x40, 2)] := by decide
private theorem cert_p2IsZJ : checkJalAt 0 0xd02 .x1 (c0RelI64 0x7c0 0xd02) 2 = true := by decide
private theorem cert_p2BrZ : checkBranchAt 0 0xd04 1 .x10 .x0 84 2 = true := by decide
private theorem cert_p2Sqr : decodeMegaBlock 0 0xd06 2 = some c0P2SqrOps := by decide
private theorem cert_p2SqrJ : checkJalAt 0 0xd0a .x1 (c0RelI64 0x940 0xd0a) 2 = true := by decide
private theorem cert_p2FetchR2 : decodeMegaBlock 0 0xd0c 2 = some c0P2FetchR2Ops := by decide
private theorem cert_p2FetchR2J : checkJalAt 0 0xd10 .x1 (c0RelI64 0x94c 0xd10) 2 = true :=
    by decide
private theorem cert_p2SetRetry : decodeMegaBlock 0 0xd12 2 = some c0P2SetRetryOps := by decide
private theorem cert_p2Mul1 : decodeMegaBlock 0 0xd18 3 = some c0P2Mul1Ops := by decide
private theorem cert_p2Mul1J : checkJalAt 0 0xd1e .x1 (c0RelI64 0x942 0xd1e) 2 = true := by decide
private theorem cert_p2Mul2 : decodeMegaBlock 0 0xd20 3 = some c0P2Mul2Ops := by decide
private theorem cert_p2Mul2J : checkJalAt 0 0xd26 .x1 (c0RelI64 0x942 0xd26) 2 = true := by decide
private theorem cert_p2Eq : decodeMegaBlock 0 0xd28 2 = some c0P2EqOps := by decide
private theorem cert_p2EqJ : checkJalAt 0 0xd2c .x1 (c0RelI64 0x7d4 0xd2c) 2 = true := by decide
private theorem cert_p2BrEq : checkBranchAt 0 0xd2e 1 .x10 .x0 48 2 = true := by decide
private theorem cert_p2LwRetry : decodeMegaBlock 0 0xd30 1 = some c0P2LwRetryOps := by decide
private theorem cert_p2BrRetry : checkBranchAt 0 0xd34 0 .x13 .x0 36 2 = true := by decide
private theorem cert_p2AddN : decodeMegaBlock 0 0xd36 5 = some c0P2AddNOps := by decide
private theorem cert_p2AddNJ : checkJalAt 0 0xd46 .x1 (c0RelI64 0x7f8 0xd46) 2 = true := by decide
private theorem cert_p2BrAdd : checkBranchAt 0 0xd48 1 .x10 .x0 16 2 = true := by decide
private theorem cert_p2FetchP : decodeMegaBlock 0 0xd4a 2 = some c0P2FetchPOps := by decide
private theorem cert_p2FetchPJ : checkJalAt 0 0xd4e .x1 (c0RelI64 0x94c 0xd4e) 2 = true := by decide
private theorem cert_p2Lt : decodeMegaBlock 0 0xd50 2 = some c0P2LtOps := by decide
private theorem cert_p2LtJ : checkJalAt 0 0xd54 .x1 (c0RelI64 0x7f0 0xd54) 2 = true := by decide
private theorem cert_p2BrLt : checkBranchAt 0 0xd56 1 .x10 .x0 (-62) 2 = true := by decide

private theorem c0Slot_read_of_agree_p0mul {im0 im1 : Imem} {d : Nat}
    (hag : ∀ idx : BitVec 10,
      (idx.toNat < (c0Sp.toNat - 64) / 4 ∨ c0Sp.toNat / 4 ≤ idx.toNat) →
      (idx.toNat < (c0Slot d).toNat / 4 ∨ (c0Slot d).toNat / 4 + 8 ≤ idx.toNat) →
      im1.readWord idx = im0.readWord idx)
    {k : Nat} (hk : k ≤ 8) (hd : d ≤ 8) (hne : k ≠ d) :
    readWords im1 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 := by
  have hkN := c0Slot_toNat hk
  have hdN := c0Slot_toNat hd
  have hspN : c0Sp.toNat = 3776 := by decide
  apply List.ext_getElem (by simp [readWords_length])
  intro i hi _
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by omega), readWords_getElem im0 _ 8 i hi (by omega)]
  have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]; omega
  exact hag _ (Or.inr (by omega)) (by omega)

private theorem c0_p2_cmp_step_exec (c0 : CSt) (im0 : Imem) (rCand x1 zsq rM rZ2 : L32)
    (hrL : rCand.length = 8) (hrLt : words32Nat rCand < p256)
    (hxL : x1.length = 8) (hzsqL : zsq.length = 8) (hzsqLt : words32Nat zsq < p256)
    (hrM : rM = natToWords32 8 (montMul (words32Nat rCand) (words32Nat constR2PWords)))
    (hrZ2 : rZ2 = natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq)))
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdZsq : readWords im0 (c0Slot 3) 8 = zsq)
    (hrdR2 : readWords im0 (c0Slot 4) 8 = constR2PWords)
    (hrdR : readWords im0 (c0Slot 8) 8 = rCand)
    (hpc : c0.pc = 0xd18#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr c1 im1,
      commProj tr = c0P0MulComm rCand constR2PWords ++ c0P0MulComm rM zsq ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = c1 ∧ im = im1 ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) ∧
      c1.pc = 0xd2e#32 ∧ c1.trapped = false ∧ c1.pendingWb = none ∧ MegaImemLoaded 0 im1 ∧
      getSReg c1 .x2 = c0Sp ∧
      getSReg c1 .x10 = (if rZ2 = x1 then 1#32 else 0#32) ∧
      readWords im1 (c0Slot 0) 8 = x1 ∧ readWords im1 (c0Slot 3) 8 = zsq ∧
      readWords im1 (c0Slot 4) 8 = constR2PWords ∧ readWords im1 (c0Slot 8) 8 = rCand ∧
      im1.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) =
        im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hR2L : constR2PWords.length = 8 := by decide
  have hR2Lt : words32Nat constR2PWords < p256 := by rw [words32Nat_constR2P]; decide
  -- 1. rM = c0_p0_mul(slot 5, slot 8, slot 4)
  obtain ⟨tr1s, c1s, hcm1s, hex1s, hpc1s, hnt1s, hnp1s, h1_1s, h2_1s, h10_1s, h11_1s, h12_1s⟩ :=
    c0_call_setup3_exec 0xd18 0xd1e 0x942 0xd20 5 8 4 3 2 c0P2Mul1Ops cert_p2Mul1
      (fun c im hpc hsp => by
        refine ⟨by simp [c0P2Mul1Ops, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [c0P2Mul1Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp,
          i64w (0xa0 : Int64) 0xa0#32, i64w (0x100 : Int64) 0x100#32,
          i64w (0x80 : Int64) 0x80#32] <;> decide)
      cert_p2Mul1J (by decide) (by decide) (by decide) c0 im0 hpc hnt hnp hld hsp
  obtain ⟨tr1m, c1, im1, hcm1m, hex1m, hpc1, hnt1, hnp1, hld1, hag1, hrdRM, _, hsp1⟩ :=
    c0_p0_mul_exec c1s im0 (c0Slot 5) (c0Slot 8) (c0Slot 4) 0xd20#32 rCand constR2PWords
      hrL hR2L hrLt hR2Lt hpc1s hnt1s hnp1s hld h2_1s h1_1s (by decide) h10_1s h11_1s h12_1s
      (by decide) (by decide) (by decide) (by decide) (by decide) hrdR (by decide)
      (by decide) (by decide) hrdR2 (by decide)
  have ⟨hrML, hrMLt⟩ := hrM ▸ c0d_natToWords_lt
    (montMul_lt (words32Nat rCand) (words32Nat constR2PWords))
  rw [← hrM] at hrdRM
  have hslot1 : ∀ k ≤ 8, k ≠ 5 → readWords im1 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 :=
    fun _ hk hne => c0Slot_read_of_agree_p0mul hag1 hk (by decide) hne
  have hrdZsq1 : readWords im1 (c0Slot 3) 8 = zsq := (hslot1 3 (by decide) (by decide)).trans hrdZsq
  -- 2. rZ2 = c0_p0_mul(slot 5, slot 5, slot 3)
  obtain ⟨tr2s, c2s, hcm2s, hex2s, hpc2s, hnt2s, hnp2s, h1_2s, h2_2s, h10_2s, h11_2s, h12_2s⟩ :=
    c0_call_setup3_exec 0xd20 0xd26 0x942 0xd28 5 5 3 3 2 c0P2Mul2Ops cert_p2Mul2
      (fun c im hpc hsp => by
        refine ⟨by simp [c0P2Mul2Ops, MegaBlockPre, MegaMiniPre], rfl,
          by rw [evalMegaBlock_pc, hpc]; decide, rfl, ?_, ?_, ?_, ?_⟩
        all_goals simp only [c0P2Mul2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, hsp,
          i64w (0xa0 : Int64) 0xa0#32, i64w (0x60 : Int64) 0x60#32] <;> decide)
      cert_p2Mul2J (by decide) (by decide) (by decide) c1 im1 hpc1 hnt1 hnp1 hld1 hsp1
  obtain ⟨tr2m, c2, im2, hcm2m, hex2m, hpc2, hnt2, hnp2, hld2, hag2, hrdRZ2, _, hsp2⟩ :=
    c0_p0_mul_exec c2s im1 (c0Slot 5) (c0Slot 5) (c0Slot 3) 0xd28#32 rM zsq
      hrML hzsqL hrMLt hzsqLt hpc2s hnt2s hnp2s hld1 h2_2s h1_2s (by decide) h10_2s h11_2s h12_2s
      (by decide) (by decide) (by decide) (by decide) (by decide) hrdRM (by decide)
      (by decide) (by decide) hrdZsq1 (by decide)
  have ⟨hrZ2L, _⟩ := hrZ2 ▸ c0d_natToWords_lt (montMul_lt (words32Nat rM) (words32Nat zsq))
  rw [← hrZ2] at hrdRZ2
  have hslot2 : ∀ k ≤ 8, k ≠ 5 → readWords im2 (c0Slot k) 8 = readWords im0 (c0Slot k) 8 :=
    fun k hk hne => (c0Slot_read_of_agree_p0mul hag2 hk (by decide) hne).trans (hslot1 k hk hne)
  have hrdX2 : readWords im2 (c0Slot 0) 8 = x1 := (hslot2 0 (by decide) (by decide)).trans hrdX
  -- 3. c0_eq8(slot 5 = rZ2, slot 0 = x1)
  let rE := evalMegaBlock c0P2EqOps c2 im2 []
  have hblkE := coreIoExec_of_megaBlock 0 2 0xd28 c0P2EqOps cert_p2Eq c2 im2 [] hpc2 hnt2 hnp2 hld2
    (by simp [c0P2EqOps, MegaBlockPre, MegaMiniPre])
  dsimp only at hblkE
  have hpcE : rE.1.pc = 0xd2c#32 := by rw [evalMegaBlock_pc, hpc2]; decide
  have hntE : rE.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt2
  have hnpE : rE.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp2
  have hjE := coreIoExec_jal_tgt 0 0xd2c .x1 (c0RelI64 0x7d4 0xd2c) 2 0x7d4#32 0xd2e#32
    cert_p2EqJ (by decide) (by decide) (by decide) rE.1 im2 hpcE hntE hnpE hld2
  let cJE := { setSReg rE.1 .x1 0xd2e#32 with pc := 0x7d4#32 }
  obtain ⟨trEq, cEq, hcmEq, hexEq, hpcEq, hntEq, hnpEq, h10Eq, hfrEq⟩ :=
    c0_eq8_exec cJE im2 (c0Slot 5) (c0Slot 0) 0xd2e#32 rZ2 x1 hrZ2L hxL
      (by decide) (by decide) hrdRZ2 (by decide) (by decide) hrdX2 rfl
      (by simp only [cJE, setSReg_trapped, hntE]) (by simp only [cJE, setSReg_pendingWb, hnpE]) hld2
      (by simp only [cJE, rE, c0P2EqOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11, getSReg_setSReg_same _ hw10,
        reduceCtorEq, ↓reduceIte, hsp2, i64w (0xa0 : Int64) 0xa0#32]; decide)
      (by simp only [cJE, rE, c0P2EqOps, evalMegaBlock, execMegaMini, evalMegaBinOp,
        getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_same _ hw11,
        reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, hsp2, BitVec.zero_add]; decide)
      (by simp only [cJE, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h2Eq : getSReg cEq .x2 = c0Sp := by
    rw [hfrEq .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [cJE, rE, c0P2EqOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      reduceCtorEq, ↓reduceIte, hsp2]
  have h12c : im2.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) =
      im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) := by
    rw [hag2 _ (Or.inr (by decide)) (Or.inr (by decide)),
      hag1 _ (Or.inr (by decide)) (Or.inr (by decide))]
  refine ⟨_, cEq, im2, ?_,
    (((((hex1s.trans (hex1m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      hex2s).trans (hex2m.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hjE.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexEq,
    hpcEq, hntEq, hnpEq, hld2, h2Eq, h10Eq, hrdX2,
    (hslot2 3 (by decide) (by decide)).trans hrdZsq,
    (hslot2 4 (by decide) (by decide)).trans hrdR2,
    (hslot2 8 (by decide) (by decide)).trans hrdR, h12c⟩
  simp only [commProj_append, hcm1s, hcm1m, hcm2s, hcm2m,
    c0_commProj_evalMegaBlock_free c0P2EqOps (by decide),
    show commProj [(0xd2c#32, .pure)] = [] from rfl, hcmEq, List.nil_append, List.append_nil,
    List.append_assoc]

private theorem c0_p2_retry_exec (c0 : CSt) (im0 : Imem) (r x1 zsq : L32)
    (hrL : r.length = 8) (hxL : x1.length = 8) (hzsqL : zsq.length = 8)
    (hzsqLt : words32Nat zsq < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1)
    (hrdZsq : readWords im0 (c0Slot 3) 8 = zsq)
    (hrdR2 : readWords im0 (c0Slot 4) 8 = constR2PWords)
    (hrdR : readWords im0 (c0Slot 8) 8 = r)
    (h12c : im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = 1#32)
    (hpc : c0.pc = 0xd30#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    let rPlusN := natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)
    let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
    let r2Z2 := natToWords32 8 (montMul (words32Nat r2M) (words32Nat zsq))
    let tail :=
      if words32Nat r + n256 ≥ 2 ^ 256 then
        [.fifoPush 0 0#32] ++ c0EpiComm 0#32
      else if words32Nat rPlusN < p256 then
        c0FetchComm 4#32 0#32 constPWords ++ c0P0MulComm rPlusN constR2PWords ++
          c0P0MulComm r2M zsq ++ [.fifoPush 0 0#32] ++
          c0EpiComm (if r2Z2 = x1 then 1#32 else 0#32)
      else
        c0FetchComm 4#32 0#32 constPWords ++ [.fifoPush 0 0#32] ++ c0EpiComm 0#32
    ∃ tr,
      commProj tr = tail ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  intro rPlusN r2M r2Z2 tail
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  let rLw := evalMegaBlock c0P2LwRetryOps c0 im0 []
  have hblkLw := coreIoExec_of_megaBlock 0 1 0xd30 c0P2LwRetryOps cert_p2LwRetry c0 im0 []
    hpc hnt hnp hld (by simp only [c0P2LwRetryOps, MegaBlockPre, MegaMiniPre, hsp,
      i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
  dsimp only at hblkLw
  have hpcLw : rLw.1.pc = 0xd34#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntLw : rLw.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpLw : rLw.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h13Lw : getSReg rLw.1 .x13 = 1#32 := by
    simp only [rLw, c0P2LwRetryOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw13, hsp, i64w (0x12c : Int64) 0x12c#32, h12c]
  have h2Lw : getSReg rLw.1 .x2 = c0Sp := by
    simp only [rLw, c0P2LwRetryOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hsp]
  have hbrRt := coreIoExec_branch_tgt 0 0xd34 0 .x13 .x0 36 2 0xd58#32 0xd36#32 cert_p2BrRetry
    (by decide) (by decide) (by decide) rLw.1 im0 hpcLw hntLw hnpLw hld
  have hcRtF : branchCond 0 (getSReg rLw.1 .x13) (getSReg rLw.1 .x0) = false := by
    rw [h13Lw, c0d_getSReg_x0]; rfl
  have hbrRt' : CoreIoExec 0 [(0xd34#32, .pure)] (fun c im => c = rLw.1 ∧ im = im0)
      (fun c im => c = { rLw.1 with pc := 0xd36#32 } ∧ im = im0 ∧ c.trapped = false ∧
        c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcRtF] using hbrRt
  let rAN := evalMegaBlock c0P2AddNOps { rLw.1 with pc := 0xd36#32 } im0 []
  have hblkAN := coreIoExec_of_megaBlock 0 5 0xd36 c0P2AddNOps cert_p2AddN
    { rLw.1 with pc := 0xd36#32 } im0 [] rfl hntLw hnpLw hld
    (by simp only [c0P2AddNOps, MegaBlockPre, MegaMiniPre, getSReg_with_pc, h2Lw,
      i64w (0x12c : Int64) 0x12c#32, h12cS, and_self])
  dsimp only at hblkAN
  let imZ0 := im0.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 0#32
  have himZ0 : rAN.2.1 = imZ0 := by
    simp only [rAN, c0P2AddNOps, evalMegaBlock, execMegaMini, getSReg_with_pc, h2Lw,
      c0d_getSReg_x0, i64w (0x12c : Int64) 0x12c#32, imZ0]
  have hagZ0 : imemAgreeOutside im0 imZ0 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldZ0 : MegaImemLoaded 0 imZ0 := megaImemLoaded_writeWord_stack hld h12cS
  have hpcAN : rAN.1.pc = 0xd46#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
  have hntAN : rAN.1.trapped = false := (evalMegaBlock_trapped ..).trans hntLw
  have hnpAN : rAN.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpLw
  have hjAN := coreIoExec_jal_tgt 0 0xd46 .x1 (c0RelI64 0x7f8 0xd46) 2 0x7f8#32 0xd48#32
    cert_p2AddNJ (by decide) (by decide) (by decide) rAN.1 imZ0 hpcAN hntAN hnpAN hldZ0
  let cJAN := { setSReg rAN.1 .x1 0xd48#32 with pc := 0x7f8#32 }
  have hrdRZ0 : readWords imZ0 (c0Slot 8) 8 = r :=
    (readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide) (Or.inl (by decide))).trans hrdR
  obtain ⟨trAdd, cAdd, imAdd, hcmAdd, hexAdd, hpcAdd, hntAdd, hnpAdd, hldAdd, hagAdd,
    hrdRN, h10Add, hfrAdd⟩ :=
    c0_add8_exec cJAN imZ0 (c0Slot 8) (c0Slot 8) 0x0dd8#32 0xd48#32 r constNWords
      hrL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdRZ0
      (by decide) (by decide) (c0_rodata_const_N hldZ0) (Or.inl rfl) (by decide) rfl
      (by simp only [cJAN, setSReg_trapped, hntAN]) (by simp only [cJAN, setSReg_pendingWb, hnpAN])
      hldZ0
      (by simp only [cJAN, rAN, c0P2AddNOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte,
        h2Lw, i64w (0x100 : Int64) 0x100#32]; decide)
      (by simp only [cJAN, rAN, c0P2AddNOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
        getSReg_setSReg_ite _ hw12, getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, h2Lw,
        i64w (0x100 : Int64) 0x100#32]; decide)
      (by simp only [cJAN, rAN, c0P2AddNOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
        getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw12,
        reduceCtorEq, ↓reduceIte, i64w (0 : Int64) 0#32, i64w (154 : Int64) 154#32]; decide)
      (by simp only [cJAN, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rw [words32Nat_constN] at hrdRN h10Add
  have h2Add : getSReg cAdd .x2 = c0Sp := by
    rw [hfrAdd .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp only [cJAN, rAN, c0P2AddNOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
      getSReg_setSReg_ite _ hw12, reduceCtorEq, ↓reduceIte, h2Lw]
  have hMidEx : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
      (fun c im => c = cAdd ∧ im = imAdd) :=
    ((((hblkLw.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hbrRt'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hblkAN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himZ0 ▸ h.2.1⟩))).trans
      (hjAN.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
      (hexAdd.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
  have hcmMid : commProj (((((evalMegaBlock c0P2LwRetryOps c0 im0 []).2.2.2 ++ [(0xd34#32,
    .pure)]) ++
      (evalMegaBlock c0P2AddNOps { rLw.1 with pc := 0xd36#32 } im0 []).2.2.2) ++
      [(0xd46#32, .pure)]) ++ trAdd) = [] := by
    simp only [commProj_append,
      c0_commProj_evalMegaBlock_free c0P2LwRetryOps (by decide),
      show commProj [(0xd34#32, .pure)] = [] from rfl,
      c0_commProj_evalMegaBlock_free c0P2AddNOps (by decide),
      show commProj [(0xd46#32, .pure)] = [] from rfl, hcmAdd, List.nil_append]
  have hbrAdd := coreIoExec_branch_tgt 0 0xd48 1 .x10 .x0 16 2 0xd58#32 0xd4a#32 cert_p2BrAdd
    (by decide) (by decide) (by decide) cAdd imAdd hpcAdd hntAdd hnpAdd hldAdd
  by_cases hOv : words32Nat r + n256 ≥ 2 ^ 256
  · have hcOvT : branchCond 1 (getSReg cAdd .x10) (getSReg cAdd .x0) = true := by
      rw [h10Add, ite_eq_left hOv, c0d_getSReg_x0]; rfl
    have hbrAdd' : CoreIoExec 0 [(0xd48#32, .pure)] (fun c im => c = cAdd ∧ im = imAdd)
        (fun c im => c = { cAdd with pc := 0xd58#32 } ∧ im = imAdd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcOvT] using hbrAdd
    obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cAdd with pc := 0xd58#32 } imAdd
      rfl hntAdd hnpAdd hldAdd (by rw [getSReg_with_pc]; exact h2Add)
    refine ⟨_, ?_, (hMidEx.trans (hbrAdd'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
      h.2.1⟩))).trans hexE⟩
    dsimp only [tail]; rw [ite_eq_left hOv]
    simp only [commProj_append, hcmMid, show commProj [(0xd48#32, .pure)] = [] from rfl,
      hcmE, List.nil_append]
  · have hcOvF : branchCond 1 (getSReg cAdd .x10) (getSReg cAdd .x0) = false := by
      rw [h10Add, ite_eq_right hOv, c0d_getSReg_x0]; rfl
    have hbrAdd' : CoreIoExec 0 [(0xd48#32, .pure)] (fun c im => c = cAdd ∧ im = imAdd)
        (fun c im => c = { cAdd with pc := 0xd4a#32 } ∧ im = imAdd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcOvF] using hbrAdd
    let rFP := evalMegaBlock c0P2FetchPOps { cAdd with pc := 0xd4a#32 } imAdd []
    have hblkFP := coreIoExec_of_megaBlock 0 2 0xd4a c0P2FetchPOps cert_p2FetchP
      { cAdd with pc := 0xd4a#32 } imAdd [] rfl hntAdd hnpAdd hldAdd
      (by simp [c0P2FetchPOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkFP
    have hpcFP : rFP.1.pc = 0xd4e#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
    have hntFP : rFP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntAdd
    have hnpFP : rFP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpAdd
    have hjFP := coreIoExec_jal_tgt 0 0xd4e .x1 (c0RelI64 0x94c 0xd4e) 2 0x94c#32 0xd50#32
      cert_p2FetchPJ (by decide) (by decide) (by decide) rFP.1 imAdd hpcFP hntFP hnpFP hldAdd
    let cJFP := { setSReg rFP.1 .x1 0xd50#32 with pc := 0x94c#32 }
    obtain ⟨trFP, cFP, imFP, hcmFP, hexFP, hpcFP', hntFP', hnpFP', hldFP, hagFP, hrdP, _, hspFP⟩ :=
      c0_fetch_const_exec cJFP imAdd (c0Slot 6) 0#32 0xd50#32 constPWords (by decide)
        (by decide) (by decide) (by decide) rfl
        (by simp only [cJFP, setSReg_trapped, hntFP]) (by simp only [cJFP, setSReg_pendingWb,
          hnpFP])
        hldAdd (by simp only [cJFP, rFP, c0P2FetchPOps, evalMegaBlock, execMegaMini,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_ite _ hw11, reduceCtorEq, ↓reduceIte, h2Add])
        (by simp only [cJFP, rFP, c0P2FetchPOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, h2Add,
          i64w (0xc0 : Int64) 0xc0#32]; decide)
        (by simp only [cJFP, rFP, c0P2FetchPOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11,
          reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add, i64w (0 : Int64) 0#32])
        (by simp only [cJFP, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have hrNL : rPlusN.length = 8 := natToWords32_length ..
    have hrdRNFP : readWords imFP (c0Slot 8) 8 = rPlusN :=
      (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans hrdRN
    let rLt := evalMegaBlock c0P2LtOps cFP imFP []
    have hblkLt := coreIoExec_of_megaBlock 0 2 0xd50 c0P2LtOps cert_p2Lt cFP imFP []
      hpcFP' hntFP' hnpFP' hldFP (by simp [c0P2LtOps, MegaBlockPre, MegaMiniPre])
    dsimp only at hblkLt
    have hpcLt : rLt.1.pc = 0xd54#32 := by rw [evalMegaBlock_pc, hpcFP']; decide
    have hntLt : rLt.1.trapped = false := (evalMegaBlock_trapped ..).trans hntFP'
    have hnpLt : rLt.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpFP'
    have hjLt := coreIoExec_jal_tgt 0 0xd54 .x1 (c0RelI64 0x7f0 0xd54) 2 0x7f0#32 0xd56#32
      cert_p2LtJ (by decide) (by decide) (by decide) rLt.1 imFP hpcLt hntLt hnpLt hldFP
    let cJLt := { setSReg rLt.1 .x1 0xd56#32 with pc := 0x7f0#32 }
    obtain ⟨trLt, cLt, imLt, hcmLt, hexLt, hpcLt', hntLt', hnpLt', hldLt, hagLt, h10Lt, hfrLt⟩ :=
      c0_lt8_exec cJLt imFP (c0Slot 8) (c0Slot 6) 0xd56#32 rPlusN constPWords hrNL (by decide)
        (by decide) (by decide) hrdRNFP (by decide) (by decide) hrdP (by decide) (by decide) rfl
        (by simp only [cJLt, setSReg_trapped, hntLt]) (by simp only [cJLt, setSReg_pendingWb,
          hnpLt])
        hldFP
        (by simp only [cJLt, rLt, c0P2LtOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
          reduceCtorEq, ↓reduceIte, hspFP])
        (by simp only [cJLt, rLt, c0P2LtOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
          getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspFP,
          i64w (0x100 : Int64) 0x100#32]; decide)
        (by simp only [cJLt, rLt, c0P2LtOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
          getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, hspFP,
          i64w (0xc0 : Int64) 0xc0#32]; decide)
        (by simp only [cJLt, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    rw [words32Nat_constP] at h10Lt
    have h2Lt : getSReg cLt .x2 = c0Sp := by
      rw [hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
        decide) (by decide)]
      simp only [cJLt, rLt, c0P2LtOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
        getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
        reduceCtorEq, ↓reduceIte, hspFP]
    have hLtEx : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
        (fun c im => c = cLt ∧ im = imLt) :=
      ((((((hMidEx.trans (hbrAdd'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkFP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjFP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexFP.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hblkLt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hjLt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexLt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
    have hcmLtAll : commProj ((((((((((((evalMegaBlock c0P2LwRetryOps c0 im0 []).2.2.2 ++
        [(0xd34#32, .pure)]) ++
        (evalMegaBlock c0P2AddNOps { rLw.1 with pc := 0xd36#32 } im0 []).2.2.2) ++
        [(0xd46#32, .pure)]) ++ trAdd) ++ [(0xd48#32, .pure)]) ++
        (evalMegaBlock c0P2FetchPOps { cAdd with pc := 0xd4a#32 } imAdd []).2.2.2) ++
        [(0xd4e#32, .pure)]) ++ trFP) ++ (evalMegaBlock c0P2LtOps cFP imFP []).2.2.2) ++
        [(0xd54#32, .pure)]) ++ trLt) = c0FetchComm 4#32 0#32 constPWords := by
      simp only [commProj_append, hcmMid, show commProj [(0xd48#32, .pure)] = [] from rfl,
        c0_commProj_evalMegaBlock_free c0P2FetchPOps (by decide),
        show commProj [(0xd4e#32, .pure)] = [] from rfl, hcmFP,
        c0_commProj_evalMegaBlock_free c0P2LtOps (by decide),
        show commProj [(0xd54#32, .pure)] = [] from rfl, hcmLt, List.nil_append, List.append_nil]
    have hbrLt := coreIoExec_branch_tgt 0 0xd56 1 .x10 .x0 (-62) 2 0xd18#32 0xd58#32
      cert_p2BrLt (by decide) (by decide) (by decide) cLt imLt hpcLt' hntLt' hnpLt' hldLt
    by_cases hLtP : words32Nat rPlusN < p256
    · have hcLtT : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = true := by
        rw [h10Lt, ite_eq_left hLtP, c0d_getSReg_x0]; rfl
      have hbrLt' : CoreIoExec 0 [(0xd56#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xd18#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcLtT] using hbrLt
      have hrdXLt : readWords imLt (c0Slot 0) 8 = x1 :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans
            ((readWords_eq_of_agreeOutside hagAdd (by decide) (by decide) (Or.inl (by
              decide))).trans
              ((readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide) (Or.inl (by
                decide))).trans hrdX)))
      have hrdZsqLt : readWords imLt (c0Slot 3) 8 = zsq :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans
            ((readWords_eq_of_agreeOutside hagAdd (by decide) (by decide) (Or.inl (by
              decide))).trans
              ((readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide) (Or.inl (by
                decide))).trans hrdZsq)))
      have hrdR2Lt : readWords imLt (c0Slot 4) 8 = constR2PWords :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans
            ((readWords_eq_of_agreeOutside hagAdd (by decide) (by decide) (Or.inl (by
              decide))).trans
              ((readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide) (Or.inl (by
                decide))).trans hrdR2)))
      have hrdRNLt : readWords imLt (c0Slot 8) 8 = rPlusN :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inr (by decide))).trans
          hrdRNFP
      have h12cLt : imLt.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) = 0#32 := by
        rw [hagLt _ (Or.inr (by decide)), hagFP _ (by decide) (Or.inr (by decide)),
          hagAdd _ (Or.inr (by decide))]
        exact WordMem.readWord_writeWord_same ..
      obtain ⟨r2M', hr2M'⟩ : ∃ x, natToWords32 8
        (montMul (words32Nat rPlusN) (words32Nat constR2PWords)) = x := ⟨_, rfl⟩
      obtain ⟨r2Z2', hr2Z2'⟩ : ∃ x,
        natToWords32 8 (montMul (words32Nat r2M') (words32Nat zsq)) = x := ⟨_, rfl⟩
      obtain ⟨trC2, cC2, imC2, hcmC2, hexC2, hpcC2, hntC2, hnpC2, hldC2, hspC2, h10C2,
        _, _, _, _, h12cC2⟩ :=
        c0_p2_cmp_step_exec { cLt with pc := 0xd18#32 } imLt rPlusN x1 zsq r2M' r2Z2' hrNL hLtP
          hxL hzsqL hzsqLt hr2M'.symm hr2Z2'.symm hrdXLt hrdZsqLt hrdR2Lt hrdRNLt rfl hntLt' hnpLt'
            hldLt
          (by rw [getSReg_with_pc]; exact h2Lt)
      have hbrE2 := coreIoExec_branch_tgt 0 0xd2e 1 .x10 .x0 48 2 0xd5e#32 0xd30#32 cert_p2BrEq
        (by decide) (by decide) (by decide) cC2 imC2 hpcC2 hntC2 hnpC2 hldC2
      by_cases hEq2 : r2Z2' = x1
      · have hc2T : branchCond 1 (getSReg cC2 .x10) (getSReg cC2 .x0) = true := by
          rw [h10C2, ite_eq_left hEq2, c0d_getSReg_x0]; rfl
        have hbrE2' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC2 ∧ im = imC2)
            (fun c im => c = { cC2 with pc := 0xd5e#32 } ∧ im = imC2 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hc2T] using hbrE2
        obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d5e_exec { cC2 with pc := 0xd5e#32 } imC2
          rfl hntC2 hnpC2 hldC2 (by rw [getSReg_with_pc]; exact hspC2)
        refine ⟨_, ?_, (((hLtEx.trans (hbrLt'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
          h.2.1⟩))).trans
          (hexC2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbrE2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexE⟩
        have hEq2' : r2Z2 = x1 := by rwa [show r2Z2 = r2Z2' from by rw [← hr2Z2', ← hr2M']]
        dsimp only [tail]; rw [ite_eq_right hOv, ite_eq_left hLtP, ite_eq_left hEq2']
        rw [commProj_append, commProj_append, commProj_append, commProj_append, hcmLtAll]
        simp only [show commProj [(0xd56#32, .pure)] = [] from rfl,
          hcmC2, show commProj [(0xd2e#32, .pure)] = [] from rfl, hcmE,
          List.append_nil, List.append_assoc, ← hr2M']; rfl
      · have hc2F : branchCond 1 (getSReg cC2 .x10) (getSReg cC2 .x0) = false := by
          rw [h10C2, ite_eq_right hEq2, c0d_getSReg_x0]; rfl
        have hbrE2' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC2 ∧ im = imC2)
            (fun c im => c = { cC2 with pc := 0xd30#32 } ∧ im = imC2 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hc2F] using hbrE2
        let rLw2 := evalMegaBlock c0P2LwRetryOps { cC2 with pc := 0xd30#32 } imC2 []
        have hblkLw2 := coreIoExec_of_megaBlock 0 1 0xd30 c0P2LwRetryOps cert_p2LwRetry
          { cC2 with pc := 0xd30#32 } imC2 [] rfl hntC2 hnpC2 hldC2
          (by simp only [c0P2LwRetryOps, MegaBlockPre, MegaMiniPre, getSReg_with_pc, hspC2,
            i64w (0x12c : Int64) 0x12c#32, h12cL, and_self])
        dsimp only at hblkLw2
        have hpcLw2 : rLw2.1.pc = 0xd34#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
        have hntLw2 : rLw2.1.trapped = false := (evalMegaBlock_trapped ..).trans hntC2
        have hnpLw2 : rLw2.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpC2
        have h13Lw2 : getSReg rLw2.1 .x13 = 0#32 := by
          simp only [rLw2, c0P2LwRetryOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_same _ hw13, hspC2, i64w (0x12c : Int64) 0x12c#32, h12cC2, h12cLt]
        have h2Lw2 : getSReg rLw2.1 .x2 = c0Sp := by
          simp only [rLw2, c0P2LwRetryOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspC2]
        have hbrRt2 := coreIoExec_branch_tgt 0 0xd34 0 .x13 .x0 36 2 0xd58#32 0xd36#32
          cert_p2BrRetry (by decide) (by decide) (by decide) rLw2.1 imC2 hpcLw2 hntLw2 hnpLw2 hldC2
        have hcRt2T : branchCond 0 (getSReg rLw2.1 .x13) (getSReg rLw2.1 .x0) = true := by
          rw [h13Lw2, c0d_getSReg_x0]; rfl
        have hbrRt2' : CoreIoExec 0 [(0xd34#32, .pure)] (fun c im => c = rLw2.1 ∧ im = imC2)
            (fun c im => c = { rLw2.1 with pc := 0xd58#32 } ∧ im = imC2 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcRt2T] using hbrRt2
        obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { rLw2.1 with pc := 0xd58#32 } imC2
          rfl hntLw2 hnpLw2 hldC2 (by rw [getSReg_with_pc]; exact h2Lw2)
        refine ⟨_, ?_, (((((hLtEx.trans (hbrLt'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
          h.2.1⟩))).trans
          (hexC2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbrE2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hblkLw2.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbrRt2'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexE⟩
        have hEq2' : r2Z2 ≠ x1 := by rwa [show r2Z2 = r2Z2' from by rw [← hr2Z2', ← hr2M']]
        dsimp only [tail]; rw [ite_eq_right hOv, ite_eq_left hLtP, ite_eq_right hEq2']
        rw [commProj_append, commProj_append, commProj_append, commProj_append, commProj_append,
          commProj_append, hcmLtAll]
        simp only [show commProj [(0xd56#32, .pure)] = [] from rfl,
          hcmC2, show commProj [(0xd2e#32, .pure)] = [] from rfl,
          c0_commProj_evalMegaBlock_free c0P2LwRetryOps (by decide),
          show commProj [(0xd34#32, .pure)] = [] from rfl, hcmE,
          List.append_nil, List.append_assoc, ← hr2M']; rfl
    · have hcLtF : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = false := by
        rw [h10Lt, ite_eq_right hLtP, c0d_getSReg_x0]; rfl
      have hbrLt' : CoreIoExec 0 [(0xd56#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xd58#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcLtF] using hbrLt
      obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cLt with pc := 0xd58#32 } imLt
        rfl hntLt' hnpLt' hldLt (by rw [getSReg_with_pc]; exact h2Lt)
      refine ⟨_, ?_, (hLtEx.trans (hbrLt'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
        h.2.1⟩))).trans hexE⟩
      dsimp only [tail]; rw [ite_eq_right hOv, ite_eq_right hLtP]
      rw [commProj_append, commProj_append, hcmLtAll]
      simp only [show commProj [(0xd56#32, .pure)] = [] from rfl,
        hcmE, List.append_nil, List.append_assoc]

private theorem c0Phase2Spec_unfold (r x1 z1 zsq rM rZ2 : L32)
    (hz : words32Nat z1 ≠ 0)
    (hzsq : natToWords32 8 (montMul (words32Nat z1) (words32Nat z1)) = zsq)
    (hrM : natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords)) = rM)
    (hrZ2 : natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq)) = rZ2) :
    (c0Phase2Spec r x1 z1 false).1 =
      (c0P0MulComm z1 z1 ++ c0FetchComm 4#32 2#32 constR2PWords ++
       c0P0MulComm r constR2PWords ++ c0P0MulComm rM zsq) ++
      (if rZ2 = x1 then
        [.fifoPush 0 0#32] ++ c0EpiComm 1#32
      else
        let rPlusN := natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)
        let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
        let r2Z2 := natToWords32 8 (montMul (words32Nat r2M) (words32Nat zsq))
        if words32Nat r + n256 ≥ 2 ^ 256 then
          [.fifoPush 0 0#32] ++ c0EpiComm 0#32
        else if words32Nat rPlusN < p256 then
          c0FetchComm 4#32 0#32 constPWords ++ c0P0MulComm rPlusN constR2PWords ++
            c0P0MulComm r2M zsq ++ [.fifoPush 0 0#32] ++
            c0EpiComm (if r2Z2 = x1 then 1#32 else 0#32)
        else
          c0FetchComm 4#32 0#32 constPWords ++ [.fifoPush 0 0#32] ++ c0EpiComm 0#32) := by
  subst hzsq hrM hrZ2
  unfold c0Phase2Spec
  rw [ite_eq_right (by decide), ite_eq_right hz]
  dsimp only
  split
  · simp only [List.append_assoc]
  · split
    · simp only [List.append_assoc]
    · split
      · generalize natToWords32 8 (montMul (words32Nat (natToWords32 8 (montMul
          (words32Nat (natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)))
          (words32Nat constR2PWords))))
          (words32Nat (natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))))) = w
        split <;> simp only [List.append_assoc]
      · simp only [List.append_assoc]

theorem c0_phase2_exec (c0 : CSt) (im0 : Imem) (r x1 z1 : L32) (isInf : Bool)
    (hrL : r.length = 8) (hrLt : words32Nat r < n256)
    (hxL : x1.length = 8) (hzL : z1.length = 8) (hzLt : words32Nat z1 < p256)
    (hrdX : readWords im0 (c0Slot 0) 8 = x1) (hrdZ : readWords im0 (c0Slot 2) 8 = z1)
    (hrdR : readWords im0 (c0Slot 8) 8 = r)
    (hinfM : im0.readWord ((c0Sp + 0x130#32).extractLsb' 2 10) = if isInf then 1#32 else 0#32)
    (hpc : c0.pc = 0xcfa#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr,
      commProj tr = (c0Phase2Spec r x1 z1 isInf).1 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  have hw1 : isWritableSReg .x1 = true := by decide
  have hw10 : isWritableSReg .x10 = true := by decide
  have hw11 : isWritableSReg .x11 = true := by decide
  have hw12 : isWritableSReg .x12 = true := by decide
  have hw13 : isWritableSReg .x13 = true := by decide
  have hw14 : isWritableSReg .x14 = true := by decide
  have h130L : isLocalWordAddr (c0Sp + 0x130#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hrLtP : words32Nat r < p256 := Nat.lt_trans hrLt n256_lt_p256
  -- 0. lw a4, 0x130(sp); bnez a4, 0xd58
  let rI := evalMegaBlock c0P2LwInfOps c0 im0 []
  have hblkI := coreIoExec_of_megaBlock 0 1 0xcfa c0P2LwInfOps cert_p2LwInf c0 im0 []
    hpc hnt hnp hld (by simp only [c0P2LwInfOps, MegaBlockPre, MegaMiniPre, hsp,
      i64w (0x130 : Int64) 0x130#32, h130L, and_self])
  dsimp only at hblkI
  have hpcI : rI.1.pc = 0xcfe#32 := by rw [evalMegaBlock_pc, hpc]; decide
  have hntI : rI.1.trapped = false := (evalMegaBlock_trapped ..).trans hnt
  have hnpI : rI.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp
  have h2I : getSReg rI.1 .x2 = c0Sp := by
    simp only [rI, c0P2LwInfOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_ite _ hw14, reduceCtorEq, ↓reduceIte, hsp]
  have h14I : getSReg rI.1 .x14 = if isInf then 1#32 else 0#32 := by
    simp only [rI, c0P2LwInfOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
      getSReg_setSReg_same _ hw14, hsp, i64w (0x130 : Int64) 0x130#32, hinfM]
  have hbrI := coreIoExec_branch_tgt 0 0xcfe 1 .x14 .x0 90 2 0xd58#32 0xd00#32 cert_p2BrInf
    (by decide) (by decide) (by decide) rI.1 im0 hpcI hntI hnpI hld
  cases isInf with
  | true =>
    have hcT : branchCond 1 (getSReg rI.1 .x14) (getSReg rI.1 .x0) = true := by
      rw [h14I, c0d_getSReg_x0]; rfl
    have hbrI' : CoreIoExec 0 [(0xcfe#32, .pure)] (fun c im => c = rI.1 ∧ im = im0)
        (fun c im => c = { rI.1 with pc := 0xd58#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrI
    obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { rI.1 with pc := 0xd58#32 } im0
      rfl hntI hnpI hld (by rw [getSReg_with_pc]; exact h2I)
    refine ⟨_, ?_, ((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
      (hbrI'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexE⟩
    simp only [commProj_append,
      c0_commProj_evalMegaBlock_free c0P2LwInfOps (by decide),
      show commProj [(0xcfe#32, .pure)] = [] from rfl, hcmE, List.nil_append, c0Phase2Spec,
        ↓reduceIte]
  | false =>
    have hcF : branchCond 1 (getSReg rI.1 .x14) (getSReg rI.1 .x0) = false := by
      rw [h14I, c0d_getSReg_x0]; rfl
    have hbrI' : CoreIoExec 0 [(0xcfe#32, .pure)] (fun c im => c = rI.1 ∧ im = im0)
        (fun c im => c = { rI.1 with pc := 0xd00#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrI
    obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hspZ, h10Z⟩ :=
      c0_call_is_zero8_exec 0xd00 2 (by decide) (by decide) (.imm .addi .x10 .x2 0x40)
        cert_p2IsZS (fun c im hpc hsp => by
          refine ⟨by simp [MegaBlockPre, MegaMiniPre], ?_, rfl⟩
          simp only [evalMegaBlock, execMegaMini, evalMegaImmOp, hsp, hpc,
            i64w (0x40 : Int64) 0x40#32, show c0Sp + 0x40#32 = c0Slot 2 from by decide,
            show (0xd00#32 : W32) + 2#32 = 0xd02#32 from rfl])
        cert_p2IsZJ (by decide) (by decide) { rI.1 with pc := 0xd00#32 } im0 z1 hzL hrdZ
        rfl hntI hnpI hld (by rw [getSReg_with_pc]; exact h2I)
    have hbrZ := coreIoExec_branch_tgt 0 0xd04 1 .x10 .x0 84 2 0xd58#32 0xd06#32 cert_p2BrZ
      (by decide) (by decide) (by decide) cZ im0 hpcZ hntZ hnpZ hld
    by_cases hZz : words32Nat z1 = 0
    · have hcZT : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = true := by
        rw [h10Z, ite_eq_left hZz, c0d_getSReg_x0]; rfl
      have hbrZ' : CoreIoExec 0 [(0xd04#32, .pure)] (fun c im => c = cZ ∧ im = im0)
          (fun c im => c = { cZ with pc := 0xd58#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcZT] using hbrZ
      obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cZ with pc := 0xd58#32 } im0
        rfl hntZ hnpZ hld (by rw [getSReg_with_pc]; exact hspZ)
      refine ⟨_, ?_, ((((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
        (hbrI'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hexZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
        (hbrZ'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans hexE⟩
      simp only [commProj_append,
        c0_commProj_evalMegaBlock_free c0P2LwInfOps (by decide),
        show commProj [(0xcfe#32, .pure)] = [] from rfl, hcmZ,
        show commProj [(0xd04#32, .pure)] = [] from rfl, hcmE, List.nil_append, c0Phase2Spec,
        Bool.false_eq_true, ↓reduceIte, hZz]
    · have hcZF : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = false := by
        rw [h10Z, ite_eq_right hZz, c0d_getSReg_x0]; rfl
      have hbrZ' : CoreIoExec 0 [(0xd04#32, .pure)] (fun c im => c = cZ ∧ im = im0)
          (fun c im => c = { cZ with pc := 0xd06#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcZF] using hbrZ
      -- Sqr Z -> slot 3
      let rSq := evalMegaBlock c0P2SqrOps { cZ with pc := 0xd06#32 } im0 []
      have hblkSq := coreIoExec_of_megaBlock 0 2 0xd06 c0P2SqrOps cert_p2Sqr
        { cZ with pc := 0xd06#32 } im0 [] rfl hntZ hnpZ hld
        (by simp [c0P2SqrOps, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkSq
      have hpcSq : rSq.1.pc = 0xd0a#32 := by rw [evalMegaBlock_pc]; dsimp only; decide
      have hntSq : rSq.1.trapped = false := (evalMegaBlock_trapped ..).trans hntZ
      have hnpSq : rSq.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpZ
      have hjSq := coreIoExec_jal_tgt 0 0xd0a .x1 (c0RelI64 0x940 0xd0a) 2 0x940#32 0xd0c#32
        cert_p2SqrJ (by decide) (by decide) (by decide) rSq.1 im0 hpcSq hntSq hnpSq hld
      let cJSq := { setSReg rSq.1 .x1 0xd0c#32 with pc := 0x940#32 }
      obtain ⟨trSq, cSq, imSq, hcmSq, hexSq, hpcSq', hntSq', hnpSq', hldSq, hagSq, hrdZsq, _,
        hspSq⟩ :=
        c0_p0_sqr_exec cJSq im0 (c0Slot 3) (c0Slot 2) 0xd0c#32 z1 hzL hzLt rfl
          (by simp only [cJSq, setSReg_trapped, hntSq]) (by simp only [cJSq, setSReg_pendingWb,
            hnpSq])
          hld (by simp only [cJSq, rSq, c0P2SqrOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
            getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
            reduceCtorEq, ↓reduceIte, hspZ])
          (by simp only [cJSq, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          (by simp only [cJSq, rSq, c0P2SqrOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
            getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspZ,
            i64w (0x60 : Int64) 0x60#32]; decide)
          (by simp only [cJSq, rSq, c0P2SqrOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10,
            getSReg_setSReg_same _ hw11, reduceCtorEq, ↓reduceIte, hspZ,
            i64w (0x40 : Int64) 0x40#32]; decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) hrdZ (by decide)
      obtain ⟨zsq, hzsq⟩ : ∃ x, natToWords32 8 (montMul (words32Nat z1) (words32Nat z1)) = x :=
        ⟨_, rfl⟩
      have ⟨hzsqL, hzsqLt⟩ := hzsq ▸ c0d_natToWords_lt (montMul_lt (words32Nat z1) (words32Nat z1))
      rw [hzsq] at hrdZsq
      have hrdXSq : readWords imSq (c0Slot 0) 8 = x1 :=
        (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagSq).trans hrdX
      have hrdRSq : readWords imSq (c0Slot 8) 8 = r :=
        (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagSq).trans hrdR
      -- Fetch R2P -> slot 4
      let rF := evalMegaBlock c0P2FetchR2Ops cSq imSq []
      have hblkF := coreIoExec_of_megaBlock 0 2 0xd0c c0P2FetchR2Ops cert_p2FetchR2 cSq imSq []
        hpcSq' hntSq' hnpSq' hldSq (by simp [c0P2FetchR2Ops, MegaBlockPre, MegaMiniPre])
      dsimp only at hblkF
      have hpcF : rF.1.pc = 0xd10#32 := by rw [evalMegaBlock_pc, hpcSq']; decide
      have hntF : rF.1.trapped = false := (evalMegaBlock_trapped ..).trans hntSq'
      have hnpF : rF.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpSq'
      have hjF := coreIoExec_jal_tgt 0 0xd10 .x1 (c0RelI64 0x94c 0xd10) 2 0x94c#32 0xd12#32
        cert_p2FetchR2J (by decide) (by decide) (by decide) rF.1 imSq hpcF hntF hnpF hldSq
      let cJF := { setSReg rF.1 .x1 0xd12#32 with pc := 0x94c#32 }
      obtain ⟨trF, cF, imF, hcmF, hexF, hpcF', hntF', hnpF', hldF, hagF, hrdR2, _, hspF⟩ :=
        c0_fetch_const_exec cJF imSq (c0Slot 4) 2#32 0xd12#32 constR2PWords (by decide)
          (by decide) (by decide) (by decide) rfl
          (by simp only [cJF, setSReg_trapped, hntF]) (by simp only [cJF, setSReg_pendingWb, hnpF])
          hldSq (by simp only [cJF, rF, c0P2FetchR2Ops, evalMegaBlock, execMegaMini,
            getSReg_with_pc,
            getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw10, getSReg_setSReg_ite _ hw11,
            reduceCtorEq, ↓reduceIte, hspSq])
          (by simp only [cJF, rF, c0P2FetchR2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_ite _ hw11,
            getSReg_setSReg_same _ hw10, reduceCtorEq, ↓reduceIte, hspSq,
            i64w (0x80 : Int64) 0x80#32]; decide)
          (by simp only [cJF, rF, c0P2FetchR2Ops, evalMegaBlock, execMegaMini, evalMegaImmOp,
            getSReg_with_pc, getSReg_setSReg_ite _ hw1, getSReg_setSReg_same _ hw11,
            reduceCtorEq, ↓reduceIte, c0d_getSReg_x0, BitVec.zero_add, i64w (2 : Int64) 2#32])
          (by simp only [cJF, getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      -- Set retry := 1 at 0x12c(sp)
      let rRt := evalMegaBlock c0P2SetRetryOps cF imF []
      have hblkRt := coreIoExec_of_megaBlock 0 2 0xd12 c0P2SetRetryOps cert_p2SetRetry cF imF []
        hpcF' hntF' hnpF' hldF (by simp only [c0P2SetRetryOps, MegaBlockPre, MegaMiniPre,
          execMegaMini, getSReg_with_pc, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte,
          hspF, i64w (0x12c : Int64) 0x12c#32, h12cS, and_self])
      dsimp only at hblkRt
      let imRt := imF.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 1#32
      have himRt : rRt.2.1 = imRt := by
        simp only [rRt, c0P2SetRetryOps, evalMegaBlock, execMegaMini, evalMegaImmOp,
          getSReg_with_pc,
          getSReg_setSReg_same _ hw13, getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspF,
          c0d_getSReg_x0, BitVec.zero_add, i64w (1 : Int64) 1#32, i64w (0x12c : Int64) 0x12c#32,
            imRt]
      have hagRt : imemAgreeOutside imF imRt 1019 1020 :=
        imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
      have hldRt : MegaImemLoaded 0 imRt := megaImemLoaded_writeWord_stack hldF h12cS
      have hpcRt : rRt.1.pc = 0xd18#32 := by rw [evalMegaBlock_pc, hpcF']; decide
      have hntRt : rRt.1.trapped = false := (evalMegaBlock_trapped ..).trans hntF'
      have hnpRt : rRt.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpF'
      have hspRt : getSReg rRt.1 .x2 = c0Sp := by
        simp only [rRt, c0P2SetRetryOps, evalMegaBlock, execMegaMini, getSReg_with_pc,
          getSReg_setSReg_ite _ hw13, reduceCtorEq, ↓reduceIte, hspF]
      have hrdXRt : readWords imRt (c0Slot 0) 8 = x1 :=
        (readWords_eq_of_agreeOutside hagRt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagF).trans hrdXSq)
      have hrdZsqRt : readWords imRt (c0Slot 3) 8 = zsq :=
        (readWords_eq_of_agreeOutside hagRt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagF).trans hrdZsq)
      have hrdR2Rt : readWords imRt (c0Slot 4) 8 = constR2PWords :=
        (readWords_eq_of_agreeOutside hagRt (by decide) (by decide) (Or.inl (by decide))).trans
          hrdR2
      have hrdRRt : readWords imRt (c0Slot 8) 8 = r :=
        (readWords_eq_of_agreeOutside hagRt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagF).trans hrdRSq)
      -- Attempt 1: cmp(r)
      obtain ⟨rM', hrM'⟩ : ∃ x, natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords)) =
        x := ⟨_, rfl⟩
      obtain ⟨rZ2', hrZ2'⟩ : ∃ x, natToWords32 8 (montMul (words32Nat rM') (words32Nat zsq)) = x :=
        ⟨_, rfl⟩
      obtain ⟨trC1, cC1, imC1, hcmC1, hexC1, hpcC1, hntC1, hnpC1, hldC1, hspC1, h10C1,
        hrdXC1, hrdZsqC1, hrdR2C1, hrdRC1, h12cC1⟩ :=
        c0_p2_cmp_step_exec rRt.1 imRt r x1 zsq rM' rZ2' hrL hrLtP hxL hzsqL hzsqLt
          hrM'.symm hrZ2'.symm hrdXRt hrdZsqRt hrdR2Rt hrdRRt hpcRt hntRt hnpRt hldRt hspRt
      have hPreEx : CoreIoExec 0 _ (fun c im => c = c0 ∧ im = im0)
          (fun c im => c = cC1 ∧ im = imC1) :=
        ((((((((((hblkI.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)).trans
          (hbrI'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexZ.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hbrZ'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hblkSq.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjSq.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexSq.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hblkF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hjF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))).trans
          (hexF.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))) |>.trans
          (hblkRt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, himRt ▸ h.2.1⟩)) |>.trans
          (hexC1.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩))
      have hcmPre : commProj (((((((((((evalMegaBlock c0P2LwInfOps c0 im0 []).2.2.2 ++ [(0xcfe#32,
        .pure)]) ++
          trZ) ++ [(0xd04#32, .pure)]) ++
          (evalMegaBlock c0P2SqrOps { cZ with pc := 0xd06#32 } im0 []).2.2.2) ++
            [(0xd0a#32, .pure)]) ++
          trSq) ++ (evalMegaBlock c0P2FetchR2Ops cSq imSq []).2.2.2) ++ [(0xd10#32, .pure)]) ++
          trF) ++ (evalMegaBlock c0P2SetRetryOps cF imF []).2.2.2 ++ trC1) =
          c0P0MulComm z1 z1 ++ c0FetchComm 4#32 2#32 constR2PWords ++
          c0P0MulComm r constR2PWords ++ c0P0MulComm rM' zsq := by
        simp only [commProj_append,
          c0_commProj_evalMegaBlock_free c0P2LwInfOps (by decide),
          show commProj [(0xcfe#32, .pure)] = [] from rfl, hcmZ,
          show commProj [(0xd04#32, .pure)] = [] from rfl,
          c0_commProj_evalMegaBlock_free c0P2SqrOps (by decide),
          show commProj [(0xd0a#32, .pure)] = [] from rfl, hcmSq,
          c0_commProj_evalMegaBlock_free c0P2FetchR2Ops (by decide),
          show commProj [(0xd10#32, .pure)] = [] from rfl, hcmF,
          c0_commProj_evalMegaBlock_free c0P2SetRetryOps (by decide),
          hcmC1, List.nil_append, List.append_assoc]
      have hbrE1 := coreIoExec_branch_tgt 0 0xd2e 1 .x10 .x0 48 2 0xd5e#32 0xd30#32 cert_p2BrEq
        (by decide) (by decide) (by decide) cC1 imC1 hpcC1 hntC1 hnpC1 hldC1
      by_cases hEq1 : rZ2' = x1
      · have hcT : branchCond 1 (getSReg cC1 .x10) (getSReg cC1 .x0) = true := by
          rw [h10C1, ite_eq_left hEq1, c0d_getSReg_x0]; rfl
        have hbrE1' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC1 ∧ im = imC1)
            (fun c im => c = { cC1 with pc := 0xd5e#32 } ∧ im = imC1 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrE1
        obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d5e_exec { cC1 with pc := 0xd5e#32 } imC1
          rfl hntC1 hnpC1 hldC1 (by rw [getSReg_with_pc]; exact hspC1)
        refine ⟨_, ?_, (hPreEx.trans (hbrE1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
          h.2.1⟩))).trans hexE⟩
        rw [c0Phase2Spec_unfold r x1 z1 zsq rM' rZ2' hZz hzsq hrM' hrZ2', ite_eq_left hEq1]
        rw [commProj_append, commProj_append, hcmPre, show commProj [(0xd2e#32,
          .pure)] = [] from rfl,
          hcmE, List.append_nil]
      · have hcF : branchCond 1 (getSReg cC1 .x10) (getSReg cC1 .x0) = false := by
          rw [h10C1, ite_eq_right hEq1, c0d_getSReg_x0]; rfl
        have hbrE1' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC1 ∧ im = imC1)
            (fun c im => c = { cC1 with pc := 0xd30#32 } ∧ im = imC1 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrE1
        obtain ⟨trRt, hcmRt, hexRt⟩ :=
          c0_p2_retry_exec { cC1 with pc := 0xd30#32 } imC1 r x1 zsq hrL hxL hzsqL hzsqLt
            hrdXC1 hrdZsqC1 hrdR2C1 hrdRC1
            (by rw [h12cC1]; exact WordMem.readWord_writeWord_same ..)
            rfl hntC1 hnpC1 hldC1 (by rw [getSReg_with_pc]; exact hspC1)
        refine ⟨_, ?_, (hPreEx.trans (hbrE1'.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1,
          h.2.1⟩))).trans hexRt⟩
        rw [c0Phase2Spec_unfold r x1 z1 zsq rM' rZ2' hZz hzsq hrM' hrZ2', ite_eq_right hEq1]
        rw [commProj_append, commProj_append, hcmPre, show commProj [(0xd2e#32,
          .pure)] = [] from rfl,
          hcmRt, List.append_nil]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
