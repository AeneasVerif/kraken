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
  have hkN := c0Slot_toNat (k := k) (by lia)
  have hdN := c0Slot_toNat (k := d) (by lia)
  refine List.ext_getElem (by simp [readWords_length]) fun i hi _ => ?_
  rw [readWords_length] at hi
  rw [readWords_getElem im1 _ 8 i hi (by lia), readWords_getElem im0 _ 8 i hi (by lia)]
  have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]
    lia
  exact hag _ (by lia) (by lia)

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
    · simp only [h15, ↓reduceIte]
      exact ⟨trivial, hag⟩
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
        · simp only [d, hd, ↓reduceIte] at hi ⊢
          exact hag i hi
      by_cases h0 : (hw.toNat / 4096) % 16 = 0
      · simp only [h0, ↓reduceIte]
        have hm2 : m ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩ = true := by
          have := hcov.1.2
          simp only [Bool.or_eq_true, beq_iff_eq] at this
          exact this.resolve_left (by lia)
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
            have := hcov.1.2
            simp only [Bool.or_eq_true, beq_iff_eq] at this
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
        dsimp only [setC0Slot]
        simp only [hne, ↓reduceIte]
      by_cases h0 : (hw.toNat / 4096) % 16 = 0
      · simp only [h0, ↓reduceIte]
        rw [ih hu.2, hstep]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : (hw.toNat / 4096) % 16 = 1
        · simp only [h1, ↓reduceIte]
          rw [ih hu.2, hstep]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (hw.toNat / 4096) % 16 = 2
          · simp only [h2, ↓reduceIte]
            rw [ih hu.2, hstep]
          · simp only [h2, ↓reduceIte]
            rw [ih hu.2, hstep]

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

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }
private theorem gr_x0 (c : CSt) : getSReg c .x0 = 0#32 := rfl
private theorem gr_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]
private theorem gr_ne (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true) (v : W32) (sz : Nat) :
    getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm (reg_bne_ne hne)) v]
private theorem gr_pc (c : CSt) (r : Reg) (sz : Nat) : getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r
private theorem pc_stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) :
    (stepC c rd v sz).pc = c.pc + w32 sz := by
      unfold stepC
      rfl
private theorem pc_stepPc (c : CSt) (sz : Nat) : (stepPc c sz).pc = c.pc + w32 sz := by
  unfold stepPc
  rfl
private theorem eval_cons {pc sz op rest c c1 im im1 pops pops1 io cF imF popsF trF}
    (he : execMegaMini op sz c im pops = (c1, im1, pops1, io))
    (h : evalMegaBlock rest c1 im1 pops1 = (cF, imF, popsF, trF)) :
    evalMegaBlock ((pc, op, sz) :: rest) c im pops = (cF, imF, popsF, (w32 pc, io) :: trF) := by
  unfold evalMegaBlock
  rw [he]
  dsimp only
  rw [h]
private abbrev EvBlk (ops : List (Nat × MegaMiniOp × Nat)) (c : CSt) (im imF : Imem)
  (cm : List BioIoOp)
    (P : CSt → Prop) : Prop :=
  ∃ cF trF, evalMegaBlock ops c im [] = (cF, imF, [], trF) ∧ commProj trF = cm ∧ P cF
private theorem ev_done {c : CSt} {im : Imem} {P : CSt → Prop} (hp : P c) :
    EvBlk [] c im im [] P := ⟨c, [], rfl, rfl, hp⟩
private theorem ev_bin {pc sz bop rd rs1 rs2 rest c im imF cm P v1 v2 v}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2)
    (hv : evalMegaBinOp bop v1 v2 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 h2 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_imm {pc sz iop rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : evalMegaImmOp c.pc iop v1 imm = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm iop rd rs1 imm, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst h1 hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_addi {pc sz rd rs1 imm rest c im imF cm P v1 v}
    (h1 : getSReg c rs1 = v1) (hv : v1 + imm.toBitVec.setWidth 32 = v := by rfl)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .imm .addi rd rs1 imm, sz) :: rest) c im imF cm P := ev_imm h1 hv hr
private theorem ev_lw {pc sz rd base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hr : EvBlk rest (stepC c rd v sz) im imF cm P) :
    EvBlk ((pc, .lw rd base ofs, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hofs hv
  unfold stepC at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_sw {pc sz rs2 base ofs ofs32 rest c im imF cm P bv v}
    (hb : getSReg c base = bv) (hv : getSReg c rs2 = v)
    (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hr : EvBlk rest (stepPc c sz) (im.writeWord ((bv + ofs32).extractLsb' 2 10) v) imF cm P) :
    EvBlk ((pc, .sw rs2 base ofs, sz) :: rest) c im imF cm P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  subst hb hv hofs
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, hcm, hp⟩
private theorem ev_pushZero {pc sz fid rest c im imF cm P}
    (hr : EvBlk rest (stepPc c sz) im imF cm P) :
    EvBlk ((pc, .fifoPushZero fid, sz) :: rest) c im imF (.fifoPush fid 0#32 :: cm) P := by
  obtain ⟨cF, trF, h, hcm, hp⟩ := hr
  unfold stepPc at h
  exact ⟨cF, _, eval_cons rfl h, by rw [← hcm]; rfl, hp⟩
private theorem run_blk {n pc ops c im imF cm P}
    (hcert : decodeMegaBlock 0 pc n = some ops) (hpc : c.pc = w32 pc)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hld : MegaImemLoaded 0 im)
    (hpre : MegaBlockPre 0 ops c im []) (hev : EvBlk ops c im imF cm P) :
    ∃ cF trF, commProj trF = cm ∧
      CoreIoExec 0 trF (fun c' im' => c' = c ∧ im' = im)
        (fun c' im' => c' = cF ∧ im' = imF ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
          MegaImemLoaded 0 im') ∧
      cF.pc = w32 pc + w32 (blockBytes ops) ∧ cF.trapped = false ∧ cF.pendingWb = none ∧ P cF := by
  obtain ⟨cF, trF, hr, hcm, hp⟩ := hev
  have hblk := coreIoExec_of_megaBlock 0 n pc ops hcert c im [] hpc hnt hnp hld hpre
  have hpcF := evalMegaBlock_pc ops c im []
  have htrF := (evalMegaBlock_trapped ops c im []).trans hnt
  have hnpF := (evalMegaBlock_pendingWb ops c im []).trans hnp
  rw [hr] at hblk hpcF htrF hnpF
  rw [hpc] at hpcF
  exact ⟨cF, trF, hcm, hblk, hpcF, htrF, hnpF, hp⟩
private theorem ct {tr1 tr2 P Q'} {cM : CSt} {imM : Imem} {R : CSt → Imem → Prop}
    (h1 : CoreIoExec 0 tr1 P (fun c im => c = cM ∧ im = imM ∧ R c im))
    (h2 : CoreIoExec 0 tr2 (fun c im => c = cM ∧ im = imM) Q') :
    CoreIoExec 0 (tr1 ++ tr2) P Q' :=
  h1.trans (h2.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h))

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | exact gr_x0 _
    | apply (gr_pc _ _ _).trans
    | apply (gr_ne _ rfl _ _).trans
    | exact gr_same _ rfl _ _
    | assumption
    | rfl)

private theorem mk_setup3_ev (ops : List (Nat × MegaMiniOp × Nat)) {pc jalPc d s1 s2 : Nat}
    (hpcJ : w32 pc + w32 (blockBytes ops) = w32 jalPc)
    (hpre : ∀ c im, MegaBlockPre 0 ops c im [])
    (hev : ∀ c im, getSReg c .x2 = c0Sp →
      EvBlk ops c im im [] (fun cF => getSReg cF .x2 = c0Sp ∧ getSReg cF .x10 = c0Slot d ∧
        getSReg cF .x11 = c0Slot s1 ∧ getSReg cF .x12 = c0Slot s2)) :
    ∀ c im, c.pc = w32 pc → getSReg c .x2 = c0Sp →
      MegaBlockPre 0 ops c im [] ∧
      commProj (evalMegaBlock ops c im []).2.2.2 = [] ∧
      (evalMegaBlock ops c im []).1.pc = w32 jalPc ∧
      (evalMegaBlock ops c im []).2.1 = im ∧
      getSReg (evalMegaBlock ops c im []).1 .x2 = c0Sp ∧
      getSReg (evalMegaBlock ops c im []).1 .x10 = c0Slot d ∧
      getSReg (evalMegaBlock ops c im []).1 .x11 = c0Slot s1 ∧
      getSReg (evalMegaBlock ops c im []).1 .x12 = c0Slot s2 := by
  intro c im hpc hsp
  obtain ⟨cF, trF, hr, hcm, h2, h10, h11, h12⟩ := hev c im hsp
  have hpcF := evalMegaBlock_pc ops c im []
  rw [hr, hpc] at hpcF
  rw [hr]
  exact ⟨hpre c im, hcm, hpcF.trans hpcJ, rfl, h2, h10, h11, h12⟩

private theorem c0_epi_push_cyc_noWb (c : CSt) (sh : SSt)
    (hpc : c.pc = 0xd7a#32) (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hld : MegaImemLoaded 0 (sh.imems.get 0))
    (hnw : (sh.fifos.get 3).writable = false) (env : BioCoreEnv) :
    stepCore 0 c sh env = (c, sh, .blocked (.fifoFull 3)) := by
  have hhw : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = 0x89ae#16 := by
    rw [hpc, bioFetchHalf_mega 0 hld (by decide) (by decide)]
    decide
  have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = some {
        size := 2, instr := { op := .ADD .x19 .x0 .x11 },
        raddr1 := .x0, raddr2 := .x11, ren1 := true, ren2 := true, rd := some .x19 } := by
    rw [hhw]
    unfold bioDecode
    rfl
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
  have hloc128 : isLocalWordAddr (c0Sp + 0x128#32) := by refine ⟨?_, ?_⟩ <;> decide
  apply CoreIoExec.elim_x13
  intro v13
  let cv := setSReg c0 .x13 v13
  have hclk := coreIoExec_readClk 0 0xd70 .x11 2 0xd72#32 cert_epiClk (by decide) cv im0
    (by rw [setSReg_pc, hpc]) (by rw [setSReg_trapped, hnt]) (by rw [setSReg_pendingWb, hnp]) hld
  have hrest : CoreIoExec 0
      [(0xd72#32, .pure), (0xd76#32, .pure), (0xd78#32, .fifoPush 2 verdict),
       (0xd7a#32, .fifoPushAny 3), (0xd7c#32, .pure), (0xd7e#32, .halt)]
      (fun c im => ∃ v : W32, c = { setSReg cv .x11 v with pc := 0xd72#32 } ∧ im = im0 ∧
        c.trapped = false ∧ c.pendingWb = none ∧ MegaImemLoaded 0 im)
      (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
    apply CoreIoExec.exists_elim
    intro tEnd
    let c1 := { setSReg cv .x11 tEnd with pc := 0xd72#32 }
    have h2_1 : getSReg c1 .x2 = c0Sp := by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_setSReg_ne _ (by decide), hsp]
    have h9_1 : getSReg c1 .x9 = verdict := by
      rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), getSReg_setSReg_ne _ (by decide), h9]
    have hnt1 : c1.trapped = false := hnt
    have hnp1 : c1.pendingWb = none := hnp
    have hpreS : MegaBlockPre 0 c0EpiSubPushOps c1 im0 [] := by
      change isLocalWordAddr (getSReg c1 .x2 + (0x128 : Int64).toBitVec.setWidth 32) ∧ True ∧
        True ∧ True
      rw [h2_1, i64w 0x128 0x128#32]
      exact ⟨hloc128, trivial, trivial, trivial⟩
    have hblkS := coreIoExec_of_megaBlock 0 3 0xd72 c0EpiSubPushOps cert_epiSubPush c1 im0 []
      rfl hnt1 hnp1 hld hpreS
    have hevS : evalMegaBlock c0EpiSubPushOps c1 im0 [] =
        (stepPc (stepC (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4)
          .x11 (tEnd - im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 2) 2, im0, [],
         [(0xd72#32, .pure), (0xd76#32, .pure), (0xd78#32, .fifoPush 2 verdict)]) := by
      have h11_1 : getSReg c1 .x11 = tEnd := by
        rw [getSReg_with_pc, getSReg_setSReg_same _ (by decide)]
      have h9s : getSReg (stepC (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10))
          4) .x11 (tEnd - im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 2) .x9 = verdict := by
        sreg
      have hstep1 : execMegaMini (.lw .x12 .x2 0x128) 4 c1 im0 [] =
          (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4, im0, [], .pure) :=
            by
        unfold stepC
        dsimp only [execMegaMini]
        rw [h2_1, i64w 0x128 0x128#32]
      have hstep2 : execMegaMini (.bin .sub .x11 .x11 .x12) 2
          (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4) im0 [] =
          (stepC (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4)
            .x11 (tEnd - im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 2, im0, [], .pure) := by
        have h11' : getSReg (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4)
            .x11 = tEnd := by sreg
        have h12' : getSReg (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4)
            .x12 = im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10) := by sreg
        dsimp only [execMegaMini, evalMegaBinOp]
        rw [h11', h12']
        unfold stepC
        rfl
      have hstep3 : execMegaMini (.fifoPush 2 .x9) 2
          (stepC (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4)
            .x11 (tEnd - im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 2) im0 [] =
          (stepPc (stepC (stepC c1 .x12 (im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 4)
            .x11 (tEnd - im0.readWord ((c0Sp + 0x128#32).extractLsb' 2 10)) 2) 2, im0, [],
            .fifoPush 2 verdict) := by
        unfold stepPc
        dsimp only [execMegaMini]
        rw [h9s]
      exact eval_cons hstep1 (eval_cons hstep2 (eval_cons hstep3 rfl))
    let cS := (evalMegaBlock c0EpiSubPushOps c1 im0 []).1
    have hpcS : cS.pc = 0xd7a#32 := by
      rw [evalMegaBlock_pc]
      dsimp [c1]
      decide
    have hntS : cS.trapped = false := (evalMegaBlock_trapped ..).trans hnt1
    have hnpS : cS.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnp1
    have hblkS' : CoreIoExec 0 [(0xd72#32, .pure), (0xd76#32, .pure),
      (0xd78#32, .fifoPush 2 verdict)]
        (fun c im => c = c1 ∧ im = im0) (fun c im => c = cS ∧ im = im0) := by
      dsimp only [cS]
      rw [hevS] at hblkS ⊢
      exact hblkS.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.1, h.2.1⟩)
    let rP := evalMegaBlock c0EpiPushCycOps cS im0 []
    have hblkP := coreIoExec_of_megaBlock 0 1 0xd7a c0EpiPushCycOps cert_epiPushCyc cS im0 []
      hpcS hntS hnpS hld ⟨trivial, trivial⟩
    have hevP := eval_cons (pc := 0xd7a) (sz := 2) (op := .fifoPush 3 .x11) (rest := [])
      (c := cS) (im := im0) (pops := []) rfl rfl
    have hblkPAny : CoreIoExec 0 [(0xd7a#32, .fifoPushAny 3)]
        (fun c im => c = cS ∧ im = im0) (fun c im => c = rP.1 ∧ im = im0) := by
      dsimp only [c0EpiPushCycOps] at hblkP
      rw [hevP] at hblkP
      exact coreIoExec_fifoPush_to_any (hblkP.conseq (fun _ _ h => h)
          (fun _ _ h => ⟨h.1.trans (by dsimp only [rP, c0EpiPushCycOps]; rw [hevP]), h.2.1⟩))
        (fun c im sh ⟨hc, him0⟩ him hnw env =>
          hc ▸ c0_epi_push_cyc_noWb cS sh hpcS hntS hnpS ((him.trans him0) ▸ hld) hnw env)
    have hpcP : rP.1.pc = 0xd7c#32 := by
      rw [evalMegaBlock_pc, hpcS]
      decide
    have hntP : rP.1.trapped = false := (evalMegaBlock_trapped ..).trans hntS
    have hnpP : rP.1.pendingWb = none := (evalMegaBlock_pendingWb ..).trans hnpS
    let rSp := evalMegaBlock c0EpiSpOps rP.1 im0 []
    have hblkSp := coreIoExec_of_megaBlock 0 1 0xd7c c0EpiSpOps cert_epiSp rP.1 im0 []
      hpcP hntP hnpP hld ⟨trivial, trivial⟩
    have hevSp := eval_cons (pc := 0xd7c) (sz := 2) (op := .imm .addi .x2 .x2 0x140) (rest := [])
      (c := rP.1) (im := im0) (pops := []) rfl rfl
    have hblkSp' : CoreIoExec 0 [(0xd7c#32, .pure)]
        (fun c im => c = rP.1 ∧ im = im0) (fun c im => c = rSp.1 ∧ im = im0) := by
      dsimp only [c0EpiSpOps] at hblkSp
      rw [hevSp] at hblkSp
      exact hblkSp.conseq (fun _ _ h => h)
        (fun _ _ h => ⟨h.1.trans (by dsimp only [rSp, c0EpiSpOps]; rw [hevSp]), h.2.1⟩)
    have hpcSp : rSp.1.pc = 0xd7e#32 := by
      rw [evalMegaBlock_pc, hpcP]
      decide
    have hhalt := coreIoExec_halt 0 0xd7e cert_epiHalt rSp.1 im0 hpcSp
      ((evalMegaBlock_trapped ..).trans hntP) ((evalMegaBlock_pendingWb ..).trans hnpP) hld
    exact (((hblkS'.conseq (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)).trans hblkPAny).trans
      hblkSp').trans (hhalt.conseq (fun _ _ h => h) (fun _ _ h => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩))
  exact hclk.trans hrest

private theorem c0_epi_evWait_step (pc : Nat) (sz : Nat) (maskI : Int64) (mask32 : W32)
    (evPc nextPc : Nat)
    (hdec : decodeMegaBlock 0 pc 1 = some [(pc, .imm .addi .x27 .x0 maskI, sz)])
    (hev : checkEvWaitAt 0 evPc .x13 2 = true)
    (hpcEv : w32 pc + w32 sz = w32 evPc) (hpcNext : w32 evPc + 2#32 = w32 nextPc)
    (hmask : (0#32 : W32) + maskI.toBitVec.setWidth 32 = mask32) (hnz : mask32 ≠ 0#32)
    (c0 : CSt) (im0 : Imem) (verdict : W32)
    (hpc : c0.pc = w32 pc) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) (h9 : getSReg c0 .x9 = verdict) :
    ∃ c1,
      CoreIoExec 0 [(w32 pc, .pure), (w32 evPc, .evWait mask32)]
        (fun c im => (∃ v, c = setSReg c0 .x13 v) ∧ im = im0)
        (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) ∧
      c1.pc = w32 nextPc ∧ c1.trapped = false ∧ c1.pendingWb = none ∧
      getSReg c1 .x2 = c0Sp ∧ getSReg c1 .x9 = verdict := by
  have hblk := coreIoExec_of_megaBlock_x13 0 1 pc [(pc, .imm .addi .x27 .x0 maskI, sz)]
    hdec rfl c0 im0 [] hpc hnt hnp hld ⟨trivial, trivial⟩
  have he : evalMegaBlock [(pc, .imm .addi .x27 .x0 maskI, sz)] c0 im0 [] =
      (stepC c0 .x27 mask32 sz, im0, [], [(w32 pc, .pure)]) := by
    have h1 : execMegaMini (.imm .addi .x27 .x0 maskI) sz c0 im0 [] =
        (stepC c0 .x27 mask32 sz, im0, [], .pure) := by
      unfold stepC
      dsimp only [execMegaMini, evalMegaImmOp]
      rw [gr_x0, hmask]
    exact eval_cons h1 rfl
  let cS := stepC c0 .x27 mask32 sz
  rw [he] at hblk
  have hpcS : cS.pc = w32 evPc := by rw [pc_stepC, hpc, hpcEv]
  have hntS : cS.trapped = false := by
    unfold cS stepC
    exact hnt
  have hnpS : cS.pendingWb = none := by
    unfold cS stepC
    exact hnp
  have h27S : getSReg cS .x27 = mask32 := by sreg
  have h2S : getSReg cS .x2 = c0Sp := by sreg
  have h9S : getSReg cS .x9 = verdict := by sreg
  let c1 := { cS with pc := w32 nextPc }
  have hwait : CoreIoExec 0 [(w32 evPc, .evWait mask32)]
      (fun c im => (∃ v, c = setSReg cS .x13 v) ∧ im = im0)
      (fun c im => (∃ v, c = setSReg c1 .x13 v) ∧ im = im0) := by
    apply CoreIoExec.elim_x13
    intro v
    have h27v : (setSReg cS .x13 v).eventMask = mask32 := by
      change getSReg (setSReg cS .x13 v) .x27 = mask32
      rw [getSReg_setSReg_ne _ (by decide), h27S]
    have h1 := coreIoExec_evWait 0 evPc .x13 2 (w32 nextPc) hev hpcNext
      (setSReg cS .x13 v) im0 (by rw [setSReg_pc, hpcS]) (by rw [setSReg_trapped, hntS])
      (by rw [setSReg_pendingWb, hnpS]) hld (by rw [h27v]; exact hnz)
    rw [h27v] at h1
    exact h1.conseq (fun _ _ h => h) (fun _ _ ⟨v', hc, him, _⟩ => ⟨⟨v', by
      rw [hc]
      dsimp only [c1]
      simp only [setSReg]
      rw [regFile_set_x13_ow]⟩, him⟩)
  exact ⟨c1, hblk.trans hwait, rfl, hntS, hnpS, by rw [getSReg_with_pc]; exact h2S,
    by
      rw [getSReg_with_pc]
      exact h9S⟩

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
  obtain ⟨c1, h1, hpc1, hnt1, hnp1, h2_1, h9_1⟩ :=
    c0_epi_evWait_step 0xd62 2 8 8#32 0xd64 0xd66 cert_epiW1 cert_epiEv1 (by decide) (by decide)
      (by decide) (by decide) c0 im0 verdict hpc hnt hnp hld hsp h9
  obtain ⟨c2, h2, hpc2, hnt2, hnp2, h2_2, h9_2⟩ :=
    c0_epi_evWait_step 0xd66 2 16 16#32 0xd68 0xd6a cert_epiW2 cert_epiEv2 (by decide) (by decide)
      (by decide) (by decide) c1 im0 verdict hpc1 hnt1 hnp1 hld h2_1 h9_1
  obtain ⟨c3, h3, hpc3, hnt3, hnp3, h2_3, h9_3⟩ :=
    c0_epi_evWait_step 0xd6a 4 32 32#32 0xd6e 0xd70 cert_epiW3 cert_epiEv3 (by decide) (by decide)
      (by decide) (by decide) c2 im0 verdict hpc2 hnt2 hnp2 hld h2_2 h9_2
  have htail := c0_epilogue_at_d70_exec c3 im0 verdict hpc3 hnt3 hnp3 hld h2_3 h9_3
  exact (((h1.conseq (fun _ _ h => ⟨⟨getSReg c0 .x13, by rw [h.1]; cases c0; rfl⟩, h.2⟩)
    (fun _ _ h => h)).trans h2).trans h3).trans htail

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
  have hblk0 := coreIoExec_of_megaBlock 0 1 0xd5a c0EpiSet0Ops cert_epiSet0 c0 im0 []
    hpc hnt hnp hld ⟨trivial, trivial⟩
  have he : evalMegaBlock c0EpiSet0Ops c0 im0 [] =
      (stepC c0 .x9 0#32 2, im0, [], [(0xd5a#32, .pure)]) := by
    have h1 : execMegaMini (.imm .addi .x9 .x0 0) 2 c0 im0 [] =
      (stepC c0 .x9 0#32 2, im0, [], .pure) := by
      unfold stepC
      rfl
    exact eval_cons h1 rfl
  let cS := stepC c0 .x9 0#32 2
  rw [he] at hblk0
  have hpcS : cS.pc = 0xd5c#32 := by
    rw [pc_stepC, hpc]
    decide
  have hntS : cS.trapped = false := by
    unfold cS stepC
    exact hnt
  have hnpS : cS.pendingWb = none := by
    unfold cS stepC
    exact hnp
  have hj := coreIoExec_jal_tgt 0 0xd5c .x0 (c0RelI64 0xd62 0xd5c) 2 0xd62#32 0xd5e#32
    cert_epiJ0 (by decide) (by decide) (by decide) cS im0 hpcS hntS hnpS hld
  have hrest := c0_epilogue_at_d62_exec { cS with pc := 0xd62#32 } im0 0#32 rfl hntS hnpS hld
    (by rw [getSReg_with_pc]; sreg) (by rw [getSReg_with_pc]; sreg)
  exact ct (ct hblk0 hj) hrest

theorem c0_epilogue_at_d58_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0xd58#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr,
      commProj tr = [.fifoPush 0 0#32] ++ c0EpiComm 0#32 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  obtain ⟨c1, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h2_0⟩ :=
    run_blk cert_epiP0 hpc hnt hnp hld (P := fun c => getSReg c .x2 = c0Sp)
      ⟨trivial, trivial⟩ (ev_pushZero <| ev_done (by sreg))
  have hrest := c0_epilogue_at_d5a_exec c1 im0 (hpc0.trans (by decide)) hnt0 hnp0 hld h2_0
  exact ⟨_, by rw [commProj_append, hcm0]; rfl, ct hblk0 hrest⟩

theorem c0_epilogue_at_d5e_exec (c0 : CSt) (im0 : Imem)
    (hpc : c0.pc = 0xd5e#32) (hnt : c0.trapped = false) (hnp : c0.pendingWb = none)
    (hld : MegaImemLoaded 0 im0) (hsp : getSReg c0 .x2 = c0Sp) :
    ∃ tr,
      commProj tr = [.fifoPush 0 0#32] ++ c0EpiComm 1#32 ∧
      CoreIoExec 0 tr (fun c im => c = c0 ∧ im = im0)
        (fun c im => c.trapped = true ∧ c.pc = megaHaltPc 0 ∧ MegaImemLoaded 0 im) := by
  obtain ⟨c1, tr0, hcm0, hblk0, hpc0, hnt0, hnp0, h2_0, h9_0⟩ :=
    run_blk cert_epiSet1 hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x9 = 1#32)
      ⟨trivial, trivial, trivial⟩
      (ev_pushZero <| ev_addi (v := 1#32) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg⟩)
  have hrest := c0_epilogue_at_d62_exec c1 im0 1#32 (hpc0.trans (by decide)) hnt0 hnp0 hld h2_0 h9_0
  exact ⟨_, by rw [commProj_append, hcm0]; rfl, ct hblk0 hrest⟩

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
  rw [readWords_getElem im1 _ 8 i hi (by lia), readWords_getElem im0 _ 8 i hi (by lia)]
  have hidx : ((c0Slot k + w32 (4 * i)).extractLsb' 2 10).toNat = (c0Slot k).toNat / 4 + i := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_add,
      Nat.shiftRight_eq_div_pow]
    lia
  exact hag _ (Or.inr (by lia)) (by lia)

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
  have hR2L : constR2PWords.length = 8 := by decide
  have hR2Lt : words32Nat constR2PWords < p256 := by
    rw [words32Nat_constR2P]
    decide
  -- 1. rM = c0_p0_mul(slot 5, slot 8, slot 4)
  obtain ⟨tr1s, c1s, hcm1s, hex1s, hpc1s, hnt1s, hnp1s, h1_1s, h2_1s, h10_1s, h11_1s, h12_1s⟩ :=
    c0_call_setup3_exec 0xd18 0xd1e 0x942 0xd20 5 8 4 3 2 c0P2Mul1Ops cert_p2Mul1
      (mk_setup3_ev c0P2Mul1Ops (pc := 0xd18) (jalPc := 0xd1e) (d := 5) (s1 := 8) (s2 := 4)
        (by decide) (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩) fun c im hsp =>
          ev_addi (v := c0Slot 5) hsp (by decide) <|
          ev_addi (v := c0Slot 8) (by sreg) (by decide) <|
          ev_addi (v := c0Slot 4) (by sreg) (by decide) <|
          ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩)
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
      (mk_setup3_ev c0P2Mul2Ops (pc := 0xd20) (jalPc := 0xd26) (d := 5) (s1 := 5) (s2 := 3)
        (by decide) (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩) fun c im hsp =>
          ev_addi (v := c0Slot 5) hsp (by decide) <|
          ev_addi (v := c0Slot 5) (by sreg) (by decide) <|
          ev_addi (v := c0Slot 3) (by sreg) (by decide) <|
          ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩)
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
  obtain ⟨cE, trE, hcmE, hblkE, hpcE, hntE, hnpE, h2E, h10E, h11E⟩ :=
    run_blk cert_p2Eq hpc2 hnt2 hnp2 hld2
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 5 ∧ getSReg c .x11 = c0Slot 0)
      ⟨trivial, trivial, trivial⟩
      (ev_addi (v := c0Slot 5) hsp2 (by decide) <|
       ev_bin (v := c0Slot 0) (by sreg) (by sreg) (BitVec.zero_add _) <|
       ev_done ⟨by sreg, by sreg, by sreg⟩)
  have hjE := coreIoExec_jal_tgt 0 0xd2c .x1 (c0RelI64 0x7d4 0xd2c) 2 0x7d4#32 0xd2e#32
    cert_p2EqJ (by decide) (by decide) (by decide) cE im2 (hpcE.trans (by decide)) hntE hnpE hld2
  let cJE := { setSReg cE .x1 0xd2e#32 with pc := 0x7d4#32 }
  obtain ⟨trEq, cEq, hcmEq, hexEq, hpcEq, hntEq, hnpEq, h10Eq, hfrEq⟩ :=
    c0_eq8_exec cJE im2 (c0Slot 5) (c0Slot 0) 0xd2e#32 rZ2 x1 hrZ2L hxL
      (by decide) (by decide) hrdRZ2 (by decide) (by decide) hrdX2 rfl hntE hnpE hld2
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10E])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11E])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  have h2Eq : getSReg cEq .x2 = c0Sp := by
    rw [hfrEq .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2E]
  have h12c : im2.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) =
      im0.readWord ((c0Sp + 0x12c#32).extractLsb' 2 10) := by
    rw [hag2 _ (Or.inr (by decide)) (Or.inr (by decide)),
      hag1 _ (Or.inr (by decide)) (Or.inr (by decide))]
  refine ⟨_, cEq, im2, ?_,
    ct (ct (ct (ct (hex1s.trans hex1m) hex2s |>.trans hex2m) hblkE) hjE) hexEq,
    hpcEq, hntEq, hnpEq, hld2, h2Eq, h10Eq, hrdX2,
    (hslot2 3 (by decide) (by decide)).trans hrdZsq,
    (hslot2 4 (by decide) (by decide)).trans hrdR2,
    (hslot2 8 (by decide) (by decide)).trans hrdR, h12c⟩
  simp only [commProj_append, hcm1s, hcm1m, hcm2s, hcm2m, hcmE,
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
  have h12cL : isLocalWordAddr (c0Sp + 0x12c#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  obtain ⟨cLw, trLw, hcmLw, hblkLw, hpcLw, hntLw, hnpLw, h13Lw, h2Lw⟩ :=
    run_blk cert_p2LwRetry hpc hnt hnp hld
      (P := fun c => getSReg c .x13 = 1#32 ∧ getSReg c .x2 = c0Sp)
      (by change isLocalWordAddr (getSReg c0 .x2 + (0x12c : Int64).toBitVec.setWidth 32) ∧ True
          rw [hsp, i64w 0x12c 0x12c#32]
          exact ⟨h12cL, trivial⟩)
      (ev_lw hsp (i64w 0x12c 0x12c#32) h12c <| ev_done ⟨by sreg, by sreg⟩)
  have hbrRt := coreIoExec_branch_tgt 0 0xd34 0 .x13 .x0 36 2 0xd58#32 0xd36#32 cert_p2BrRetry
    (by decide) (by decide) (by decide) cLw im0 (hpcLw.trans (by decide)) hntLw hnpLw hld
  have hcRtF : branchCond 0 (getSReg cLw .x13) (getSReg cLw .x0) = false := by
    rw [h13Lw, gr_x0]
    rfl
  let cAN0 := { cLw with pc := 0xd36#32 }
  have hbrRt' : CoreIoExec 0 [(0xd34#32, .pure)] (fun c im => c = cLw ∧ im = im0)
      (fun c im => c = cAN0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
        MegaImemLoaded 0 im) := by simpa [hcRtF, cAN0] using hbrRt
  have h2AN0 : getSReg cAN0 .x2 = c0Sp := by
    rw [getSReg_with_pc]
    exact h2Lw
  let imZ0 := im0.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 0#32
  obtain ⟨cAN, trAN, hcmAN, hblkAN, hpcAN, hntAN, hnpAN, h2AN, h10AN, h11AN, h12AN⟩ :=
    run_blk cert_p2AddN (c := cAN0) rfl hntLw hnpLw hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 8 ∧
        getSReg c .x11 = c0Slot 8 ∧ getSReg c .x12 = 0x0dd8#32)
      (by change isMegaStackWordAddr 0 (getSReg cAN0 .x2 + (0x12c : Int64).toBitVec.setWidth 32) ∧
            True ∧ True ∧ True ∧ True ∧ True
          rw [h2AN0, i64w 0x12c 0x12c#32]
          exact ⟨h12cS, trivial, trivial, trivial, trivial, trivial⟩)
      (ev_sw h2AN0 (by sreg) (i64w 0x12c 0x12c#32) <|
       ev_addi (v := c0Slot 8) (by sreg) (by decide) <|
       ev_addi (v := c0Slot 8) (by sreg) (by decide) <|
       ev_imm (v := 0xd3e#32) (by sreg) (by
         change (stepC (stepC (stepPc cAN0 4) .x10 (c0Slot 8) 2) .x11 (c0Slot 8) 2).pc + _ = _
         rw [pc_stepC, pc_stepC, pc_stepPc]; change 0xd36#32 + 4#32 + 2#32 + 2#32 + _ =
           _; decide) <|
       ev_addi (v := 0x0dd8#32) (by sreg) (by decide) <|
       ev_done ⟨by sreg, by sreg, by sreg, by sreg⟩)
  have hagZ0 : imemAgreeOutside im0 imZ0 1019 1020 :=
    imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
  have hldZ0 : MegaImemLoaded 0 imZ0 := megaImemLoaded_writeWord_stack hld h12cS
  have hjAN := coreIoExec_jal_tgt 0 0xd46 .x1 (c0RelI64 0x7f8 0xd46) 2 0x7f8#32 0xd48#32
    cert_p2AddNJ (by decide) (by decide) (by decide) cAN imZ0 (hpcAN.trans (by decide)) hntAN hnpAN
      hldZ0
  let cJAN := { setSReg cAN .x1 0xd48#32 with pc := 0x7f8#32 }
  have hrdRZ0 : readWords imZ0 (c0Slot 8) 8 = r :=
    (readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide) (Or.inl (by decide))).trans hrdR
  obtain ⟨trAdd, cAdd, imAdd, hcmAdd, hexAdd, hpcAdd, hntAdd, hnpAdd, hldAdd, hagAdd,
    hrdRN, h10Add, hfrAdd⟩ :=
    c0_add8_exec cJAN imZ0 (c0Slot 8) (c0Slot 8) 0x0dd8#32 0xd48#32 r constNWords
      hrL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hrdRZ0
      (by decide) (by decide) (c0_rodata_const_N hldZ0) (Or.inl rfl) (by decide) rfl hntAN hnpAN
      hldZ0
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10AN])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11AN])
      (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h12AN])
      (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
  rw [words32Nat_constN] at hrdRN h10Add
  have h2Add : getSReg cAdd .x2 = c0Sp := by
    rw [hfrAdd .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2AN]
  have hMidEx := ct (ct (ct (ct hblkLw hbrRt') hblkAN) hjAN) hexAdd
  have hcmMid : commProj ((((trLw ++ [(0xd34#32, .pure)]) ++ trAN) ++ [(0xd46#32, .pure)]) ++
    trAdd) = [] := by
    simp only [commProj_append, hcmLw, hcmAN, hcmAdd,
      show commProj [(0xd34#32, .pure)] = [] from rfl,
      show commProj [(0xd46#32, .pure)] = [] from rfl, List.nil_append]
  have hbrAdd := coreIoExec_branch_tgt 0 0xd48 1 .x10 .x0 16 2 0xd58#32 0xd4a#32 cert_p2BrAdd
    (by decide) (by decide) (by decide) cAdd imAdd hpcAdd hntAdd hnpAdd hldAdd
  by_cases hOv : words32Nat r + n256 ≥ 2 ^ 256
  · have hcOvT : branchCond 1 (getSReg cAdd .x10) (getSReg cAdd .x0) = true := by
      rw [h10Add, ite_eq_left hOv, gr_x0]
      rfl
    have hbrAdd' : CoreIoExec 0 [(0xd48#32, .pure)] (fun c im => c = cAdd ∧ im = imAdd)
        (fun c im => c = { cAdd with pc := 0xd58#32 } ∧ im = imAdd ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcOvT] using hbrAdd
    obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cAdd with pc := 0xd58#32 } imAdd
      rfl hntAdd hnpAdd hldAdd (by rw [getSReg_with_pc]; exact h2Add)
    refine ⟨_, ?_, ct (ct hMidEx hbrAdd') hexE⟩
    dsimp only [tail]
    rw [ite_eq_left hOv]
    simp only [commProj_append, hcmMid, show commProj [(0xd48#32, .pure)] = [] from rfl,
      hcmE, List.nil_append]
  · have hcOvF : branchCond 1 (getSReg cAdd .x10) (getSReg cAdd .x0) = false := by
      rw [h10Add, ite_eq_right hOv, gr_x0]
      rfl
    let cFP0 := { cAdd with pc := 0xd4a#32 }
    have hbrAdd' : CoreIoExec 0 [(0xd48#32, .pure)] (fun c im => c = cAdd ∧ im = imAdd)
        (fun c im => c = cFP0 ∧ im = imAdd ∧ c.trapped = false ∧ c.pendingWb = none ∧
          MegaImemLoaded 0 im) := by simpa [hcOvF, cFP0] using hbrAdd
    have h2FP0 : getSReg cFP0 .x2 = c0Sp := by
      rw [getSReg_with_pc]
      exact h2Add
    obtain ⟨cFP1, trFPp, hcmFPp, hblkFP, hpcFP, hntFP, hnpFP, h2FP1, h10FP1, h11FP1⟩ :=
      run_blk cert_p2FetchP (c := cFP0) rfl hntAdd hnpAdd hldAdd
        (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 6 ∧ getSReg c .x11 = 0#32)
        ⟨trivial, trivial, trivial⟩
        (ev_addi (v := c0Slot 6) h2FP0 (by decide) <|
         ev_addi (v := 0#32) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg, by sreg⟩)
    have hjFP := coreIoExec_jal_tgt 0 0xd4e .x1 (c0RelI64 0x94c 0xd4e) 2 0x94c#32 0xd50#32
      cert_p2FetchPJ (by decide) (by decide) (by decide) cFP1 imAdd (hpcFP.trans (by decide))
      hntFP hnpFP hldAdd
    let cJFP := { setSReg cFP1 .x1 0xd50#32 with pc := 0x94c#32 }
    obtain ⟨trFP, cFP, imFP, hcmFP, hexFP, hpcFP', hntFP', hnpFP', hldFP, hagFP, hrdP, _, hspFP⟩ :=
      c0_fetch_const_exec cJFP imAdd (c0Slot 6) 0#32 0xd50#32 constPWords (by decide)
        (by decide) (by decide) (by decide) rfl hntFP hnpFP hldAdd
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2FP1])
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10FP1])
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11FP1])
        (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    have hrNL : rPlusN.length = 8 := natToWords32_length ..
    have hrdRNFP : readWords imFP (c0Slot 8) 8 = rPlusN :=
      (c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans hrdRN
    obtain ⟨cLt1, trLtp, hcmLtp, hblkLt, hpcLt, hntLt, hnpLt, h2Lt1, h10Lt1, h11Lt1⟩ :=
      run_blk cert_p2Lt hpcFP' hntFP' hnpFP' hldFP
        (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 8 ∧ getSReg c .x11 = c0Slot 6)
        ⟨trivial, trivial, trivial⟩
        (ev_addi (v := c0Slot 8) hspFP (by decide) <|
         ev_addi (v := c0Slot 6) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg, by sreg⟩)
    have hjLt := coreIoExec_jal_tgt 0 0xd54 .x1 (c0RelI64 0x7f0 0xd54) 2 0x7f0#32 0xd56#32
      cert_p2LtJ (by decide) (by decide) (by decide) cLt1 imFP (hpcLt.trans (by decide))
      hntLt hnpLt hldFP
    let cJLt := { setSReg cLt1 .x1 0xd56#32 with pc := 0x7f0#32 }
    obtain ⟨trLt, cLt, imLt, hcmLt, hexLt, hpcLt', hntLt', hnpLt', hldLt, hagLt, h10Lt, hfrLt⟩ :=
      c0_lt8_exec cJLt imFP (c0Slot 8) (c0Slot 6) 0xd56#32 rPlusN constPWords hrNL (by decide)
        (by decide) (by decide) hrdRNFP (by decide) (by decide) hrdP (by decide) (by decide) rfl
        hntLt hnpLt hldFP
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2Lt1])
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10Lt1])
        (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11Lt1])
        (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
    rw [words32Nat_constP] at h10Lt
    have h2Lt : getSReg cLt .x2 = c0Sp := by
      rw [hfrLt .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2Lt1]
    have hLtEx := ct (ct (ct (ct (ct (ct (ct hMidEx hbrAdd') hblkFP) hjFP) hexFP) hblkLt) hjLt)
      hexLt
    have hcmLtAll : commProj (((((((((((trLw ++ [(0xd34#32, .pure)]) ++ trAN) ++
        [(0xd46#32, .pure)]) ++ trAdd) ++ [(0xd48#32, .pure)]) ++ trFPp) ++
        [(0xd4e#32, .pure)]) ++ trFP) ++ trLtp) ++ [(0xd54#32, .pure)]) ++ trLt) =
        c0FetchComm 4#32 0#32 constPWords := by
      simp only [commProj_append, hcmMid, hcmFPp, hcmFP, hcmLtp, hcmLt,
        show commProj [(0xd48#32, .pure)] = [] from rfl,
        show commProj [(0xd4e#32, .pure)] = [] from rfl,
        show commProj [(0xd54#32, .pure)] = [] from rfl, List.nil_append, List.append_nil]
    have hbrLt := coreIoExec_branch_tgt 0 0xd56 1 .x10 .x0 (-62) 2 0xd18#32 0xd58#32
      cert_p2BrLt (by decide) (by decide) (by decide) cLt imLt hpcLt' hntLt' hnpLt' hldLt
    by_cases hLtP : words32Nat rPlusN < p256
    · have hcLtT : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = true := by
        rw [h10Lt, ite_eq_left hLtP, gr_x0]
        rfl
      have hbrLt' : CoreIoExec 0 [(0xd56#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xd18#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcLtT] using hbrLt
      have hrdXLt : readWords imLt (c0Slot 0) 8 = x1 :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans
            ((readWords_eq_of_agreeOutside hagAdd (by decide) (by decide)
              (Or.inl (by decide))).trans
              ((readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide)
                (Or.inl (by decide))).trans hrdX)))
      have hrdZsqLt : readWords imLt (c0Slot 3) 8 = zsq :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans
            ((readWords_eq_of_agreeOutside hagAdd (by decide) (by decide)
              (Or.inl (by decide))).trans
              ((readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide)
                (Or.inl (by decide))).trans hrdZsq)))
      have hrdR2Lt : readWords imLt (c0Slot 4) 8 = constR2PWords :=
        (readWords_eq_of_agreeOutside hagLt (by decide) (by decide) (Or.inl (by decide))).trans
          ((c0Slot_agree_fetch (by decide) (by decide) (by decide) hagFP).trans
            ((readWords_eq_of_agreeOutside hagAdd (by decide) (by decide)
              (Or.inl (by decide))).trans
              ((readWords_eq_of_agreeOutside hagZ0 (by decide) (by decide)
                (Or.inl (by decide))).trans hrdR2)))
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
          hldLt (by rw [getSReg_with_pc]; exact h2Lt)
      have hbrE2 := coreIoExec_branch_tgt 0 0xd2e 1 .x10 .x0 48 2 0xd5e#32 0xd30#32 cert_p2BrEq
        (by decide) (by decide) (by decide) cC2 imC2 hpcC2 hntC2 hnpC2 hldC2
      by_cases hEq2 : r2Z2' = x1
      · have hc2T : branchCond 1 (getSReg cC2 .x10) (getSReg cC2 .x0) = true := by
          rw [h10C2, ite_eq_left hEq2, gr_x0]
          rfl
        have hbrE2' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC2 ∧ im = imC2)
            (fun c im => c = { cC2 with pc := 0xd5e#32 } ∧ im = imC2 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hc2T] using hbrE2
        obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d5e_exec { cC2 with pc := 0xd5e#32 } imC2
          rfl hntC2 hnpC2 hldC2 (by rw [getSReg_with_pc]; exact hspC2)
        refine ⟨_, ?_, ct (ct (ct (ct hLtEx hbrLt') hexC2) hbrE2') hexE⟩
        have hEq2' : r2Z2 = x1 := by rwa [show r2Z2 = r2Z2' from by rw [← hr2Z2', ← hr2M']]
        dsimp only [tail]
        rw [ite_eq_right hOv, ite_eq_left hLtP, ite_eq_left hEq2']
        rw [commProj_append, commProj_append, commProj_append, commProj_append, hcmLtAll]
        simp only [show commProj [(0xd56#32, .pure)] = [] from rfl,
          hcmC2, show commProj [(0xd2e#32, .pure)] = [] from rfl, hcmE,
          List.append_nil, List.append_assoc, ← hr2M']
        rfl
      · have hc2F : branchCond 1 (getSReg cC2 .x10) (getSReg cC2 .x0) = false := by
          rw [h10C2, ite_eq_right hEq2, gr_x0]
          rfl
        let cLw2_0 := { cC2 with pc := 0xd30#32 }
        have hbrE2' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC2 ∧ im = imC2)
            (fun c im => c = cLw2_0 ∧ im = imC2 ∧ c.trapped = false ∧ c.pendingWb = none ∧
              MegaImemLoaded 0 im) := by simpa [hc2F, cLw2_0] using hbrE2
        have h2Lw2_0 : getSReg cLw2_0 .x2 = c0Sp := by
          rw [getSReg_with_pc]
          exact hspC2
        obtain ⟨cLw2, trLw2, hcmLw2, hblkLw2, hpcLw2, hntLw2, hnpLw2, h13Lw2, h2Lw2⟩ :=
          run_blk cert_p2LwRetry (c := cLw2_0) rfl hntC2 hnpC2 hldC2
            (P := fun c => getSReg c .x13 = 0#32 ∧ getSReg c .x2 = c0Sp)
            (by change isLocalWordAddr (getSReg cLw2_0 .x2 + (0x12c : Int64).toBitVec.setWidth 32) ∧
              True
                rw [h2Lw2_0, i64w 0x12c 0x12c#32]
                exact ⟨h12cL, trivial⟩)
            (ev_lw h2Lw2_0 (i64w 0x12c 0x12c#32) (h12cC2.trans h12cLt) <|
              ev_done ⟨by sreg, by sreg⟩)
        have hbrRt2 := coreIoExec_branch_tgt 0 0xd34 0 .x13 .x0 36 2 0xd58#32 0xd36#32
          cert_p2BrRetry (by decide) (by decide) (by decide) cLw2 imC2 (hpcLw2.trans (by decide))
          hntLw2 hnpLw2 hldC2
        have hcRt2T : branchCond 0 (getSReg cLw2 .x13) (getSReg cLw2 .x0) = true := by
          rw [h13Lw2, gr_x0]
          rfl
        have hbrRt2' : CoreIoExec 0 [(0xd34#32, .pure)] (fun c im => c = cLw2 ∧ im = imC2)
            (fun c im => c = { cLw2 with pc := 0xd58#32 } ∧ im = imC2 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcRt2T] using hbrRt2
        obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cLw2 with pc := 0xd58#32 } imC2
          rfl hntLw2 hnpLw2 hldC2 (by rw [getSReg_with_pc]; exact h2Lw2)
        refine ⟨_, ?_, ct (ct (ct (ct (ct (ct hLtEx hbrLt') hexC2) hbrE2') hblkLw2) hbrRt2') hexE⟩
        have hEq2' : r2Z2 ≠ x1 := by rwa [show r2Z2 = r2Z2' from by rw [← hr2Z2', ← hr2M']]
        dsimp only [tail]
        rw [ite_eq_right hOv, ite_eq_left hLtP, ite_eq_right hEq2']
        rw [commProj_append, commProj_append, commProj_append, commProj_append, commProj_append,
          commProj_append, hcmLtAll]
        simp only [show commProj [(0xd56#32, .pure)] = [] from rfl,
          hcmC2, show commProj [(0xd2e#32, .pure)] = [] from rfl, hcmLw2,
          show commProj [(0xd34#32, .pure)] = [] from rfl, hcmE,
          List.append_nil, List.append_assoc, ← hr2M']
        rfl
    · have hcLtF : branchCond 1 (getSReg cLt .x10) (getSReg cLt .x0) = false := by
        rw [h10Lt, ite_eq_right hLtP, gr_x0]
        rfl
      have hbrLt' : CoreIoExec 0 [(0xd56#32, .pure)] (fun c im => c = cLt ∧ im = imLt)
          (fun c im => c = { cLt with pc := 0xd58#32 } ∧ im = imLt ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcLtF] using hbrLt
      obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cLt with pc := 0xd58#32 } imLt
        rfl hntLt' hnpLt' hldLt (by rw [getSReg_with_pc]; exact h2Lt)
      refine ⟨_, ?_, ct (ct hLtEx hbrLt') hexE⟩
      dsimp only [tail]
      rw [ite_eq_right hOv, ite_eq_right hLtP]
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
  have h130L : isLocalWordAddr (c0Sp + 0x130#32) := by refine ⟨?_, ?_⟩ <;> decide
  have h12cS : isMegaStackWordAddr 0 (c0Sp + 0x12c#32) := by refine ⟨?_, ?_, ?_⟩ <;> decide
  have hrLtP : words32Nat r < p256 := Nat.lt_trans hrLt n256_lt_p256
  obtain ⟨cI, trI, hcmI, hblkI, hpcI, hntI, hnpI, h2I, h14I⟩ :=
    run_blk cert_p2LwInf hpc hnt hnp hld
      (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x14 = if isInf then 1#32 else 0#32)
      (by change isLocalWordAddr (getSReg c0 .x2 + (0x130 : Int64).toBitVec.setWidth 32) ∧ True
          rw [hsp, i64w 0x130 0x130#32]
          exact ⟨h130L, trivial⟩)
      (ev_lw hsp (i64w 0x130 0x130#32) hinfM <| ev_done ⟨by sreg, by sreg⟩)
  have hbrI := coreIoExec_branch_tgt 0 0xcfe 1 .x14 .x0 90 2 0xd58#32 0xd00#32 cert_p2BrInf
    (by decide) (by decide) (by decide) cI im0 (hpcI.trans (by decide)) hntI hnpI hld
  cases isInf with
  | true =>
    have hcT : branchCond 1 (getSReg cI .x14) (getSReg cI .x0) = true := by
      rw [h14I, gr_x0]
      rfl
    have hbrI' : CoreIoExec 0 [(0xcfe#32, .pure)] (fun c im => c = cI ∧ im = im0)
        (fun c im => c = { cI with pc := 0xd58#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrI
    obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cI with pc := 0xd58#32 } im0
      rfl hntI hnpI hld (by rw [getSReg_with_pc]; exact h2I)
    refine ⟨_, ?_, ct (ct hblkI hbrI') hexE⟩
    simp only [commProj_append, hcmI, show commProj [(0xcfe#32, .pure)] = [] from rfl,
      hcmE, List.nil_append, c0Phase2Spec, ↓reduceIte]
  | false =>
    have hcF : branchCond 1 (getSReg cI .x14) (getSReg cI .x0) = false := by
      rw [h14I, gr_x0]
      rfl
    have hbrI' : CoreIoExec 0 [(0xcfe#32, .pure)] (fun c im => c = cI ∧ im = im0)
        (fun c im => c = { cI with pc := 0xd00#32 } ∧ im = im0 ∧ c.trapped = false ∧
          c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrI
    obtain ⟨trZ, cZ, hcmZ, hexZ, hpcZ, hntZ, hnpZ, hspZ, h10Z⟩ :=
      c0_call_is_zero8_exec 0xd00 2 (by decide) (by decide) (.imm .addi .x10 .x2 0x40)
        cert_p2IsZS (fun c im hpc hsp => ⟨⟨trivial, trivial⟩,
          by
            have he := eval_cons (pc := 0xd00) (sz := 2) (op := .imm .addi .x10 .x2 0x40)
              (rest := []) (c := c) (im := im) (pops := []) rfl rfl
            rw [he]; change { setSReg c .x10 (getSReg c .x2 + (0x40 : Int64).toBitVec.setWidth 32)
              with pc := c.pc + 2#32 } = _
            rw [hsp, hpc, i64w 0x40 0x40#32]
            rfl, rfl⟩)
        cert_p2IsZJ (by decide) (by decide) { cI with pc := 0xd00#32 } im0 z1 hzL hrdZ
        rfl hntI hnpI hld (by rw [getSReg_with_pc]; exact h2I)
    have hbrZ := coreIoExec_branch_tgt 0 0xd04 1 .x10 .x0 84 2 0xd58#32 0xd06#32 cert_p2BrZ
      (by decide) (by decide) (by decide) cZ im0 hpcZ hntZ hnpZ hld
    by_cases hZz : words32Nat z1 = 0
    · have hcZT : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = true := by
        rw [h10Z, ite_eq_left hZz, gr_x0]
        rfl
      have hbrZ' : CoreIoExec 0 [(0xd04#32, .pure)] (fun c im => c = cZ ∧ im = im0)
          (fun c im => c = { cZ with pc := 0xd58#32 } ∧ im = im0 ∧ c.trapped = false ∧
            c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcZT] using hbrZ
      obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d58_exec { cZ with pc := 0xd58#32 } im0
        rfl hntZ hnpZ hld (by rw [getSReg_with_pc]; exact hspZ)
      refine ⟨_, ?_, ct (ct (ct (ct hblkI hbrI') hexZ) hbrZ') hexE⟩
      simp only [commProj_append, hcmI, show commProj [(0xcfe#32, .pure)] = [] from rfl, hcmZ,
        show commProj [(0xd04#32, .pure)] = [] from rfl, hcmE, List.nil_append, c0Phase2Spec,
        Bool.false_eq_true, ↓reduceIte, hZz]
    · have hcZF : branchCond 1 (getSReg cZ .x10) (getSReg cZ .x0) = false := by
        rw [h10Z, ite_eq_right hZz, gr_x0]
        rfl
      let cSq0 := { cZ with pc := 0xd06#32 }
      have hbrZ' : CoreIoExec 0 [(0xd04#32, .pure)] (fun c im => c = cZ ∧ im = im0)
          (fun c im => c = cSq0 ∧ im = im0 ∧ c.trapped = false ∧ c.pendingWb = none ∧
            MegaImemLoaded 0 im) := by simpa [hcZF, cSq0] using hbrZ
      have h2Sq0 : getSReg cSq0 .x2 = c0Sp := by
        rw [getSReg_with_pc]
        exact hspZ
      obtain ⟨cSq1, trSqp, hcmSqp, hblkSq, hpcSq, hntSq, hnpSq, h2Sq1, h10Sq1, h11Sq1⟩ :=
        run_blk cert_p2Sqr (c := cSq0) rfl hntZ hnpZ hld
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 3 ∧ getSReg c .x11 =
            c0Slot 2)
          ⟨trivial, trivial, trivial⟩
          (ev_addi (v := c0Slot 3) h2Sq0 (by decide) <|
           ev_addi (v := c0Slot 2) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg, by sreg⟩)
      have hjSq := coreIoExec_jal_tgt 0 0xd0a .x1 (c0RelI64 0x940 0xd0a) 2 0x940#32 0xd0c#32
        cert_p2SqrJ (by decide) (by decide) (by decide) cSq1 im0 (hpcSq.trans (by decide))
        hntSq hnpSq hld
      let cJSq := { setSReg cSq1 .x1 0xd0c#32 with pc := 0x940#32 }
      obtain ⟨trSq, cSq, imSq, hcmSq, hexSq, hpcSq', hntSq', hnpSq', hldSq, hagSq, hrdZsq, _,
        hspSq⟩ :=
        c0_p0_sqr_exec cJSq im0 (c0Slot 3) (c0Slot 2) 0xd0c#32 z1 hzL hzLt rfl hntSq hnpSq hld
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2Sq1])
          (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10Sq1])
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11Sq1])
          (by decide) (by decide) (by decide) (by decide) (by decide) hrdZ (by decide)
      obtain ⟨zsq, hzsq⟩ : ∃ x, natToWords32 8 (montMul (words32Nat z1) (words32Nat z1)) = x :=
        ⟨_, rfl⟩
      have ⟨hzsqL, hzsqLt⟩ := hzsq ▸ c0d_natToWords_lt (montMul_lt (words32Nat z1) (words32Nat z1))
      rw [hzsq] at hrdZsq
      have hrdXSq : readWords imSq (c0Slot 0) 8 = x1 :=
        (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagSq).trans hrdX
      have hrdRSq : readWords imSq (c0Slot 8) 8 = r :=
        (c0Slot_read_of_agree_mul (by decide) (by decide) (by decide) hagSq).trans hrdR
      obtain ⟨cF1, trFp, hcmFp, hblkF, hpcF, hntF, hnpF, h2F1, h10F1, h11F1⟩ :=
        run_blk cert_p2FetchR2 hpcSq' hntSq' hnpSq' hldSq
          (P := fun c => getSReg c .x2 = c0Sp ∧ getSReg c .x10 = c0Slot 4 ∧ getSReg c .x11 = 2#32)
          ⟨trivial, trivial, trivial⟩
          (ev_addi (v := c0Slot 4) hspSq (by decide) <|
           ev_addi (v := 2#32) (by sreg) (by decide) <| ev_done ⟨by sreg, by sreg, by sreg⟩)
      have hjF := coreIoExec_jal_tgt 0 0xd10 .x1 (c0RelI64 0x94c 0xd10) 2 0x94c#32 0xd12#32
        cert_p2FetchR2J (by decide) (by decide) (by decide) cF1 imSq (hpcF.trans (by decide))
        hntF hnpF hldSq
      let cJF := { setSReg cF1 .x1 0xd12#32 with pc := 0x94c#32 }
      obtain ⟨trF, cF, imF, hcmF, hexF, hpcF', hntF', hnpF', hldF, hagF, hrdR2, _, hspF⟩ :=
        c0_fetch_const_exec cJF imSq (c0Slot 4) 2#32 0xd12#32 constR2PWords (by decide)
          (by decide) (by decide) (by decide) rfl hntF hnpF hldSq
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h2F1])
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h10F1])
          (by rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), h11F1])
          (by rw [getSReg_with_pc, getSReg_setSReg_same _ hw1]) (by decide)
      let imRt := imF.writeWord ((c0Sp + 0x12c#32).extractLsb' 2 10) 1#32
      obtain ⟨cRt, trRt0, hcmRt0, hblkRt, hpcRt, hntRt, hnpRt, hspRt⟩ :=
        run_blk cert_p2SetRetry hpcF' hntF' hnpF' hldF (P := fun c => getSReg c .x2 = c0Sp)
          (by change True ∧ isMegaStackWordAddr 0 (getSReg _ .x2 +
                (0x12c : Int64).toBitVec.setWidth 32) ∧ True
              rw [getSReg_with_pc, getSReg_setSReg_ne _ (by decide), hspF, i64w 0x12c 0x12c#32]
              exact ⟨trivial, h12cS, trivial⟩)
          (ev_addi (v := 1#32) (by sreg) (by decide) <|
           ev_sw (by sreg) (by sreg) (i64w 0x12c 0x12c#32) <| ev_done (by sreg))
      have hagRt : imemAgreeOutside imF imRt 1019 1020 :=
        imemAgreeOutside_writeWord_addr (a := c0Sp + 0x12c#32) (by decide) (by decide) (by decide)
      have hldRt : MegaImemLoaded 0 imRt := megaImemLoaded_writeWord_stack hldF h12cS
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
      obtain ⟨rM', hrM'⟩ : ∃ x, natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords)) =
        x := ⟨_, rfl⟩
      obtain ⟨rZ2', hrZ2'⟩ : ∃ x, natToWords32 8 (montMul (words32Nat rM') (words32Nat zsq)) = x :=
        ⟨_, rfl⟩
      obtain ⟨trC1, cC1, imC1, hcmC1, hexC1, hpcC1, hntC1, hnpC1, hldC1, hspC1, h10C1,
        hrdXC1, hrdZsqC1, hrdR2C1, hrdRC1, h12cC1⟩ :=
        c0_p2_cmp_step_exec cRt imRt r x1 zsq rM' rZ2' hrL hrLtP hxL hzsqL hzsqLt
          hrM'.symm hrZ2'.symm hrdXRt hrdZsqRt hrdR2Rt hrdRRt (hpcRt.trans (by decide))
          hntRt hnpRt hldRt hspRt
      have hPreEx :=
        ct (ct (ct (ct (ct (ct (ct (ct (ct (ct (ct hblkI hbrI') hexZ) hbrZ') hblkSq) hjSq) hexSq)
          hblkF) hjF) hexF) hblkRt) hexC1
      have hcmPre : commProj (((((((((((trI ++ [(0xcfe#32, .pure)]) ++ trZ) ++
        [(0xd04#32, .pure)]) ++
          trSqp) ++ [(0xd0a#32, .pure)]) ++ trSq) ++ trFp) ++ [(0xd10#32, .pure)]) ++ trF) ++
          trRt0) ++ trC1) =
          c0P0MulComm z1 z1 ++ c0FetchComm 4#32 2#32 constR2PWords ++
          c0P0MulComm r constR2PWords ++ c0P0MulComm rM' zsq := by
        simp only [commProj_append, hcmI, hcmZ, hcmSqp, hcmSq, hcmFp, hcmF, hcmRt0, hcmC1,
          show commProj [(0xcfe#32, .pure)] = [] from rfl,
          show commProj [(0xd04#32, .pure)] = [] from rfl,
          show commProj [(0xd0a#32, .pure)] = [] from rfl,
          show commProj [(0xd10#32, .pure)] = [] from rfl, List.nil_append, List.append_assoc]
      have hbrE1 := coreIoExec_branch_tgt 0 0xd2e 1 .x10 .x0 48 2 0xd5e#32 0xd30#32 cert_p2BrEq
        (by decide) (by decide) (by decide) cC1 imC1 hpcC1 hntC1 hnpC1 hldC1
      by_cases hEq1 : rZ2' = x1
      · have hcT : branchCond 1 (getSReg cC1 .x10) (getSReg cC1 .x0) = true := by
          rw [h10C1, ite_eq_left hEq1, gr_x0]
          rfl
        have hbrE1' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC1 ∧ im = imC1)
            (fun c im => c = { cC1 with pc := 0xd5e#32 } ∧ im = imC1 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcT] using hbrE1
        obtain ⟨trE, hcmE, hexE⟩ := c0_epilogue_at_d5e_exec { cC1 with pc := 0xd5e#32 } imC1
          rfl hntC1 hnpC1 hldC1 (by rw [getSReg_with_pc]; exact hspC1)
        refine ⟨_, ?_, ct (ct hPreEx hbrE1') hexE⟩
        rw [c0Phase2Spec_unfold r x1 z1 zsq rM' rZ2' hZz hzsq hrM' hrZ2', ite_eq_left hEq1,
          commProj_append, commProj_append, hcmPre, show commProj [(0xd2e#32, .pure)] = [] from rfl,
          hcmE, List.append_nil]
      · have hcF : branchCond 1 (getSReg cC1 .x10) (getSReg cC1 .x0) = false := by
          rw [h10C1, ite_eq_right hEq1, gr_x0]
          rfl
        have hbrE1' : CoreIoExec 0 [(0xd2e#32, .pure)] (fun c im => c = cC1 ∧ im = imC1)
            (fun c im => c = { cC1 with pc := 0xd30#32 } ∧ im = imC1 ∧ c.trapped = false ∧
              c.pendingWb = none ∧ MegaImemLoaded 0 im) := by simpa [hcF] using hbrE1
        obtain ⟨trRt, hcmRt, hexRt⟩ :=
          c0_p2_retry_exec { cC1 with pc := 0xd30#32 } imC1 r x1 zsq hrL hxL hzsqL hzsqLt
            hrdXC1 hrdZsqC1 hrdR2C1 hrdRC1
            (by rw [h12cC1]; exact WordMem.readWord_writeWord_same ..)
            rfl hntC1 hnpC1 hldC1 (by rw [getSReg_with_pc]; exact hspC1)
        refine ⟨_, ?_, ct (ct hPreEx hbrE1') hexRt⟩
        rw [c0Phase2Spec_unfold r x1 z1 zsq rM' rZ2' hZz hzsq hrM' hrZ2', ite_eq_right hEq1,
          commProj_append, commProj_append, hcmPre, show commProj [(0xd2e#32, .pure)] = [] from rfl,
          hcmRt, List.append_nil]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
