/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Sim.FrontendQuartz
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Native Quartz Verified SerDes Canary Core (`Quartz.Sim.SerdesCanaryVerified`)

Phase 4 native Quartz (`Lean 4`, `<= std3`, `0` `sorry`, `0` warnings) specification and direct
machine-checked safety & `SimModule` trace-transfer proofs for the `SiGeLink` SerDes digital
canary core (`qSigelinkCanaryCore`):
1. **Synthesizable Quartz Core (`qSigelinkCanaryCore`):**
   - 31-bit ITU-T O.150 PRBS-31 LFSR (`x^31 + x^28 + 1`, non-zero reset seed `0x7FFF_FFFF`),
   - Saturating 32-bit BER error counter (`err_acc`, never wraps mod `2^32` back to `0`!),
   - Atomic `ber_latch` snapshot pair `(latched_err, latched_bits)` immune to multi-transfer
     SPI read tearing,
   - Clockless fail-safe `safe_kill` (immediately forcing `blk_en_mask = 0#6`,
     `dcc_en = 0#1`, `rf_ext_en = 0#1`, `tx_prbs_word = 0#32` with zero clock edges).
2. **Direct `QSeqModule` & `SimModule` Safety Theorems (`#assert_std3`):**
   - `qSigelinkCanaryCore_wf` & `sigelinkCanary_sim_checkWf`.
   - `sigelink_safe_kill_clockless`: proved directly on `qSigelinkCanaryCore.stepFn`!
   - `sigelink_err_acc_no_rollover`: proved directly on `qSigelinkCanaryCore.stepFn`!
   - `sigelink_ber_latch_coherent`: proved directly on `qSigelinkCanaryCore.stepFn`!
   - `sigelink_sim_safe_kill_at`: transfers `safe_kill` across `t` cycles of `SimModule.runTrace`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open LeanQbe.T.Examples.Quartz

@[expose] public section

/-- Input `QType` (`44` bits):
`(safe_kill : 1, (en : 1, (ber_clr : 1, (ber_latch_req : 1,
  (dcc_cfg : 1, (rf_ext_cfg : 1, (blk_cfg_mask : 6, rx_err_cnt : 32)))))))`. -/
def sigelinkInTy : QType :=
  .pair .bool (.pair .bool (.pair .bool (.pair .bool
    (.pair .bool (.pair .bool (.pair (.bits 6) (.bits 32)))))))

/-- State `QType` (`159` bits):
`(prbs_state : 31, (err_acc : 32, (bit_acc : 32, (latched_err : 32, latched_bits : 32))))`. -/
def sigelinkStateTy : QType :=
  .pair (.bits 31) (.pair (.bits 32) (.pair (.bits 32) (.pair (.bits 32) (.bits 32))))

/-- Output `QType` (`104` bits):
`(blk_en_mask : 6, (dcc_en : 1, (rf_ext_en : 1,
  (tx_prbs_word : 32, (latched_err : 32, latched_bits : 32)))))`. -/
def sigelinkOutTy : QType :=
  .pair (.bits 6) (.pair .bool (.pair .bool
    (.pair (.bits 32) (.pair (.bits 32) (.bits 32)))))

/-- Synthesizable native Quartz `QSeqModule` for `qSigelinkCanaryCore`. -/
def qSigelinkCanaryCore : QSeqModule sigelinkInTy sigelinkStateTy sigelinkOutTy where
  name := "tt_um_sigelink_canary_core"
  initState := .pair (.det 0x7fffffff#31)
    (.pair (.det 0#32) (.pair (.det 0#32) (.pair (.det 0#32) (.det 0#32))))
  step := fun _ _ => .retFn "sigelink_canary_step" "si" fun si => (quartz|
    let st := si.1
    let inp := si.2
    let prbsRaw := st.1
    let errAcc := st.2.1
    let bitAcc := st.2.2.1
    let latErr := st.2.2.2.1
    let latBits := st.2.2.2.2
    let safeKill := inp.1
    let en := inp.2.1
    let berClr := inp.2.2.1
    let latReq := inp.2.2.2.1
    let dccCfg := inp.2.2.2.2.1
    let rfCfg := inp.2.2.2.2.2.1
    let blkCfg := inp.2.2.2.2.2.2.1
    let rxErrCnt := inp.2.2.2.2.2.2.2
    let isZero := prbsRaw == 0#31
    let seed := if isZero then 0x7fffffff#31 else prbsRaw
    let fb := seed[30:30] ^^^ seed[27:27]
    let prbsSh := seed[29:0] ++ fb
    let prbsNext := if en then prbsSh else seed
    let rawErrSum := errAcc + rxErrCnt
    let errOverflow := rawErrSum < errAcc
    let errSat := if errOverflow then 0xffffffff#32 else rawErrSum
    let errNext := if berClr then 0#32 else (if en then errSat else errAcc)
    let rawBitSum := bitAcc + 32#32
    let bitOverflow := rawBitSum < bitAcc
    let bitSat := if bitOverflow then 0xffffffff#32 else rawBitSum
    let bitNext := if berClr then 0#32 else (if en then bitSat else bitAcc)
    let latErrNext := if berClr then 0#32 else (if latReq then errNext else latErr)
    let latBitsNext := if berClr then 0#32 else (if latReq then bitNext else latBits)
    let blkOut := if safeKill then 0#6 else blkCfg
    let dccOut := if safeKill then 0#1 else dccCfg
    let rfOut := if safeKill then 0#1 else rfCfg
    let txWord := if safeKill then 0#32 else (fb ++ seed)
    let stNext := (prbsNext, (errNext, (bitNext, (latErrNext, latBitsNext))))
    let outVal := (blkOut, (dccOut, (rfOut, (txWord, (latErr, latBits)))))
    (stNext, outVal))

end

public section

/-- `qSigelinkCanaryCore` is structurally well-formed. -/
theorem qSigelinkCanaryCore_wf : qSigelinkCanaryCore.Wf := by quartz_wf

/-- `simOfQSeq qSigelinkCanaryCore` passes `SimModule.checkWf`. -/
theorem sigelinkCanary_sim_checkWf : (simOfQSeq qSigelinkCanaryCore).checkWf = true :=
  simOfQSeq_checkWf qSigelinkCanaryCore qSigelinkCanaryCore_wf

/-- Saturating 32-bit unsigned addition never rolls over from non-zero `a` back to `0#32`. -/
theorem satAdd32_ne_zero {a b : BitVec 32} (ha : a ≠ 0#32) :
    (if a + b < a then 0xffffffff#32 else a + b) ≠ 0#32 := by
  by_cases hlt : a + b < a
  · simp only [hlt, ↓reduceIte]
    decide
  · simp only [hlt, ↓reduceIte]
    intro hsum
    have haPos : 0 < a.toNat := by
      cases Nat.eq_zero_or_pos a.toNat with
      | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) ha
      | inr hp => exact hp
    have hlt' : a + b < a := by
      rw [hsum]
      show (0#32 : BitVec 32).toNat < a.toNat
      exact haPos
    exact hlt hlt'

/-- **Clockless `safe_kill` Theorem (Direct on `qSigelinkCanaryCore.stepFn`):**
Whenever `safe_kill = 1#1`, `blk_en_mask = 0#6`, `dcc_en = 0#1`, `rf_ext_en = 0#1`, and
`tx_prbs_word = 0#32` immediately in **every** state `st` (zero clock edges required!). -/
theorem sigelink_safe_kill_clockless
    (st : sigelinkStateTy.interp)
    (en berClr latReq dccCfg rfCfg : BitVec 1) (blkCfg : BitVec 6) (rxErrCnt : BitVec 32) :
    let inp : sigelinkInTy.interp :=
      (1#1, (en, (berClr, (latReq, (dccCfg, (rfCfg, (blkCfg, rxErrCnt)))))))
    let out := (qSigelinkCanaryCore.stepFn st inp).2
    out.1 = 0#6 ∧ out.2.1 = 0#1 ∧ out.2.2.1 = 0#1 ∧ out.2.2.2.1 = 0#32 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **BER Accumulator Rollover-Safety Theorem (Direct on `qSigelinkCanaryCore.stepFn`):**
Once `err_acc ≠ 0#32` and `ber_clr = 0#1`, `st'.err_acc ≠ 0#32` for **all** `en` and
`rx_err_cnt` (saturates cleanly at `0xFFFF_FFFF#32`, never wrapping mod `2^32` to `0`). -/
theorem sigelink_err_acc_no_rollover
    (prbs : BitVec 31) (errAcc bitAcc latErr latBits : BitVec 32)
    (safeKill en latReq dccCfg rfCfg : BitVec 1) (blkCfg : BitVec 6) (rxErrCnt : BitVec 32)
    (herr : errAcc ≠ 0#32) :
    let st : sigelinkStateTy.interp := (prbs, (errAcc, (bitAcc, (latErr, latBits))))
    let inp : sigelinkInTy.interp :=
      (safeKill, (en, (0#1, (latReq, (dccCfg, (rfCfg, (blkCfg, rxErrCnt)))))))
    (qSigelinkCanaryCore.stepFn st inp).1.2.1 ≠ 0#32 := by
  have hEnCases : en = 0#1 ∨ en = 1#1 := by
    rcases en with ⟨⟨v, hv⟩⟩
    match v with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr rfl
  rcases hEnCases with rfl | rfl
  · exact herr
  · change (if (BitVec.ofBool (BitVec.ult (errAcc + rxErrCnt) errAcc) != 0#1) = true
      then 0xffffffff#32 else errAcc + rxErrCnt) ≠ 0#32
    by_cases hlt : errAcc + rxErrCnt < errAcc
    · have hult : BitVec.ult (errAcc + rxErrCnt) errAcc = true := decide_eq_true hlt
      have hcond : (BitVec.ofBool true != 0#1) = true := rfl
      rw [hult, hcond]
      simp only [↓reduceIte]
      decide
    · have hult : BitVec.ult (errAcc + rxErrCnt) errAcc = false := decide_eq_false hlt
      have hcond : (BitVec.ofBool false != 0#1) = false := rfl
      rw [hult, hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsat := satAdd32_ne_zero (b := rxErrCnt) herr
      simpa [hlt] using hsat

/-- **Atomic `ber_latch` Multi-Read Coherence Theorem (Direct on `qSigelinkCanaryCore.stepFn`):**
While `ber_clr = 0#1` and `ber_latch_req = 0#1`, both `(latched_err, latched_bits)` remain
bit-exact across arbitrary incoming RX error bursts (zero multi-word SPI tearing), and on
`ber_latch_req = 1#1` both words atomically capture the same cycle's `(err_acc', bit_acc')`. -/
theorem sigelink_ber_latch_coherent
    (prbs : BitVec 31) (errAcc bitAcc latErr latBits : BitVec 32)
    (safeKill en dccCfg rfCfg : BitVec 1) (blkCfg : BitVec 6) (rxErrCnt : BitVec 32) :
    let st : sigelinkStateTy.interp := (prbs, (errAcc, (bitAcc, (latErr, latBits))))
    let inpHold : sigelinkInTy.interp :=
      (safeKill, (en, (0#1, (0#1, (dccCfg, (rfCfg, (blkCfg, rxErrCnt)))))))
    let inpLatch : sigelinkInTy.interp :=
      (safeKill, (en, (0#1, (1#1, (dccCfg, (rfCfg, (blkCfg, rxErrCnt)))))))
    let stHold := (qSigelinkCanaryCore.stepFn st inpHold).1
    let stLat  := (qSigelinkCanaryCore.stepFn st inpLatch).1
    (stHold.2.2.2.1 = latErr ∧ stHold.2.2.2.2 = latBits) ∧
    (stLat.2.2.2.1 = stLat.2.1 ∧ stLat.2.2.2.2 = stLat.2.2.1) := by
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Multi-Cycle `SimModule` Safety Transfer Theorem (`<= std3`):**
At any cycle `t` where `safe_kill = 1#1` (`(inputs t).1 = 1#1`), the lowered `SimModule`
(`simOfQSeq qSigelinkCanaryCore`) produces `blk_en_mask = 0#6`, `dcc_en = 0#1`,
`rf_ext_en = 0#1`, and `tx_prbs_word = 0#32` after unpacking `sigelinkOutTy`. -/
theorem sigelink_sim_safe_kill_at
    (s0 : sigelinkStateTy.interp) (inputs : Nat → sigelinkInTy.interp) (t : Nat)
    (hkill : (inputs t).1 = 1#1) :
    let packedOut :=
      ((simOfQSeq qSigelinkCanaryCore).runTrace (sigelinkStateTy.pack s0, ())
        (fun _ => 1) (fun k => (sigelinkInTy.pack (inputs k), ())) t).2.1
    let out := sigelinkOutTy.unpack packedOut
    out.1 = 0#6 ∧ out.2.1 = 0#1 ∧ out.2.2.1 = 0#1 ∧ out.2.2.2.1 = 0#32 := by
  dsimp only
  have htr := simOfQSeq_outAt qSigelinkCanaryCore qSigelinkCanaryCore_wf s0 inputs t
  have hfst :
      ((simOfQSeq qSigelinkCanaryCore).runTrace (sigelinkStateTy.pack s0, ())
        (fun _ => 1) (fun k => (sigelinkInTy.pack (inputs k), ())) t).2.1 =
      sigelinkOutTy.pack (qSigelinkCanaryCore.outAt s0 inputs t) :=
    congrArg Prod.fst htr
  rw [hfst, QType.unpack_pack]
  unfold QSeqModule.outAt
  rcases hInp : inputs t with ⟨sk, en, clr, lat, dcc, rf, blk, rx⟩
  have hsk : sk = 1#1 := by rw [hInp] at hkill; exact hkill
  subst hsk
  exact sigelink_safe_kill_clockless (qSigelinkCanaryCore.stateAt s0 inputs t)
    en clr lat dcc rf blk rx

#assert_std3 qSigelinkCanaryCore_wf
#assert_std3 sigelinkCanary_sim_checkWf
#assert_std3 satAdd32_ne_zero
#assert_std3 sigelink_safe_kill_clockless
#assert_std3 sigelink_err_acc_no_rollover
#assert_std3 sigelink_ber_latch_coherent
#assert_std3 sigelink_sim_safe_kill_at

end

end LeanQbe.T.Examples.Quartz.Sim
