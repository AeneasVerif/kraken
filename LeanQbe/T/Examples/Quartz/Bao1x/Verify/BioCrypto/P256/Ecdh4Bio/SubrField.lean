/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.StackMem

/-!
# Lifted `P256.Subr.All` Field, Montgomery & Utility Subroutines (`Ecdh4Bio.SubrField`)

Pure `BioCoreState` + `Imem` `CoreObsIoExec` theorems (ZERO Kraken types in theorem
signatures!) lifted from `P256.Subr.All` via `SubrBridge` + `StackMem` + direct
`checkLeakPure` certificates:
- `fe_add` (`c3@0x0504`)
- `fe_sub` (`c0@0x0544`, `c1@0x04dc`, `c3@0x05c8`)
- `fe_freeze` (`c1@0x059c`, `c2@0x02e0`, `c3@0x0688`)
- `.Lmont_red8_lazy` (`c0@0x06b8`, `c1@0x06fc`, `c3@0x06e0`)
- `zero_w` (`c0@0x0d24`, `c1@0x0cbc`, `c2@0x0db4`)
- `is_zero_mask` (`c1@0x0cc8`, `c3@0x0d4c`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open Std.ExtHashMap
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr

@[expose] public section

/-! ## 1. Direct Fetch-Trace Purity Checker & Tail-Jump Decoder -/

/-- Check `checkPurePc cid` on every `.fetch pc _` event in `L` (ignoring secret data pointers
in `.load`/`.store`/`.jalr`). -/
noncomputable def checkLeakPure (cid : CoreId) (L : LeakTrace 32) : Bool :=
  L.all fun
    | .fetch pc _ => checkPurePc cid pc.toNat
    | _ => true

theorem checkLeakPure_append (cid : CoreId) (L₁ L₂ : LeakTrace 32) :
    checkLeakPure cid (L₁ ++ L₂) = (checkLeakPure cid L₁ && checkLeakPure cid L₂) := by
  unfold checkLeakPure
  exact List.all_append

private theorem checkLeakPure_montRed8LimbLeak (cid : CoreId) (base sp : BitVec 32)
    (pcOff spOff : Nat) (szs : List Nat) :
    checkLeakPure cid (montRed8LimbLeak base sp pcOff spOff szs) =
    checkLeakPure cid (montRed8LimbLeak base 0#32 pcOff spOff szs) := by
  unfold montRed8LimbLeak checkLeakPure
  rfl

theorem leakPureOnCore_of_checkLeakPure {cid : CoreId} {L : LeakTrace 32}
    (h : checkLeakPure cid L = true) : LeakPureOnCore cid L := by
  intro pc sz hm
  have h1 := List.all_eq_true.mp h (.fetch pc sz) hm
  have hp := purePcOk_of_check h1
  simpa using hp

theorem leakPureOnCore_append {cid : CoreId} {L₁ L₂ : LeakTrace 32}
    (h1 : LeakPureOnCore cid L₁) (h2 : LeakPureOnCore cid L₂) :
    LeakPureOnCore cid (L₁ ++ L₂) := fun pc sz hm =>
  (List.mem_append.mp hm).elim (h1 pc sz) (h2 pc sz)

theorem isAligned32_of_mod4 {a : BitVec 32} (h : a.toNat % 4 = 0) :
    isAligned .W32 a = true := by
  unfold isAligned
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, h]

theorem coreBytes_fit_u32 (cid : CoreId) :
    (0#32 : BitVec 32).toNat + (coreBytes cid).size ≤ 2 ^ 32 := by
  rw [coreBytes_size cid]
  have := coreTextBytes_lt_0x1000 cid
  simp only [BitVec.toNat_ofNat]
  omega

/-- Fast kernel-decidable check for a `JAL .x0` tail-jump at even offset `off` in core `cid`. -/
noncomputable def checkCoreJal0 (cid : CoreId) (off sz : Nat) (delta : Int64) : Bool :=
  if off % 2 == 0 && off + sz ≤ coreTextBytes cid then
    let lo := coreHwAt cid (off / 2)
    let hi := coreHwAt cid (off / 2 + 1)
    if sz == 4 then
      (lo.extractLsb' 0 2 == 3#2) &&
      match decode32 .RV32 (hi ++ lo) with
      | some ins => decide (ins = ⟨.JAL .x0 (.int64 delta)⟩)
      | none => false
    else if sz == 2 then
      (lo.extractLsb' 0 2 != 3#2) &&
      match decode16 .RV32 lo with
      | some ins => decide (ins = ⟨.JAL .x0 (.int64 delta)⟩)
      | none => false
    else false
  else false

private theorem decodeAt_coreBytes_of_checkJal0 {cid : CoreId} {off sz : Nat} {delta : Int64}
    (hchk : checkCoreJal0 cid off sz delta = true) :
    decodeAt (coreBytes cid) off = some (sz, ⟨.JAL .x0 (.int64 delta)⟩) := by
  unfold checkCoreJal0 at hchk
  split at hchk
  · rename_i hbd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbd
    rcases hbd with ⟨hev, hfit⟩
    have hhwLen := coreTextHws_len cid
    have hszPos : 0 < sz := by
      split at hchk
      · rename_i h4; have := beq_iff_eq.mp h4; omega
      · split at hchk
        · rename_i h2; have := beq_iff_eq.mp h2; omega
        · cases hchk
    have htbEv := coreTextBytes_even cid
    have hidx : off / 2 < coreHwLen cid := by unfold coreHwLen; omega
    have hget0 : (imgOfCore cid).textHalfwords[off / 2]? = some (coreHwAt cid (off / 2)) := by
      rw [List.getElem?_eq_getElem (by rw [hhwLen]; exact hidx), coreHwAt_eq cid (off / 2) hidx]
    change decodeAt (bioHalfwordsToBytes (imgOfCore cid).textHalfwords) off = _
    rw [decodeAt_bioHalfwordsToBytes _ off hev]
    unfold decodeHwsAt
    rw [hget0]
    split at hchk
    · rename_i h4
      have hsz4 : sz = 4 := beq_iff_eq.mp h4
      subst hsz4
      simp only [Bool.and_eq_true] at hchk
      have hidx1 : off / 2 + 1 < coreHwLen cid := by unfold coreHwLen; omega
      have hget1 : (imgOfCore cid).textHalfwords[off / 2 + 1]? =
        some (coreHwAt cid (off / 2 + 1)) := by
        rw [List.getElem?_eq_getElem (by rw [hhwLen]; exact hidx1),
          coreHwAt_eq cid (off / 2 + 1) hidx1]
      simp only [hchk.1, ↓reduceIte, hget1]
      cases hd : decode32 .RV32 (coreHwAt cid (off / 2 + 1) ++ coreHwAt cid (off / 2)) with
      | none => rw [hd] at hchk; cases hchk.2
      | some ins =>
        rw [hd] at hchk
        have hins := decide_eq_true_eq.mp hchk.2
        subst hins
        rfl
    · split at hchk
      · rename_i h2
        have hsz2 : sz = 2 := beq_iff_eq.mp h2
        subst hsz2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hchk
        have hnot3 : ((coreHwAt cid (off / 2)).extractLsb' 0 2 == 3#2) = false := by
          cases h : ((coreHwAt cid (off / 2)).extractLsb' 0 2 == 3#2)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hchk.1
        simp only [hnot3, Bool.false_eq_true, ↓reduceIte]
        cases hd : decode16 .RV32 (coreHwAt cid (off / 2)) with
        | none => rw [hd] at hchk; cases hchk.2
        | some ins =>
          rw [hd] at hchk
          have hins := decide_eq_true_eq.mp hchk.2
          subst hins
          rfl
      · cases hchk
  · cases hchk

private theorem checkLeakPure_zeroWLoop (cid : CoreId) (base dst : BitVec 32) (n : Nat)
    (h1 : checkLeakPure cid (zeroWLoopLeak base 0#32 1) = true) :
    checkLeakPure cid (zeroWLoopLeak base dst n) = true := by
  induction n generalizing dst with
  | zero => rfl
  | succ k ih =>
    unfold zeroWLoopLeak checkLeakPure at h1 ⊢
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (dst + 4#32)⟩

private theorem checkLeakPure_isZeroMaskLoop (cid : CoreId) (base ptr : BitVec 32) (n : Nat)
    (h1 : checkLeakPure cid (isZeroMaskLoopLeak base 0#32 1) = true) :
    checkLeakPure cid (isZeroMaskLoopLeak base ptr n) = true := by
  induction n generalizing ptr with
  | zero => rfl
  | succ k ih =>
    unfold isZeroMaskLoopLeak checkLeakPure at h1 ⊢
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (ptr + 4#32)⟩

/-! ## 2. `fe_add`, `fe_sub`, `fe_freeze` Lifted Specs -/

/-- Exact public trace of `fe_add` on Core 3 (`0x0504` → `0x044c`). -/
noncomputable def feAddC3Trace (outPtr xPtr yPtr ra : BitVec 32) : List CoreStepSpec :=
  pureStepsOfLeak (feAddBodyLeak 0x0504#32 xPtr yPtr ++
    [.fetch (0x0504#32 + 194#32) 2, .jump] ++
    lazyFoldAddLeak 0x044c#32 outPtr ra)

private theorem c3_feAdd_pure_cert :
    checkLeakPure 3 (feAddBodyLeak 0x0504#32 0#32 0#32 ++
      [.fetch (0x0504#32 + 194#32) 2, .jump] ++
      lazyFoldAddLeak 0x044c#32 0#32 0#32) = true := by decide +kernel

/-- Unique `-p256⁻¹ mod 2^256` used to compute the exact Montgomery quotient `M < 2^256`. -/
def p256NegInv256 : Nat :=
  0xffffffff00000002000000000000000000000001000000000000000000000001

/-- Exact deterministic `[0, 2^256)` output value of `.Lmont_red8_lazy` on 512-bit `T`. -/
def montRed8LazyVal (T : Nat) : Nat :=
  let M := (T * p256NegInv256) % 2 ^ 256
  let U := (T + M * p256) / 2 ^ 256
  (U % 2 ^ 256 + (U / 2 ^ 256) * p256Delta) % 2 ^ 256

set_option exponentiation.threshold 600 in
theorem montRed8LazyVal_eq {T M uVal c8 outVal : Nat}
    (hMlt : M < 2 ^ 256) (huLt : uVal < 2 ^ 256)
    (hid : T + M * p256 = 2 ^ 256 * (uVal + c8 * 2 ^ 256))
    (hout : outVal = (uVal + c8 * p256Delta) % 2 ^ 256) :
    outVal = montRed8LazyVal T := by
  have hinv : (p256 * p256NegInv256 + 1) % 2 ^ 256 = 0 := by decide
  have hM : M = (T * p256NegInv256) % 2 ^ 256 := by
    have h1 : (T + M * p256) * p256NegInv256 % 2 ^ 256 = 0 := by
      rw [hid, Nat.mul_assoc, Nat.mul_mod_right]
    have h2 : (T * p256NegInv256 + M * (p256 * p256NegInv256 + 1)) % 2 ^ 256 =
        (T * p256NegInv256) % 2 ^ 256 := by
      rw [Nat.add_mod, Nat.mul_mod M, hinv, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    have h3 : (T + M * p256) * p256NegInv256 + M =
        T * p256NegInv256 + M * (p256 * p256NegInv256 + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_succ]
    have h4 : ((T + M * p256) * p256NegInv256 + M) % 2 ^ 256 = M % 2 ^ 256 := by
      rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
    rw [← Nat.mod_eq_of_lt hMlt, ← h4, h3, h2]
  unfold montRed8LazyVal
  dsimp only
  rw [← hM, hid, Nat.mul_div_cancel_left _ (by decide : 0 < 2 ^ 256)]
  have hmod : (uVal + c8 * 2 ^ 256) % 2 ^ 256 = uVal := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt huLt]
  have hdiv : (uVal + c8 * 2 ^ 256) / 2 ^ 256 = c8 := by
    rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 256), Nat.div_eq_of_lt huLt, Nat.zero_add]
  rw [hmod, hdiv, hout]

set_option exponentiation.threshold 600 in
theorem montRed8LazyVal_lt (T : Nat) : montRed8LazyVal T < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

set_option exponentiation.threshold 600 in
private theorem montRed8_arith_bundle {T M uVal c8 outVal : Nat}
    (hTle : T ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) (hMlt : M < 2 ^ 256) (huLt : uVal < 2 ^ 256)
    (hc8le : c8 ≤ 1) (hid : T + M * p256 = 2 ^ 256 * (uVal + c8 * 2 ^ 256))
    (houtVal : outVal = (uVal + c8 * p256Delta) % 2 ^ 256) :
    outVal = montRed8LazyVal T ∧
    (outVal * 2 ^ 256) % p256 = T % p256 ∧
    (∀ x y : Nat, T = x * y → outVal % p256 = montMul x y) := by
  have hval := montRed8LazyVal_eq hMlt huLt hid houtVal
  have hnoWrap : uVal + c8 * p256Delta < 2 ^ 256 := by
    have hMbound : M * p256 ≤ (2 ^ 256 - 1) * p256 :=
      Nat.mul_le_mul_right p256 (Nat.le_sub_one_of_lt hMlt)
    have hmax : (2 ^ 256 - 1) * (2 ^ 256 - 1) + (2 ^ 256 - 1) * p256 <
        2 ^ 256 * (2 ^ 256 + p256) := by
      have h1 : (2 ^ 256 - 1) * (2 ^ 256 - 1) < 2 ^ 256 * 2 ^ 256 :=
        Nat.mul_lt_mul'' (by decide) (by decide)
      have h2 : (2 ^ 256 - 1) * p256 < 2 ^ 256 * p256 :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by decide)
      have h3 : 2 ^ 256 * 2 ^ 256 + 2 ^ 256 * p256 = 2 ^ 256 * (2 ^ 256 + p256) :=
        (Nat.mul_add ..).symm
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add h1 h2) h3
    have hdel : p256 + p256Delta = 2 ^ 256 := p256_add_delta
    have hc01 : c8 = 0 ∨ c8 = 1 := by
      cases c8 with
      | zero => exact .inl rfl
      | succ k =>
        cases k with
        | zero => exact .inr rfl
        | succ _ => exact absurd (Nat.le_of_succ_le_succ hc8le) (Nat.not_succ_le_zero _)
    rcases hc01 with rfl | rfl
    · simpa only [Nat.zero_mul, Nat.add_zero] using huLt
    · have hsum : 2 ^ 256 * (uVal + 2 ^ 256) < 2 ^ 256 * (2 ^ 256 + p256) := by
        rw [show uVal + 2 ^ 256 = uVal + 1 * 2 ^ 256 by rw [Nat.one_mul], ← hid]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add hTle hMbound) hmax
      have hlt : uVal + 2 ^ 256 < 2 ^ 256 + p256 := Nat.lt_of_mul_lt_mul_left hsum
      have huP : uVal < p256 := by
        rw [Nat.add_comm uVal (2 ^ 256)] at hlt
        exact Nat.lt_of_add_lt_add_left hlt
      rw [Nat.one_mul, ← hdel]
      exact Nat.add_lt_add_right huP p256Delta
  have houtEq : outVal = uVal + c8 * p256Delta := by rw [houtVal, Nat.mod_eq_of_lt hnoWrap]
  have hcong : (outVal * 2 ^ 256) % p256 = T % p256 := by
    have hdel : p256 + p256Delta = 2 ^ 256 := p256_add_delta
    have hmul : c8 * p256 + c8 * p256Delta = c8 * 2 ^ 256 := by rw [← Nat.mul_add, hdel]
    have h1 : outVal + c8 * p256 = uVal + c8 * 2 ^ 256 := by
      rw [houtEq, Nat.add_assoc, Nat.add_comm (c8 * p256Delta), hmul]
    have h2 : outVal * 2 ^ 256 + (c8 * 2 ^ 256) * p256 = T + M * p256 := by
      calc outVal * 2 ^ 256 + (c8 * 2 ^ 256) * p256
          = outVal * 2 ^ 256 + (c8 * p256) * 2 ^ 256 := by rw [Nat.mul_right_comm c8 (2 ^ 256) p256]
        _ = (outVal + c8 * p256) * 2 ^ 256 := (Nat.add_mul ..).symm
        _ = 2 ^ 256 * (uVal + c8 * 2 ^ 256) := by rw [h1, Nat.mul_comm]
        _ = T + M * p256 := hid.symm
    have hmod := congrArg (· % p256) h2
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hmod
    exact hmod
  refine ⟨hval, hcong, fun x y hTxy => ?_⟩
  unfold montMul LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath.p256MontMul
  have hR : (p256RInv * 2 ^ 256) % p256 = 1 := by decide +kernel
  have h1 : (outVal * 2 ^ 256 * p256RInv) % p256 = (x * y * p256RInv) % p256 := by
    rw [Nat.mul_mod, hcong, hTxy, ← Nat.mul_mod]
  have h2 : (outVal * (2 ^ 256 * p256RInv)) % p256 = outVal % p256 := by
    rw [Nat.mul_mod, Nat.mul_comm (2 ^ 256) p256RInv, hR, Nat.mul_one, Nat.mod_mod]
  rw [Nat.mul_assoc] at h1
  rw [← h2, h1]

theorem feAdd_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr yPtr ra : BitVec 32}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0504#32)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = yPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 3 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3 (feAddC3Trace outPtr xPtr yPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val =
          feLazyAdd (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        (imemReadFe8 im' outPtr).val % p256 =
          ((imemReadFe8 im₀ xPtr).val + (imemReadFe8 im₀ yPtr).val) % p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hjDec : decodeAt (coreBytes 3) (0x0504 + 194) =
      some (2, ⟨.JAL .x0 (.int64 (-378 : Int64))⟩) :=
    decodeAt_coreBytes_of_checkJal0 (cid := 3) (off := 0x0504 + 194) (sz := 2) (delta := -378)
      (by decide +kernel)
  have hev := feAdd_spec (img := coreBytes 3) (baseAddr := 0#32) (addBase := 0x0504#32)
    (foldBase := 0x044c#32) (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (x := imemReadFe8 im₀ xPtr) (y := imemReadFe8 im₀ yPtr) (old := imemReadFe8 im₀ outPtr)
    (d := (mkKrakenState 3 c₀ im₀).data) (R := stackFrame 3 im₀ outPtr 8) (tr := [])
    (delta := -378) (by decide) (coreBytes_fit_u32 3)
    feAddBody_subimage_ecdh_4core_c3 lazyFoldAdd_subimage_ecdh_4core_c3
    (by decide) (by decide) (by rw [coreBytes_size 3]; decide) hjDec (by decide)
    (isAligned32_of_mod4 hout.1.2.2) (isAligned32_of_mod4 hx.1.2.2) (isAligned32_of_mod4 hy.1.2.2)
    ha0 ha1 ha2
    (imemStackDmem_fe8Readable 3 im₀ xPtr hx.1.2.2 hx.1.1 hx.2)
    (imemStackDmem_fe8Readable 3 im₀ yPtr hy.1.2.2 hy.1.1 hy.2)
    (imemStackDmem_sep_fe8 3 im₀ outPtr hout.1.2.2 hout.1.1 hout.2)
  have hpcEq : (mkKrakenState 3 c₀ im₀).pc = pcAt 0x0504#32 0 := by
    simp [mkKrakenState, pcAt, hpc]
  have hpure : LeakPureOnCore 3 (feAddBodyLeak 0x0504#32 xPtr yPtr ++
      [.fetch (0x0504#32 + 194#32) 2, .jump] ++ lazyFoldAddLeak 0x044c#32 outPtr ra) :=
    leakPureOnCore_of_checkLeakPure (by
      simpa [checkLeakPure, feAddBodyLeak, lazyAddSubLimbLeak,
        lazyFoldAddLeak] using c3_feAdd_pure_cert)
  have hrel0 := bioImemKrakenRel_mkKrakenState hload hnt hnp (by rw [hpc]; decide)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.regs.get .a0 = outPtr ∧
    ks.data.regs.get .sp = c₀.regs.get .sp ∧
    ks.data.regs.get .ra = ra ∧
    ∃ out : Fe8,
      out.val = feLazyAdd (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
      out.val % p256 = ((imemReadFe8 im₀ xPtr).val + (imemReadFe8 im₀ yPtr).val) % p256 ∧
      ks.data.dmem =⋆ fe8At outPtr out ⋆ stackFrame 3 im₀ outPtr 8
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes 3) 0#32)
      (fun st => st.leak = (feAddBodyLeak 0x0504#32 xPtr yPtr ++
          [.fetch (0x0504#32 + 194#32) 2, .jump] ++ lazyFoldAddLeak 0x044c#32 outPtr ra) ∧ Q st.ms)
      ⟨mkKrakenState 3 c₀ im₀, []⟩ := by
    rw [show mkKrakenState 3 c₀ im₀ = ⟨(mkKrakenState 3 c₀ im₀).data, pcAt 0x0504#32 0⟩ by
      cases h : mkKrakenState 3 c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', ha0', hsp', hra', ⟨out, hval, _, hmod, hsep⟩, hlk⟩
    have hra0 : (mkKrakenState 3 c₀ im₀).data.regs.get .ra = ra := hra
    have hsp0 : (mkKrakenState 3 c₀ im₀).data.regs.get .sp = c₀.regs.get .sp := rfl
    rw [hra0] at hpc' hra' hlk
    rw [hsp0] at hsp'
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', ha0', hsp', hra', out, hval, hmod, hsep⟩
  refine (coreObsIoExec_of_kraken_ct (Q :=
    Q) hload hrel0 (imemStackDmem_dom 3 im₀) hpure hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', ha0', hsp', hra', out, hval, hmod, hsep⟩, hld', hr',
      hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have ⟨hfe, hagOut⟩ := imem_of_rel_fe8At hr' hag' hout.1.2.2 hout.1.1 hout.2 hsep
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, ?_, by rw [hfe]; exact hval, by rw [hfe]; exact hmod,
    hagOut⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .a0 (by decide), ha0']
  · rw [hregsR .sp (by decide), hsp']
  · rw [hregsR .ra (by decide), hra']

/-- Generic `fe_sub` lifter (`c0@0x0544`, `c1@0x04dc`, `c3@0x05c8`). -/
noncomputable def feSubTrace
    (subBase foldBase outPtr xPtr yPtr ra : BitVec 32) : List CoreStepSpec :=
  pureStepsOfLeak (feSubBodyLeak subBase xPtr yPtr ++
    [.fetch (subBase + 190#32) 2, .jump] ++
    lazyFoldSubLeak foldBase outPtr ra)

theorem feSub_core_exec {cid : CoreId} {subBase foldBase : BitVec 32} {delta : Int64}
    (hpureCert : checkLeakPure cid (feSubBodyLeak subBase 0#32 0#32 ++
      [.fetch (subBase + 190#32) 2, .jump] ++ lazyFoldSubLeak foldBase 0#32 0#32) = true)
    (hsubB : SubImageAt (coreBytes cid) feSubBodySubr 0#32 subBase)
    (hsubF : SubImageAt (coreBytes cid) lazyFoldSubSubr 0#32 foldBase)
    (halS : subBase.toNat % 2 = 0) (halF : foldBase.toNat % 2 = 0)
    (hjChk : checkCoreJal0 cid (subBase.toNat + 190) 2 delta = true)
    (hjTgt : ((subBase.toNat + 190 : Nat) : Int) + delta.toInt = (foldBase.toNat : Int))
    {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr yPtr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = subBase)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = yPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr cid xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr cid yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec cid (feSubTrace subBase foldBase outPtr xPtr yPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val =
          feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hjDec := decodeAt_coreBytes_of_checkJal0 hjChk
  have hfitJ : subBase.toNat - (0#32 : BitVec 32).toNat + 190 < (coreBytes cid).size := by
    rw [coreBytes_size cid]
    simp only [BitVec.toNat_ofNat]
    unfold checkCoreJal0 at hjChk
    split at hjChk
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd; omega
    · cases hjChk
  have hev := Subr.feSub_spec (img := coreBytes cid) (baseAddr := 0#32) (subBase := subBase)
    (foldBase := foldBase) (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (x := imemReadFe8 im₀ xPtr) (y := imemReadFe8 im₀ yPtr) (old := imemReadFe8 im₀ outPtr)
    (d := (mkKrakenState cid c₀ im₀).data) (R := stackFrame cid im₀ outPtr 8) (tr := [])
    (delta := delta) (by decide) (coreBytes_fit_u32 cid) hsubB hsubF halS halF hfitJ
    (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] using hjDec)
    (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] using hjTgt)
    (isAligned32_of_mod4 hout.1.2.2) (isAligned32_of_mod4 hx.1.2.2) (isAligned32_of_mod4 hy.1.2.2)
    ha0 ha1 ha2
    (imemStackDmem_fe8Readable cid im₀ xPtr hx.1.2.2 hx.1.1 hx.2)
    (imemStackDmem_fe8Readable cid im₀ yPtr hy.1.2.2 hy.1.1 hy.2)
    (imemStackDmem_sep_fe8 cid im₀ outPtr hout.1.2.2 hout.1.1 hout.2)
  have hpcEq : (mkKrakenState cid c₀ im₀).pc = pcAt subBase 0 := by simp [mkKrakenState, pcAt, hpc]
  have hpure : LeakPureOnCore cid (feSubBodyLeak subBase xPtr yPtr ++
      [.fetch (subBase + 190#32) 2, .jump] ++ lazyFoldSubLeak foldBase outPtr ra) :=
    leakPureOnCore_of_checkLeakPure (by
      simpa [checkLeakPure, feSubBodyLeak, lazyAddSubLimbLeak, lazyFoldSubLeak] using hpureCert)
  have hrel0 := bioImemKrakenRel_mkKrakenState hload hnt hnp (by rw [hpc]; exact halS)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.regs.get .a0 = outPtr ∧
    ks.data.regs.get .sp = c₀.regs.get .sp ∧
    ks.data.regs.get .ra = ra ∧
    ∃ out : Fe8,
      out.val = feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
      (out.val : Int) % (p256 : Int) =
        (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
      ks.data.dmem =⋆ fe8At outPtr out ⋆ stackFrame cid im₀ outPtr 8
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = (feSubBodyLeak subBase xPtr yPtr ++
          [.fetch (subBase + 190#32) 2, .jump] ++ lazyFoldSubLeak foldBase outPtr ra) ∧ Q st.ms)
      ⟨mkKrakenState cid c₀ im₀, []⟩ := by
    rw [show mkKrakenState cid c₀ im₀ = ⟨(mkKrakenState cid c₀ im₀).data, pcAt subBase 0⟩ by
      cases h : mkKrakenState cid c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', ha0', hsp', hra', ⟨out, hval, _, hmod, hsep⟩, hlk⟩
    have hra0 : (mkKrakenState cid c₀ im₀).data.regs.get .ra = ra := hra
    have hsp0 : (mkKrakenState cid c₀ im₀).data.regs.get .sp = c₀.regs.get .sp := rfl
    rw [hra0] at hpc' hra' hlk
    rw [hsp0] at hsp'
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', ha0', hsp', hra', out, hval, hmod, hsep⟩
  refine (coreObsIoExec_of_kraken_ct (Q :=
    Q) hload hrel0 (imemStackDmem_dom cid im₀) hpure hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', ha0', hsp', hra', out, hval, hmod, hsep⟩, hld', hr',
      hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have ⟨hfe, hagOut⟩ := imem_of_rel_fe8At hr' hag' hout.1.2.2 hout.1.1 hout.2 hsep
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, ?_, by rw [hfe]; exact hval, by rw [hfe]; exact hmod,
    hagOut⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .a0 (by decide), ha0']
  · rw [hregsR .sp (by decide), hsp']
  · rw [hregsR .ra (by decide), hra']

/-- Generic `fe_freeze` lifter (`c1@0x059c`, `c2@0x02e0`, `c3@0x0688`). -/
noncomputable def feFreezeTrace
    (freezeBase foldBase outPtr xPtr ra : BitVec 32) : List CoreStepSpec :=
  pureStepsOfLeak (feFreezeBodyLeak freezeBase xPtr ++
    [.fetch (freezeBase + 84#32) 4, .jump] ++
    lazyFoldAddLeak foldBase outPtr ra)

theorem feFreeze_core_exec {cid : CoreId} {freezeBase foldBase : BitVec 32} {delta : Int64}
    (hpureCert : checkLeakPure cid (feFreezeBodyLeak freezeBase 0#32 ++
      [.fetch (freezeBase + 84#32) 4, .jump] ++ lazyFoldAddLeak foldBase 0#32 0#32) = true)
    (hsubB : SubImageAt (coreBytes cid) feFreezeBodySubr 0#32 freezeBase)
    (hsubF : SubImageAt (coreBytes cid) lazyFoldAddSubr 0#32 foldBase)
    (halFr : freezeBase.toNat % 2 = 0) (halF : foldBase.toNat % 2 = 0)
    (hjChk : checkCoreJal0 cid (freezeBase.toNat + 84) 4 delta = true)
    (hjTgt : ((freezeBase.toNat + 84 : Nat) : Int) + delta.toInt = (foldBase.toNat : Int))
    {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = freezeBase)
    (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr cid xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec cid (feFreezeTrace freezeBase foldBase outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val = (imemReadFe8 im₀ xPtr).val % p256 ∧
        (imemReadFe8 im' outPtr).val < p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hjDec := decodeAt_coreBytes_of_checkJal0 hjChk
  have hfitJ : freezeBase.toNat - (0#32 : BitVec 32).toNat + 84 < (coreBytes cid).size := by
    rw [coreBytes_size cid]
    simp only [BitVec.toNat_ofNat]
    unfold checkCoreJal0 at hjChk
    split at hjChk
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd; omega
    · cases hjChk
  have hev := Subr.feFreeze_spec (img := coreBytes cid) (baseAddr := 0#32) (freezeBase :=
    freezeBase)
    (foldBase := foldBase) (outPtr := outPtr) (xPtr := xPtr)
    (x := imemReadFe8 im₀ xPtr) (old := imemReadFe8 im₀ outPtr)
    (d := (mkKrakenState cid c₀ im₀).data) (R := stackFrame cid im₀ outPtr 8) (tr := [])
    (delta := delta) (by decide) (coreBytes_fit_u32 cid) hsubB hsubF halFr halF hfitJ
    (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] using hjDec)
    (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] using hjTgt)
    (isAligned32_of_mod4 hout.1.2.2) (isAligned32_of_mod4 hx.1.2.2) ha0 ha1
    (imemStackDmem_fe8Readable cid im₀ xPtr hx.1.2.2 hx.1.1 hx.2)
    (imemStackDmem_sep_fe8 cid im₀ outPtr hout.1.2.2 hout.1.1 hout.2)
  have hpcEq : (mkKrakenState cid c₀ im₀).pc = pcAt freezeBase 0 := by
    simp [mkKrakenState, pcAt, hpc]
  have hpure : LeakPureOnCore cid (feFreezeBodyLeak freezeBase xPtr ++
      [.fetch (freezeBase + 84#32) 4, .jump] ++ lazyFoldAddLeak foldBase outPtr ra) :=
    leakPureOnCore_of_checkLeakPure (by
      simpa [checkLeakPure, feFreezeBodyLeak, lazyFoldAddLeak] using hpureCert)
  have hrel0 := bioImemKrakenRel_mkKrakenState hload hnt hnp (by rw [hpc]; exact halFr)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.regs.get .a0 = outPtr ∧
    ks.data.regs.get .sp = c₀.regs.get .sp ∧
    ks.data.regs.get .ra = ra ∧
    ∃ out : Fe8, out.val = (imemReadFe8 im₀ xPtr).val % p256 ∧ out.val < p256 ∧
      ks.data.dmem =⋆ fe8At outPtr out ⋆ stackFrame cid im₀ outPtr 8
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = (feFreezeBodyLeak freezeBase xPtr ++
          [.fetch (freezeBase + 84#32) 4, .jump] ++ lazyFoldAddLeak foldBase outPtr ra) ∧ Q st.ms)
      ⟨mkKrakenState cid c₀ im₀, []⟩ := by
    rw [show mkKrakenState cid c₀ im₀ = ⟨(mkKrakenState cid c₀ im₀).data, pcAt freezeBase 0⟩ by
      cases h : mkKrakenState cid c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', ha0', hsp', hra', ⟨out, hmod, hltP, hsep⟩, hlk⟩
    have hra0 : (mkKrakenState cid c₀ im₀).data.regs.get .ra = ra := hra
    have hsp0 : (mkKrakenState cid c₀ im₀).data.regs.get .sp = c₀.regs.get .sp := rfl
    rw [hra0] at hpc' hra' hlk
    rw [hsp0] at hsp'
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', ha0', hsp', hra', out, hmod, hltP, hsep⟩
  refine (coreObsIoExec_of_kraken_ct (Q :=
    Q) hload hrel0 (imemStackDmem_dom cid im₀) hpure hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', ha0', hsp', hra', out, hmod, hltP, hsep⟩, hld', hr',
      hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have ⟨hfe, hagOut⟩ := imem_of_rel_fe8At hr' hag' hout.1.2.2 hout.1.1 hout.2 hsep
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, ?_, by rw [hfe]; exact hmod, by rw [hfe]; exact hltP,
    hagOut⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .a0 (by decide), ha0']
  · rw [hregsR .sp (by decide), hsp']
  · rw [hregsR .ra (by decide), hra']

private theorem c0_feSub_pure_cert :
    checkLeakPure 0 (feSubBodyLeak 0x0544#32 0#32 0#32 ++
      [.fetch (0x0544#32 + 190#32) 2, .jump] ++ lazyFoldSubLeak 0x04e8#32 0#32 0#32) = true := by
  decide +kernel
private theorem c0_feSub_jal_cert : checkCoreJal0 0 (0x0544 + 190) 2 (-282) = true := by
  decide +kernel
private theorem c1_feSub_pure_cert :
    checkLeakPure 1 (feSubBodyLeak 0x04dc#32 0#32 0#32 ++
      [.fetch (0x04dc#32 + 190#32) 2, .jump] ++ lazyFoldSubLeak 0x0480#32 0#32 0#32) = true := by
  decide +kernel
private theorem c1_feSub_jal_cert : checkCoreJal0 1 (0x04dc + 190) 2 (-282) = true := by
  decide +kernel
private theorem c3_feSub_pure_cert :
    checkLeakPure 3 (feSubBodyLeak 0x05c8#32 0#32 0#32 ++
      [.fetch (0x05c8#32 + 190#32) 2, .jump] ++ lazyFoldSubLeak 0x04a8#32 0#32 0#32) = true := by
  decide +kernel
private theorem c3_feSub_jal_cert : checkCoreJal0 3 (0x05c8 + 190) 2 (-478) = true := by
  decide +kernel
private theorem c1_feFreeze_pure_cert :
    checkLeakPure 1 (feFreezeBodyLeak 0x059c#32 0#32 ++
      [.fetch (0x059c#32 + 84#32) 4, .jump] ++ lazyFoldAddLeak 0x0424#32 0#32 0#32) = true := by
  decide +kernel
private theorem c1_feFreeze_jal_cert : checkCoreJal0 1 (0x059c + 84) 4 (-460) = true := by
  decide +kernel
private theorem c2_feFreeze_pure_cert :
    checkLeakPure 2 (feFreezeBodyLeak 0x02e0#32 0#32 ++
      [.fetch (0x02e0#32 + 84#32) 4, .jump] ++ lazyFoldAddLeak 0x0228#32 0#32 0#32) = true := by
  decide +kernel
private theorem c2_feFreeze_jal_cert : checkCoreJal0 2 (0x02e0 + 84) 4 (-268) = true := by
  decide +kernel
private theorem c3_feFreeze_pure_cert :
    checkLeakPure 3 (feFreezeBodyLeak 0x0688#32 0#32 ++
      [.fetch (0x0688#32 + 84#32) 4, .jump] ++ lazyFoldAddLeak 0x044c#32 0#32 0#32) = true := by
  decide +kernel
private theorem c3_feFreeze_jal_cert : checkCoreJal0 3 (0x0688 + 84) 4 (-656) = true := by
  decide +kernel

theorem feSub_c0_rodata_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr yPtr ra : BitVec 32}
    (hload : coreImemLoaded 0 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0544#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = yPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 0 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isLocalWordAddr yPtr ∧ 0x0d30 ≤ yPtr.toNat ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 0 (feSubTrace 0x0544#32 0x04e8#32 outPtr xPtr yPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 0 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val =
          feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hjDec := decodeAt_coreBytes_of_checkJal0 c0_feSub_jal_cert
  have hfitJ : (0x0544#32 : BitVec 32).toNat - (0#32 : BitVec 32).toNat + 190 <
      (coreBytes 0).size := by
    rw [coreBytes_size 0]; decide +kernel
  have hbaseLe : 4 * 844 ≤ coreStackBase 0 := by decide +kernel
  have hev := Subr.feSub_spec (img := coreBytes 0) (baseAddr := 0#32) (subBase := 0x0544#32)
    (foldBase := 0x04e8#32) (outPtr := outPtr) (xPtr := xPtr) (yPtr := yPtr)
    (x := imemReadFe8 im₀ xPtr) (y := imemReadFe8 im₀ yPtr) (old := imemReadFe8 im₀ outPtr)
    (d := (mkKrakenStateRange 844 c₀ im₀).data) (R := rangeFrame 844 im₀ outPtr 8) (tr := [])
    (delta := -282) (by decide) (coreBytes_fit_u32 0)
    feSubBody_subimage_ecdh_4core_c0 lazyFoldSub_subimage_ecdh_4core_c0
    (by decide) (by decide) hfitJ
    (by
      simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl,
        show (0x0544#32 : BitVec 32).toNat = 0x0544 from rfl, Nat.sub_zero] using hjDec)
    (by decide)
    (isAligned32_of_mod4 hout.1.2.2) (isAligned32_of_mod4 hx.1.2.2) (isAligned32_of_mod4 hy.1.2)
    ha0 ha1 ha2
    (imemRangeDmem_fe8Readable 844 im₀ xPtr hx.1.2.2 (by have := hx.1.1; omega) hx.2)
    (imemRangeDmem_fe8Readable 844 im₀ yPtr hy.1.2 (by omega) hy.2.2)
    (imemRangeDmem_sep_fe8 844 im₀ outPtr hout.1.2.2 (by have := hout.1.1; omega) hout.2)
  have hpcEq : (mkKrakenStateRange 844 c₀ im₀).pc = pcAt 0x0544#32 0 := by
    simp [mkKrakenStateRange, pcAt, hpc]
  have hpure : LeakPureOnCore 0 (feSubBodyLeak 0x0544#32 xPtr yPtr ++
      [.fetch (0x0544#32 + 190#32) 2, .jump] ++ lazyFoldSubLeak 0x04e8#32 outPtr ra) :=
    leakPureOnCore_of_checkLeakPure (by
      simpa [checkLeakPure, feSubBodyLeak, lazyAddSubLimbLeak, lazyFoldSubLeak] using
        c0_feSub_pure_cert)
  have hrel0 := bioImemKrakenRel_mkKrakenStateRange (cid := 0) (baseWord := 844)
    (by decide +kernel) (by decide +kernel) hload hnt hnp (by rw [hpc]; decide)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.regs.get .a0 = outPtr ∧
    ks.data.regs.get .sp = c₀.regs.get .sp ∧
    ks.data.regs.get .ra = ra ∧
    ∃ out : Fe8,
      out.val = feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
      (out.val : Int) % (p256 : Int) =
        (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
      ks.data.dmem =⋆ fe8At outPtr out ⋆ rangeFrame 844 im₀ outPtr 8
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes 0) 0#32)
      (fun st => st.leak = (feSubBodyLeak 0x0544#32 xPtr yPtr ++
          [.fetch (0x0544#32 + 190#32) 2, .jump] ++ lazyFoldSubLeak 0x04e8#32 outPtr ra) ∧ Q st.ms)
      ⟨mkKrakenStateRange 844 c₀ im₀, []⟩ := by
    rw [show mkKrakenStateRange 844 c₀ im₀ = ⟨(mkKrakenStateRange 844 c₀ im₀).data,
      pcAt 0x0544#32 0⟩ by
      cases h : mkKrakenStateRange 844 c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', ha0', hsp', hra', ⟨out, hval, _, hmod, hsep⟩, hlk⟩
    have hra0 : (mkKrakenStateRange 844 c₀ im₀).data.regs.get .ra = ra := hra
    have hsp0 : (mkKrakenStateRange 844 c₀ im₀).data.regs.get .sp = c₀.regs.get .sp := rfl
    rw [hra0] at hpc' hra' hlk
    rw [hsp0] at hsp'
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', ha0', hsp', hra', out, hval, hmod, hsep⟩
  have hstoreL : ∀ a mw, LeakEvent.store a mw ∈
      (feSubBodyLeak 0x0544#32 xPtr yPtr ++ [.fetch (0x0544#32 + 190#32) 2, .jump] ++
        lazyFoldSubLeak 0x04e8#32 outPtr ra) → coreStackBase 0 ≤ a.toNat := by
    intro a mw hmem
    have hloOut := hout.1.1
    have hhiOut := hout.2
    simp only [feSubBodyLeak, lazyAddSubLimbLeak, lazyFoldSubLeak, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, reduceCtorEq, false_or, or_false, LeakEvent.store.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ <;> first | exact hloOut | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine (coreObsIoExec_of_kraken_ct_range (cid := 0) (baseWord := 844) (Q := Q)
    (by decide +kernel) (by decide +kernel) hload hrel0
    (imemRangeDmem_dom 844 (by decide +kernel) im₀) hpure hstoreL hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', ha0', hsp', hra', out, hval, hmod, hsep⟩,
      hld', hr', hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have ⟨hfe, hagOut⟩ := imem_of_rel_fe8At_range hr' hag' hout.1.2.2
    (by have := hout.1.1; omega) hout.2 hsep
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, ?_, by rw [hfe]; exact hval, by rw [hfe]; exact hmod,
    hagOut⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .a0 (by decide), ha0']
  · rw [hregsR .sp (by decide), hsp']
  · rw [hregsR .ra (by decide), hra']

theorem feSub_c0_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr yPtr ra : BitVec 32}
    (hload : coreImemLoaded 0 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0544#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = yPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 0 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 0 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 0 (feSubTrace 0x0544#32 0x04e8#32 outPtr xPtr yPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 0 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val =
          feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  feSub_core_exec c0_feSub_pure_cert feSubBody_subimage_ecdh_4core_c0
    lazyFoldSub_subimage_ecdh_4core_c0 (by decide) (by decide)
    c0_feSub_jal_cert (by decide) hload hnt hnp hpc ha0 ha1 ha2 hra hout hx hy

theorem feSub_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr yPtr ra : BitVec 32}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x04dc#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = yPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 1 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 1 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1 (feSubTrace 0x04dc#32 0x0480#32 outPtr xPtr yPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val =
          feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  feSub_core_exec c1_feSub_pure_cert feSubBody_subimage_ecdh_4core_c1
    lazyFoldSub_subimage_ecdh_4core_c1 (by decide) (by decide)
    c1_feSub_jal_cert (by decide) hload hnt hnp hpc ha0 ha1 ha2 hra hout hx hy

theorem feSub_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr yPtr ra : BitVec 32}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x05c8#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (ha2 : c₀.regs.get .a2 = yPtr) (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000)
    (hy : isCoreStackAddr 3 yPtr ∧ yPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3 (feSubTrace 0x05c8#32 0x04a8#32 outPtr xPtr yPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val =
          feLazySub (imemReadFe8 im₀ xPtr).val (imemReadFe8 im₀ yPtr).val ∧
        ((imemReadFe8 im' outPtr).val : Int) % (p256 : Int) =
          (((imemReadFe8 im₀ xPtr).val : Int) - ((imemReadFe8 im₀ yPtr).val : Int)) % (p256 : Int) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  feSub_core_exec c3_feSub_pure_cert feSubBody_subimage_ecdh_4core_c3
    lazyFoldSub_subimage_ecdh_4core_c3 (by decide) (by decide)
    c3_feSub_jal_cert (by decide) hload hnt hnp hpc ha0 ha1 ha2 hra hout hx hy

theorem feFreeze_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x059c#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 1 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1 (feFreezeTrace 0x059c#32 0x0424#32 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val = (imemReadFe8 im₀ xPtr).val % p256 ∧
        (imemReadFe8 im' outPtr).val < p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  feFreeze_core_exec c1_feFreeze_pure_cert feFreezeBody_subimage_ecdh_4core_c1
    lazyFoldAdd_subimage_ecdh_4core_c1 (by decide) (by decide)
    c1_feFreeze_jal_cert (by decide) hload hnt hnp hpc ha0 ha1 hra hout hx

theorem feFreeze_c2_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x02e0#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 2 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 2 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 2 (feFreezeTrace 0x02e0#32 0x0228#32 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val = (imemReadFe8 im₀ xPtr).val % p256 ∧
        (imemReadFe8 im' outPtr).val < p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  feFreeze_core_exec c2_feFreeze_pure_cert feFreezeBody_subimage_ecdh_4core_c2
    lazyFoldAdd_subimage_ecdh_4core_c2 (by decide) (by decide)
    c2_feFreeze_jal_cert (by decide) hload hnt hnp hpc ha0 ha1 hra hout hx

theorem feFreeze_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {outPtr xPtr ra : BitVec 32}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0688#32) (ha0 : c₀.regs.get .a0 = outPtr) (ha1 : c₀.regs.get .a1 = xPtr)
    (hra : c₀.regs.get .ra = ra)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hx : isCoreStackAddr 3 xPtr ∧ xPtr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3 (feFreezeTrace 0x0688#32 0x044c#32 outPtr xPtr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        (imemReadFe8 im' outPtr).val = (imemReadFe8 im₀ xPtr).val % p256 ∧
        (imemReadFe8 im' outPtr).val < p256 ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  feFreeze_core_exec c3_feFreeze_pure_cert feFreezeBody_subimage_ecdh_4core_c3
    lazyFoldAdd_subimage_ecdh_4core_c3 (by decide) (by decide)
    c3_feFreeze_jal_cert (by decide) hload hnt hnp hpc ha0 ha1 hra hout hx

/-! ## 3. `.Lmont_red8_lazy` Lifted Spec (`c0@0x06b8`, `c1@0x06fc`, `c3@0x06e0`) -/

private theorem montRed8FrameReadable_of_imem {cid : CoreId} {im : Imem} {sp0 : BitVec 32}
    {T : Fe16} {savedRa outPtr : BitVec 32}
    (hsp : isCoreStackAddr cid sp0 ∧ sp0.toNat + 72 ≤ 0x1000)
    (hlo : imemReadFe8 im sp0 = T.lo)
    (hhi0 : im.readWord (BitVec.ofNat 10 ((sp0 + 32#32).toNat / 4)) = T.hi.l0)
    (hhi1 : im.readWord (BitVec.ofNat 10 ((sp0 + 36#32).toNat / 4)) = T.hi.l1)
    (hhi2 : im.readWord (BitVec.ofNat 10 ((sp0 + 40#32).toNat / 4)) = T.hi.l2)
    (hhi3 : im.readWord (BitVec.ofNat 10 ((sp0 + 44#32).toNat / 4)) = T.hi.l3)
    (hhi4 : im.readWord (BitVec.ofNat 10 ((sp0 + 48#32).toNat / 4)) = T.hi.l4)
    (hhi5 : im.readWord (BitVec.ofNat 10 ((sp0 + 52#32).toNat / 4)) = T.hi.l5)
    (hhi6 : im.readWord (BitVec.ofNat 10 ((sp0 + 56#32).toNat / 4)) = T.hi.l6)
    (hra : im.readWord (BitVec.ofNat 10 ((sp0 + 64#32).toNat / 4)) = savedRa)
    (hout : im.readWord (BitVec.ofNat 10 ((sp0 + 68#32).toNat / 4)) = outPtr) :
    MontRed8FrameReadable (imemStackDmem cid im) sp0 T savedRa outPtr := by
  have h1w : ∀ (off : Nat), off % 4 = 0 → off + 4 ≤ 72 →
      ∃ R, imemStackDmem cid im =⋆
        Eq ((UInt32.ofBitVec (im.readWord (BitVec.ofNat 10 ((sp0 +
          BitVec.ofNat 32 off).toNat / 4)))).At
          (sp0 + BitVec.ofNat 32 off)) ⋆ R := fun off hoff hle => by
    have hsp0 := hsp.1.1; have hsp1 := hsp.1.2.1; have hsp2 := hsp.1.2.2; have hsp3 := hsp.2
    have ha : (sp0 + BitVec.ofNat 32 off).toNat = sp0.toNat + off := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsep := imemStackDmem_sep_words cid im (sp0 + BitVec.ofNat 32 off) 1
      (by omega) (by omega) (by omega)
    unfold imemReadWords wordsAt at hsep
    exact ⟨_, by ecancel⟩
  refine ⟨hlo ▸ imemStackDmem_fe8Readable cid im sp0 hsp.1.2.2 hsp.1.1 (by omega),
    hhi0 ▸ h1w 32 (by decide) (by decide), hhi1 ▸ h1w 36 (by decide) (by decide),
    hhi2 ▸ h1w 40 (by decide) (by decide), hhi3 ▸ h1w 44 (by decide) (by decide),
    hhi4 ▸ h1w 48 (by decide) (by decide), hhi5 ▸ h1w 52 (by decide) (by decide),
    hhi6 ▸ h1w 56 (by decide) (by decide), hra ▸ h1w 64 (by decide) (by decide),
    hout ▸ h1w 68 (by decide) (by decide)⟩

noncomputable def montRed8LazyTrace (redBase foldBase sp0 outPtr savedRa : BitVec 32) :
    List CoreStepSpec :=
  pureStepsOfLeak (montRed8BodyLeak redBase sp0 ++
    [.fetch (redBase + 468#32) 4, .jump] ++
    lazyFoldAddLeak foldBase outPtr savedRa)

private theorem montRed8Lazy_spec_exact {img : ByteArray}
    {baseAddr redBase foldBase sp0 savedRa outPtr : BitVec 32}
    {T : Fe16} {old : Fe8} {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    {delta : Int64}
    (halImg : baseAddr.toNat % 2 = 0) (hfitImg : baseAddr.toNat + img.size ≤ 2 ^ 32)
    (hsubRed : SubImageAt img montRed8BodySubr baseAddr redBase)
    (hsubFold : SubImageAt img lazyFoldAddSubr baseAddr foldBase)
    (halRed : redBase.toNat % 2 = 0) (halFold : foldBase.toNat % 2 = 0)
    (hjOff : redBase.toNat - baseAddr.toNat + 468 < img.size)
    (hjDec : decodeAt img (redBase.toNat - baseAddr.toNat + 468) =
      some (4, ⟨.JAL .x0 (.int64 delta)⟩))
    (hjTarget : ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt =
      ((foldBase.toNat - baseAddr.toNat : Nat) : Int))
    (hspAl : isAligned .W32 sp0 = true) (houtAl : isAligned .W32 outPtr = true)
    (hsp : d.regs.get .sp = sp0) (ht2 : d.regs.get .t2 = T.hi.l7)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1))
    (hframe : MontRed8FrameReadable d.dmem sp0 T savedRa outPtr)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x img baseAddr)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .ra = savedRa ∧
        st.ms.data.regs.get .sp = sp0 + 80#32 ∧
        (∃ out : Fe8,
          out.val = montRed8LazyVal T.val ∧
          (out.val * 2 ^ 256) % p256 = T.val % p256 ∧
          (∀ x y : Nat, T.val = x * y → out.val % p256 = montMul x y) ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ montRed8BodyLeak redBase sp0 ++
          [.fetch (redBase + 468#32) 4, .jump] ++
          lazyFoldAddLeak foldBase outPtr savedRa)
      ⟨⟨d, pcAt redBase 0⟩, tr⟩ := by
  have hfitB : redBase.toNat + montRed8BodySubr.size ≤ 2 ^ 32 := by
    have := hsubRed.1
    have := hsubRed.2.2.1
    omega
  have hfitF : foldBase.toNat + lazyFoldAddSubr.size ≤ 2 ^ 32 := by
    have := hsubFold.1
    have := hsubFold.2.2.1
    omega
  have hev1 := eventually_byteStepCT_subimage hsubRed
    (montRed8Body_spec (tr := tr) halRed hfitB hspAl hsp ht2 (Or.inr hTle) hframe)
  refine eventually_trans _ _ _ _ hev1 fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hdm1, ha01, hra1, hsp1,
    ⟨u, M, hMlt, hs01, hs11, hgp1, htp1, hx261, hx271, ha11, ha21, hc8le1, hid⟩, hlk1⟩
  have hpc1Eq : st1.ms.pc = pcAt baseAddr (redBase.toNat - baseAddr.toNat + 468) := by
    rw [hpc1]
    unfold pcAt
    apply congrArg (fun v : BitVec 32 => Int64.ofBitVec (v.zeroExtend 64))
    apply BitVec.eq_of_toNat_eq
    have := hsubRed.2.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases st1 with ⟨⟨d1, pc1⟩, tr1⟩
  dsimp only at hpc1Eq hdm1 ha01 hra1 hsp1 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 hc8le1 hlk1
  subst hpc1Eq hlk1
  have hleBase := hsubFold.2.1
  have hloJ : 0 ≤ ((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt := by omega
  have htoNatJ : (((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt).toNat =
      foldBase.toNat - baseAddr.toNat := by omega
  refine reloc_jal_step (sz := 4) (rd := .x0) (delta := delta) halImg hfitImg hjOff hjDec hloJ
    (by have := hsubFold.2.2.1; have := hsubFold.1; omega) (by rw [htoNatJ]; omega) ?_
  have hx0 : d1.regs.set .x0
      (baseAddr + BitVec.ofNat 32 (redBase.toNat - baseAddr.toNat + 468 + 4)) =
      d1.regs := rfl
  have hpcFold : pcAt baseAddr
      (((redBase.toNat - baseAddr.toNat + 468 : Nat) : Int) + delta.toInt).toNat =
      pcAt foldBase 0 := by
    rw [htoNatJ]
    unfold pcAt
    apply congrArg (fun v : BitVec 32 => Int64.ofBitVec (v.zeroExtend 64))
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hx0, hpcFold]
  have hev2 := eventually_byteStepCT_subimage hsubFold
    (lazyFoldAdd_spec (tr := tr ++ montRed8BodyLeak redBase sp0 ++
        [.fetch (baseAddr + BitVec.ofNat 32 (redBase.toNat - baseAddr.toNat + 468)) 4, .jump])
      halFold hfitF houtAl (by omega) ha01 hs01 hs11 hgp1 htp1 hx261 hx271 ha11 ha21 rfl
      (hdm1.symm ▸ hmem))
  refine eventually_weaken _ _ _ _ (fun st2 h2 => ?_) hev2
  rcases h2 with ⟨hpc2, ha02, hsp2, hra2, ⟨out, houtVal, hdm2⟩, hlk2⟩
  have ⟨hvalExact, hcong, hmulSpec⟩ :=
    montRed8_arith_bundle hTle hMlt u.val_lt hc8le1 hid houtVal
  have hfetchEq : baseAddr + BitVec.ofNat 32 (redBase.toNat - baseAddr.toNat + 468) =
      redBase + 468#32 := by
    apply BitVec.eq_of_toNat_eq
    have := hsubRed.2.1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hra1] at hpc2 hra2 hlk2
  rw [hsp1] at hsp2
  rw [hfetchEq] at hlk2
  exact ⟨hpc2, ha02, hra2, hsp2, ⟨out, hvalExact, hcong, hmulSpec, hdm2⟩, hlk2⟩

theorem montRed8Lazy_core_exec {cid : CoreId} {redBase foldBase : BitVec 32} {delta : Int64}
    (hpureCert : checkLeakPure cid (montRed8BodyLeak redBase 0#32 ++
      [.fetch (redBase + 468#32) 4, .jump] ++ lazyFoldAddLeak foldBase 0#32 0#32) = true)
    (hsubR : SubImageAt (coreBytes cid) montRed8BodySubr 0#32 redBase)
    (hsubF : SubImageAt (coreBytes cid) lazyFoldAddSubr 0#32 foldBase)
    (halR : redBase.toNat % 2 = 0) (halF : foldBase.toNat % 2 = 0)
    (hjChk : checkCoreJal0 cid (redBase.toNat + 468) 4 delta = true)
    (hjTgt : ((redBase.toNat + 468 : Nat) : Int) + delta.toInt = (foldBase.toNat : Int))
    {c₀ : BioCoreState} {im₀ : Imem} {sp0 savedRa outPtr : BitVec 32} {T : Fe16}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = redBase) (hspReg : c₀.regs.get .sp = sp0) (ht2 : c₀.regs.get .t2 = T.hi.l7)
    (hsp : isCoreStackAddr cid sp0 ∧ sp0.toNat + 72 ≤ 0x1000)
    (hout : isCoreStackAddr cid outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1))
    (hTlo : imemReadFe8 im₀ sp0 = T.lo)
    (hhi0 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 32#32).toNat / 4)) = T.hi.l0)
    (hhi1 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 36#32).toNat / 4)) = T.hi.l1)
    (hhi2 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 40#32).toNat / 4)) = T.hi.l2)
    (hhi3 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 44#32).toNat / 4)) = T.hi.l3)
    (hhi4 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 48#32).toNat / 4)) = T.hi.l4)
    (hhi5 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 52#32).toNat / 4)) = T.hi.l5)
    (hhi6 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 56#32).toNat / 4)) = T.hi.l6)
    (hsavedRa : im₀.readWord (BitVec.ofNat 10 ((sp0 + 64#32).toNat / 4)) = savedRa)
    (houtSlot : im₀.readWord (BitVec.ofNat 10 ((sp0 + 68#32).toNat / 4)) = outPtr) :
    CoreObsIoExec cid (montRed8LazyTrace redBase foldBase sp0 outPtr savedRa)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = savedRa &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = savedRa ∧ c'.regs.get .sp = sp0 + 80#32 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal T.val ∧
        ((imemReadFe8 im' outPtr).val * 2 ^ 256) % p256 = T.val % p256 ∧
        (∀ x y : Nat, T.val = x * y → (imemReadFe8 im' outPtr).val % p256 = montMul x y) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) := by
  have hjDec := decodeAt_coreBytes_of_checkJal0 hjChk
  have hfitJ : redBase.toNat - (0#32 : BitVec 32).toNat + 468 < (coreBytes cid).size := by
    rw [coreBytes_size cid]
    simp only [BitVec.toNat_ofNat]
    unfold checkCoreJal0 at hjChk
    split at hjChk
    · rename_i hbd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd; omega
    · cases hjChk
  have hev := montRed8Lazy_spec_exact (img := coreBytes cid) (baseAddr := 0#32) (redBase := redBase)
    (foldBase := foldBase) (sp0 := sp0) (savedRa := savedRa) (outPtr := outPtr) (T := T)
    (old := imemReadFe8 im₀ outPtr) (d := (mkKrakenState cid c₀ im₀).data)
    (R := stackFrame cid im₀ outPtr 8) (tr := []) (delta := delta)
    (by decide) (coreBytes_fit_u32 cid) hsubR hsubF halR halF hfitJ
    (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] using hjDec)
    (by simpa only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] using hjTgt)
    (isAligned32_of_mod4 hsp.1.2.2) (isAligned32_of_mod4 hout.1.2.2) hspReg ht2 hTle
    (montRed8FrameReadable_of_imem hsp hTlo hhi0 hhi1 hhi2 hhi3 hhi4 hhi5 hhi6 hsavedRa houtSlot)
    (imemStackDmem_sep_fe8 cid im₀ outPtr hout.1.2.2 hout.1.1 hout.2)
  have hpcEq : (mkKrakenState cid c₀ im₀).pc = pcAt redBase 0 := by simp [mkKrakenState, pcAt, hpc]
  have hpure : LeakPureOnCore cid (montRed8BodyLeak redBase sp0 ++
      [.fetch (redBase + 468#32) 4, .jump] ++ lazyFoldAddLeak foldBase outPtr savedRa) := by
    have hspEq : checkLeakPure cid (montRed8BodyLeak redBase sp0 ++
        [.fetch (redBase + 468#32) 4, .jump] ++ lazyFoldAddLeak foldBase outPtr savedRa) =
      checkLeakPure cid (montRed8BodyLeak redBase 0#32 ++
        [.fetch (redBase + 468#32) 4, .jump] ++ lazyFoldAddLeak foldBase 0#32 0#32) := by
      have hlo : checkLeakPure cid (montRed8LoLeak redBase sp0) =
          checkLeakPure cid (montRed8LoLeak redBase 0#32) := by
        unfold montRed8LoLeak checkLeakPure
        simp only [List.all_cons, List.all_nil]
      have hmid : checkLeakPure cid (montRed8MidLeak redBase sp0) =
          checkLeakPure cid (montRed8MidLeak redBase 0#32) := by
        unfold montRed8MidLeak
        simp only [checkLeakPure_append, checkLeakPure_montRed8LimbLeak]
      have hhi : checkLeakPure cid (montRed8HiLeak redBase sp0) =
          checkLeakPure cid (montRed8HiLeak redBase 0#32) := by
        unfold montRed8HiLeak
        simp only [checkLeakPure_append, checkLeakPure_montRed8LimbLeak]
        unfold checkLeakPure
        simp only [List.all_cons, List.all_nil]
      have hfold : checkLeakPure cid (lazyFoldAddLeak foldBase outPtr savedRa) =
          checkLeakPure cid (lazyFoldAddLeak foldBase 0#32 0#32) := by
        unfold lazyFoldAddLeak checkLeakPure
        simp only [List.all_cons, List.all_nil]
      unfold montRed8BodyLeak
      simp only [checkLeakPure_append, hlo, hmid, hhi, hfold]
    exact leakPureOnCore_of_checkLeakPure (hspEq.trans hpureCert)
  have hrel0 := bioImemKrakenRel_mkKrakenState hload hnt hnp (by rw [hpc]; exact halR)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.regs.get .a0 = outPtr ∧
    ks.data.regs.get .ra = savedRa ∧
    ks.data.regs.get .sp = sp0 + 80#32 ∧
    ∃ out : Fe8,
      out.val = montRed8LazyVal T.val ∧
      (out.val * 2 ^ 256) % p256 = T.val % p256 ∧
      (∀ x y : Nat, T.val = x * y → out.val % p256 = montMul x y) ∧
      ks.data.dmem =⋆ fe8At outPtr out ⋆ stackFrame cid im₀ outPtr 8
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = (montRed8BodyLeak redBase sp0 ++
          [.fetch (redBase + 468#32) 4,
            .jump] ++ lazyFoldAddLeak foldBase outPtr savedRa) ∧ Q st.ms)
      ⟨mkKrakenState cid c₀ im₀, []⟩ := by
    rw [show mkKrakenState cid c₀ im₀ = ⟨(mkKrakenState cid c₀ im₀).data, pcAt redBase 0⟩ by
      cases h : mkKrakenState cid c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', ha0', hra', hsp', ⟨out, hval, hmod, hmul, hsep⟩, hlk⟩
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', ha0', hra', hsp', out, hval, hmod, hmul, hsep⟩
  refine (coreObsIoExec_of_kraken_ct (Q :=
    Q) hload hrel0 (imemStackDmem_dom cid im₀) hpure hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', ha0', hra', hsp', out, hval, hmod, hmul, hsep⟩, hld',
      hr', hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have ⟨hfe, hagOut⟩ := imem_of_rel_fe8At hr' hag' hout.1.2.2 hout.1.1 hout.2 hsep
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, ?_, by rw [hfe]; exact hval, by rw [hfe]; exact hmod,
    by rw [hfe]; exact hmul, hagOut⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .a0 (by decide), ha0']
  · rw [hregsR .ra (by decide), hra']
  · rw [hregsR .sp (by decide), hsp']

private theorem c0_montRed8_pure_cert :
    checkLeakPure 0 (montRed8BodyLeak 0x06b8#32 0#32 ++
      [.fetch (0x06b8#32 + 468#32) 4, .jump] ++ lazyFoldAddLeak 0x048c#32 0#32 0#32) = true := by
  decide +kernel
private theorem c0_montRed8_jal_cert : checkCoreJal0 0 (0x06b8 + 468) 4 (-1024) = true := by
  decide +kernel
private theorem c1_montRed8_pure_cert :
    checkLeakPure 1 (montRed8BodyLeak 0x06fc#32 0#32 ++
      [.fetch (0x06fc#32 + 468#32) 4, .jump] ++ lazyFoldAddLeak 0x0424#32 0#32 0#32) = true := by
  decide +kernel
private theorem c1_montRed8_jal_cert : checkCoreJal0 1 (0x06fc + 468) 4 (-1196) = true := by
  decide +kernel
private theorem c3_montRed8_pure_cert :
    checkLeakPure 3 (montRed8BodyLeak 0x06e0#32 0#32 ++
      [.fetch (0x06e0#32 + 468#32) 4, .jump] ++ lazyFoldAddLeak 0x044c#32 0#32 0#32) = true := by
  decide +kernel
private theorem c3_montRed8_jal_cert : checkCoreJal0 3 (0x06e0 + 468) 4 (-1128) = true := by
  decide +kernel

theorem montRed8Lazy_c0_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 savedRa outPtr : BitVec 32}
    {T : Fe16} (hload : coreImemLoaded 0 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x06b8#32) (hspReg : c₀.regs.get .sp = sp0) (ht2 : c₀.regs.get .t2 = T.hi.l7)
    (hsp : isCoreStackAddr 0 sp0 ∧ sp0.toNat + 72 ≤ 0x1000)
    (hout : isCoreStackAddr 0 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) (hTlo : imemReadFe8 im₀ sp0 = T.lo)
    (hhi0 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 32#32).toNat / 4)) = T.hi.l0)
    (hhi1 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 36#32).toNat / 4)) = T.hi.l1)
    (hhi2 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 40#32).toNat / 4)) = T.hi.l2)
    (hhi3 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 44#32).toNat / 4)) = T.hi.l3)
    (hhi4 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 48#32).toNat / 4)) = T.hi.l4)
    (hhi5 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 52#32).toNat / 4)) = T.hi.l5)
    (hhi6 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 56#32).toNat / 4)) = T.hi.l6)
    (hsavedRa : im₀.readWord (BitVec.ofNat 10 ((sp0 + 64#32).toNat / 4)) = savedRa)
    (houtSlot : im₀.readWord (BitVec.ofNat 10 ((sp0 + 68#32).toNat / 4)) = outPtr) :
    CoreObsIoExec 0 (montRed8LazyTrace 0x06b8#32 0x048c#32 sp0 outPtr savedRa)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 0 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = savedRa &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = savedRa ∧ c'.regs.get .sp = sp0 + 80#32 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal T.val ∧
        ((imemReadFe8 im' outPtr).val * 2 ^ 256) % p256 = T.val % p256 ∧
        (∀ x y : Nat, T.val = x * y → (imemReadFe8 im' outPtr).val % p256 = montMul x y) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  montRed8Lazy_core_exec c0_montRed8_pure_cert montRed8Body_subimage_ecdh_4core_c0
    lazyFoldAdd_subimage_ecdh_4core_c0 (by decide) (by decide)
    c0_montRed8_jal_cert (by decide) hload hnt hnp hpc hspReg ht2 hsp
    hout hTle hTlo hhi0 hhi1 hhi2 hhi3 hhi4 hhi5 hhi6 hsavedRa houtSlot

theorem montRed8Lazy_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 savedRa outPtr : BitVec 32}
    {T : Fe16} (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x06fc#32) (hspReg : c₀.regs.get .sp = sp0) (ht2 : c₀.regs.get .t2 = T.hi.l7)
    (hsp : isCoreStackAddr 1 sp0 ∧ sp0.toNat + 72 ≤ 0x1000)
    (hout : isCoreStackAddr 1 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) (hTlo : imemReadFe8 im₀ sp0 = T.lo)
    (hhi0 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 32#32).toNat / 4)) = T.hi.l0)
    (hhi1 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 36#32).toNat / 4)) = T.hi.l1)
    (hhi2 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 40#32).toNat / 4)) = T.hi.l2)
    (hhi3 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 44#32).toNat / 4)) = T.hi.l3)
    (hhi4 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 48#32).toNat / 4)) = T.hi.l4)
    (hhi5 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 52#32).toNat / 4)) = T.hi.l5)
    (hhi6 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 56#32).toNat / 4)) = T.hi.l6)
    (hsavedRa : im₀.readWord (BitVec.ofNat 10 ((sp0 + 64#32).toNat / 4)) = savedRa)
    (houtSlot : im₀.readWord (BitVec.ofNat 10 ((sp0 + 68#32).toNat / 4)) = outPtr) :
    CoreObsIoExec 1 (montRed8LazyTrace 0x06fc#32 0x0424#32 sp0 outPtr savedRa)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = savedRa &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = savedRa ∧ c'.regs.get .sp = sp0 + 80#32 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal T.val ∧
        ((imemReadFe8 im' outPtr).val * 2 ^ 256) % p256 = T.val % p256 ∧
        (∀ x y : Nat, T.val = x * y → (imemReadFe8 im' outPtr).val % p256 = montMul x y) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  montRed8Lazy_core_exec c1_montRed8_pure_cert montRed8Body_subimage_ecdh_4core_c1
    lazyFoldAdd_subimage_ecdh_4core_c1 (by decide) (by decide)
    c1_montRed8_jal_cert (by decide) hload hnt hnp hpc hspReg ht2 hsp
    hout hTle hTlo hhi0 hhi1 hhi2 hhi3 hhi4 hhi5 hhi6 hsavedRa houtSlot

theorem montRed8Lazy_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {sp0 savedRa outPtr : BitVec 32}
    {T : Fe16} (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x06e0#32) (hspReg : c₀.regs.get .sp = sp0) (ht2 : c₀.regs.get .t2 = T.hi.l7)
    (hsp : isCoreStackAddr 3 sp0 ∧ sp0.toNat + 72 ≤ 0x1000)
    (hout : isCoreStackAddr 3 outPtr ∧ outPtr.toNat + 32 ≤ 0x1000)
    (hTle : T.val ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1)) (hTlo : imemReadFe8 im₀ sp0 = T.lo)
    (hhi0 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 32#32).toNat / 4)) = T.hi.l0)
    (hhi1 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 36#32).toNat / 4)) = T.hi.l1)
    (hhi2 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 40#32).toNat / 4)) = T.hi.l2)
    (hhi3 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 44#32).toNat / 4)) = T.hi.l3)
    (hhi4 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 48#32).toNat / 4)) = T.hi.l4)
    (hhi5 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 52#32).toNat / 4)) = T.hi.l5)
    (hhi6 : im₀.readWord (BitVec.ofNat 10 ((sp0 + 56#32).toNat / 4)) = T.hi.l6)
    (hsavedRa : im₀.readWord (BitVec.ofNat 10 ((sp0 + 64#32).toNat / 4)) = savedRa)
    (houtSlot : im₀.readWord (BitVec.ofNat 10 ((sp0 + 68#32).toNat / 4)) = outPtr) :
    CoreObsIoExec 3 (montRed8LazyTrace 0x06e0#32 0x044c#32 sp0 outPtr savedRa)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = savedRa &&& ~~~1#32 ∧ c'.regs.get .a0 = outPtr ∧
        c'.regs.get .ra = savedRa ∧ c'.regs.get .sp = sp0 + 80#32 ∧
        (imemReadFe8 im' outPtr).val = montRed8LazyVal T.val ∧
        ((imemReadFe8 im' outPtr).val * 2 ^ 256) % p256 = T.val % p256 ∧
        (∀ x y : Nat, T.val = x * y → (imemReadFe8 im' outPtr).val % p256 = montMul x y) ∧
        imemAgreeOutside im₀ im' (outPtr.toNat / 4) (outPtr.toNat / 4 + 8)) :=
  montRed8Lazy_core_exec c3_montRed8_pure_cert montRed8Body_subimage_ecdh_4core_c3
    lazyFoldAdd_subimage_ecdh_4core_c3 (by decide) (by decide)
    c3_montRed8_jal_cert (by decide) hload hnt hnp hpc hspReg ht2 hsp
    hout hTle hTlo hhi0 hhi1 hhi2 hhi3 hhi4 hhi5 hhi6 hsavedRa houtSlot

/-! ## 4. `zero_w` & `is_zero_mask` Lifted Specs -/

noncomputable def zeroWTrace (subrBase dstPtr ra : BitVec 32) (n : Nat) : List CoreStepSpec :=
  pureStepsOfLeak (zeroWLoopLeak subrBase dstPtr n ++
    [.fetch (subrBase + 10#32) 2, .jalr (ra &&& ~~~1#32)])

theorem zeroW_core_exec {cid : CoreId} {subrBase : BitVec 32}
    (hpureLoop : checkLeakPure cid (zeroWLoopLeak subrBase 0#32 1) = true)
    (hpureRet : checkPurePc cid (subrBase + 10#32).toNat = true)
    (hsub : SubImageAt (coreBytes cid) zeroWSubr 0#32 subrBase)
    (hal : subrBase.toNat % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {dstPtr ra : BitVec 32} {n : Nat}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = subrBase) (ha0 : c₀.regs.get .a0 = dstPtr)
    (ha1 : c₀.regs.get .a1 = BitVec.ofNat 32 n) (hra : c₀.regs.get .ra = ra)
    (hn1 : 1 ≤ n) (hdst : isCoreStackAddr cid dstPtr ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    CoreObsIoExec cid (zeroWTrace subrBase dstPtr ra n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        imemReadWords im' dstPtr n = List.replicate n 0#32 ∧
        imemAgreeOutside im₀ im' (dstPtr.toNat / 4) (dstPtr.toNat / 4 + n)) := by
  have hfit : subrBase.toNat + zeroWSubr.size ≤ 2 ^ 32 := by
    have := hsub.1; have := hsub.2.2.1; omega
  have hlen : (imemReadWords im₀ dstPtr n).length = n := imemReadWords_length im₀ dstPtr n
  have hev := eventually_byteStepCT_subimage hsub (zeroW_spec (subrBase := subrBase)
    (dstPtr := dstPtr) (dst := imemReadWords im₀ dstPtr n) (d := (mkKrakenState cid c₀ im₀).data)
    (R := stackFrame cid im₀ dstPtr n) (tr := []) hal hfit (by omega) (by omega)
    (isAligned32_of_mod4 hdst.1.2.2) ha0 (by rw [hlen]; exact ha1)
    (imemStackDmem_sep_words cid im₀ dstPtr n hdst.1.2.2 hdst.1.1 hdst.2))
  have hpcEq : (mkKrakenState cid c₀ im₀).pc = pcAt subrBase 0 := by simp [mkKrakenState, pcAt, hpc]
  have hpure : LeakPureOnCore cid (zeroWLoopLeak subrBase dstPtr n ++
      [.fetch (subrBase + 10#32) 2, .jalr (ra &&& ~~~1#32)]) :=
    leakPureOnCore_append
      (leakPureOnCore_of_checkLeakPure (checkLeakPure_zeroWLoop cid subrBase dstPtr n hpureLoop))
      (leakPureOnCore_of_checkLeakPure (by
        simp only [checkLeakPure, List.all_cons, List.all_nil,
          Bool.and_true, hpureRet]))
  have hrel0 := bioImemKrakenRel_mkKrakenState hload hnt hnp (by rw [hpc]; exact hal)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.regs.get .sp = c₀.regs.get .sp ∧ ks.data.regs.get .ra = ra ∧
    ks.data.dmem =⋆ wordsAt dstPtr (List.replicate n 0#32) ⋆ stackFrame cid im₀ dstPtr n
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = (zeroWLoopLeak subrBase dstPtr n ++
          [.fetch (subrBase + 10#32) 2, .jalr (ra &&& ~~~1#32)]) ∧ Q st.ms)
      ⟨mkKrakenState cid c₀ im₀, []⟩ := by
    rw [show mkKrakenState cid c₀ im₀ = ⟨(mkKrakenState cid c₀ im₀).data, pcAt subrBase 0⟩ by
      cases h : mkKrakenState cid c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', hsp', hra', hsep, hlk⟩
    have hra0 : (mkKrakenState cid c₀ im₀).data.regs.get .ra = ra := hra
    have hsp0 : (mkKrakenState cid c₀ im₀).data.regs.get .sp = c₀.regs.get .sp := rfl
    rw [hra0] at hpc' hra' hlk
    rw [hsp0] at hsp'
    rw [hlen] at hsep hlk
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', hsp', hra', hsep⟩
  refine (coreObsIoExec_of_kraken_ct (Q :=
    Q) hload hrel0 (imemStackDmem_dom cid im₀) hpure hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', hsp', hra', hsep⟩, hld', hr', hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have ⟨hw, hagOut⟩ :=
    imem_of_rel_wordsAt (ws' := List.replicate n 0#32) hr' hag' hdst.1.2.2 hdst.1.1
    (by simp [hdst.2]) (by simpa using hsep)
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, by simpa using hw, by simpa using hagOut⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .sp (by decide), hsp']
  · rw [hregsR .ra (by decide), hra']

noncomputable def isZeroMaskTrace (subrBase ptr ra : BitVec 32) : List CoreStepSpec :=
  pureStepsOfLeak ([.fetch subrBase 2, .fetch (subrBase + 2#32) 2] ++
    isZeroMaskLoopLeak subrBase ptr 8 ++
    [.fetch (subrBase + 14#32) 4, .fetch (subrBase + 18#32) 4,
     .fetch (subrBase + 22#32) 2, .jalr (ra &&& ~~~1#32)])

theorem isZeroMask_core_exec {cid : CoreId} {subrBase : BitVec 32}
    (hpurePro : checkLeakPure cid [.fetch subrBase 2, .fetch (subrBase + 2#32) 2] = true)
    (hpureLoop : checkLeakPure cid (isZeroMaskLoopLeak subrBase 0#32 1) = true)
    (hpureEpi : checkLeakPure cid [.fetch (subrBase + 14#32) 4, .fetch (subrBase + 18#32) 4,
      .fetch (subrBase + 22#32) 2] = true)
    (hsub : SubImageAt (coreBytes cid) isZeroMaskSubr 0#32 subrBase)
    (hal : subrBase.toNat % 2 = 0)
    {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32}
    (hload : coreImemLoaded cid im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = subrBase) (ha0 : c₀.regs.get .a0 = ptr) (hra : c₀.regs.get .ra = ra)
    (hptr : isCoreStackAddr cid ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec cid (isZeroMaskTrace subrBase ptr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded cid im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .a0 = (if (imemReadFe8 im₀ ptr).val = 0 then 0xffffffff#32 else 0#32) ∧
        imemAgreeOutside im₀ im' 0 0) := by
  have hfit : subrBase.toNat + isZeroMaskSubr.size ≤ 2 ^ 32 := by
    have := hsub.1; have := hsub.2.2.1; omega
  have hev := eventually_byteStepCT_subimage hsub (isZeroMask_spec (subrBase := subrBase)
    (ptr := ptr) (ws := imemReadWords im₀ ptr 8) (d := (mkKrakenState cid c₀ im₀).data)
    (R := stackFrame cid im₀ ptr 8) (tr := []) hal hfit (imemReadWords_length im₀ ptr 8)
    (isAligned32_of_mod4 hptr.1.2.2) ha0
    (imemStackDmem_sep_words cid im₀ ptr 8 hptr.1.2.2 hptr.1.1 hptr.2))
  have hpcEq : (mkKrakenState cid c₀ im₀).pc = pcAt subrBase 0 := by simp [mkKrakenState, pcAt, hpc]
  have hpure : LeakPureOnCore cid ([.fetch subrBase 2, .fetch (subrBase + 2#32) 2] ++
      isZeroMaskLoopLeak subrBase ptr 8 ++
      [.fetch (subrBase + 14#32) 4, .fetch (subrBase + 18#32) 4,
       .fetch (subrBase + 22#32) 2, .jalr (ra &&& ~~~1#32)]) :=
    leakPureOnCore_append
      (leakPureOnCore_append (leakPureOnCore_of_checkLeakPure hpurePro)
        (leakPureOnCore_of_checkLeakPure
          (checkLeakPure_isZeroMaskLoop cid subrBase ptr 8 hpureLoop)))
      (leakPureOnCore_of_checkLeakPure (by simpa [checkLeakPure] using hpureEpi))
  have hrel0 := bioImemKrakenRel_mkKrakenState hload hnt hnp (by rw [hpc]; exact hal)
  let Q : MachineState 32 → Prop := fun ks =>
    ks.pc = Int64.ofBitVec ((ra &&& ~~~1#32).zeroExtend 64) ∧
    ks.data.dmem = imemStackDmem cid im₀ ∧
    ks.data.regs.get .a0 =
      (if orWords (imemReadWords im₀ ptr 8) == 0#32 then 0xffffffff#32 else 0#32) ∧
    ks.data.regs.get .sp = c₀.regs.get .sp ∧ ks.data.regs.get .ra = ra
  have hev' : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x (coreBytes cid) 0#32)
      (fun st => st.leak = ([.fetch subrBase 2, .fetch (subrBase + 2#32) 2] ++
          isZeroMaskLoopLeak subrBase ptr 8 ++
          [.fetch (subrBase + 14#32) 4, .fetch (subrBase + 18#32) 4,
           .fetch (subrBase + 22#32) 2, .jalr (ra &&& ~~~1#32)]) ∧ Q st.ms)
      ⟨mkKrakenState cid c₀ im₀, []⟩ := by
    rw [show mkKrakenState cid c₀ im₀ = ⟨(mkKrakenState cid c₀ im₀).data, pcAt subrBase 0⟩ by
      cases h : mkKrakenState cid c₀ im₀; simp [← hpcEq, h]]
    refine eventually_trans _ _ _ _ hev fun st hst => .done st ?_
    rcases hst with ⟨hpc', hdm', ha0', hsp', hra', hlk⟩
    have hra0 : (mkKrakenState cid c₀ im₀).data.regs.get .ra = ra := hra
    have hsp0 : (mkKrakenState cid c₀ im₀).data.regs.get .sp = c₀.regs.get .sp := rfl
    rw [hra0] at hpc' hra' hlk
    rw [hsp0] at hsp'
    rw [List.nil_append] at hlk
    exact ⟨hlk, hpc', hdm', ha0', hsp', hra'⟩
  refine (coreObsIoExec_of_kraken_ct (Q :=
    Q) hload hrel0 (imemStackDmem_dom cid im₀) hpure hev').conseq
    (fun _ _ h => h) fun c' im' h_pt => ?_
  rcases h_pt with ⟨ks', ⟨hpc', hdm', ha0', hsp', hra'⟩, hld', hr', hag', _⟩
  have ⟨hnt', hnp', _, hpcR, hregsR, _, _⟩ := bioReg_of_rel hr'
  have himAg : imemAgreeOutside im₀ im' 0 0 := by
    have ⟨hw, hagOut⟩ := imem_of_rel_wordsAt (ws' := imemReadWords im₀ ptr 8) hr' hag'
      hptr.1.2.2 hptr.1.1 (by simp [imemReadWords_length, hptr.2])
      (by
        rw [hdm', imemReadWords_length]
        exact imemStackDmem_sep_words cid im₀ ptr 8 hptr.1.2.2 hptr.1.1 hptr.2)
    rw [imemReadWords_length] at hw hagOut
    intro w hwLt _
    by_cases hwin : ptr.toNat / 4 ≤ w ∧ w < ptr.toNat / 4 + 8
    · have hi : w - ptr.toNat / 4 < 8 := by omega
      have h1 := congrArg (fun l => l[w - ptr.toNat / 4]?) hw
      rw [List.getElem?_eq_getElem (by rw [imemReadWords_length]; exact hi),
        List.getElem?_eq_getElem (by rw [imemReadWords_length]; exact hi),
        imemReadWords_getElem im' ptr 8 hptr.2 _ hi,
        imemReadWords_getElem im₀ ptr 8 hptr.2 _ hi] at h1
      injection h1 with h2
      have hidxEq : ptr.toNat / 4 + (w - ptr.toNat / 4) = w := by omega
      rwa [hidxEq] at h2
    · exact hagOut w hwLt (by omega)
  have horEq : (orWords (imemReadWords im₀ ptr 8) == 0#32) =
    decide ((imemReadFe8 im₀ ptr).val = 0) := by
    rw [← imemReadFe8_toList im₀ ptr]
    have hiff := orWords_eq_zero_iff (imemReadFe8 im₀ ptr).toList
    rw [Fe8.val_eq_evalWords32]
    have hev0 : evalWords32 (imemReadFe8 im₀ ptr).toList = 0 ↔
        ∀ w ∈ (imemReadFe8 im₀ ptr).toList, w = 0#32 := by
      clear hiff
      induction (imemReadFe8 im₀ ptr).toList with
      | nil => simp [evalWords32, LimbGrind.evalRadix]
      | cons hd tl ih =>
        have hcons : evalWords32 (hd :: tl) = hd.toNat + 2 ^ 32 * evalWords32 tl := by
          simp [evalWords32, LimbGrind.evalRadix]
        rw [hcons]
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · intro h
          have hhd : hd.toNat = 0 := by omega
          have htl0 : evalWords32 tl = 0 := by omega
          exact ⟨BitVec.eq_of_toNat_eq (by simpa using hhd), ih.mp htl0⟩
        · rintro ⟨rfl, htl⟩
          rw [ih.mpr htl]
          simp
    cases h : (orWords (imemReadFe8 im₀ ptr).toList == 0#32)
    · symm; rw [decide_eq_false_iff_not]; intro h0
      have h1 := hiff.mpr (hev0.mp h0)
      rw [h1] at h; cases h
    · symm; rw [decide_eq_true_eq]
      exact hev0.mpr (hiff.mp (beq_iff_eq.mp h))
  refine ⟨hld', hnt', hnp', ?_, ?_, ?_, ?_, himAg⟩
  · rw [hpcR, hpc', int64_setWidth32_zeroExtend]
  · rw [hregsR .sp (by decide), hsp']
  · rw [hregsR .ra (by decide), hra']
  · rw [hregsR .a0 (by decide), ha0', horEq]
    by_cases h0 : (imemReadFe8 im₀ ptr).val = 0 <;> simp [h0]

private theorem c0_zeroW_loop_cert : checkLeakPure 0 (zeroWLoopLeak 0x0d24#32 0#32 1) = true := by
  decide +kernel
private theorem c0_zeroW_ret_cert : checkPurePc 0 (0x0d24#32 + 10#32).toNat = true := by
  decide +kernel
private theorem c1_zeroW_loop_cert : checkLeakPure 1 (zeroWLoopLeak 0x0cbc#32 0#32 1) = true := by
  decide +kernel
private theorem c1_zeroW_ret_cert : checkPurePc 1 (0x0cbc#32 + 10#32).toNat = true := by
  decide +kernel
private theorem c2_zeroW_loop_cert : checkLeakPure 2 (zeroWLoopLeak 0x0db4#32 0#32 1) = true := by
  decide +kernel
private theorem c2_zeroW_ret_cert : checkPurePc 2 (0x0db4#32 + 10#32).toNat = true := by
  decide +kernel
private theorem c1_izm_pro_cert : checkLeakPure 1 [.fetch 0x0cc8#32 2,
    .fetch (0x0cc8#32 + 2#32) 2] = true := by decide +kernel
private theorem c1_izm_loop_cert : checkLeakPure 1 (isZeroMaskLoopLeak 0x0cc8#32 0#32 1) =
    true := by decide +kernel
private theorem c1_izm_epi_cert : checkLeakPure 1 [.fetch (0x0cc8#32 + 14#32) 4,
    .fetch (0x0cc8#32 + 18#32) 4, .fetch (0x0cc8#32 + 22#32) 2] = true := by decide +kernel
private theorem c3_izm_pro_cert : checkLeakPure 3 [.fetch 0x0d4c#32 2,
    .fetch (0x0d4c#32 + 2#32) 2] = true := by decide +kernel
private theorem c3_izm_loop_cert : checkLeakPure 3 (isZeroMaskLoopLeak 0x0d4c#32 0#32 1) =
    true := by decide +kernel
private theorem c3_izm_epi_cert : checkLeakPure 3 [.fetch (0x0d4c#32 + 14#32) 4,
    .fetch (0x0d4c#32 + 18#32) 4, .fetch (0x0d4c#32 + 22#32) 2] = true := by decide +kernel

theorem zeroW_c0_exec {c₀ : BioCoreState} {im₀ : Imem} {dstPtr ra : BitVec 32} {n : Nat}
    (hload : coreImemLoaded 0 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0d24#32) (ha0 : c₀.regs.get .a0 = dstPtr)
    (ha1 : c₀.regs.get .a1 = BitVec.ofNat 32 n) (hra : c₀.regs.get .ra = ra)
    (hn1 : 1 ≤ n) (hdst : isCoreStackAddr 0 dstPtr ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    CoreObsIoExec 0 (zeroWTrace 0x0d24#32 dstPtr ra n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 0 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        imemReadWords im' dstPtr n = List.replicate n 0#32 ∧
        imemAgreeOutside im₀ im' (dstPtr.toNat / 4) (dstPtr.toNat / 4 + n)) :=
  zeroW_core_exec c0_zeroW_loop_cert c0_zeroW_ret_cert zeroW_subimage_ecdh_4core_c0
    (by decide) hload hnt hnp hpc ha0 ha1 hra hn1 hdst

theorem zeroW_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {dstPtr ra : BitVec 32} {n : Nat}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0cbc#32) (ha0 : c₀.regs.get .a0 = dstPtr)
    (ha1 : c₀.regs.get .a1 = BitVec.ofNat 32 n) (hra : c₀.regs.get .ra = ra)
    (hn1 : 1 ≤ n) (hdst : isCoreStackAddr 1 dstPtr ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    CoreObsIoExec 1 (zeroWTrace 0x0cbc#32 dstPtr ra n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        imemReadWords im' dstPtr n = List.replicate n 0#32 ∧
        imemAgreeOutside im₀ im' (dstPtr.toNat / 4) (dstPtr.toNat / 4 + n)) :=
  zeroW_core_exec c1_zeroW_loop_cert c1_zeroW_ret_cert zeroW_subimage_ecdh_4core_c1
    (by decide) hload hnt hnp hpc ha0 ha1 hra hn1 hdst

theorem zeroW_c2_exec {c₀ : BioCoreState} {im₀ : Imem} {dstPtr ra : BitVec 32} {n : Nat}
    (hload : coreImemLoaded 2 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0db4#32) (ha0 : c₀.regs.get .a0 = dstPtr)
    (ha1 : c₀.regs.get .a1 = BitVec.ofNat 32 n) (hra : c₀.regs.get .ra = ra)
    (hn1 : 1 ≤ n) (hdst : isCoreStackAddr 2 dstPtr ∧ dstPtr.toNat + 4 * n ≤ 0x1000) :
    CoreObsIoExec 2 (zeroWTrace 0x0db4#32 dstPtr ra n)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 2 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        imemReadWords im' dstPtr n = List.replicate n 0#32 ∧
        imemAgreeOutside im₀ im' (dstPtr.toNat / 4) (dstPtr.toNat / 4 + n)) :=
  zeroW_core_exec c2_zeroW_loop_cert c2_zeroW_ret_cert zeroW_subimage_ecdh_4core_c2
    (by decide) hload hnt hnp hpc ha0 ha1 hra hn1 hdst

theorem isZeroMask_c1_exec {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32}
    (hload : coreImemLoaded 1 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0cc8#32) (ha0 : c₀.regs.get .a0 = ptr) (hra : c₀.regs.get .ra = ra)
    (hptr : isCoreStackAddr 1 ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 1 (isZeroMaskTrace 0x0cc8#32 ptr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 1 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .a0 = (if (imemReadFe8 im₀ ptr).val = 0 then 0xffffffff#32 else 0#32) ∧
        imemAgreeOutside im₀ im' 0 0) :=
  isZeroMask_core_exec c1_izm_pro_cert c1_izm_loop_cert c1_izm_epi_cert
    isZeroMask_subimage_ecdh_4core_c1 (by decide) hload hnt hnp hpc ha0 hra hptr

theorem isZeroMask_c3_exec {c₀ : BioCoreState} {im₀ : Imem} {ptr ra : BitVec 32}
    (hload : coreImemLoaded 3 im₀) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (hpc : c₀.pc = 0x0d4c#32) (ha0 : c₀.regs.get .a0 = ptr) (hra : c₀.regs.get .ra = ra)
    (hptr : isCoreStackAddr 3 ptr ∧ ptr.toNat + 32 ≤ 0x1000) :
    CoreObsIoExec 3 (isZeroMaskTrace 0x0d4c#32 ptr ra)
      (fun c im => c = c₀ ∧ im = im₀)
      (fun c' im' =>
        coreImemLoaded 3 im' ∧ c'.trapped = false ∧ c'.pendingWb = none ∧
        c'.pc = ra &&& ~~~1#32 ∧ c'.regs.get .sp = c₀.regs.get .sp ∧ c'.regs.get .ra = ra ∧
        c'.regs.get .a0 = (if (imemReadFe8 im₀ ptr).val = 0 then 0xffffffff#32 else 0#32) ∧
        imemAgreeOutside im₀ im' 0 0) :=
  isZeroMask_core_exec c3_izm_pro_cert c3_izm_loop_cert c3_izm_epi_cert
    isZeroMask_subimage_ecdh_4core_c3 (by decide) hload hnt hnp hpc ha0 hra hptr

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
