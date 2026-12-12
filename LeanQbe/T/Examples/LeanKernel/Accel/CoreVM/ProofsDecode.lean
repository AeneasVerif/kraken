/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Wire-Format Decode Lemmas & WP Proofs (`CoreVM.ProofsDecode`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Pure wire-format lemmas bridging `decodeInstrs`, `decodeFns`, `decodeMod0`, `headerOk`,
   `fnWordOff`, and `ValidModBytes` to `loadLE (bytesToNats progBs) ...`.
2. FrameCalc WP proofs for `lqb0_validate_mod` (exact soundness and completeness against
   `ValidModBytes`) and `lqb0_find_fn` (exact agreement with `fnWordOff`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure `decodeInstrs` / `decodeFns` / `fnWordOff` / `ValidModBytes` Bridges -/

theorem decodeInstrs_length (prog wordIdx count : Nat) :
    (decodeInstrs prog wordIdx count).length = count := by
  induction count generalizing wordIdx with
  | zero => rfl
  | succ k ih => simp [decodeInstrs, ih]

theorem getInstr?_decodeInstrs (prog wordIdx count pc : Nat) (hpc : pc < count) :
    getInstr? (decodeInstrs prog wordIdx count) pc =
      some (decodeInstr0 (readWord64 prog (wordIdx + pc))) := by
  induction count generalizing wordIdx pc with
  | zero => cases hpc
  | succ k ih =>
    cases pc with
    | zero => simp [decodeInstrs, getInstr?]
    | succ p =>
      simp only [decodeInstrs, getInstr?]
      rw [ih (wordIdx + 1) p (by omega), show wordIdx + 1 + p = wordIdx + (p + 1) by omega]

theorem getInstr?_lt_length {code : List Instr0} {pc : Nat} {ins : Instr0}
    (h : getInstr? code pc = some ins) : pc < code.length := by
  induction code generalizing pc with
  | nil => cases h
  | cons _ rest ih =>
    cases pc with
    | zero => simp
    | succ p =>
      simp only [getInstr?] at h
      have hp := ih h
      simp; omega

theorem getFn?_lt_length {fns : List FlatFn0} {i : Nat} {fn : FlatFn0}
    (h : getFn? fns i = some fn) : i < fns.length := by
  induction fns generalizing i with
  | nil => cases h
  | cons _ rest ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [getFn?] at h
      have hk := ih h
      simp; omega

theorem getFn?_exists_of_lt {fns : List FlatFn0} {i : Nat} (hi : i < fns.length) :
    ∃ fn, getFn? fns i = some fn := by
  induction fns generalizing i with
  | nil => cases hi
  | cons fn rest ih =>
    cases i with
    | zero => exact ⟨fn, rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem getFn?_none_of_ge {fns : List FlatFn0} {i : Nat} (hge : fns.length ≤ i) :
    getFn? fns i = none := by
  induction fns generalizing i with
  | nil => rfl
  | cons _ rest ih =>
    cases i with
    | zero => simp at hge
    | succ k => exact ih (by simp at hge; omega)

theorem getInstr?_none_of_ge {code : List Instr0} {pc : Nat} (hge : code.length ≤ pc) :
    getInstr? code pc = none := by
  induction code generalizing pc with
  | nil => rfl
  | cons _ rest ih =>
    cases pc with
    | zero => simp at hge
    | succ p => exact ih (by simp at hge; omega)

theorem getInstr?_exists_of_lt {code : List Instr0} {pc : Nat} (hpc : pc < code.length) :
    ∃ ins, getInstr? code pc = some ins := by
  induction code generalizing pc with
  | nil => cases hpc
  | cons ins rest ih =>
    cases pc with
    | zero => exact ⟨ins, rfl⟩
    | succ p => exact ih (Nat.lt_of_succ_lt_succ hpc)

theorem fnWordOffAux_succ (fns : List FlatFn0) (acc i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    fnWordOffAux fns acc (i + 1) = fnWordOffAux fns acc i + 1 + fn.code.length := by
  induction fns generalizing acc i with
  | nil => cases hfn
  | cons f rest ih =>
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn
      subst hfn
      cases rest <;> rfl
    | succ k =>
      simp only [getFn?] at hfn
      exact ih (acc + 1 + f.code.length) k hfn

theorem fnWordOff_succ (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    fnWordOff fns (i + 1) = fnWordOff fns i + 1 + fn.code.length :=
  fnWordOffAux_succ fns 2 i fn hfn

theorem fnWordOff_zero (fns : List FlatFn0) : fnWordOff fns 0 = 2 := by
  cases fns <;> rfl

theorem decodeFns_length {prog wordIdx totalWords remFns : Nat} {fns : List FlatFn0} {endIdx : Nat}
    (h : decodeFns prog wordIdx totalWords remFns = some (fns, endIdx)) :
    fns.length = remFns := by
  induction remFns generalizing wordIdx fns with
  | zero =>
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | succ k ih =>
    unfold decodeFns at h
    split at h
    · dsimp only at h
      split at h
      · split at h
        · rename_i rest endIdx' hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [ih hrec]
        · cases h
      · cases h
    · cases h

theorem decodeFns_wordIdx_le_endIdx {prog wordIdx totalWords remFns : Nat}
    {fns : List FlatFn0} {endIdx : Nat}
    (h : decodeFns prog wordIdx totalWords remFns = some (fns, endIdx)) :
    wordIdx ≤ endIdx := by
  induction remFns generalizing wordIdx fns with
  | zero =>
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; exact Nat.le_refl _
  | succ k ih =>
    unfold decodeFns at h
    split at h
    · dsimp only at h
      split at h
      · split at h
        · rename_i rest endIdx' hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hle := ih hrec
          omega
        · cases h
      · cases h
    · cases h

theorem decodeFns_fn_props {prog wordIdx totalWords remFns : Nat}
    {fns : List FlatFn0} {endIdx : Nat}
    (h : decodeFns prog wordIdx totalWords remFns = some (fns, endIdx)) :
    ∀ i fn, getFn? fns i = some fn →
      let off := fnWordOffAux fns wordIdx i
      off + 1 + fn.code.length ≤ endIdx ∧
      readWord64 prog off % 256 = fn.numArgs ∧
      (Nat.shiftRight (readWord64 prog off) 8) % 256 = fn.numRegs ∧
      (Nat.shiftRight (readWord64 prog off) 16) % 65536 = 0 ∧
      (Nat.shiftRight (readWord64 prog off) 32) % u32Mod = fn.code.length ∧
      (∀ pc ins, getInstr? fn.code pc = some ins →
        pc < fn.code.length ∧ decodeInstr0 (readWord64 prog (off + 1 + pc)) = ins) := by
  induction remFns generalizing wordIdx fns with
  | zero =>
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro i fn hfn; cases hfn
  | succ k ih =>
    unfold decodeFns at h
    split at h
    · rename_i hle1
      dsimp only at h
      split at h
      · rename_i hchk
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hchk
        split at h
        · rename_i rest endIdx' hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          intro i fn hfn
          cases i with
          | zero =>
            simp only [getFn?, Option.some.injEq] at hfn
            subst hfn
            have hcodeL : (decodeInstrs prog (wordIdx + 1)
                (Nat.shiftRight (readWord64 prog wordIdx) 32 % u32Mod)).length =
                Nat.shiftRight (readWord64 prog wordIdx) 32 % u32Mod :=
              decodeInstrs_length _ _ _
            have hend := decodeFns_wordIdx_le_endIdx hrec
            refine ⟨?_, rfl, rfl, hchk.1, ?_, ?_⟩
            · dsimp only [fnWordOffAux]; rw [hcodeL]; exact hend
            · dsimp only [fnWordOffAux]; rw [hcodeL]
            · intro pc ins hins
              have hpc : pc < Nat.shiftRight (readWord64 prog wordIdx) 32 % u32Mod := by
                have hlt := getInstr?_lt_length hins
                rwa [hcodeL] at hlt
              have hgi := getInstr?_decodeInstrs prog (wordIdx + 1)
                (Nat.shiftRight (readWord64 prog wordIdx) 32 % u32Mod) pc hpc
              rw [hgi, Option.some.injEq] at hins
              exact ⟨by rw [hcodeL]; exact hpc, hins⟩
          | succ j =>
            simp only [getFn?] at hfn
            have hcodeL : (decodeInstrs prog (wordIdx + 1)
                (Nat.shiftRight (readWord64 prog wordIdx) 32 % u32Mod)).length =
                Nat.shiftRight (readWord64 prog wordIdx) 32 % u32Mod :=
              decodeInstrs_length _ _ _
            have hsub := ih hrec j fn hfn
            simpa only [fnWordOffAux, hcodeL] using hsub
        · cases h
      · cases h
    · cases h

theorem fnsRegsOk_getFn {fns : List FlatFn0} (hok : fnsRegsOk fns = true) {i : Nat}
    {fn : FlatFn0} (hfn : getFn? fns i = some fn) :
    fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  induction fns generalizing i with
  | nil => cases hfn
  | cons f rest ih =>
    simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at hok
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn
      subst hfn
      exact ⟨hok.1.1, hok.1.2⟩
    | succ k =>
      simp only [getFn?] at hfn
      exact ih hok.2 hfn

/-- Unpack `decodeMod0 (encodeBytesU8 progBs) = some m0` for `progBs.length < maxArenaLen`. -/
theorem decodeMod0_encodeBytesU8_unpack {progBs : List UInt8} {m0 : FlatMod0}
    (hlen : progBs.length < maxArenaLen)
    (hdec : decodeMod0 (encodeBytesU8 progBs) = some m0) :
    progBs.length % 8 = 0 ∧
    2 ≤ progBs.length / 8 ∧
    let prog := encodeBytesU8 progBs
    let totalWords := progBs.length / 8
    let w0 := readWord64 prog 0
    let w1 := readWord64 prog 1
    w0 % u32Mod = lqb0Magic ∧
    (Nat.shiftRight w0 32) % u32Mod = m0.fns.length ∧
    w1 % u32Mod = m0.outLen ∧
    (Nat.shiftRight w1 32) % u32Mod = m0.maxDepth ∧
    decodeFns prog 2 totalWords m0.fns.length = some (m0.fns, totalWords) := by
  have hsbl : sizedBytesLen? (encodeBytesU8 progBs) = some progBs.length := by
    unfold encodeBytesU8
    have h := sizedBytesLen?_encodeBytesNat (bs := bytesToNats progBs)
      (by rw [bytesToNats_length]; exact hlen)
    rwa [bytesToNats_length] at h
  unfold decodeMod0 at hdec
  rw [hsbl] at hdec
  dsimp only at hdec
  split at hdec
  · rename_i hmod8
    rw [Nat.beq_eq] at hmod8
    split at hdec
    · rename_i hge2
      rw [Nat.ble_eq] at hge2
      split at hdec
      · rename_i hmag
        rw [Nat.beq_eq] at hmag
        split at hdec
        · rename_i fns endIdx hfns
          split at hdec
          · rename_i hend
            rw [Nat.beq_eq] at hend
            simp only [Option.some.injEq] at hdec
            subst hdec; subst hend
            have hfl := decodeFns_length hfns
            refine ⟨hmod8, hge2, hmag, hfl.symm, rfl, rfl, ?_⟩
            simpa only [hfl] using hfns
          · cases hdec
        · cases hdec
      · cases hdec
    · cases hdec
  · cases hdec

theorem validModBytes_props {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    progBs.length < maxArenaLen ∧
    progBs.length % 8 = 0 ∧
    2 ≤ progBs.length / 8 ∧
    loadLE (bytesToNats progBs) 0 8 % u32Mod = lqb0Magic ∧
    (Nat.shiftRight (loadLE (bytesToNats progBs) 0 8) 32) % u32Mod = m0.fns.length ∧
    loadLE (bytesToNats progBs) 8 8 % u32Mod = m0.outLen ∧
    (Nat.shiftRight (loadLE (bytesToNats progBs) 8 8) 32) % u32Mod = m0.maxDepth ∧
    0 < m0.fns.length ∧ m0.fns.length < u32Mod ∧
    m0.outLen ≤ maxBufLen ∧ m0.maxDepth ≤ maxAllowedDepth := by
  rcases hv with ⟨hlen, hdec, hhok⟩
  obtain ⟨hmod8, hge2, hmag, hnf, hout, hmd, hfns⟩ := decodeMod0_encodeBytesU8_unpack hlen hdec
  have hw0 : readWord64 (encodeBytesU8 progBs) 0 = loadLE (bytesToNats progBs) 0 8 :=
    readWord64_encodeBytesU8 progBs 0 (by omega)
  have hw1 : readWord64 (encodeBytesU8 progBs) 1 = loadLE (bytesToNats progBs) 8 8 :=
    readWord64_encodeBytesU8 progBs 1 (by omega)
  cases hfl : m0.fns with
  | nil => simp [headerOk, hfl] at hhok
  | cons fn0 rest =>
    simp only [headerOk, hfl, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hhok
    rw [hfl] at hnf
    have hnfLt : (fn0 :: rest).length < u32Mod := by
      rw [← hnf]; exact Nat.mod_lt _ (by decide)
    refine ⟨hlen, hmod8, hge2, ?_, ?_, ?_, ?_, by simp, hnfLt, hhok.1.1.1.1, hhok.1.1.1.2⟩
    · rwa [← hw0]
    · rwa [← hw0]
    · rwa [← hw1]
    · rwa [← hw1]

theorem validModBytes_fn_props {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0)
    {i : Nat} {fn : FlatFn0} (hfn : getFn? m0.fns i = some fn) :
    fn.numArgs ≤ fn.numRegs ∧
    fn.numRegs ≤ maxRegs ∧
    fnWordOff m0.fns i + 1 + fn.code.length ≤ progBs.length / 8 ∧
    let hdr := loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns i) 8
    hdr % 256 = fn.numArgs ∧
    (Nat.shiftRight hdr 8) % 256 = fn.numRegs ∧
    (Nat.shiftRight hdr 32) % u32Mod = fn.code.length ∧
    (∀ pc ins, getInstr? fn.code pc = some ins →
      pc < fn.code.length ∧
      decodeInstr0 (loadLE (bytesToNats progBs) (8 * (fnWordOff m0.fns i + 1 + pc)) 8) = ins) := by
  rcases hv with ⟨hlen, hdec, hhok⟩
  obtain ⟨hmod8, hge2, _, _, _, _, hfns⟩ := decodeMod0_encodeBytesU8_unpack hlen hdec
  have hregOk : fnsRegsOk m0.fns = true := by
    cases hfl : m0.fns with
    | nil => simp [headerOk, hfl] at hhok
    | cons _ _ => simp only [headerOk, hfl, Bool.and_eq_true] at hhok; exact hhok.2
  obtain ⟨hnaNr, hnrMax⟩ := fnsRegsOk_getFn hregOk hfn
  obtain ⟨hoffLe, hna, hnr, _, hcl, hins⟩ := decodeFns_fn_props hfns i fn hfn
  have hhdr : readWord64 (encodeBytesU8 progBs) (fnWordOff m0.fns i) =
      loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns i) 8 :=
    readWord64_encodeBytesU8 progBs (fnWordOff m0.fns i) (by unfold fnWordOff at *; omega)
  refine ⟨hnaNr, hnrMax, hoffLe, ?_, ?_, ?_, ?_⟩
  · rwa [← hhdr]
  · rwa [← hhdr]
  · rwa [← hhdr]
  · intro pc ins hgi
    obtain ⟨hpc, hdi⟩ := hins pc ins hgi
    have hwi : readWord64 (encodeBytesU8 progBs) (fnWordOff m0.fns i + 1 + pc) =
        loadLE (bytesToNats progBs) (8 * (fnWordOff m0.fns i + 1 + pc)) 8 :=
      readWord64_encodeBytesU8 progBs (fnWordOff m0.fns i + 1 + pc)
        (by unfold fnWordOff at *; omega)
    exact ⟨hpc, hwi ▸ hdi⟩

theorem validModBytes_fn0_abi {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    ∃ fn0, getFn? m0.fns 0 = some fn0 ∧ fn0.numArgs = abiNumArgs ∧ abiNumArgs ≤ fn0.numRegs := by
  rcases hv with ⟨_, _, hhok⟩
  cases hfl : m0.fns with
  | nil => simp [headerOk, hfl] at hhok
  | cons fn0 rest =>
    simp only [headerOk, hfl, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hhok
    exact ⟨fn0, by simp [getFn?], hhok.1.1.2, hhok.1.2⟩

/-! ## 2. Bidirectional Tail Invariant for `lqb0_validate_mod` -/

private def validFnsTail (prog wordIdx totalWords remFns : Nat) (needAbi0 : Bool) : Prop :=
  ∃ fns,
    decodeFns prog wordIdx totalWords remFns = some (fns, totalWords) ∧
    fnsRegsOk fns = true ∧
    (needAbi0 = true → match fns with
      | [] => False
      | fn0 :: _ => Nat.beq fn0.numArgs abiNumArgs = true ∧
                    Nat.ble abiNumArgs fn0.numRegs = true)

private theorem validFnsTail_zero_iff (prog wordIdx totalWords : Nat) :
    validFnsTail prog wordIdx totalWords 0 false ↔ wordIdx = totalWords := by
  constructor
  · rintro ⟨fns, hdec, _, _⟩
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at hdec
    exact hdec.2
  · intro heq
    refine ⟨[], ?_, rfl, by intro h; cases h⟩
    simp [decodeFns, heq]

private theorem validFnsTail_succ_oob {prog wordIdx totalWords k : Nat} {needAbi0 : Bool}
    (hge : totalWords ≤ wordIdx) :
    ¬ validFnsTail prog wordIdx totalWords (k + 1) needAbi0 := by
  rintro ⟨fns, hdec, _, _⟩
  unfold decodeFns at hdec
  have hble : Nat.ble (wordIdx + 1) totalWords = false := by
    cases hc : Nat.ble (wordIdx + 1) totalWords with
    | false => rfl
    | true => have := Nat.ble_eq.mp hc; omega
  rw [hble] at hdec; cases hdec

private theorem validFnsTail_succ_iff {prog wordIdx totalWords k : Nat} {needAbi0 : Bool}
    (hlt : wordIdx < totalWords) :
    validFnsTail prog wordIdx totalWords (k + 1) needAbi0 ↔
      ((Nat.shiftRight (readWord64 prog wordIdx) 16) % 65536 = 0 ∧
       (Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod ≤ totalWords - (wordIdx + 1) ∧
       readWord64 prog wordIdx % 256 ≤ (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256 ∧
       (needAbi0 = true →
         readWord64 prog wordIdx % 256 = abiNumArgs ∧
         abiNumArgs ≤ (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256) ∧
       validFnsTail prog (wordIdx + 1 + (Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
         totalWords k false) := by
  have hble1 : Nat.ble (wordIdx + 1) totalWords = true := Nat.ble_eq.mpr (by omega)
  have hnrMax : (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256 ≤ maxRegs := by
    dsimp only [maxRegs]; omega
  constructor
  · rintro ⟨fns, hdec, hreg, habi⟩
    unfold decodeFns at hdec
    rw [hble1] at hdec
    simp only [↓reduceIte] at hdec
    split at hdec
    · rename_i hchk
      split at hdec
      · rename_i rest endIdx hrec
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hchk
        simp only [Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl⟩
        simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at hreg
        refine ⟨hchk.1, hchk.2, hreg.1.1, ?_, ⟨rest, hrec, hreg.2, by intro h; cases h⟩⟩
        intro hneed
        have ha := habi hneed
        simp only [Nat.beq_eq, Nat.ble_eq] at ha
        exact ha
      · cases hdec
    · cases hdec
  · rintro ⟨hrsv, hcl, hnaNr, habi, ⟨rest, hrec, hregRest, _⟩⟩
    have hchk : (Nat.beq ((Nat.shiftRight (readWord64 prog wordIdx) 16) % 65536) 0 &&
        Nat.ble ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
          (totalWords - (wordIdx + 1))) = true := by
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; exact ⟨hrsv, hcl⟩
    refine ⟨{ numArgs := readWord64 prog wordIdx % 256
              numRegs := (Nat.shiftRight (readWord64 prog wordIdx) 8) % 256
              code := decodeInstrs prog (wordIdx + 1)
                ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod) } :: rest,
            ?_, ?_, ?_⟩
    · unfold decodeFns; rw [hble1]; dsimp only; rw [hchk]; simp only [↓reduceIte, hrec]
    · simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨hnaNr, hnrMax⟩, hregRest⟩
    · intro hneed
      obtain ⟨h6a, h6r⟩ := habi hneed
      simp only [Nat.beq_eq, Nat.ble_eq]; exact ⟨h6a, h6r⟩

private theorem exists_validModBytes_iff_tail {progBs : List UInt8}
    (hlen : progBs.length < maxArenaLen) (hmod8 : progBs.length % 8 = 0)
    (hge2 : 2 ≤ progBs.length / 8) :
    let prog := encodeBytesU8 progBs
    let totalWords := progBs.length / 8
    let w0 := readWord64 prog 0
    let w1 := readWord64 prog 1
    let magic := w0 % u32Mod
    let numFns := (Nat.shiftRight w0 32) % u32Mod
    let outLen := w1 % u32Mod
    let maxDepth := (Nat.shiftRight w1 32) % u32Mod
    (∃ m0, ValidModBytes progBs m0) ↔
      (magic = lqb0Magic ∧ numFns ≠ 0 ∧ outLen ≤ maxBufLen ∧ maxDepth ≤ maxAllowedDepth ∧
       validFnsTail prog 2 totalWords numFns true) := by
  dsimp only
  have hsbl : sizedBytesLen? (encodeBytesU8 progBs) = some progBs.length := by
    unfold encodeBytesU8
    have h := sizedBytesLen?_encodeBytesNat (bs := bytesToNats progBs)
      (by rw [bytesToNats_length]; exact hlen)
    rwa [bytesToNats_length] at h
  constructor
  · rintro ⟨m0, hv⟩
    obtain ⟨_, _, _, _, _, _, _, hnfPos, _, houtLe, hmdLe⟩ := validModBytes_props hv
    obtain ⟨_, _, hmag, hnf, hout, hmd, hfns⟩ := decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
    refine ⟨hmag, by omega, by omega, by omega, ⟨m0.fns, ?_, ?_, ?_⟩⟩
    · rwa [hnf]
    · cases hfl : m0.fns with
      | nil => have hhok := hv.2.2; simp [headerOk, hfl] at hhok
      | cons _ _ => have hhok := hv.2.2; simp only [headerOk, hfl, Bool.and_eq_true] at hhok
                    exact hhok.2
    · intro _
      cases hfl : m0.fns with
      | nil => have hhok := hv.2.2; simp [headerOk, hfl] at hhok
      | cons _ _ => have hhok := hv.2.2; simp only [headerOk, hfl, Bool.and_eq_true] at hhok
                    exact ⟨hhok.1.1.2, hhok.1.2⟩
  · rintro ⟨hmag, hnfNe, houtLe, hmdLe, ⟨fns, hdecFns, hregOk, habi⟩⟩
    let m0 : FlatMod0 :=
      { outLen := readWord64 (encodeBytesU8 progBs) 1 % u32Mod
        maxDepth := Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32 % u32Mod
        fns := fns }
    refine ⟨m0, hlen, ?_, ?_⟩
    · unfold decodeMod0
      rw [hsbl]; dsimp only
      rw [show Nat.beq (progBs.length % 8) 0 = true from Nat.beq_eq.mpr hmod8,
          show Nat.ble 2 (progBs.length / 8) = true from Nat.ble_eq.mpr hge2,
          show Nat.beq (readWord64 (encodeBytesU8 progBs) 0 % u32Mod) lqb0Magic = true from
            Nat.beq_eq.mpr hmag]
      rw [hdecFns]
      simp [m0]
    · cases hfl : fns with
      | nil =>
        have hlen0 := decodeFns_length hdecFns
        rw [hfl] at hlen0
        exact absurd hlen0.symm hnfNe
      | cons fn0 rest =>
        have ha := habi rfl
        rw [hfl] at ha
        simp only [headerOk, m0, hfl, Bool.and_eq_true, Nat.ble_eq]
        exact ⟨⟨⟨⟨houtLe, hmdLe⟩, ha.1⟩, Nat.ble_eq.mp ha.2⟩, hfl ▸ hregOk⟩

/-! ## 3. BitVec Extraction Helpers (`u64` Wire Fields) -/

private theorem bv64_and_u32_toNat (w : BitVec 64) :
    (w &&& 0xFFFFFFFF).toNat = w.toNat % u32Mod := by
  rw [BitVec.toNat_and, show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_lshr32_toNat (w : BitVec 64) :
    (w >>> 32).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  have hw := w.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show Nat.shiftRight w.toNat 32 = w.toNat / 2 ^ 32 from Nat.shiftRight_eq_div_pow _ _]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by dsimp only [u32Mod]; omega
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem bv64_and_u8_toNat (w : BitVec 64) :
    (w &&& 0xFF).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr8_u8_toNat (w : BitVec 64) :
    ((w >>> 8) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 8) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_shr16_u16_toNat (w : BitVec 64) :
    ((w >>> 16) &&& 0xFFFF).toNat = (Nat.shiftRight w.toNat 16) % 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFFFF : BitVec 64).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_lshr3_toNat (w : BitVec 64) : (w >>> 3).toNat = w.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_and7_toNat (w : BitVec 64) : (w &&& 7).toNat = w.toNat % 8 := by
  rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_ofNat_loadLE8_toNat (bs : List UInt8) (addr : Nat) :
    (BitVec.ofNat 64 (loadLE (bytesToNats bs) addr 8)).toNat =
      loadLE (bytesToNats bs) addr 8 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (loadLE_lt (bytesToNats bs) addr 8)]

/-- Generic single-step call elimination for `fsteps`-unfolded `Expr.call` goals. -/
theorem call_step_of_has {Γ : Env} {f : Sym} {as bs : List Ty} {S : Spec as bs}
    (hHas : Γ.Has f S) {xs : Tup Val as} {m : Mem 64}
    {K : Post bs} {X : XPost} (hPre : S xs m K X) :
    ∃ P E, Γ f as bs xs m P E ∧
      (∀ r m', P r m' → K r m') ∧
      (∀ g cs xs' m', E g cs xs' m' → X g cs xs' m') :=
  ⟨K, X, hHas xs m K X hPre, fun _ _ h => h, fun _ _ _ _ h => h⟩

/-- Direct `wp`-level call elimination for 8-byte `lqb0_load_le`: avoids unfolding the
continuation `k`, keeping `Expr.call` stepping strictly `O(1)`. -/
theorem wp_call_load_le8 {Γ : Env} (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (bs : List UInt8) (R : Mem 64 → Prop) (bufPtr : BitVec 64) (addrNat : Nat)
    (hbuf : a1.val = bufPtr) (haddr : a2.val.toNat = addrNat)
    (hfit : bs.length ≤ 2 ^ 64) (hbounds : addrNat + 8 ≤ bs.length)
    (hm : (Eq (bs.At bufPtr) ⋆ R) m)
    (hk : ∀ v : BitVec 64, v.toNat = loadLE (bytesToNats bs) addrNat 8 →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lqb0_load_le" (as := [i64, i64, i64]) (bs := [i64])
      (a1, a2, Arg.imm 8, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hLoad (a1.val, a2.val, 8, ()) m _ X ⟨bs, R, hfit, by decide, ?_, ?_, ?_⟩
  · change a2.val.toNat + (8 : BitVec 64).toNat ≤ bs.length
    rw [haddr]; exact hbounds
  · change (Eq (bs.At a1.val) ⋆ R) m
    rw [hbuf]; exact hm
  · change wp Γ Q X (k (BitVec.ofNat 64 (loadLE (bytesToNats bs) a2.val.toNat
      (8 : BitVec 64).toNat), ())) m
    rw [haddr, show (8 : BitVec 64).toNat = 8 from rfl]
    exact hk _ (bv64_ofNat_loadLE8_toNat bs addrNat)

private theorem validate_tail_not_mod {progBs : List UInt8} {totalW numFns wordIdx fi : Nat}
    {needAbi0 : Bool}
    (hlenLt : progBs.length < maxArenaLen) (hmod8 : progBs.length % 8 = 0)
    (hge2 : 2 ≤ progBs.length / 8) (htot : totalW = progBs.length / 8)
    (hnf : numFns = (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod)
    (hiff : validFnsTail (encodeBytesU8 progBs) 2 totalW numFns true ↔
      validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0)
    (hfail : ¬ validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0) :
    ∀ m0, ¬ ValidModBytes progBs m0 := by
  intro m0 hv
  have hvt := ((exists_validModBytes_iff_tail hlenLt hmod8 hge2).mp ⟨m0, hv⟩).2.2.2.2
  rw [← htot, ← hnf] at hvt
  exact hfail (hiff.mp hvt)

private theorem validate_step_fail_of_hdr {progBs : List UInt8} {totalW numFns wordIdx fi : Nat}
    {needAbi0 : Bool} {hdr : BitVec 64}
    (hwiLt : wordIdx < totalW) (hfiLt : fi < numFns)
    (hbd : 8 * wordIdx + 8 ≤ progBs.length)
    (hhdr : hdr.toNat = loadLE (bytesToNats progBs) (8 * wordIdx) 8)
    (hbad : (hdr >>> 16 &&& 0xFFFF) ≠ 0 ∨
            totalW - (wordIdx + 1) < (hdr >>> 32).toNat ∨
            (hdr >>> 8 &&& 0xFF).toNat < (hdr &&& 0xFF).toNat ∨
            (needAbi0 = true ∧ ((hdr &&& 0xFF) ≠ 6 ∨ (hdr >>> 8 &&& 0xFF).toNat < 6))) :
    ¬ validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0 := by
  intro htail
  have hhdrEq : readWord64 (encodeBytesU8 progBs) wordIdx = hdr.toNat := by
    rw [hhdr]; exact readWord64_encodeBytesU8 progBs wordIdx hbd
  rw [show numFns - fi = (numFns - (fi + 1)) + 1 by omega] at htail
  obtain ⟨hrsv, hcl, hnaNr, habi, _⟩ := (validFnsTail_succ_iff hwiLt).mp htail
  rw [hhdrEq] at hrsv hcl hnaNr habi
  rcases hbad with h1 | h2 | h3 | ⟨hneed, h4 | h5⟩
  · apply h1; apply BitVec.eq_of_toNat_eq; rw [bv64_shr16_u16_toNat, hrsv]; rfl
  · rw [bv64_lshr32_toNat] at h2; omega
  · rw [bv64_shr8_u8_toNat, bv64_and_u8_toNat] at h3; omega
  · obtain ⟨h6a, _⟩ := habi hneed
    apply h4; apply BitVec.eq_of_toNat_eq; rw [bv64_and_u8_toNat, h6a]; rfl
  · obtain ⟨_, h6r⟩ := habi hneed
    rw [bv64_shr8_u8_toNat] at h5; dsimp only [abiNumArgs] at h6r; omega

private theorem validate_step_ok_of_hdr {progBs : List UInt8} {totalW numFns wordIdx fi : Nat}
    {needAbi0 : Bool} {hdr : BitVec 64}
    (hwiLt : wordIdx < totalW) (hfiLt : fi < numFns)
    (hbd : 8 * wordIdx + 8 ≤ progBs.length)
    (hhdr : hdr.toNat = loadLE (bytesToNats progBs) (8 * wordIdx) 8)
    (hrsv : (hdr >>> 16 &&& 0xFFFF) = 0)
    (hcl : (hdr >>> 32).toNat ≤ totalW - (wordIdx + 1))
    (hnaNr : ¬ (hdr >>> 8 &&& 0xFF).toNat < (hdr &&& 0xFF).toNat)
    (habi : needAbi0 = true → (hdr &&& 0xFF) = 6 ∧ ¬ (hdr >>> 8 &&& 0xFF).toNat < 6) :
    validFnsTail (encodeBytesU8 progBs) wordIdx totalW (numFns - fi) needAbi0 ↔
      validFnsTail (encodeBytesU8 progBs) (wordIdx + 1 + (hdr >>> 32).toNat) totalW
        (numFns - (fi + 1)) false := by
  have hhdrEq : readWord64 (encodeBytesU8 progBs) wordIdx = hdr.toNat := by
    rw [hhdr]; exact readWord64_encodeBytesU8 progBs wordIdx hbd
  rw [show numFns - fi = (numFns - (fi + 1)) + 1 by omega, validFnsTail_succ_iff hwiLt, hhdrEq]
  have hrsv' : (Nat.shiftRight hdr.toNat 16) % 65536 = 0 := by
    have h := congrArg BitVec.toNat hrsv; rwa [bv64_shr16_u16_toNat] at h
  have hcl' : (Nat.shiftRight hdr.toNat 32) % u32Mod ≤ totalW - (wordIdx + 1) := by
    rwa [bv64_lshr32_toNat] at hcl
  have hclEq : (hdr >>> 32).toNat = (Nat.shiftRight hdr.toNat 32) % u32Mod := bv64_lshr32_toNat hdr
  have hnaNr' : hdr.toNat % 256 ≤ (Nat.shiftRight hdr.toNat 8) % 256 := by
    rw [bv64_shr8_u8_toNat, bv64_and_u8_toNat] at hnaNr; omega
  have habi' : needAbi0 = true →
      hdr.toNat % 256 = abiNumArgs ∧ abiNumArgs ≤ (Nat.shiftRight hdr.toNat 8) % 256 := by
    intro hn
    obtain ⟨h6a, h6r⟩ := habi hn
    have h6a' := congrArg BitVec.toNat h6a; rw [bv64_and_u8_toNat] at h6a'
    rw [bv64_shr8_u8_toNat] at h6r
    exact ⟨h6a', by dsimp only [abiNumArgs]; omega⟩
  rw [hclEq]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hrsv', hcl', hnaNr', habi', h⟩⟩

/-! ## 4. FrameCalc WP Proofs: `lqb0_validate_mod_wp` & `lqb0_find_fn_wp` -/

theorem lqb0_validate_mod_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, lqb0ValidateModSpec xs m Q X → Func.wp Γ lqb0_validate_mod_body xs m Q X := by
  rintro ⟨modPtr, modLen, ⟨⟩⟩ m Q X ⟨progBs, R, hlen, hm, hQ1, hQ0⟩
  unfold Func.wp lqb0_validate_mod_body
  have hfit : progBs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt modLen.isLt
  c0_hfast_nogrp_nobound
  · apply hQ0; intro m0 hv
    have hlt := hv.1; dsimp only [maxArenaLen] at hlt
    have hge : (268435456 : BitVec 64).toNat ≤ modLen.toNat := ‹_›
    change 268435456 ≤ modLen.toNat at hge; omega
  · apply hQ0; intro m0 hv
    have hlt : progBs.length < maxArenaLen := hv.1
    obtain ⟨hmod8, _, _, _, _, _, _⟩ := decodeMod0_encodeBytesU8_unpack hlt hv.2.1
    have h7 : (modLen &&& 7).toNat = progBs.length % 8 := by
      rw [hlen]; exact bv64_and7_toNat modLen
    have hne : (modLen &&& 7) ≠ 0 := ‹¬ modLen &&& 7 = 0›
    apply hne; apply BitVec.eq_of_toNat_eq; rw [h7, hmod8]; rfl
  · apply hQ0; intro m0 hv
    have hlt : progBs.length < maxArenaLen := hv.1
    obtain ⟨_, hge2, _, _, _, _, _⟩ := decodeMod0_encodeBytesU8_unpack hlt hv.2.1
    have hdiv : (modLen >>> 3).toNat = progBs.length / 8 := by
      rw [hlen]; exact bv64_lshr3_toNat modLen
    have hlt2 : (modLen >>> 3).toNat < (2 : BitVec 64).toNat := ‹_›
    rw [hdiv] at hlt2
    change progBs.length / 8 < 2 at hlt2; omega
  · have hlenLt : progBs.length < maxArenaLen := by
      have hnge : ¬ (268435456 : BitVec 64).toNat ≤ modLen.toNat := ‹_›
      change ¬ 268435456 ≤ modLen.toNat at hnge; dsimp only [maxArenaLen]; omega
    have hmod8 : progBs.length % 8 = 0 := by
      have h0 : modLen &&& 7 = 0 := ‹_›
      have h7 := bv64_and7_toNat modLen
      rw [h0] at h7
      change 0 = modLen.toNat % 8 at h7; omega
    have htot : (modLen >>> 3).toNat = progBs.length / 8 := by
      rw [hlen]; exact bv64_lshr3_toNat modLen
    have hge2 : 2 ≤ progBs.length / 8 := by
      have hnl : ¬ (modLen >>> 3).toNat < (2 : BitVec 64).toNat := ‹_›
      rw [htot] at hnl
      change ¬ (progBs.length / 8 < 2) at hnl; omega
    have hlenGe16 : 16 ≤ progBs.length := by omega
    refine wp_call_load_le8 hLoad progBs R modPtr 0 rfl rfl hfit (by omega) hm
      fun w0Bv hw0Def => ?_
    refine wp_call_load_le8 hLoad progBs R modPtr 8 rfl rfl hfit (by omega) hm
      fun w1Bv hw1Def => ?_
    c0_hfast_nogrp_nobound
    · apply hQ0; intro m0 hv
      have hw0Eq : readWord64 (encodeBytesU8 progBs) 0 = w0Bv.toNat := by
        rw [hw0Def]; exact readWord64_encodeBytesU8 progBs 0 (by omega)
      obtain ⟨_, _, hmag, _, _, _, _⟩ := decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
      rw [hw0Eq] at hmag
      have hne : (w0Bv &&& 0xFFFFFFFF) ≠ 0x4142514C := ‹_›
      apply hne; apply BitVec.eq_of_toNat_eq; rw [bv64_and_u32_toNat, hmag]; rfl
    · apply hQ0; intro m0 hv
      obtain ⟨_, _, _, _, hnf, _, _, hnfPos, _, _, _⟩ := validModBytes_props hv
      have h0 : w0Bv >>> 32 = 0 := ‹_›
      have hnf0 := congrArg BitVec.toNat h0
      rw [bv64_lshr32_toNat, hw0Def, hnf] at hnf0
      change m0.fns.length = 0 at hnf0; omega
    · apply hQ0; intro m0 hv
      obtain ⟨_, _, _, _, _, hout, _, _, _, houtLe, _⟩ := validModBytes_props hv
      have hgt : (134217728 : BitVec 64).toNat < (w1Bv &&& 0xFFFFFFFF).toNat := ‹_›
      rw [bv64_and_u32_toNat, hw1Def, hout] at hgt
      change maxBufLen < m0.outLen at hgt; omega
    · apply hQ0; intro m0 hv
      obtain ⟨_, _, _, _, _, _, hmd, _, _, _, hmdLe⟩ := validModBytes_props hv
      have hgt : (256 : BitVec 64).toNat < (w1Bv >>> 32).toNat := ‹_›
      rw [bv64_lshr32_toNat, hw1Def, hmd] at hgt
      change maxAllowedDepth < m0.maxDepth at hgt; omega
    · have hnfNe0 : ¬ (w0Bv >>> 32 = 0) := ‹_›
      have hmagEq : (w0Bv &&& 0xFFFFFFFF) = 0x4142514C := ‹_›
      have houtNg : ¬ ((134217728 : BitVec 64).toNat < (w1Bv &&& 0xFFFFFFFF).toNat) := ‹_›
      have hmdNg : ¬ ((256 : BitVec 64).toNat < (w1Bv >>> 32).toNat) := ‹_›
      generalize htotDef : (modLen >>> 3) = totalWBv
      generalize hnfDef : (w0Bv >>> 32) = numFnsBv
      have htotEq : totalWBv.toNat = progBs.length / 8 := by
        rw [← htotDef, hlen]; exact bv64_lshr3_toNat modLen
      have hw0Eq : readWord64 (encodeBytesU8 progBs) 0 = w0Bv.toNat := by
        rw [hw0Def]; exact readWord64_encodeBytesU8 progBs 0 (by omega)
      have hw1Eq : readWord64 (encodeBytesU8 progBs) 1 = w1Bv.toNat := by
        rw [hw1Def]; exact readWord64_encodeBytesU8 progBs 1 (by omega)
      have hmagOk : readWord64 (encodeBytesU8 progBs) 0 % u32Mod = lqb0Magic := by
        have h := congrArg BitVec.toNat hmagEq; rwa [bv64_and_u32_toNat, ← hw0Eq] at h
      have hnfEq : numFnsBv.toNat =
          (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod := by
        rw [← hnfDef, bv64_lshr32_toNat, hw0Eq]
      have hnfNe : (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod ≠ 0 := by
        intro h0; apply hnfNe0; apply BitVec.eq_of_toNat_eq; rw [hnfDef, hnfEq, h0]; rfl
      have houtOk : readWord64 (encodeBytesU8 progBs) 1 % u32Mod ≤ maxBufLen := by
        rw [bv64_and_u32_toNat, ← hw1Eq] at houtNg
        change ¬ (maxBufLen < readWord64 (encodeBytesU8 progBs) 1 % u32Mod) at houtNg; omega
      have hmdOk : (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32) % u32Mod ≤
          maxAllowedDepth := by
        rw [bv64_lshr32_toNat, ← hw1Eq] at hmdNg
        change ¬ (maxAllowedDepth <
          (Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 1) 32) % u32Mod) at hmdNg
        omega
      let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (wordIdx, fi, ()) m' =>
        fi.toNat ≤ numFnsBv.toNat ∧
        wordIdx.toNat ≤ totalWBv.toNat ∧
        (validFnsTail (encodeBytesU8 progBs) 2 totalWBv.toNat numFnsBv.toNat true ↔
          validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
            (numFnsBv.toNat - fi.toNat) (fi == 0)) ∧
        m' = m
      refine wp_loop_inv Inv (fun (_, fi, ()) _ => numFnsBv.toNat - fi.toNat)
        (fun J hJ => ?_) (fun J (wordIdx, fi, ()) m' hInv ih => ?_)
      · c0_hfast_nogrp_nobound
        apply hJ
        refine ⟨Nat.zero_le _,
          by rw [show (2 : BitVec 64).toNat = 2 from rfl, htotEq]; exact hge2, ?_, rfl⟩
        rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero,
          show ((0 : BitVec 64) == 0) = true from rfl,
          show (2 : BitVec 64).toNat = 2 from rfl]
      · rcases hInv with ⟨hfiLe, hwiLe, hTailIff, hmEq⟩
        subst hmEq
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        · have hfiLt : fi.toNat < numFnsBv.toNat := ‹_›
          have hgeW : totalWBv.toNat ≤ wordIdx.toNat := ‹_›
          apply hQ0
          refine validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff ?_
          rw [show numFnsBv.toNat - fi.toNat =
            (numFnsBv.toNat - (fi.toNat + 1)) + 1 by omega]
          exact validFnsTail_succ_oob hgeW
        · have hfiLt : fi.toNat < numFnsBv.toNat := ‹_›
          have hwiLt : wordIdx.toNat < totalWBv.toNat := by
            have hc : ¬ totalWBv.toNat ≤ wordIdx.toNat := ‹_›; omega
          have hmul8 : (wordIdx * 8).toNat = 8 * wordIdx.toNat := by
            rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm,
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
          have hbd8 : 8 * wordIdx.toNat + 8 ≤ progBs.length := by omega
          refine wp_call_load_le8 hLoad progBs R modPtr (8 * wordIdx.toNat) rfl hmul8
            hfit hbd8 hm fun hdrBv hhdrDef => ?_
          c0_hfast_nogrp_nobound
          · exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
              (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef (Or.inl ‹_›)))
          · have hgt : (totalWBv - (wordIdx + 1)).toNat < (hdrBv >>> 32).toNat := ‹_›
            have hsub : (totalWBv - (wordIdx + 1)).toNat =
                totalWBv.toNat - (wordIdx.toNat + 1) := by
              have h1 : (wordIdx + (1 : BitVec 64)).toNat = wordIdx.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
              rw [BitVec.toNat_sub, h1]; omega
            rw [hsub] at hgt
            exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
              (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef (Or.inr (Or.inl hgt))))
          · exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
              (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                (Or.inr (Or.inr (Or.inl ‹_›)))))
          · let PJoin : Tup Val [] → Mem 64 → Prop := fun () m'' =>
              (fi = 0 → (hdrBv &&& 0xFF) = 6 ∧ ¬ (hdrBv >>> 8 &&& 0xFF).toNat < 6) ∧ m'' = m'
            refine wp_join_group PJoin (fun J2 () m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
            · rcases hJ2 with ⟨habiOk, hmEq2⟩
              subst hmEq2
              rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              have hfiNext : (fi + (1 : BitVec 64)).toNat = fi.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by have := numFnsBv.isLt; omega)]
              refine ih _ _ (by dsimp only; rw [hfiNext]; omega) ?_
              dsimp only [Inv]
              have hclLe : (hdrBv >>> 32).toNat ≤ totalWBv.toNat - (wordIdx.toNat + 1) := by
                have hng : ¬ ((totalWBv - (wordIdx + 1)).toNat < (hdrBv >>> 32).toNat) := ‹_›
                have hsub : (totalWBv - (wordIdx + 1)).toNat =
                    totalWBv.toNat - (wordIdx.toNat + 1) := by
                  have h1 : (wordIdx + (1 : BitVec 64)).toNat = wordIdx.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
                  rw [BitVec.toNat_sub, h1]; omega
                omega
              have hwiNext : (wordIdx + (1 : BitVec 64) + hdrBv >>> 32).toNat =
                  wordIdx.toNat + 1 + (hdrBv >>> 32).toNat := by
                rw [BitVec.toNat_add, BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega),
                  Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
              have hfiNextBeqF : ((fi + (1 : BitVec 64)) == 0) = false := by
                have hne : fi + (1 : BitVec 64) ≠ 0 := by
                  intro h; have h0 := congrArg BitVec.toNat h
                  rw [hfiNext] at h0; change fi.toNat + 1 = 0 at h0; omega
                cases hc : ((fi + (1 : BitVec 64)) == 0) with
                | false => rfl
                | true => exact absurd (beq_iff_eq.mp hc) hne
              refine ⟨by rw [hfiNext]; omega, by rw [hwiNext]; omega, ?_, rfl⟩
              rw [hwiNext, hfiNext, hfiNextBeqF, hTailIff]
              exact validate_step_ok_of_hdr hwiLt hfiLt hbd8 hhdrDef ‹_› hclLe ‹_›
                (fun hneed => habiOk (beq_iff_eq.mp hneed))
            · c0_hfast_nogrp_nobound
              · have hfi0 : fi = 0 := ‹_›
                exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
                  (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                    (Or.inr (Or.inr (Or.inr ⟨by rw [hfi0]; rfl, Or.inl ‹_›⟩)))))
              · have hfi0 : fi = 0 := ‹_›
                exact hQ0 (validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff
                  (validate_step_fail_of_hdr hwiLt hfiLt hbd8 hhdrDef
                    (Or.inr (Or.inr (Or.inr ⟨by rw [hfi0]; rfl, Or.inr ‹_›⟩)))))
              · exact hJ2 () m' ⟨fun _ => ⟨‹_›, ‹_›⟩, rfl⟩
              · exact hJ2 () m' ⟨fun h => absurd h ‹_›, rfl⟩
        · have hfiEq : fi.toNat = numFnsBv.toNat := by
            have hnl : ¬ (fi.toNat < numFnsBv.toNat) := ‹_›; omega
          have hfiBeqF : (fi == 0) = false := by
            have hne : fi ≠ 0 := by
              intro h; rw [h] at hfiEq; change 0 = numFnsBv.toNat at hfiEq; omega
            cases hc : (fi == 0) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hc) hne
          apply hQ0
          refine validate_tail_not_mod hlenLt hmod8 hge2 htotEq hnfEq hTailIff ?_
          rw [hfiEq, Nat.sub_self, hfiBeqF, validFnsTail_zero_iff]
          intro heq; apply (‹wordIdx ≠ totalWBv›); exact BitVec.eq_of_toNat_eq heq
        · have hfiEq : fi.toNat = numFnsBv.toNat := by
            have hnl : ¬ (fi.toNat < numFnsBv.toNat) := ‹_›; omega
          have hfiBeqF : (fi == 0) = false := by
            have hne : fi ≠ 0 := by
              intro h; rw [h] at hfiEq; change 0 = numFnsBv.toNat at hfiEq; omega
            cases hc : (fi == 0) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp hc) hne
          have hwiEq : wordIdx.toNat = totalWBv.toNat := by
            have heq : wordIdx = totalWBv := ‹_›; rw [heq]
          have htail0 : validFnsTail (encodeBytesU8 progBs) wordIdx.toNat totalWBv.toNat
              (numFnsBv.toNat - fi.toNat) (fi == 0) := by
            rw [hfiEq, Nat.sub_self, hfiBeqF, validFnsTail_zero_iff]; exact hwiEq
          have hvt : validFnsTail (encodeBytesU8 progBs) 2 (progBs.length / 8)
              ((Nat.shiftRight (readWord64 (encodeBytesU8 progBs) 0) 32) % u32Mod) true :=
            by rw [← htotEq, ← hnfEq]; exact hTailIff.mpr htail0
          have hIffAll := exists_validModBytes_iff_tail hlenLt hmod8 hge2
          obtain ⟨m0, hm0⟩ := hIffAll.mpr ⟨hmagOk, hnfNe, houtOk, hmdOk, hvt⟩
          exact hQ1 m0 hm0

theorem lqb0_find_fn_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, lqb0FindFnSpec xs m Q X → Func.wp Γ lqb0_find_fn_body xs m Q X := by
  rintro ⟨modPtr, targetIdx, ⟨⟩⟩ m Q X ⟨progBs, m0, R, hv, hlt, hm, hQ⟩
  unfold Func.wp lqb0_find_fn_body
  obtain ⟨hlenLt, hmod8, hge2, _, _, _, _, _, _, _, _⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (wordIdx, fi, ()) m' =>
    fi.toNat ≤ targetIdx.toNat ∧
    wordIdx.toNat = fnWordOff m0.fns fi.toNat ∧
    m' = m
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (_, fi, ()) _ => targetIdx.toNat - fi.toNat)
        (fun J hJ => ?_) (fun J (wordIdx, fi, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        exact ⟨Nat.zero_le _, by rw [show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_zero]; rfl,
          rfl⟩
    · ftactic =>
        rename_i hfiLe hwiEq hmEq
        subst hmEq
        rw [Blocks.get_here]
      fstep; fstep
      · fstep
        ftactic =>
          have hfiLt : fi.toNat < targetIdx.toNat := by bv_omega
          obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt (by omega : fi.toNat < m0.fns.length)
          obtain ⟨_, _, hoffLe, _, _, hcl, _⟩ := validModBytes_fn_props hv hfn
          have hmul8 : (wordIdx * 8).toNat = 8 * fnWordOff m0.fns fi.toNat := by
            rw [← hwiEq]; dsimp only [maxArenaLen] at *; bv_omega
          have hbd8 : 8 * fnWordOff m0.fns fi.toNat + 8 ≤ progBs.length := by omega
          refine wp_call_load_le8 hLoad progBs R modPtr (8 * fnWordOff m0.fns fi.toNat) rfl hmul8
            hfit hbd8 hm fun hdrBv hhdrDef => ?_
        fsteps
        · tactic => bv_omega
        · tactic =>
            have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
              rw [bv64_lshr32_toNat, hhdrDef, hcl]
            have hnextFi : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
            refine ⟨by omega, ?_, rfl⟩
            rw [hnextFi, fnWordOff_succ m0.fns fi.toNat fn hfn,
              BitVec.toNat_add, BitVec.toNat_add, hwiEq, hclVal,
              show (1 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at *; omega),
              Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at *; omega)]
      · fsteps
        tactic =>
          have hfiEq : fi.toNat = targetIdx.toNat := by bv_omega
          have hbv : wordIdx = BitVec.ofNat 64 (fnWordOff m0.fns targetIdx.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [hwiEq, hfiEq, BitVec.toNat_ofNat]
            obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hlt
            obtain ⟨_, _, hoffLe, _, _, _, _⟩ := validModBytes_fn_props hv hfn
            rw [Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at *; omega)]
          rw [hbv]; exact hQ

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
