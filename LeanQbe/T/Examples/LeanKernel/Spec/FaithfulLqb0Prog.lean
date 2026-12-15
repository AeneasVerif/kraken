/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0ProgA
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `LQB0` Reference Interpreter in System T — Part B (`Spec/FaithfulLqb0Prog`)

Zero-ISA, `<= std3`, `0`-`sorry` System-T compilation of Group E (`sEnv30`..`sEnv43 = lqb0DefEnv`):
complete `Accel/InterpSpec.runSafeLqb0` CEK machine (all 30 opcodes, 64-bit ALU/bitwise/shifts,
SFI linear memory `loadLE`/`storeLE`/`inBounds`, explicit call-frame stack, 6-register ABI),
plus:
- `lqb0DefEnv_allAccelFresh : lqb0DefEnv.AllAccelFresh`
- `lqb0DefEnv_sem_runSafeLqb0Core : ∀ prog inBuf scrLen fuel, lqb0DefEnv.sem.1 prog inBuf scrLen
  fuel = encRes (runSafeLqb0 prog inBuf scrLen fuel)`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Prog

open LeanQbe.T.NatBytesCore
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Recs
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Compiler
open LeanQbe.T.Examples.LeanKernel.Accel

public section

attribute [local irreducible] SDefEnv.sem

/-! ## 5. Group E: `InterpSpec` Helpers & CEK Machine (`sEnv30`..`sEnv43`) -/

-- 30: getFn?
@[expose] def sEnv30 :=
  sDef sEnv29 "s_getFn" (.arrow (.list tyFlatFn0) (.arrow .nat (.prod .bool tyFlatFn0)))
    (sListRecFun (.lam (.mkPair .bfalse sDefFlatFn0))
      (.lam (.lam (.lam (.lam (.natRec (.mkPair .btrue v3) (.lam (.lam (.app v3 v1))) v0))))))

theorem sem30_getFn (fs : List FlatFn0) (i : Nat) :
    sEnv30.sem.1 (fs.map encFlatFn0) i = encOpt defFlatFn0 ((getFn? fs i).map encFlatFn0) := by
  rw [sEnv30, sem_defn_fst]
  induction fs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

-- 31: getInstr?
@[expose] def sEnv31 :=
  sDef sEnv30 "s_getInstr" (.arrow (.list tyInstr0) (.arrow .nat (.prod .bool tyInstr0)))
    (sListRecFun (.lam (.mkPair .bfalse sDefInstr0))
      (.lam (.lam (.lam (.lam (.natRec (.mkPair .btrue v3) (.lam (.lam (.app v3 v1))) v0))))))

theorem sem31_getInstr (cs : List Instr0) (i : Nat) :
    sEnv31.sem.1 (cs.map encInstr0) i = encOpt defInstr0 ((getInstr? cs i).map encInstr0) := by
  rw [sEnv31, sem_defn_fst]
  induction cs generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

-- 32: listLenInstr
@[expose] def sEnv32 :=
  sDef sEnv31 "s_listLenInstr" (.arrow (.list tyInstr0) .nat)
    (sListRecFun .zero (.lam (.lam (.lam (.succ v0)))))

theorem sem32_listLenInstr (cs : List Instr0) : sEnv32.sem.1 (cs.map encInstr0) = cs.length := by
  rw [sEnv32, sem_defn_fst]
  induction cs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

-- 33: sliceRegs (regs, k, start)
@[expose] def sSliceRegsBody {sig : List SConst} (L : LibRefs sig) :
    STerm sig [] (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat)))) :=
  .lam (sNatRecFun (.lam .nil)
    (.lam (.lam (.lam (.cons (sApp2 (.const L.nthNat) v3 v0) (.app v1 (.succ v0)))))))

theorem sSliceRegsBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    (hL : LibSpec L sem) (regs : List Nat) (k start : Nat) :
    (sSliceRegsBody L).eval sem () regs k start = sliceRegs regs start k := by
  induction k generalizing start with
  | zero =>
    unfold sSliceRegsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
  | succ k' ih =>
    have hStep0 :
        (sSliceRegsBody L).eval sem () regs (k' + 1) start =
        L.nthNat.get sem regs start :: (sSliceRegsBody L).eval sem () regs k' (start + 1) := by
      unfold sSliceRegsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hL.nthNat, ih]; rfl

@[expose] def libRefs32 : LibRefs (sigOf sEnv32) := libRefs26.succ.succ.succ.succ.succ.succ
theorem libSpec32 : LibSpec libRefs32 sEnv32.sem := libSpec26.step.step.step.step.step.step

@[expose] def sEnv33 :=
  sDef sEnv32 "s_sliceRegs" (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))
    (sSliceRegsBody libRefs32)

theorem sem33_sliceRegs (regs : List Nat) (k start : Nat) :
    sEnv33.sem.1 regs k start = sliceRegs regs start k := by
  rw [sEnv33, sem_defn_fst]; exact sSliceRegsBody_eval libSpec32 regs k start

-- 34: loadLE (mem, k, addr)
@[expose] def sLoadLEBody {sig : List SConst} (L : LibRefs sig) :
    STerm sig [] (.arrow (.list .nat) (.arrow .nat (.arrow .nat .nat))) :=
  .lam (sNatRecFun (.lam .zero)
    (.lam (.lam (.lam
      (sApp2 (.const L.add)
        (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) v3 v0) (.app (.const L.pow2) (sLit 8)))
        (sApp2 (.const L.mul) (.app (.const L.pow2) (sLit 8)) (.app v1 (.succ v0))))))))

theorem sLoadLEBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    (hL : LibSpec L sem) (mem : List Nat) (k addr : Nat) :
    (sLoadLEBody L).eval sem () mem k addr = loadLE mem addr k := by
  induction k generalizing addr with
  | zero =>
    unfold sLoadLEBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
  | succ k' ih =>
    have hStep0 :
        (sLoadLEBody L).eval sem () mem (k' + 1) addr =
        L.add.get sem (L.mod.get sem (L.nthNat.get sem mem addr) (L.pow2.get sem 8))
          (L.mul.get sem (L.pow2.get sem 8) ((sLoadLEBody L).eval sem () mem k' (addr + 1))) := by
      unfold sLoadLEBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hL.add, hL.mod, hL.nthNat, hL.pow2, hL.mul, ih]; rfl

@[expose] def sEnv34 :=
  sDef sEnv33 "s_loadLE" (.arrow (.list .nat) (.arrow .nat (.arrow .nat .nat)))
    (sLoadLEBody libRefs32.succ)

theorem sem34_loadLE (mem : List Nat) (k addr : Nat) :
    sEnv34.sem.1 mem k addr = loadLE mem addr k := by
  rw [sEnv34, sem_defn_fst]; exact sLoadLEBody_eval libSpec32.step mem k addr

-- 35: storeLE (k, mem, addr, val)
@[expose] def sStoreLEBody {sig : List SConst} (L : LibRefs sig) :
    STerm sig [] (.arrow .nat (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))) :=
  sNatRecFun (.lam (.lam (.lam v2)))
    (.lam (.lam (.lam (.lam (.lam
      (sLet (.app (.const L.pow2) (sLit 8))
        (sApp3 v4 (sApp3 (.const L.setNat) v3 v2 (sApp2 (.const L.mod) v1 v0))
          (.succ v2) (sApp2 (.const L.div) v1 v0))))))))

theorem sStoreLEBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    (hL : LibSpec L sem) (k : Nat) (mem : List Nat) (addr val : Nat) :
    (sStoreLEBody L).eval sem () k mem addr val = storeLE mem addr val k := by
  induction k generalizing mem addr val with
  | zero =>
    unfold sStoreLEBody; rw [sNatRecFun_eval_zero]; rfl
  | succ k' ih =>
    have hStep0 :
        (sStoreLEBody L).eval sem () (k' + 1) mem addr val =
        (let c256 := L.pow2.get sem 8
         (sStoreLEBody L).eval sem () k'
           (L.setNat.get sem mem addr (L.mod.get sem val c256))
           (addr + 1) (L.div.get sem val c256)) := by
      unfold sStoreLEBody; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hL.pow2, hL.setNat, hL.mod, hL.div]; dsimp only; rw [ih]; rfl

@[expose] def sEnv35 :=
  sDef sEnv34 "s_storeLE"
    (.arrow .nat (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat)))))
    (sStoreLEBody libRefs32.succ.succ)

theorem sem35_storeLE (k : Nat) (mem : List Nat) (addr val : Nat) :
    sEnv35.sem.1 k mem addr val = storeLE mem addr val k := by
  rw [sEnv35, sem_defn_fst]; exact sStoreLEBody_eval libSpec32.step.step k mem addr val

-- 36: evalBinOp (op, a, b)
@[expose] def sEvalBinOpBody {sig : List SConst} (A : ArithRefs sig) :
    STerm sig [] (.arrow .nat (.arrow .nat (.arrow .nat .nat))) :=
  .lam (.lam (.lam
    (.ite (sApp2 (.const A.ble) v2 (sLit 9))
      (.ite (sApp2 (.const A.beq) v2 (sLit 3))
        (sApp2 (.const A.mod) (sApp2 (.const A.add) v1 v0) (sU64Mod A))
      (.ite (sApp2 (.const A.beq) v2 (sLit 4))
        (sApp2 (.const A.mod)
          (sApp2 (.const A.add) v1
            (sApp2 (.const A.sub) (sU64Mod A) (sApp2 (.const A.mod) v0 (sU64Mod A))))
          (sU64Mod A))
      (.ite (sApp2 (.const A.beq) v2 (sLit 5))
        (sApp2 (.const A.mod) (sApp2 (.const A.mul) v1 v0) (sU64Mod A))
      (.ite (sApp2 (.const A.beq) v2 (sLit 6))
        (.ite (sApp2 (.const A.beq) v0 .zero) .zero (sApp2 (.const A.div) v1 v0))
      (.ite (sApp2 (.const A.beq) v2 (sLit 7))
        (.ite (sApp2 (.const A.beq) v0 .zero)
          (sApp2 (.const A.mod) v1 (sU64Mod A)) (sApp2 (.const A.mod) v1 v0))
      (.ite (sApp2 (.const A.beq) v2 (sLit 8))
        (sApp2 (.const A.mod) (sApp3 (.const A.bitOp) .zero v1 v0) (sU64Mod A))
      (.ite (sApp2 (.const A.beq) v2 (sLit 9))
        (sApp2 (.const A.mod) (sApp3 (.const A.bitOp) (sLit 1) v1 v0) (sU64Mod A))
        .zero)))))))
      (.ite (sApp2 (.const A.beq) v2 (sLit 10))
        (sApp2 (.const A.mod) (sApp3 (.const A.bitOp) (sLit 2) v1 v0) (sU64Mod A))
      (.ite (sApp2 (.const A.beq) v2 (sLit 11))
        (sApp2 (.const A.mod)
          (sApp2 (.const A.shl) v1 (sApp2 (.const A.mod) v0 (sLit 64))) (sU64Mod A))
      (.ite (sApp2 (.const A.beq) v2 (sLit 12))
        (sApp2 (.const A.shr) (sApp2 (.const A.mod) v1 (sU64Mod A))
          (sApp2 (.const A.mod) v0 (sLit 64)))
      (.ite (sApp2 (.const A.beq) v2 (sLit 13))
        (sLet (sApp2 (.const A.mod) v1 (sU64Mod A))
          (sLet (sApp2 (.const A.mod) v1 (sLit 64))
            (sLet (sApp2 (.const A.shr) v1 v0)
              (.ite (sOr (sApp2 (.const A.beq) v1 .zero)
                  (sApp2 (.const A.ble) (.succ v2) (.app (.const A.pow2) (sLit 63))))
                v0
                (sApp3 (.const A.bitOp) (sLit 1) v0
                  (sApp2 (.const A.sub) (sU64Mod A)
                    (sApp2 (.const A.shl) (sLit 1) (sApp2 (.const A.sub) (sLit 64) v1))))))))
      (.ite (sApp2 (.const A.beq) v2 (sLit 14))
        (.ite (sApp2 (.const A.beq) (sApp2 (.const A.mod) v1 (sU64Mod A))
            (sApp2 (.const A.mod) v0 (sU64Mod A))) (sLit 1) .zero)
      (.ite (sApp2 (.const A.beq) v2 (sLit 15))
        (.ite (sApp2 (.const A.ble) (.succ (sApp2 (.const A.mod) v1 (sU64Mod A)))
            (sApp2 (.const A.mod) v0 (sU64Mod A))) (sLit 1) .zero)
      (.ite (sApp2 (.const A.beq) v2 (sLit 16))
        (sLet (.app (.const A.pow2) (sLit 63))
          (sLet (sApp3 (.const A.bitOp) (sLit 2) (sApp2 (.const A.mod) v2 (sU64Mod A)) v0)
            (sLet (sApp3 (.const A.bitOp) (sLit 2) (sApp2 (.const A.mod) v2 (sU64Mod A)) v1)
              (.ite (sApp2 (.const A.ble) (.succ v1) v0) (sLit 1) .zero))))
        .zero))))))))))

theorem sEvalBinOpBody_eval {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    (hA : ArithSpec A sem) (op a b : Nat) :
    (sEvalBinOpBody A).eval sem () op a b = evalBinOp op a b := by
  have hUnf :
      (sEvalBinOpBody A).eval sem () op a b =
      (match A.ble.get sem op 9 with
       | true =>
         match A.beq.get sem op 3 with
         | true => A.mod.get sem (A.add.get sem a b) (A.pow2.get sem 64)
         | false => match A.beq.get sem op 4 with
           | true => A.mod.get sem (A.add.get sem a
               (A.sub.get sem (A.pow2.get sem 64) (A.mod.get sem b (A.pow2.get sem 64))))
               (A.pow2.get sem 64)
           | false => match A.beq.get sem op 5 with
             | true => A.mod.get sem (A.mul.get sem a b) (A.pow2.get sem 64)
             | false => match A.beq.get sem op 6 with
               | true => match A.beq.get sem b 0 with | true => 0 | false => A.div.get sem a b
               | false => match A.beq.get sem op 7 with
                 | true => match A.beq.get sem b 0 with
                   | true => A.mod.get sem a (A.pow2.get sem 64)
                   | false => A.mod.get sem a b
                 | false => match A.beq.get sem op 8 with
                   | true => A.mod.get sem (A.bitOp.get sem 0 a b) (A.pow2.get sem 64)
                   | false => match A.beq.get sem op 9 with
                     | true => A.mod.get sem (A.bitOp.get sem 1 a b) (A.pow2.get sem 64)
                     | false => 0
       | false =>
         match A.beq.get sem op 10 with
         | true => A.mod.get sem (A.bitOp.get sem 2 a b) (A.pow2.get sem 64)
         | false => match A.beq.get sem op 11 with
           | true => A.mod.get sem (A.shl.get sem a (A.mod.get sem b 64)) (A.pow2.get sem 64)
           | false => match A.beq.get sem op 12 with
             | true => A.shr.get sem (A.mod.get sem a (A.pow2.get sem 64)) (A.mod.get sem b 64)
             | false => match A.beq.get sem op 13 with
               | true =>
                 let v := A.mod.get sem a (A.pow2.get sem 64)
                 let sh := A.mod.get sem b 64
                 let lo := A.shr.get sem v sh
                 match (match A.beq.get sem sh 0 with
                   | true => true
                   | false => A.ble.get sem (v + 1) (A.pow2.get sem 63)) with
                 | true => lo
                 | false => A.bitOp.get sem 1 lo
                     (A.sub.get sem (A.pow2.get sem 64)
                       (A.shl.get sem 1 (A.sub.get sem 64 sh)))
               | false => match A.beq.get sem op 14 with
                 | true => match A.beq.get sem (A.mod.get sem a (A.pow2.get sem 64))
                     (A.mod.get sem b (A.pow2.get sem 64)) with | true => 1 | false => 0
                 | false => match A.beq.get sem op 15 with
                   | true => match A.ble.get sem (A.mod.get sem a (A.pow2.get sem 64) + 1)
                       (A.mod.get sem b (A.pow2.get sem 64)) with | true => 1 | false => 0
                   | false => match A.beq.get sem op 16 with
                     | true =>
                       let sb := A.pow2.get sem 63
                       let sa := A.bitOp.get sem 2 (A.mod.get sem a (A.pow2.get sem 64)) sb
                       let sb' := A.bitOp.get sem 2 (A.mod.get sem b (A.pow2.get sem 64)) sb
                       match A.ble.get sem (sa + 1) sb' with | true => 1 | false => 0
                     | false => 0) := rfl
  rw [hUnf, hA.ble, hA.beq, hA.mod, hA.add, hA.sub, hA.mul, hA.div, hA.bitOp, hA.shl, hA.shr,
    hA.pow2]
  have hSgn : (2 ^ 63 : Nat) = u64SignBit := rfl
  have h64 : (2 ^ 64 : Nat) = u64Mod := rfl
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | op'
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp only; unfold evalBinOp; cases Nat.beq b 0 <;> rfl
  · dsimp only; rw [h64]; unfold evalBinOp; cases Nat.beq b 0 <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · dsimp only; rw [hSgn, h64]; unfold evalBinOp ashr64 bitOpSpec; dsimp only
    cases Nat.beq (b % 64) 0 <;> cases Nat.ble (a % u64Mod + 1) u64SignBit <;> rfl
  · dsimp only; rw [h64]; unfold evalBinOp
    cases Nat.beq (a % u64Mod) (b % u64Mod) <;> rfl
  · dsimp only; rw [h64]; unfold evalBinOp
    cases Nat.ble (a % u64Mod + 1) (b % u64Mod) <;> rfl
  · have hXor : ∀ x y, bitOpSpec 2 x y = Nat.xor x y := fun _ _ => rfl
    dsimp only; rw [hSgn, h64, hXor, hXor]; unfold evalBinOp cslt64; dsimp only
    cases Nat.ble (Nat.xor (a % u64Mod) u64SignBit + 1) (Nat.xor (b % u64Mod) u64SignBit) <;> rfl
  · have hLe9 : Nat.ble (op' + 17) 9 = false := by
      cases h : Nat.ble (op' + 17) 9 with
      | false => rfl
      | true => have := Nat.ble_eq.mp h; omega
    have hne : ∀ k, k ≤ 16 → Nat.beq (op' + 17) k = false := fun k hk => by
      cases h : Nat.beq (op' + 17) k with
      | false => rfl
      | true => have := Nat.beq_eq.mp h; omega
    rw [hLe9, hne 10 (by decide), hne 11 (by decide), hne 12 (by decide), hne 13 (by decide),
      hne 14 (by decide), hne 15 (by decide), hne 16 (by decide)]
    rfl

@[expose] def sEnv36 :=
  sDef sEnv35 "s_evalBinOp" (.arrow .nat (.arrow .nat (.arrow .nat .nat)))
    (sEvalBinOpBody libRefs32.succ.succ.succ.toArithRefs)

theorem sem36_evalBinOp (op a b : Nat) : sEnv36.sem.1 op a b = evalBinOp op a b := by
  rw [sEnv36, sem_defn_fst]; exact sEvalBinOpBody_eval libSpec32.step.step.step.toArithSpec op a b

/-! ### Split `stepInstr`: `s_stepAluMem` (ops `0..22`) + `s_stepCtrl` (ops `23..`) -/

abbrev sInBounds {sig Γ} (L : LibRefs sig)
    (memLen addr width : STerm sig Γ .nat) : STerm sig Γ .bool :=
  sAnd (sApp2 (.const L.ble) width memLen)
    (sApp2 (.const L.ble) addr (sApp2 (.const L.sub) memLen width))

-- 37: stepAluMem (fn, st, ins) handles op <= 22
@[expose] def sStepAluMemBody {sig : List SConst} (L : LibRefs sig)
    (rLoadLE : SRef sig (.arrow (.list .nat) (.arrow .nat (.arrow .nat .nat))))
    (rStoreLE : SRef sig
      (.arrow .nat (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))))
    (rEvalBin : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat .nat)))) :
    STerm sig [] (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes))) :=
  .lam (.lam (.lam
    (sLet (sFnRegs v2)
    (.ite (sApp2 (.const L.ble) (sInsOp v1) (sLit 2))
      (.ite (sApp2 (.const L.beq) (sInsOp v1) .zero)
        (.ite (sApp2 (.const L.ble) (.succ (sInsDst v1)) v0)
          (sCont (sMkSt (sStFn v2) (.succ (sStPc v2))
            (sApp3 (.const L.setNat) (sStRegs v2) (sInsDst v1)
              (sApp2 (.const L.mod) (sInsImm v1) (sU32Mod L.toArithRefs)))
            (sStMem v2) (sStFrames v2) (sStDepth v2)))
          sStuckStep)
      (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 1))
        (.ite (sApp2 (.const L.ble) (.succ (sInsDst v1)) v0)
          (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v2) (sInsDst v1))
              (sU32Mod L.toArithRefs))
            (sLet (sApp2 (.const L.add) v0
                (sApp2 (.const L.mul) (sApp2 (.const L.mod) (sInsImm v2) (sU32Mod L.toArithRefs))
                  (sU32Mod L.toArithRefs)))
              (sCont (sMkSt (sStFn v4) (.succ (sStPc v4))
                (sApp3 (.const L.setNat) (sStRegs v4) (sInsDst v3) v0)
                (sStMem v4) (sStFrames v4) (sStDepth v4)))))
          sStuckStep)
        (.ite (sAnd (sApp2 (.const L.ble) (.succ (sInsDst v1)) v0)
            (sApp2 (.const L.ble) (.succ (sInsSrc1 v1)) v0))
          (sCont (sMkSt (sStFn v2) (.succ (sStPc v2))
            (sApp3 (.const L.setNat) (sStRegs v2) (sInsDst v1)
              (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v2) (sInsSrc1 v1))
                (sU64Mod L.toArithRefs)))
            (sStMem v2) (sStFrames v2) (sStDepth v2)))
          sStuckStep)))
    (.ite (sApp2 (.const L.ble) (sInsOp v1) (sLit 16))
      (.ite (sAnd (sAnd (sApp2 (.const L.ble) (.succ (sInsDst v1)) v0)
          (sApp2 (.const L.ble) (.succ (sInsSrc1 v1)) v0))
          (sApp2 (.const L.ble) (.succ (sInsSrc2 v1)) v0))
        (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v2) (sInsSrc1 v1))
            (sU64Mod L.toArithRefs))
          (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v3) (sInsSrc2 v2))
              (sU64Mod L.toArithRefs))
            (sCont (sMkSt (sStFn v4) (.succ (sStPc v4))
              (sApp3 (.const L.setNat) (sStRegs v4) (sInsDst v3)
                (sApp3 (.const rEvalBin) (sInsOp v3) v1 v0))
              (sStMem v4) (sStFrames v4) (sStDepth v4)))))
        sStuckStep)
    (.ite (sApp2 (.const L.ble) (sInsOp v1) (sLit 19))
      (sLet (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 17)) (sLit 1)
          (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 18)) (sLit 4) (sLit 8)))
        (.ite (sAnd (sApp2 (.const L.ble) (.succ (sInsDst v2)) v1)
            (sApp2 (.const L.ble) (.succ (sInsSrc1 v2)) v1))
          (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v3) (sInsSrc1 v2))
              (sU64Mod L.toArithRefs))
            (.ite (sInBounds L (.app (.const L.listLenNat) (sStMem v4)) v0 v1)
              (sCont (sMkSt (sStFn v4) (.succ (sStPc v4))
                (sApp3 (.const L.setNat) (sStRegs v4) (sInsDst v3)
                  (sApp3 (.const rLoadLE) (sStMem v4) v1 v0))
                (sStMem v4) (sStFrames v4) (sStDepth v4)))
              sStuckStep))
          sStuckStep))
      (sLet (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 20)) (sLit 1)
          (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 21)) (sLit 4) (sLit 8)))
        (.ite (sAnd (sApp2 (.const L.ble) (.succ (sInsSrc1 v2)) v1)
            (sApp2 (.const L.ble) (.succ (sInsSrc2 v2)) v1))
          (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v3) (sInsSrc1 v2))
              (sU64Mod L.toArithRefs))
            (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v4) (sInsSrc2 v3))
                (sU64Mod L.toArithRefs))
              (.ite (sInBounds L (.app (.const L.listLenNat) (sStMem v5)) v1 v2)
                (sCont (sMkSt (sStFn v5) (.succ (sStPc v5)) (sStRegs v5)
                  (sApp4 (.const rStoreLE) v2 (sStMem v5) v1 v0)
                  (sStFrames v5) (sStDepth v5)))
                sStuckStep)))
          sStuckStep))))))))

theorem sStepAluMemBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rLoadLE : SRef sig (.arrow (.list .nat) (.arrow .nat (.arrow .nat .nat)))}
    {rStoreLE : SRef sig
      (.arrow .nat (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat)))))}
    {rEvalBin : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat .nat)))}
    (hL : LibSpec L sem)
    (hLd : rLoadLE.get sem = fun m k a => loadLE m a k)
    (hSt : rStoreLE.get sem = fun k m a v => storeLE m a v k)
    (hBin : rEvalBin.get sem = evalBinOp)
    (m : FlatMod0) (fn : FlatFn0) (st : ExecState) (ins : Instr0)
    (hle : Nat.ble ins.op 22 = true) :
    (sStepAluMemBody L rLoadLE rStoreLE rEvalBin).eval sem ()
        (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
      encStepRes (stepInstr m fn st ins) := by
  have hUnf :
      (sStepAluMemBody L rLoadLE rStoreLE rEvalBin).eval sem ()
          (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
      (let nr := fn.numRegs
       match L.ble.get sem ins.op 2 with
       | true =>
         match L.beq.get sem ins.op 0 with
         | true =>
           match L.ble.get sem (ins.dst + 1) nr with
           | true => (0, ((st.fnIdx, (st.pc + 1,
               (L.setNat.get sem st.regs ins.dst (L.mod.get sem ins.imm (L.pow2.get sem 32)),
                (st.mem, (st.frames.map encFrame, st.remDepth))))), (0, [])))
           | false => (2, (defExecState, (0, [])))
         | false => match L.beq.get sem ins.op 1 with
           | true =>
             match L.ble.get sem (ins.dst + 1) nr with
             | true =>
               let lo := L.mod.get sem (L.nthNat.get sem st.regs ins.dst) (L.pow2.get sem 32)
               let v := L.add.get sem lo (L.mul.get sem
                 (L.mod.get sem ins.imm (L.pow2.get sem 32)) (L.pow2.get sem 32))
               (0, ((st.fnIdx, (st.pc + 1,
                 (L.setNat.get sem st.regs ins.dst v,
                  (st.mem, (st.frames.map encFrame, st.remDepth))))), (0, [])))
             | false => (2, (defExecState, (0, [])))
           | false =>
             match (match L.ble.get sem (ins.dst + 1) nr with
               | true => L.ble.get sem (ins.src1 + 1) nr | false => false) with
             | true => (0, ((st.fnIdx, (st.pc + 1,
                 (L.setNat.get sem st.regs ins.dst
                   (L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64)),
                  (st.mem, (st.frames.map encFrame, st.remDepth))))), (0, [])))
             | false => (2, (defExecState, (0, [])))
       | false => match L.ble.get sem ins.op 16 with
         | true =>
           match (match (match L.ble.get sem (ins.dst + 1) nr with
               | true => L.ble.get sem (ins.src1 + 1) nr | false => false) with
             | true => L.ble.get sem (ins.src2 + 1) nr | false => false) with
           | true =>
             let a := L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64)
             let b := L.mod.get sem (L.nthNat.get sem st.regs ins.src2) (L.pow2.get sem 64)
             (0, ((st.fnIdx, (st.pc + 1,
               (L.setNat.get sem st.regs ins.dst (rEvalBin.get sem ins.op a b),
                (st.mem, (st.frames.map encFrame, st.remDepth))))), (0, [])))
           | false => (2, (defExecState, (0, [])))
         | false => match L.ble.get sem ins.op 19 with
           | true =>
             let w := match L.beq.get sem ins.op 17 with
               | true => 1 | false => match L.beq.get sem ins.op 18 with | true => 4 | false => 8
             match (match L.ble.get sem (ins.dst + 1) nr with
               | true => L.ble.get sem (ins.src1 + 1) nr | false => false) with
             | true =>
               let addr := L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64)
               match (match L.ble.get sem w (L.listLenNat.get sem st.mem) with
                 | true => L.ble.get sem addr (L.sub.get sem (L.listLenNat.get sem st.mem) w)
                 | false => false) with
               | true => (0, ((st.fnIdx, (st.pc + 1,
                   (L.setNat.get sem st.regs ins.dst (rLoadLE.get sem st.mem w addr),
                    (st.mem, (st.frames.map encFrame, st.remDepth))))), (0, [])))
               | false => (2, (defExecState, (0, [])))
             | false => (2, (defExecState, (0, [])))
           | false =>
             let w := match L.beq.get sem ins.op 20 with
               | true => 1 | false => match L.beq.get sem ins.op 21 with | true => 4 | false => 8
             match (match L.ble.get sem (ins.src1 + 1) nr with
               | true => L.ble.get sem (ins.src2 + 1) nr | false => false) with
             | true =>
               let addr := L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64)
               let val := L.mod.get sem (L.nthNat.get sem st.regs ins.src2) (L.pow2.get sem 64)
               match (match L.ble.get sem w (L.listLenNat.get sem st.mem) with
                 | true => L.ble.get sem addr (L.sub.get sem (L.listLenNat.get sem st.mem) w)
                 | false => false) with
               | true => (0, ((st.fnIdx, (st.pc + 1,
                   (st.regs, (rStoreLE.get sem w st.mem addr val,
                     (st.frames.map encFrame, st.remDepth))))), (0, [])))
               | false => (2, (defExecState, (0, [])))
             | false => (2, (defExecState, (0, [])))) := rfl
  rw [hUnf, hL.ble, hL.beq, hL.setNat, hL.mod, hL.pow2, hL.nthNat, hL.add, hL.mul,
    hL.listLenNat, hL.sub, hLd, hSt, hBin]
  have h32 : (2 ^ 32 : Nat) = u32Mod := rfl
  have h64 : (2 ^ 64 : Nat) = u64Mod := rfl
  dsimp only; rw [h32, h64]
  unfold stepInstr opKind
  cases hLe2 : Nat.ble ins.op 2 with
  | true =>
    dsimp only
    cases hEq0 : Nat.beq ins.op 0 with
    | true => dsimp only; cases Nat.ble (ins.dst + 1) fn.numRegs <;> rfl
    | false =>
      dsimp only
      cases hEq1 : Nat.beq ins.op 1 with
      | true => dsimp only; cases Nat.ble (ins.dst + 1) fn.numRegs <;> rfl
      | false =>
        dsimp only
        cases Nat.ble (ins.dst + 1) fn.numRegs <;> cases Nat.ble (ins.src1 + 1) fn.numRegs <;> rfl
  | false =>
    dsimp only
    cases hLe16 : Nat.ble ins.op 16 with
    | true =>
      dsimp only
      cases Nat.ble (ins.dst + 1) fn.numRegs <;> cases Nat.ble (ins.src1 + 1) fn.numRegs <;>
        cases Nat.ble (ins.src2 + 1) fn.numRegs <;> rfl
    | false =>
      dsimp only
      cases hLe19 : Nat.ble ins.op 19 with
      | true =>
        dsimp only
        have hRange : ins.op = 17 ∨ ins.op = 18 ∨ ins.op = 19 := by
          have h1 := Nat.ble_eq.mp hLe19
          have h2 : ¬ ins.op ≤ 16 := fun h => by rw [Nat.ble_eq.mpr h] at hLe16; cases hLe16
          omega
        rcases hRange with h | h | h <;>
          (rw [h]; dsimp only; unfold memOpWidth inBounds
           cases Nat.ble (ins.dst + 1) fn.numRegs <;> cases Nat.ble (ins.src1 + 1) fn.numRegs <;>
             cases Nat.ble _ st.mem.length <;>
             cases Nat.ble (nthNat st.regs ins.src1 % u64Mod) (st.mem.length - _) <;> rfl)
      | false =>
        dsimp only
        have hRange : ins.op = 20 ∨ ins.op = 21 ∨ ins.op = 22 := by
          have h1 := Nat.ble_eq.mp hle
          have h2 : ¬ ins.op ≤ 19 := fun h => by rw [Nat.ble_eq.mpr h] at hLe19; cases hLe19
          omega
        rcases hRange with h | h | h <;>
          (rw [h]; dsimp only; unfold memOpWidth inBounds
           cases Nat.ble (ins.src1 + 1) fn.numRegs <;> cases Nat.ble (ins.src2 + 1) fn.numRegs <;>
             cases Nat.ble _ st.mem.length <;>
             cases Nat.ble (nthNat st.regs ins.src1 % u64Mod) (st.mem.length - _) <;> rfl)

@[expose] def sEnv37 :=
  sDef sEnv36 "s_stepAluMem"
    (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes)))
    (sStepAluMemBody libRefs32.succ.succ.succ.succ (.succ (.succ .zero)) (.succ .zero) .zero)

theorem sem37_stepAluMem (m : FlatMod0) (fn : FlatFn0) (st : ExecState) (ins : Instr0)
    (hle : Nat.ble ins.op 22 = true) :
    sEnv37.sem.1 (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
      encStepRes (stepInstr m fn st ins) := by
  rw [sEnv37, sem_defn_fst]
  exact sStepAluMemBody_eval libSpec32.step.step.step.step
    (by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_zero_sem]
      exact funext fun a => funext fun b => funext fun c => sem34_loadLE a b c)
    (by
      rw [sRef_succ_sem, sRef_zero_sem]
      exact funext fun a => funext fun b => funext fun c => funext fun d => sem35_storeLE a b c d)
    (by
      rw [sRef_zero_sem]
      exact funext fun a => funext fun b => funext fun c => sem36_evalBinOp a b c)
    m fn st ins hle

-- 38: stepCtrl (m, fn, st, ins) handles op >= 23
@[expose] def sStepCtrlBody {sig : List SConst} (L : LibRefs sig)
    (rGetFn : SRef sig (.arrow (.list tyFlatFn0) (.arrow .nat (.prod .bool tyFlatFn0))))
    (rLenInstr : SRef sig (.arrow (.list tyInstr0) .nat))
    (rSliceRegs : SRef sig (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))) :
    STerm sig []
      (.arrow tyFlatMod0 (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes)))) :=
  .lam (.lam (.lam (.lam
    (sLet (sFnRegs v2)
    (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 23))
      (.ite (sApp2 (.const L.ble) (.succ (sInsImm v1)) (.app (.const rLenInstr) (sFnCode v3)))
        (sCont (sMkSt (sStFn v2) (sInsImm v1) (sStRegs v2) (sStMem v2) (sStFrames v2)
          (sStDepth v2)))
        sStuckStep)
    (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 24))
      (.ite (sAnd (sApp2 (.const L.ble) (.succ (sInsSrc1 v1)) v0)
          (sApp2 (.const L.ble) (.succ (sInsImm v1)) (.app (.const rLenInstr) (sFnCode v3))))
        (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v2) (sInsSrc1 v1))
            (sU64Mod L.toArithRefs))
          (sCont (sMkSt (sStFn v3)
            (.ite (sApp2 (.const L.beq) v0 .zero) (.succ (sStPc v3)) (sInsImm v2))
            (sStRegs v3) (sStMem v3) (sStFrames v3) (sStDepth v3))))
        sStuckStep)
    (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 25))
      (.ite (sApp2 (.const L.ble) (.succ (sInsDst v1)) v0)
        (sLet (sApp2 (.const rGetFn) (sModFns v4) (sInsImm v1))
          (.ite (.fst v0)
            (sLet (.snd v0)
              (.ite (sAnd (sApp2 (.const L.beq) (sInsSrc2 v3) (sFnArgs v0))
                  (sApp2 (.const L.ble) (sApp2 (.const L.add) (sInsSrc1 v3) (sInsSrc2 v3)) v2))
                (.ite (sApp2 (.const L.ble) (sLit 1) (sStDepth v4))
                  (sLet (sApp3 (.const rSliceRegs) (sStRegs v4) (sInsSrc2 v3) (sInsSrc1 v3))
                    (sLet (sApp2 (.const L.listAppNat) v0
                        (.app (.const L.listRepZero)
                          (sApp2 (.const L.sub) (sFnRegs v1) (sFnArgs v1))))
                      (sLet (.mkPair (sStFn v6) (.mkPair (.succ (sStPc v6))
                          (.mkPair (sInsDst v5) (sStRegs v6))))
                        (sCont (sMkSt (sInsImm v6) .zero v1 (sStMem v7)
                          (.cons v0 (sStFrames v7))
                          (sApp2 (.const L.sub) (sStDepth v7) (sLit 1)))))))
                  sStuckStep)
                sStuckStep))
            sStuckStep))
        sStuckStep)
    (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 26))
      (.ite (sApp2 (.const L.ble) (.succ (sInsSrc1 v1)) v0)
        (sLet (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v2) (sInsSrc1 v1))
            (sU64Mod L.toArithRefs))
          (.listRec (sHalt v0 (sStMem v3))
            (.lam (.lam (.lam
              (sCont (sMkSt (sFrFn v2) (sFrPc v2)
                (sApp3 (.const L.setNat) (sFrRegs v2) (sFrDst v2) v3)
                (sStMem v6) v1 (.succ (sStDepth v6)))))))
            (sStFrames v3)))
        sStuckStep)
    (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 27))
      (.ite (sAnd (sApp2 (.const L.ble) (.succ (sInsSrc1 v1)) v0)
          (sInBounds L (.app (.const L.listLenNat) (sStMem v2))
            (sApp2 (.const L.mod) (sApp2 (.const L.nthNat) (sStRegs v2) (sInsSrc1 v1))
              (sU64Mod L.toArithRefs))
            (sInsImm v1)))
        (sCont (sMkSt (sStFn v2) (.succ (sStPc v2)) (sStRegs v2) (sStMem v2) (sStFrames v2)
          (sStDepth v2)))
        sStuckStep)
    (.ite (sApp2 (.const L.beq) (sInsOp v1) (sLit 28))
      (.ite (sApp2 (.const L.ble) (sLit 1) (sStDepth v2))
        (sCont (sMkSt (sStFn v2) (.succ (sStPc v2)) (sStRegs v2) (sStMem v2) (sStFrames v2)
          (sStDepth v2)))
        sStuckStep)
      sStuckStep))))))))))

theorem sStepCtrlBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rGetFn : SRef sig (.arrow (.list tyFlatFn0) (.arrow .nat (.prod .bool tyFlatFn0)))}
    {rLenInstr : SRef sig (.arrow (.list tyInstr0) .nat)}
    {rSliceRegs : SRef sig (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))}
    (hL : LibSpec L sem)
    (hGF : ∀ (fs : List FlatFn0) (i : Nat), rGetFn.get sem (fs.map encFlatFn0) i =
      encOpt defFlatFn0 ((getFn? fs i).map encFlatFn0))
    (hLI : ∀ (cs : List Instr0), rLenInstr.get sem (cs.map encInstr0) = cs.length)
    (hSR : rSliceRegs.get sem = fun rs k s => sliceRegs rs s k)
    (m : FlatMod0) (fn : FlatFn0) (st : ExecState) (ins : Instr0)
    (hgt : Nat.ble ins.op 22 = false) :
    (sStepCtrlBody L rGetFn rLenInstr rSliceRegs).eval sem ()
        (encFlatMod0 m) (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
      encStepRes (stepInstr m fn st ins) := by
  have hGe23 : 23 ≤ ins.op := Nat.le_of_not_lt fun hlt => by
    rw [Nat.ble_eq.mpr (Nat.le_of_lt_succ hlt)] at hgt; cases hgt
  have hLe2 : Nat.ble ins.op 2 = false := by
    cases h : Nat.ble ins.op 2 with | false => rfl | true => have := Nat.ble_eq.mp h; omega
  have hLe16 : Nat.ble ins.op 16 = false := by
    cases h : Nat.ble ins.op 16 with | false => rfl | true => have := Nat.ble_eq.mp h; omega
  have hLe19 : Nat.ble ins.op 19 = false := by
    cases h : Nat.ble ins.op 19 with | false => rfl | true => have := Nat.ble_eq.mp h; omega
  have hUnf :
      (sStepCtrlBody L rGetFn rLenInstr rSliceRegs).eval sem ()
          (encFlatMod0 m) (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
      (let nr := fn.numRegs
       match L.beq.get sem ins.op 23 with
       | true =>
         match L.ble.get sem (ins.imm + 1) (rLenInstr.get sem (fn.code.map encInstr0)) with
         | true => (0, ((st.fnIdx, (ins.imm, (st.regs, (st.mem, (st.frames.map encFrame,
             st.remDepth))))), (0, [])))
         | false => (2, (defExecState, (0, [])))
       | false => match L.beq.get sem ins.op 24 with
         | true =>
           match (match L.ble.get sem (ins.src1 + 1) nr with
             | true => L.ble.get sem (ins.imm + 1) (rLenInstr.get sem (fn.code.map encInstr0))
             | false => false) with
           | true =>
             let cond := L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64)
             (0, ((st.fnIdx,
               (match L.beq.get sem cond 0 with | true => st.pc + 1 | false => ins.imm,
               (st.regs, (st.mem, (st.frames.map encFrame, st.remDepth))))), (0, [])))
           | false => (2, (defExecState, (0, [])))
         | false => match L.beq.get sem ins.op 25 with
           | true =>
             match L.ble.get sem (ins.dst + 1) nr with
             | true =>
               let gf := rGetFn.get sem (m.fns.map encFlatFn0) ins.imm
               match gf.1 with
               | true =>
                 let callee := gf.2
                 match (match L.beq.get sem ins.src2 callee.1 with
                   | true => L.ble.get sem (L.add.get sem ins.src1 ins.src2) nr
                   | false => false) with
                 | true =>
                   match L.ble.get sem 1 st.remDepth with
                   | true =>
                     let args := rSliceRegs.get sem st.regs ins.src2 ins.src1
                     let cRegs := L.listAppNat.get sem args
                       (L.listRepZero.get sem (L.sub.get sem callee.2.1 callee.1))
                     let fr := (st.fnIdx, (st.pc + 1, (ins.dst, st.regs)))
                     (0, ((ins.imm, (0, (cRegs, (st.mem, (fr :: st.frames.map encFrame,
                       L.sub.get sem st.remDepth 1))))), (0, [])))
                   | false => (2, (defExecState, (0, [])))
                 | false => (2, (defExecState, (0, [])))
               | false => (2, (defExecState, (0, [])))
             | false => (2, (defExecState, (0, [])))
           | false => match L.beq.get sem ins.op 26 with
             | true =>
               match L.ble.get sem (ins.src1 + 1) nr with
               | true =>
                 let rv := L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64)
                 sListRec (1, (defExecState, (rv, st.mem)))
                   (fun fr rest _ => (0, ((fr.1, (fr.2.1,
                     (L.setNat.get sem fr.2.2.2 fr.2.2.1 rv,
                      (st.mem, (rest, st.remDepth + 1))))), (0, []))))
                   (st.frames.map encFrame)
               | false => (2, (defExecState, (0, [])))
             | false => match L.beq.get sem ins.op 27 with
               | true =>
                 match (match L.ble.get sem (ins.src1 + 1) nr with
                   | true =>
                     match L.ble.get sem ins.imm (L.listLenNat.get sem st.mem) with
                     | true => L.ble.get sem
                         (L.mod.get sem (L.nthNat.get sem st.regs ins.src1) (L.pow2.get sem 64))
                         (L.sub.get sem (L.listLenNat.get sem st.mem) ins.imm)
                     | false => false
                   | false => false) with
                 | true => (0, ((st.fnIdx, (st.pc + 1, (st.regs, (st.mem,
                     (st.frames.map encFrame, st.remDepth))))), (0, [])))
                 | false => (2, (defExecState, (0, [])))
               | false => match L.beq.get sem ins.op 28 with
                 | true =>
                   match L.ble.get sem 1 st.remDepth with
                   | true => (0, ((st.fnIdx, (st.pc + 1, (st.regs, (st.mem,
                       (st.frames.map encFrame, st.remDepth))))), (0, [])))
                   | false => (2, (defExecState, (0, [])))
                 | false => (2, (defExecState, (0, [])))) := rfl
  rw [hUnf, hL.beq, hL.ble, hL.mod, hL.nthNat, hL.pow2, hL.add, hL.sub, hL.listAppNat,
    hL.listRepZero, hL.setNat, hL.listLenNat, hLI, hGF, hSR]
  have h64 : (2 ^ 64 : Nat) = u64Mod := rfl
  dsimp only; rw [h64]
  unfold stepInstr opKind
  rw [hLe2, hLe16, hLe19, hgt]
  have hCases : ins.op = 23 ∨ ins.op = 24 ∨ ins.op = 25 ∨ ins.op = 26 ∨
      ins.op = 27 ∨ ins.op = 28 ∨ 29 ≤ ins.op := by omega
  rcases hCases with h | h | h | h | h | h | h
  · rw [h]; dsimp only
    cases Nat.ble (ins.imm + 1) fn.code.length <;> rfl
  · rw [h]; dsimp only
    cases Nat.ble (ins.src1 + 1) fn.numRegs <;> cases Nat.ble (ins.imm + 1) fn.code.length <;>
      cases Nat.beq (nthNat st.regs ins.src1 % u64Mod) 0 <;> rfl
  · rw [h]; dsimp only
    cases Nat.ble (ins.dst + 1) fn.numRegs with
    | false => rfl
    | true =>
      dsimp only
      cases getFn? m.fns ins.imm with
      | none => rfl
      | some callee =>
        dsimp only [Option.map, encOpt, encFlatFn0]
        cases Nat.beq ins.src2 callee.numArgs <;>
          cases Nat.ble (ins.src1 + ins.src2) fn.numRegs <;>
          cases Nat.ble 1 st.remDepth <;> rfl
  · rw [h]; dsimp only
    cases Nat.ble (ins.src1 + 1) fn.numRegs with
    | false => rfl
    | true => cases st.frames <;> rfl
  · rw [h]; dsimp only; unfold inBounds
    cases Nat.ble (ins.src1 + 1) fn.numRegs <;> cases Nat.ble ins.imm st.mem.length <;>
      cases Nat.ble (nthNat st.regs ins.src1 % u64Mod) (st.mem.length - ins.imm) <;> rfl
  · rw [h]; dsimp only
    cases Nat.ble 1 st.remDepth <;> rfl
  · have hne : ∀ k, k ≤ 28 → Nat.beq ins.op k = false := fun k hk => by
      cases hb : Nat.beq ins.op k with
      | false => rfl
      | true => have := Nat.beq_eq.mp hb; omega
    rw [hne 23 (by decide), hne 24 (by decide), hne 25 (by decide), hne 26 (by decide),
      hne 27 (by decide), hne 28 (by decide)]
    obtain ⟨k, hk⟩ : ∃ k, ins.op - 23 = k + 6 := ⟨ins.op - 29, by omega⟩
    rw [hk]; cases k <;> rfl

@[expose] def sEnv38 :=
  sDef sEnv37 "s_stepCtrl"
    (.arrow tyFlatMod0 (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes))))
    (sStepCtrlBody libRefs32.succ.succ.succ.succ.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.succ (.succ (.succ (.succ (.succ .zero)))))
      (.succ (.succ (.succ (.succ .zero)))))

theorem sem38_stepCtrl (m : FlatMod0) (fn : FlatFn0) (st : ExecState) (ins : Instr0)
    (hgt : Nat.ble ins.op 22 = false) :
    sEnv38.sem.1 (encFlatMod0 m) (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
      encStepRes (stepInstr m fn st ins) := by
  rw [sEnv38, sem_defn_fst]
  exact sStepCtrlBody_eval libSpec32.step.step.step.step.step
    (fun fs i => by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sEnv32,
        sRef_succ_sem, sEnv31, sRef_succ_sem, sEnv30, sRef_zero_sem]
      exact sem30_getFn fs i)
    (fun cs => by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sEnv32,
        sRef_zero_sem]
      exact sem32_listLenInstr cs)
    (by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_zero_sem]
      exact funext fun rs => funext fun k => funext fun s => sem33_sliceRegs rs k s)
    m fn st ins hgt

-- 39: stepMod0 (m, st)
@[expose] def sStepMod0Body {sig : List SConst} (L : LibRefs sig)
    (rGetFn : SRef sig (.arrow (.list tyFlatFn0) (.arrow .nat (.prod .bool tyFlatFn0))))
    (rGetInstr : SRef sig (.arrow (.list tyInstr0) (.arrow .nat (.prod .bool tyInstr0))))
    (rAluMem : SRef sig (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes))))
    (rCtrl : SRef sig
      (.arrow tyFlatMod0 (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes))))) :
    STerm sig [] (.arrow tyFlatMod0 (.arrow tyExecState tyStepRes)) :=
  .lam (.lam
    (sLet (sApp2 (.const rGetFn) (sModFns v1) (sStFn v0))
      (.ite (.fst v0)
        (sLet (.snd v0)
          (sLet (sApp2 (.const rGetInstr) (sFnCode v0) (sStPc v2))
            (.ite (.fst v0)
              (sLet (.snd v0)
                (.ite (sApp2 (.const L.ble) (sInsOp v0) (sLit 22))
                  (sApp3 (.const rAluMem) v2 v4 v0)
                  (sApp4 (.const rCtrl) v5 v2 v4 v0)))
              sStuckStep)))
        sStuckStep)))

theorem sStepMod0Body_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rGetFn : SRef sig (.arrow (.list tyFlatFn0) (.arrow .nat (.prod .bool tyFlatFn0)))}
    {rGetInstr : SRef sig (.arrow (.list tyInstr0) (.arrow .nat (.prod .bool tyInstr0)))}
    {rAluMem : SRef sig (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes)))}
    {rCtrl : SRef sig
      (.arrow tyFlatMod0 (.arrow tyFlatFn0 (.arrow tyExecState (.arrow tyInstr0 tyStepRes))))}
    (hL : LibSpec L sem)
    (hGF : ∀ fs i, rGetFn.get sem (fs.map encFlatFn0) i =
      encOpt defFlatFn0 ((getFn? fs i).map encFlatFn0))
    (hGI : ∀ cs i, rGetInstr.get sem (cs.map encInstr0) i =
      encOpt defInstr0 ((getInstr? cs i).map encInstr0))
    (hAM : ∀ m fn st ins, Nat.ble ins.op 22 = true →
      rAluMem.get sem (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
        encStepRes (stepInstr m fn st ins))
    (hCt : ∀ m fn st ins, Nat.ble ins.op 22 = false →
      rCtrl.get sem (encFlatMod0 m) (encFlatFn0 fn) (encExecState st) (encInstr0 ins) =
        encStepRes (stepInstr m fn st ins))
    (m : FlatMod0) (st : ExecState) :
    (sStepMod0Body L rGetFn rGetInstr rAluMem rCtrl).eval sem ()
        (encFlatMod0 m) (encExecState st) =
      encStepRes (stepMod0 m st) := by
  have hUnf :
      (sStepMod0Body L rGetFn rGetInstr rAluMem rCtrl).eval sem ()
          (encFlatMod0 m) (encExecState st) =
      (let gf := rGetFn.get sem (m.fns.map encFlatFn0) st.fnIdx
       match gf.1 with
       | true =>
         let fn := gf.2
         let gi := rGetInstr.get sem fn.2.2 st.pc
         match gi.1 with
         | true =>
           let ins := gi.2
           match L.ble.get sem ins.1 22 with
           | true => rAluMem.get sem fn (encExecState st) ins
           | false => rCtrl.get sem (encFlatMod0 m) fn (encExecState st) ins
         | false => (2, (defExecState, (0, [])))
       | false => (2, (defExecState, (0, [])))) := rfl
  rw [hUnf, hL.ble, hGF]; dsimp only
  unfold stepMod0
  cases getFn? m.fns st.fnIdx with
  | none => rfl
  | some fn =>
    dsimp only [Option.map, encOpt, encFlatFn0]
    rw [hGI]
    cases getInstr? fn.code st.pc with
    | none => rfl
    | some ins =>
      dsimp only [Option.map, encOpt, encInstr0]
      cases hle : Nat.ble ins.op 22 with
      | true => exact hAM m fn st ins hle
      | false => exact hCt m fn st ins hle

@[expose] def sEnv39 :=
  sDef sEnv38 "s_stepMod0" (.arrow tyFlatMod0 (.arrow tyExecState tyStepRes))
    (sStepMod0Body libRefs32.succ.succ.succ.succ.succ.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.succ .zero) .zero)

theorem sem39_stepMod0 (m : FlatMod0) (st : ExecState) :
    sEnv39.sem.1 (encFlatMod0 m) (encExecState st) = encStepRes (stepMod0 m st) := by
  rw [sEnv39, sem_defn_fst]
  exact sStepMod0Body_eval libSpec32.step.step.step.step.step.step
    (fun fs i => by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem,
        sEnv32, sRef_succ_sem, sEnv31, sRef_succ_sem, sEnv30, sRef_zero_sem]
      exact sem30_getFn fs i)
    (fun cs i => by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sRef_succ_sem,
        sEnv32, sRef_succ_sem, sEnv31, sRef_zero_sem]
      exact sem31_getInstr cs i)
    (fun m fn st ins hle => by
      rw [sRef_succ_sem, sRef_zero_sem]; exact sem37_stepAluMem m fn st ins hle)
    (fun m fn st ins hgt => by
      rw [sRef_zero_sem]; exact sem38_stepCtrl m fn st ins hgt)
    m st

-- 40: runSteps (m, fuel, st)
@[expose] def sRunStepsBody {sig : List SConst} (L : LibRefs sig)
    (rStepMod0 : SRef sig (.arrow tyFlatMod0 (.arrow tyExecState tyStepRes))) :
    STerm sig [] (.arrow tyFlatMod0 (.arrow .nat (.arrow tyExecState tyResSteps))) :=
  .lam (sNatRecFun
    (.lam (.mkPair (sLit 2) (.mkPair .zero .nil)))
    (.lam (.lam (.lam
      (sLet (sApp2 (.const rStepMod0) v3 v0)
        (.ite (sApp2 (.const L.beq) (.fst v0) .zero)
          (.app v2 (.fst (.snd v0)))
          (.ite (sApp2 (.const L.beq) (.fst v0) (sLit 1))
            (.mkPair .zero (.snd (.snd v0)))
            (.mkPair (sLit 1) (.mkPair .zero .nil)))))))))

theorem sRunStepsBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rStepMod0 : SRef sig (.arrow tyFlatMod0 (.arrow tyExecState tyStepRes))}
    (hL : LibSpec L sem)
    (hSM : ∀ m st, rStepMod0.get sem (encFlatMod0 m) (encExecState st) = encStepRes (stepMod0 m st))
    (m : FlatMod0) (fuel : Nat) (st : ExecState) :
    (sRunStepsBody L rStepMod0).eval sem () (encFlatMod0 m) fuel (encExecState st) =
      encResSteps (runSteps m fuel st) := by
  induction fuel generalizing st with
  | zero =>
    unfold sRunStepsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
  | succ f ih =>
    have hStep0 :
        (sRunStepsBody L rStepMod0).eval sem () (encFlatMod0 m) (f + 1) (encExecState st) =
        (let sr := rStepMod0.get sem (encFlatMod0 m) (encExecState st)
         match L.beq.get sem sr.1 0 with
         | true => (sRunStepsBody L rStepMod0).eval sem () (encFlatMod0 m) f sr.2.1
         | false =>
           match L.beq.get sem sr.1 1 with
           | true => (0, sr.2.2)
           | false => (1, (0, []))) := by
      unfold sRunStepsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hSM, hL.beq]; dsimp only
    unfold runSteps
    cases stepMod0 m st with
    | cont st' => exact ih st'
    | halt rc mem' => rfl
    | stuck => rfl

@[expose] def sEnv40 :=
  sDef sEnv39 "s_runSteps" (.arrow tyFlatMod0 (.arrow .nat (.arrow tyExecState tyResSteps)))
    (sRunStepsBody libRefs32.succ.succ.succ.succ.succ.succ.succ .zero)

theorem sem40_runSteps (m : FlatMod0) (fuel : Nat) (st : ExecState) :
    sEnv40.sem.1 (encFlatMod0 m) fuel (encExecState st) = encResSteps (runSteps m fuel st) := by
  rw [sEnv40, sem_defn_fst]
  exact sRunStepsBody_eval libSpec32.step.step.step.step.step.step.step
    (fun m' st' => by rw [sRef_zero_sem]; exact sem39_stepMod0 m' st') m fuel st

-- 41: fnsRegsOk
@[expose] def sFnsRegsOkBody {sig : List SConst} (L : LibRefs sig) :
    STerm sig [] (.arrow (.list tyFlatFn0) .bool) :=
  sListRecFun .btrue
    (.lam (.lam (.lam
      (sAnd (sAnd (sApp2 (.const L.ble) (sFnArgs v2) (sFnRegs v2))
        (sApp2 (.const L.ble) (sFnRegs v2) (.app (.const L.pred) (.app (.const L.pow2) (sLit 8)))))
        v0))))

theorem sFnsRegsOkBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    (hL : LibSpec L sem) (fs : List FlatFn0) :
    (sFnsRegsOkBody L).eval sem () (fs.map encFlatFn0) = fnsRegsOk fs := by
  induction fs with
  | nil => rfl
  | cons fn rest ih =>
    have hStep0 :
        (sFnsRegsOkBody L).eval sem () (encFlatFn0 fn :: rest.map encFlatFn0) =
        (match (match L.ble.get sem fn.numArgs fn.numRegs with
          | true => L.ble.get sem fn.numRegs (L.pred.get sem (L.pow2.get sem 8))
          | false => false) with
         | true => (sFnsRegsOkBody L).eval sem () (rest.map encFlatFn0)
         | false => false) := by
      unfold sFnsRegsOkBody; rw [sListRecFun_eval_cons]; rfl
    change (sFnsRegsOkBody L).eval sem () (encFlatFn0 fn :: rest.map encFlatFn0) = _
    rw [hStep0, hL.ble, hL.pred, hL.pow2, ih]; dsimp only
    have hDef : fnsRegsOk (fn :: rest) =
        (Nat.ble fn.numArgs fn.numRegs && Nat.ble fn.numRegs maxRegs && fnsRegsOk rest) := rfl
    have h255 : (2 ^ 8 - 1 : Nat) = maxRegs := rfl
    rw [hDef, h255]
    cases Nat.ble fn.numArgs fn.numRegs <;> cases Nat.ble fn.numRegs maxRegs <;>
      cases fnsRegsOk rest <;> rfl

@[expose] def libRefs40 : LibRefs (sigOf sEnv40) :=
  libRefs32.succ.succ.succ.succ.succ.succ.succ.succ
theorem libSpec40 : LibSpec libRefs40 sEnv40.sem :=
  libSpec32.step.step.step.step.step.step.step.step

@[expose] def sEnv41 :=
  sDef sEnv40 "s_fnsRegsOk" (.arrow (.list tyFlatFn0) .bool)
    (sFnsRegsOkBody libRefs40)

theorem sem41_fnsRegsOk (fs : List FlatFn0) : sEnv41.sem.1 (fs.map encFlatFn0) = fnsRegsOk fs := by
  rw [sEnv41, sem_defn_fst]; exact sFnsRegsOkBody_eval libSpec40 fs

-- 42: initState (m, inBuf, scrLen)
@[expose] def sInitStateBody {sig : List SConst} (L : LibRefs sig)
    (rFnsRegsOk : SRef sig (.arrow (.list tyFlatFn0) .bool)) :
    STerm sig []
      (.arrow tyFlatMod0 (.arrow .nat (.arrow .nat (.prod .bool (.prod tyExecState .nat))))) :=
  .lam (.lam (.lam
    (.listRec (.mkPair .bfalse (.mkPair sDefExecState .zero))
      (.lam (.lam (.lam
        (sLet (sAnd (sAnd (sAnd (sAnd
            (sApp2 (.const L.ble) (sModOut v5) (.app (.const L.pow2) (sLit 27)))
            (sApp2 (.const L.ble) (sModDepth v5) (.app (.const L.pow2) (sLit 8))))
            (sApp2 (.const L.beq) (sFnArgs v2) (sLit 6)))
            (sApp2 (.const L.ble) (sLit 6) (sFnRegs v2)))
            (.app (.const rFnsRegsOk) (sModFns v5)))
          (.ite v0
            (sLet (.app (.const L.sizedBytesLen) v5)
              (.ite (.fst v0)
                (sLet (.snd v0)
                  (.ite (sAnd
                      (sApp2 (.const L.ble) v0 (.app (.const L.pow2) (sLit 27)))
                      (sApp2 (.const L.ble)
                        (sApp2 (.const L.add) (sApp2 (.const L.add) v0 (sModOut v8)) v6)
                        (.app (.const L.pow2) (sLit 28))))
                    (sLet (sApp2 (.const L.decodeBytesNatAux) v0 v7)
                      (sLet (sApp2 (.const L.listAppNat) v0
                          (.app (.const L.listRepZero) (sApp2 (.const L.add) (sModOut v9) v7)))
                        (sLet (sApp2 (.const L.listAppNat)
                            (.cons .zero (.cons v2 (.cons v2 (.cons (sModOut v10)
                              (.cons (sApp2 (.const L.add) v2 (sModOut v10))
                                (.cons v8 .nil))))))
                            (.app (.const L.listRepZero)
                              (sApp2 (.const L.sub) (sFnRegs v7) (sLit 6))))
                          (.mkPair .btrue (.mkPair
                            (sMkSt .zero .zero v0 v1 .nil
                              (sModDepth (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ
                                (.succ (.succ (.succ (.succ .zero)))))))))))))) v3)))))
                    (.mkPair .bfalse (.mkPair sDefExecState .zero))))
                (.mkPair .bfalse (.mkPair sDefExecState .zero))))
            (.mkPair .bfalse (.mkPair sDefExecState .zero)))))))
      (sModFns v2))))

theorem sInitStateBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rFnsRegsOk : SRef sig (.arrow (.list tyFlatFn0) .bool)}
    (hL : LibSpec L sem)
    (hFO : ∀ fs, rFnsRegsOk.get sem (fs.map encFlatFn0) = fnsRegsOk fs)
    (m : FlatMod0) (inBuf scrLen : Nat) :
    (sInitStateBody L rFnsRegsOk).eval sem () (encFlatMod0 m) inBuf scrLen =
      encOpt (defExecState, 0)
        ((initState m inBuf scrLen).map fun (st, n) => (encExecState st, n)) := by
  unfold initState headerOk
  cases hFns : m.fns with
  | nil =>
    have h0 : (sInitStateBody L rFnsRegsOk).eval sem () (m.outLen, (m.maxDepth, [])) inBuf scrLen =
        (false, (defExecState, 0)) := rfl
    simpa [encFlatMod0, hFns, encOpt] using h0
  | cons fn0 rest =>
    have hUnf :
        (sInitStateBody L rFnsRegsOk).eval sem ()
            (m.outLen, (m.maxDepth, encFlatFn0 fn0 :: rest.map encFlatFn0)) inBuf scrLen =
        (let ok := match (match (match (match L.ble.get sem m.outLen (L.pow2.get sem 27) with
            | true => L.ble.get sem m.maxDepth (L.pow2.get sem 8) | false => false) with
            | true => L.beq.get sem fn0.numArgs 6 | false => false) with
            | true => L.ble.get sem 6 fn0.numRegs | false => false) with
            | true => rFnsRegsOk.get sem (encFlatFn0 fn0 :: rest.map encFlatFn0) | false => false
         match ok with
         | true =>
           let sb := L.sizedBytesLen.get sem inBuf
           match sb.1 with
           | true =>
             let inLen := sb.2
             match (match L.ble.get sem inLen (L.pow2.get sem 27) with
               | true => L.ble.get sem (L.add.get sem (L.add.get sem inLen m.outLen) scrLen)
                   (L.pow2.get sem 28)
               | false => false) with
             | true =>
               let inBytes := L.decodeBytesNatAux.get sem inLen inBuf
               let mem := L.listAppNat.get sem inBytes
                 (L.listRepZero.get sem (L.add.get sem m.outLen scrLen))
               let regs := L.listAppNat.get sem
                 [0, inLen, inLen, m.outLen, L.add.get sem inLen m.outLen, scrLen]
                 (L.listRepZero.get sem (L.sub.get sem fn0.numRegs 6))
               (true, ((0, (0, (regs, (mem, ([], m.maxDepth))))), inLen))
             | false => (false, (defExecState, 0))
           | false => (false, (defExecState, 0))
         | false => (false, (defExecState, 0))) := rfl
    change (sInitStateBody L rFnsRegsOk).eval sem ()
        (m.outLen, (m.maxDepth, (m.fns.map encFlatFn0))) inBuf scrLen = _
    rw [hFns, List.map_cons, hUnf, hL.ble, hL.beq, hL.pow2, hL.sizedBytesLen, hL.add,
      hL.decodeBytesNatAux, hL.listAppNat, hL.listRepZero, hL.sub]
    dsimp only
    have hBuf : (2 ^ 27 : Nat) = maxBufLen := rfl
    have hDep : (2 ^ 8 : Nat) = maxAllowedDepth := rfl
    have hAr : (2 ^ 28 : Nat) = maxArenaLen := rfl
    have hFO' : rFnsRegsOk.get sem (encFlatFn0 fn0 :: rest.map encFlatFn0) =
        fnsRegsOk (fn0 :: rest) := hFO (fn0 :: rest)
    rw [hBuf, hDep, hAr, hFO']
    clear hUnf hBuf hDep hAr hFO'
    simp only [abiNumArgs]
    rcases Bool.eq_false_or_eq_true (Nat.ble m.outLen maxBufLen) with h1 | h1
    · simp only [h1, Bool.true_and]
      rcases Bool.eq_false_or_eq_true (Nat.ble m.maxDepth maxAllowedDepth) with h2 | h2
      · simp only [h2, Bool.true_and]
        rcases Bool.eq_false_or_eq_true (Nat.beq fn0.numArgs 6) with h3 | h3
        · simp only [h3, Bool.true_and]
          rcases Bool.eq_false_or_eq_true (Nat.ble 6 fn0.numRegs) with h4 | h4
          · simp only [h4, Bool.true_and]
            rcases Bool.eq_false_or_eq_true (fnsRegsOk (fn0 :: rest)) with h5 | h5
            · simp only [h5, ↓reduceIte]
              cases sizedBytesLen? inBuf with
              | none => rfl
              | some inLen =>
                dsimp only [encOpt]
                rcases Bool.eq_false_or_eq_true (Nat.ble inLen maxBufLen) with h6 | h6
                · simp only [h6, Bool.true_and]
                  rcases Bool.eq_false_or_eq_true
                    (Nat.ble (inLen + m.outLen + scrLen) maxArenaLen) with h7 | h7 <;>
                    (simp only [h7, Bool.false_eq_true, ↓reduceIte]; rfl)
                · simp only [h6, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
            · simp only [h5, Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [h4, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl

@[expose] def sEnv42 :=
  sDef sEnv41 "s_initState"
    (.arrow tyFlatMod0 (.arrow .nat (.arrow .nat (.prod .bool (.prod tyExecState .nat)))))
    (sInitStateBody libRefs40.succ .zero)

theorem sem42_initState (m : FlatMod0) (inBuf scrLen : Nat) :
    sEnv42.sem.1 (encFlatMod0 m) inBuf scrLen =
      encOpt (defExecState, 0)
        ((initState m inBuf scrLen).map fun (st, n) => (encExecState st, n)) := by
  rw [sEnv42, sem_defn_fst]
  exact sInitStateBody_eval libSpec40.step
    (fun fs => by rw [sRef_zero_sem]; exact sem41_fnsRegsOk fs) m inBuf scrLen

-- 43: runSafeLqb0Core (prog, inBuf, scrLen, fuel)
@[expose] def sRunSafeLqb0CoreBody {sig : List SConst} (L : LibRefs sig)
    (rDecMod : SRef sig (.arrow .nat (.prod .bool tyFlatMod0)))
    (rRunSteps : SRef sig (.arrow tyFlatMod0 (.arrow .nat (.arrow tyExecState tyResSteps))))
    (rInitState : SRef sig
      (.arrow tyFlatMod0 (.arrow .nat (.arrow .nat (.prod .bool (.prod tyExecState .nat)))))) :
    STerm sig [] (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes)))) :=
  .lam (.lam (.lam (.lam
    (sLet (.app (.const rDecMod) v3)
      (.ite (.fst v0)
        (sLet (.snd v0)
          (sLet (sApp3 (.const rInitState) v0 v4 v3)
            (.ite (.fst v0)
              (sLet (sApp3 (.const rRunSteps) v1 v3 (.fst (.snd v0)))
                (.ite (sApp2 (.const L.beq) (.fst v0) .zero)
                  (.mkPair .zero (.mkPair (.fst (.snd v0))
                    (.app (.const L.encodeBytesNat)
                      (sApp2 (.const L.listTakeNat) (sModOut v2)
                        (sApp2 (.const L.listDropNat) (.snd (.snd v1)) (.snd (.snd v0)))))))
                  (.ite (sApp2 (.const L.beq) (.fst v0) (sLit 1))
                    (.mkPair (sLit 1) (.mkPair .zero .zero))
                    (.mkPair (sLit 2) (.mkPair .zero .zero)))))
              (.mkPair (sLit 1) (.mkPair .zero .zero)))))
        (.mkPair (sLit 1) (.mkPair .zero .zero)))))))

theorem sRunSafeLqb0CoreBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rDecMod : SRef sig (.arrow .nat (.prod .bool tyFlatMod0))}
    {rRunSteps : SRef sig (.arrow tyFlatMod0 (.arrow .nat (.arrow tyExecState tyResSteps)))}
    {rInitState : SRef sig
      (.arrow tyFlatMod0 (.arrow .nat (.arrow .nat (.prod .bool (.prod tyExecState .nat)))))}
    (hL : LibSpec L sem)
    (hDM : ∀ p, rDecMod.get sem p = encOpt defFlatMod0 ((decodeMod0 p).map encFlatMod0))
    (hRS : ∀ m f st, rRunSteps.get sem (encFlatMod0 m) f (encExecState st) =
      encResSteps (runSteps m f st))
    (hIS : ∀ m i s, rInitState.get sem (encFlatMod0 m) i s =
      encOpt (defExecState, 0) ((initState m i s).map fun (st, n) => (encExecState st, n)))
    (prog inBuf scrLen fuel : Nat) :
    (sRunSafeLqb0CoreBody L rDecMod rRunSteps rInitState).eval sem () prog inBuf scrLen fuel =
      encRes (runSafeLqb0 prog inBuf scrLen fuel) := by
  have hUnf :
      (sRunSafeLqb0CoreBody L rDecMod rRunSteps rInitState).eval sem () prog inBuf scrLen fuel =
      (let dm := rDecMod.get sem prog
       match dm.1 with
       | true =>
         let m := dm.2
         let is := rInitState.get sem m inBuf scrLen
         match is.1 with
         | true =>
           let rs := rRunSteps.get sem m fuel is.2.1
           match L.beq.get sem rs.1 0 with
           | true => (0, (rs.2.1, L.encodeBytesNat.get sem
               (L.listTakeNat.get sem m.1 (L.listDropNat.get sem is.2.2 rs.2.2))))
           | false =>
             match L.beq.get sem rs.1 1 with
             | true => (1, (0, 0))
             | false => (2, (0, 0))
         | false => (1, (0, 0))
       | false => (1, (0, 0))) := rfl
  rw [hUnf, hDM, hL.beq, hL.encodeBytesNat, hL.listTakeNat, hL.listDropNat]
  dsimp only; unfold runSafeLqb0 runSafeMod0
  cases decodeMod0 prog with
  | none => rfl
  | some m =>
    dsimp only [Option.map, encOpt]
    rw [hIS]
    cases initState m inBuf scrLen with
    | none => rfl
    | some p =>
      dsimp only [Option.map, encOpt]
      rw [hRS]
      cases runSteps m fuel p.1 <;> rfl

@[expose] def lqb0DefEnv :=
  sDef sEnv42 "s_runSafeLqb0Core"
    (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat tyRunRes))))
    (sRunSafeLqb0CoreBody libRefs40.succ.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero)))))))))))))
      (.succ (.succ .zero)) .zero)

/-! ## 6. Headline Freshness & Equivalence Theorems (`<= std3`) -/

private theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | x :: rest, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj hinj h.2⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    exact h.1 ((hinj y x heq) ▸ hy)

/-- `lqb0DefEnv` is `AllAccelFresh` (all 43 names distinct and rooted at `"Accel"`). -/
theorem lqb0DefEnv_allAccelFresh : lqb0DefEnv.AllAccelFresh := by
  let strs : List String :=
    ["s_runSafeLqb0Core", "s_initState", "s_fnsRegsOk", "s_runSteps", "s_stepMod0",
     "s_stepCtrl", "s_stepAluMem", "s_evalBinOp", "s_storeLE", "s_loadLE", "s_sliceRegs",
     "s_listLenInstr", "s_getInstr", "s_getFn", "s_decodeMod0", "s_decodeFns",
     "s_decodeInstrs", "s_readWord64", "s_encodeBytesNat", "s_decodeBytesNatAux",
     "s_sizedBytesLen", "s_sizedBytesLenAux", "s_setNat", "s_nthNat",
     "s_listTakeNat", "s_listDropNat", "s_listRepZero", "s_listAppNat", "s_listLenNat",
     "s_bitOp", "s_bitAux", "s_shr", "s_shl", "s_pow2",
     "s_mod", "s_div", "s_divAux", "s_beq", "s_ble", "s_mul", "s_sub", "s_pred", "s_add"]
  have hNames : lqb0DefEnv.names = strs.map accelName := rfl
  rw [SDefEnv.AllAccelFresh, hNames]
  refine ⟨nodup_map_of_inj (fun _ _ h => accelName_inj h) (by decide), ?_⟩
  intro nm hnm
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hnm
  exact vNameRoot_accelName s

/-- **Bit-for-Bit Equivalence Theorem (`lqb0DefEnv_sem_runSafeLqb0Core`)**:
for ALL `(prog inBuf scrLen fuel : Nat)`, the System-T compiled interpreter
`lqb0DefEnv.sem.1` produces the exact encoded `Accel.runSafeLqb0` result! -/
theorem lqb0DefEnv_sem_runSafeLqb0Core (prog inBuf scrLen fuel : Nat) :
    lqb0DefEnv.sem.1 prog inBuf scrLen fuel = encRes (runSafeLqb0 prog inBuf scrLen fuel) := by
  rw [lqb0DefEnv, sem_defn_fst]
  exact sRunSafeLqb0CoreBody_eval libSpec40.step.step
    (fun p => by
      rw [sRef_succ_sem, sRef_succ_sem, sEnv40, sRef_succ_sem, sEnv39, sRef_succ_sem, sEnv38,
        sRef_succ_sem, sEnv37, sRef_succ_sem, sEnv36, sRef_succ_sem, sEnv35, sRef_succ_sem,
        sEnv34, sRef_succ_sem, sEnv33, sRef_succ_sem, sEnv32, sRef_succ_sem, sEnv31,
        sRef_succ_sem, sEnv30, sRef_succ_sem, sEnv29, sRef_zero_sem]
      exact sem29_decodeMod0 p)
    (fun m f st => by
      rw [sRef_succ_sem, sRef_succ_sem, sEnv40, sRef_zero_sem]
      exact sem40_runSteps m f st)
    (fun m i s => by
      rw [sRef_zero_sem]; exact sem42_initState m i s)
    prog inBuf scrLen fuel

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 lqb0DefEnv_allAccelFresh
#assert_std3 lqb0DefEnv_sem_runSafeLqb0Core

end LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Prog
