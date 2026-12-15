/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Compiler
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled `LQB0` Reference Interpreter in System T — Part A (`Spec/FaithfulLqb0ProgA`)

Zero-ISA, `<= std3`, `0`-`sorry` System-T compilation of Group A–D (`sEnv01`..`sEnv29`):
pure `Nat` arithmetic & bitwise ops (`add`, `pred`, `sub`, `mul`, `ble`, `beq`, `div`, `mod`,
`pow2`, `shl`, `shr`, `bitOp`), `List Nat` helpers, `NatBytesCore` `SizedBytes` codec, and
the `LQB0` binary wire decoder (`decodeInstrs`, `decodeFns`, `decodeMod0`).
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

/-! ## 1. System-T Combinators, `O(1)` `SDefEnv.sem` Stepping, & `LQB0` Types -/

@[expose] def accelName (s : String) : VName := VName.mkStr2 "Accel" s

theorem vNameRoot_accelName (s : String) :
    vNameRoot (accelName s) = some "Accel".toUTF8.toList := rfl

theorem accelName_inj {s1 s2 : String} (h : accelName s1 = accelName s2) : s1 = s2 := by
  simp only [accelName, VName.mkStr2, VName.str.injEq] at h
  exact String.toUTF8_toList_inj h.2

@[expose] def sLit {sig : List SConst} {Γ : List STy} : Nat → STerm sig Γ .nat
  | 0 => .zero
  | k + 1 => .succ (sLit k)

theorem sLit_eval {sig : List SConst} {Γ : List STy} (sem : SConstSem sig) (ρ : SVarEnv Γ)
    (n : Nat) : (sLit (sig := sig) (Γ := Γ) n).eval sem ρ = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

abbrev sigOf {sig : List SConst} (_ : SDefEnv sig) : List SConst := sig

abbrev v0 {sig : List SConst} {a : STy} {Γ : List STy} : STerm sig (a :: Γ) a := .var .zero
abbrev v1 {sig : List SConst} {a b : STy} {Γ : List STy} : STerm sig (a :: b :: Γ) b :=
  .var (.succ .zero)
abbrev v2 {sig : List SConst} {a b c : STy} {Γ : List STy} : STerm sig (a :: b :: c :: Γ) c :=
  .var (.succ (.succ .zero))
abbrev v3 {sig : List SConst} {a b c d : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: Γ) d :=
  .var (.succ (.succ (.succ .zero)))
abbrev v4 {sig : List SConst} {a b c d e : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: Γ) e :=
  .var (.succ (.succ (.succ (.succ .zero))))
abbrev v5 {sig : List SConst} {a b c d e f : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: f :: Γ) f :=
  .var (.succ (.succ (.succ (.succ (.succ .zero)))))
abbrev v6 {sig : List SConst} {a b c d e f g : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: f :: g :: Γ) g :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
abbrev v7 {sig : List SConst} {a b c d e f g h : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: f :: g :: h :: Γ) h :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
abbrev v8 {sig : List SConst} {a b c d e f g h i : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: f :: g :: h :: i :: Γ) i :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
abbrev v9 {sig : List SConst} {a b c d e f g h i j : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: Γ) j :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
abbrev v10 {sig : List SConst} {a b c d e f g h i j k : STy} {Γ : List STy} :
    STerm sig (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: k :: Γ) k :=
  .var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

abbrev sApp2 {sig : List SConst} {Γ : List STy} {a b c : STy}
    (f : STerm sig Γ (.arrow a (.arrow b c))) (x : STerm sig Γ a) (y : STerm sig Γ b) :
    STerm sig Γ c :=
  .app (.app f x) y

abbrev sApp3 {sig : List SConst} {Γ : List STy} {a b c d : STy}
    (f : STerm sig Γ (.arrow a (.arrow b (.arrow c d))))
    (x : STerm sig Γ a) (y : STerm sig Γ b) (z : STerm sig Γ c) : STerm sig Γ d :=
  .app (.app (.app f x) y) z

abbrev sApp4 {sig : List SConst} {Γ : List STy} {a b c d e : STy}
    (f : STerm sig Γ (.arrow a (.arrow b (.arrow c (.arrow d e)))))
    (x : STerm sig Γ a) (y : STerm sig Γ b) (z : STerm sig Γ c) (w : STerm sig Γ d) :
    STerm sig Γ e :=
  .app (.app (.app (.app f x) y) z) w

@[expose] def sLet {sig : List SConst} {Γ : List STy} {a b : STy}
    (e : STerm sig Γ a) (body : STerm sig (a :: Γ) b) : STerm sig Γ b :=
  .app (.lam body) e

abbrev sAnd {sig : List SConst} {Γ : List STy}
    (a b : STerm sig Γ .bool) : STerm sig Γ .bool :=
  .ite a b .bfalse

abbrev sOr {sig : List SConst} {Γ : List STy}
    (a b : STerm sig Γ .bool) : STerm sig Γ .bool :=
  .ite a .btrue b

abbrev sDef {sig : List SConst} (prev : SDefEnv sig) (nm : String) (τ : STy)
    (body : STerm sig [] τ) : SDefEnv (⟨accelName nm, τ⟩ :: sig) :=
  prev.defn (accelName nm) τ body

-- One-step `SDefEnv.sem` stepping lemmas (proved BEFORE marking `SDefEnv.sem` irreducible
-- locally, so `isDefEq` NEVER exponentially inlines the 43-function call DAG!)
theorem sem_defn_eq {sig : List SConst} (prev : SDefEnv sig) (nm : String) (τ : STy)
    (body : STerm sig [] τ) :
    (sDef prev nm τ body).sem = (body.eval prev.sem (), prev.sem) := rfl

theorem sem_defn_fst {sig : List SConst} (prev : SDefEnv sig) (nm : String) (τ : STy)
    (body : STerm sig [] τ) :
    (sDef prev nm τ body).sem.1 = body.eval prev.sem () := rfl

theorem sRef_zero_sem {sig : List SConst} (prev : SDefEnv sig) (nm : String) (τ : STy)
    (body : STerm sig [] τ) :
    SRef.get .zero (sDef prev nm τ body).sem = (sDef prev nm τ body).sem.1 := rfl

theorem sRef_succ_sem {sig : List SConst} {τ' : STy} (r : SRef sig τ')
    (prev : SDefEnv sig) (nm : String) (τ : STy) (body : STerm sig [] τ) :
    SRef.get (.succ r) (sDef prev nm τ body).sem = r.get prev.sem := rfl

/-- Non-capturing `Nat` recursor combinator (`O(1)` step unfolding). -/
@[expose] def sNatRecFun {sig : List SConst} {Γ : List STy} {τ : STy}
    (z : STerm sig Γ τ) (s : STerm sig Γ (.arrow .nat (.arrow τ τ))) :
    STerm sig Γ (.arrow .nat τ) :=
  .app (.app (.lam (.lam (.lam (.natRec v2 v1 v0)))) z) s

theorem sNatRecFun_eval_zero {sig : List SConst} {Γ : List STy} {τ : STy}
    (z : STerm sig Γ τ) (s : STerm sig Γ (.arrow .nat (.arrow τ τ)))
    (sem : SConstSem sig) (ρ : SVarEnv Γ) :
    (sNatRecFun z s).eval sem ρ 0 = z.eval sem ρ := rfl

theorem sNatRecFun_eval_succ {sig : List SConst} {Γ : List STy} {τ : STy}
    (z : STerm sig Γ τ) (s : STerm sig Γ (.arrow .nat (.arrow τ τ)))
    (sem : SConstSem sig) (ρ : SVarEnv Γ) (k : Nat) :
    (sNatRecFun z s).eval sem ρ (k + 1) = s.eval sem ρ k ((sNatRecFun z s).eval sem ρ k) := rfl

/-- Non-capturing `List` recursor combinator (`O(1)` `cons` unfolding). -/
@[expose] def sListRecFun {sig : List SConst} {Γ : List STy} {a τ : STy}
    (hNil : STerm sig Γ τ) (hCons : STerm sig Γ (.arrow a (.arrow (.list a) (.arrow τ τ)))) :
    STerm sig Γ (.arrow (.list a) τ) :=
  .app (.app (.lam (.lam (.lam (.listRec v2 v1 v0)))) hNil) hCons

theorem sListRecFun_eval_nil {sig : List SConst} {Γ : List STy} {a τ : STy}
    (hNil : STerm sig Γ τ) (hCons : STerm sig Γ (.arrow a (.arrow (.list a) (.arrow τ τ))))
    (sem : SConstSem sig) (ρ : SVarEnv Γ) :
    (sListRecFun hNil hCons).eval sem ρ [] = hNil.eval sem ρ := rfl

theorem sListRecFun_eval_cons {sig : List SConst} {Γ : List STy} {a τ : STy}
    (hNil : STerm sig Γ τ) (hCons : STerm sig Γ (.arrow a (.arrow (.list a) (.arrow τ τ))))
    (sem : SConstSem sig) (ρ : SVarEnv Γ) (hd : a.denote) (tl : List a.denote) :
    (sListRecFun hNil hCons).eval sem ρ (hd :: tl) =
      hCons.eval sem ρ hd tl ((sListRecFun hNil hCons).eval sem ρ tl) := rfl

-- Prevent `isDefEq` from ever recursively inlining `SDefEnv.sem` across the call DAG!
attribute [local irreducible] SDefEnv.sem

/-! ### `LQB0` Structural Type Encodings in `STy` -/

abbrev tyInstr0 : STy :=
  .prod .nat (.prod .nat (.prod .nat (.prod .nat .nat)))
abbrev tyFlatFn0 : STy :=
  .prod .nat (.prod .nat (.list tyInstr0))
abbrev tyFlatMod0 : STy :=
  .prod .nat (.prod .nat (.list tyFlatFn0))
abbrev tyFrame : STy :=
  .prod .nat (.prod .nat (.prod .nat (.list .nat)))
abbrev tyExecState : STy :=
  .prod .nat (.prod .nat (.prod (.list .nat) (.prod (.list .nat) (.prod (.list tyFrame) .nat))))
abbrev tyStepRes : STy :=
  .prod .nat (.prod tyExecState (.prod .nat (.list .nat)))
abbrev tyResSteps : STy :=
  .prod .nat (.prod .nat (.list .nat))
abbrev tyRunRes : STy :=
  .prod .nat (.prod .nat .nat)

@[expose] def defInstr0 : tyInstr0.denote := (0, (0, (0, (0, 0))))
@[expose] def defFlatFn0 : tyFlatFn0.denote := (0, (0, []))
@[expose] def defFlatMod0 : tyFlatMod0.denote := (0, (0, []))
@[expose] def defExecState : tyExecState.denote := (0, (0, ([], ([], ([], 0)))))

@[expose] def encOpt {α : Type} (d : α) : Option α → Bool × α
  | none => (false, d)
  | some x => (true, x)

@[expose] def encInstr0 (ins : Instr0) : tyInstr0.denote :=
  (ins.op, (ins.dst, (ins.src1, (ins.src2, ins.imm))))

@[expose] def encFlatFn0 (fn : FlatFn0) : tyFlatFn0.denote :=
  (fn.numArgs, (fn.numRegs, fn.code.map encInstr0))

@[expose] def encFlatMod0 (m : FlatMod0) : tyFlatMod0.denote :=
  (m.outLen, (m.maxDepth, m.fns.map encFlatFn0))

@[expose] def encFrame (fr : Frame) : tyFrame.denote :=
  (fr.fnIdx, (fr.pc, (fr.dstReg, fr.regs)))

@[expose] def encExecState (st : ExecState) : tyExecState.denote :=
  (st.fnIdx, (st.pc, (st.regs, (st.mem, (st.frames.map encFrame, st.remDepth)))))

@[expose] def encStepRes : StepRes → tyStepRes.denote
  | .cont st => (0, (encExecState st, (0, [])))
  | .halt rc mem => (1, (defExecState, (rc, mem)))
  | .stuck => (2, (defExecState, (0, [])))

@[expose] def encResSteps : Res (Nat × List Nat) → tyResSteps.denote
  | .ok (rc, mem) => (0, (rc, mem))
  | .stuck => (1, (0, []))
  | .outOfFuel => (2, (0, []))

@[expose] def encRes : Res (Nat × Nat) → tyRunRes.denote
  | .ok (rc, out) => (0, (rc, out))
  | .stuck => (1, (0, 0))
  | .outOfFuel => (2, (0, 0))

abbrev sDefInstr0 {sig : List SConst} {Γ : List STy} : STerm sig Γ tyInstr0 :=
  .mkPair .zero (.mkPair .zero (.mkPair .zero (.mkPair .zero .zero)))
abbrev sDefFlatFn0 {sig : List SConst} {Γ : List STy} : STerm sig Γ tyFlatFn0 :=
  .mkPair .zero (.mkPair .zero .nil)
abbrev sDefFlatMod0 {sig : List SConst} {Γ : List STy} : STerm sig Γ tyFlatMod0 :=
  .mkPair .zero (.mkPair .zero .nil)
abbrev sDefExecState {sig : List SConst} {Γ : List STy} : STerm sig Γ tyExecState :=
  .mkPair .zero (.mkPair .zero (.mkPair .nil (.mkPair .nil (.mkPair .nil .zero))))

abbrev sInsOp {sig Γ} (x : STerm sig Γ tyInstr0) : STerm sig Γ .nat := .fst x
abbrev sInsDst {sig Γ} (x : STerm sig Γ tyInstr0) : STerm sig Γ .nat := .fst (.snd x)
abbrev sInsSrc1 {sig Γ} (x : STerm sig Γ tyInstr0) : STerm sig Γ .nat := .fst (.snd (.snd x))
abbrev sInsSrc2 {sig Γ} (x : STerm sig Γ tyInstr0) : STerm sig Γ .nat :=
  .fst (.snd (.snd (.snd x)))
abbrev sInsImm {sig Γ} (x : STerm sig Γ tyInstr0) : STerm sig Γ .nat :=
  .snd (.snd (.snd (.snd x)))

abbrev sFnArgs {sig Γ} (x : STerm sig Γ tyFlatFn0) : STerm sig Γ .nat := .fst x
abbrev sFnRegs {sig Γ} (x : STerm sig Γ tyFlatFn0) : STerm sig Γ .nat := .fst (.snd x)
abbrev sFnCode {sig Γ} (x : STerm sig Γ tyFlatFn0) : STerm sig Γ (.list tyInstr0) := .snd (.snd x)

abbrev sModOut {sig Γ} (x : STerm sig Γ tyFlatMod0) : STerm sig Γ .nat := .fst x
abbrev sModDepth {sig Γ} (x : STerm sig Γ tyFlatMod0) : STerm sig Γ .nat := .fst (.snd x)
abbrev sModFns {sig Γ} (x : STerm sig Γ tyFlatMod0) : STerm sig Γ (.list tyFlatFn0) :=
  .snd (.snd x)

abbrev sFrFn {sig Γ} (x : STerm sig Γ tyFrame) : STerm sig Γ .nat := .fst x
abbrev sFrPc {sig Γ} (x : STerm sig Γ tyFrame) : STerm sig Γ .nat := .fst (.snd x)
abbrev sFrDst {sig Γ} (x : STerm sig Γ tyFrame) : STerm sig Γ .nat := .fst (.snd (.snd x))
abbrev sFrRegs {sig Γ} (x : STerm sig Γ tyFrame) : STerm sig Γ (.list .nat) := .snd (.snd (.snd x))

abbrev sStFn {sig Γ} (x : STerm sig Γ tyExecState) : STerm sig Γ .nat := .fst x
abbrev sStPc {sig Γ} (x : STerm sig Γ tyExecState) : STerm sig Γ .nat := .fst (.snd x)
abbrev sStRegs {sig Γ} (x : STerm sig Γ tyExecState) : STerm sig Γ (.list .nat) :=
  .fst (.snd (.snd x))
abbrev sStMem {sig Γ} (x : STerm sig Γ tyExecState) : STerm sig Γ (.list .nat) :=
  .fst (.snd (.snd (.snd x)))
abbrev sStFrames {sig Γ} (x : STerm sig Γ tyExecState) : STerm sig Γ (.list tyFrame) :=
  .fst (.snd (.snd (.snd (.snd x))))
abbrev sStDepth {sig Γ} (x : STerm sig Γ tyExecState) : STerm sig Γ .nat :=
  .snd (.snd (.snd (.snd (.snd x))))

abbrev sMkSt {sig Γ} (fn pc : STerm sig Γ .nat) (regs mem : STerm sig Γ (.list .nat))
    (frames : STerm sig Γ (.list tyFrame)) (remDepth : STerm sig Γ .nat) :
    STerm sig Γ tyExecState :=
  .mkPair fn (.mkPair pc (.mkPair regs (.mkPair mem (.mkPair frames remDepth))))

abbrev sCont {sig Γ} (st : STerm sig Γ tyExecState) : STerm sig Γ tyStepRes :=
  .mkPair .zero (.mkPair st (.mkPair .zero .nil))

abbrev sHalt {sig Γ} (rc : STerm sig Γ .nat) (mem : STerm sig Γ (.list .nat)) :
    STerm sig Γ tyStepRes :=
  .mkPair (sLit 1) (.mkPair sDefExecState (.mkPair rc mem))

abbrev sStuckStep {sig Γ} : STerm sig Γ tyStepRes :=
  .mkPair (sLit 2) (.mkPair sDefExecState (.mkPair .zero .nil))

theorem bool_and_match (a b : Bool) :
    (match a with | true => b | false => false) = (a && b) := by
  cases a <;> rfl

/-! ## 2. Group A: Pure `Nat` Arithmetic, Shifts, and Bitwise Ops (`sEnv01`..`sEnv14`) -/

@[expose] def sEnv00 : SDefEnv [] := .base

-- 01: add
@[expose] def sEnv01 :=
  sDef sEnv00 "s_add" (.arrow .nat (.arrow .nat .nat))
    (.lam (.lam (.natRec v1 (.lam (.lam (.succ v0))) v0)))

theorem sem01_add (a b : Nat) : sEnv01.sem.1 a b = a + b := by
  rw [sEnv01, sem_defn_fst]
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

-- 02: pred
@[expose] def sEnv02 :=
  sDef sEnv01 "s_pred" (.arrow .nat .nat)
    (.lam (.natRec .zero (.lam (.lam v1)) v0))

theorem sem02_pred (n : Nat) : sEnv02.sem.1 n = n - 1 := by
  rw [sEnv02, sem_defn_fst]; cases n <;> rfl

-- 03: sub
@[expose] def sEnv03 :=
  sDef sEnv02 "s_sub" (.arrow .nat (.arrow .nat .nat))
    (.lam (sNatRecFun v0 (.lam (.lam (.app (.const .zero) v0)))))

theorem sem03_sub (a b : Nat) : sEnv03.sem.1 a b = a - b := by
  rw [sEnv03, sem_defn_fst]
  have hr : SRef.get .zero sEnv02.sem = sEnv02.sem.1 := sRef_zero_sem sEnv01 _ _ _
  induction b with
  | zero => rfl
  | succ k ih =>
    simp only [STerm.eval]; rw [sNatRecFun_eval_succ]
    change SRef.get .zero sEnv02.sem _ = a - (k + 1)
    rw [hr, sem02_pred]
    change (sNatRecFun (Γ := [.nat]) v0 (.lam (.lam (.app (.const .zero) v0)))).eval
        sEnv02.sem (a, ()) k - 1 = a - (k + 1)
    simp only [STerm.eval] at ih
    rw [ih]; exact (Nat.sub_succ a k).symm

-- 04: mul
@[expose] def sEnv04 :=
  sDef sEnv03 "s_mul" (.arrow .nat (.arrow .nat .nat))
    (.lam (sNatRecFun .zero (.lam (.lam (sApp2 (.const (.succ (.succ .zero))) v0 v2)))))

theorem sem04_mul (a b : Nat) : sEnv04.sem.1 a b = a * b := by
  rw [sEnv04, sem_defn_fst]
  have hr : SRef.get (.succ (.succ .zero)) sEnv03.sem = sEnv01.sem.1 := by
    rw [sEnv03, sRef_succ_sem, sEnv02, sRef_succ_sem, sEnv01, sRef_zero_sem]
  induction b with
  | zero => rfl
  | succ k ih =>
    simp only [STerm.eval]; rw [sNatRecFun_eval_succ]
    change SRef.get (.succ (.succ .zero)) sEnv03.sem _ a = a * (k + 1)
    rw [hr, sem01_add]
    change (sNatRecFun (Γ := [.nat]) .zero
        (.lam (.lam (sApp2 (.const (.succ (.succ .zero))) v0 v2)))).eval
        sEnv03.sem (a, ()) k + a = a * (k + 1)
    simp only [STerm.eval] at ih
    rw [ih, Nat.mul_succ]

-- 05: ble
@[expose] def sEnv05 :=
  sDef sEnv04 "s_ble" (.arrow .nat (.arrow .nat .bool))
    (.lam (.lam (.natRec .btrue (.lam (.lam .bfalse)) (sApp2 (.const (.succ .zero)) v1 v0))))

theorem sem05_ble (a b : Nat) : sEnv05.sem.1 a b = Nat.ble a b := by
  rw [sEnv05, sem_defn_fst]
  have hr : SRef.get (.succ .zero) sEnv04.sem = sEnv03.sem.1 := by
    rw [sEnv04, sRef_succ_sem, sEnv03, sRef_zero_sem]
  change sNatRec true (fun _ _ => false) (SRef.get (.succ .zero) sEnv04.sem a b) = Nat.ble a b
  rw [hr, sem03_sub]
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h]; simp [sNatRec, Nat.ble_eq.mpr h]
  · obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
    rw [hk]; simp only [sNatRec]
    cases hb : Nat.ble a b with
    | false => rfl
    | true => exact False.elim (h (Nat.ble_eq.mp hb))

-- 06: beq
@[expose] def sEnv06 :=
  sDef sEnv05 "s_beq" (.arrow .nat (.arrow .nat .bool))
    (.lam (.lam (sAnd (sApp2 (.const .zero) v1 v0) (sApp2 (.const .zero) v0 v1))))

theorem sem06_beq (a b : Nat) : sEnv06.sem.1 a b = Nat.beq a b := by
  rw [sEnv06, sem_defn_fst]
  have hr : SRef.get .zero sEnv05.sem = sEnv05.sem.1 := by rw [sEnv05, sRef_zero_sem]
  change (match SRef.get .zero sEnv05.sem a b with
    | true => SRef.get .zero sEnv05.sem b a | false => false) = Nat.beq a b
  rw [hr, sem05_ble, sem05_ble]
  cases h1 : Nat.ble a b with
  | false =>
    dsimp only
    cases h3 : Nat.beq a b with
    | false => rfl
    | true =>
      have heq := Nat.beq_eq.mp h3; subst heq
      rw [Nat.ble_eq.mpr (Nat.le_refl a)] at h1; cases h1
  | true =>
    dsimp only
    cases h2 : Nat.ble b a with
    | false =>
      cases h3 : Nat.beq a b with
      | false => rfl
      | true =>
        have heq := Nat.beq_eq.mp h3; subst heq
        rw [Nat.ble_eq.mpr (Nat.le_refl a)] at h2; cases h2
    | true =>
      have heq : a = b := Nat.le_antisymm (Nat.ble_eq.mp h1) (Nat.ble_eq.mp h2)
      subst heq; exact (Nat.beq_refl a).symm

-- 07: divAux
@[expose] def sDivAuxBody {sig : List SConst}
    (rSub : SRef sig (.arrow .nat (.arrow .nat .nat)))
    (rBle : SRef sig (.arrow .nat (.arrow .nat .bool))) :
    STerm sig [] (.arrow .nat (.arrow .nat (.arrow .nat .nat))) :=
  sNatRecFun (.lam (.lam .zero))
    (.lam (.lam (.lam (.lam
      (.ite (sApp2 (.const rBle) v0 v1)
        (.succ (sApp2 v2 (sApp2 (.const rSub) v1 v0) v0))
        .zero)))))

@[expose] def sEnv07 :=
  sDef sEnv06 "s_divAux" (.arrow .nat (.arrow .nat (.arrow .nat .nat)))
    (sDivAuxBody (.succ (.succ (.succ .zero))) (.succ .zero))

theorem sem07_divAux (fuel a b : Nat) (hb : 0 < b) (hle : a ≤ fuel) :
    sEnv07.sem.1 fuel a b = a / b := by
  rw [sEnv07, sem_defn_fst]
  have hrSub : SRef.get (.succ (.succ (.succ .zero))) sEnv06.sem = sEnv03.sem.1 := by
    rw [sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem, sEnv03, sRef_zero_sem]
  have hrBle : SRef.get (.succ .zero) sEnv06.sem = sEnv05.sem.1 := by
    rw [sEnv06, sRef_succ_sem, sEnv05, sRef_zero_sem]
  induction fuel generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact (Nat.zero_div b).symm
  | succ k ih =>
    have hStep :
        (sDivAuxBody (.succ (.succ (.succ .zero))) (.succ .zero)).eval sEnv06.sem () (k + 1) a b =
        (match SRef.get (.succ .zero) sEnv06.sem b a with
         | true => Nat.succ ((sDivAuxBody (.succ (.succ (.succ .zero))) (.succ .zero)).eval
             sEnv06.sem () k (SRef.get (.succ (.succ (.succ .zero))) sEnv06.sem a b) b)
         | false => 0) := by
      unfold sDivAuxBody; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep, hrBle, hrSub, sem05_ble, sem03_sub]
    cases hba : Nat.ble b a with
    | true =>
      have hle' : b ≤ a := Nat.ble_eq.mp hba
      dsimp only; rw [ih (a - b) (by omega), Nat.div_eq_sub_div hb hle']
    | false =>
      have hlt : a < b := Nat.lt_of_not_ge fun hge => by
        rw [Nat.ble_eq.mpr hge] at hba; cases hba
      exact (Nat.div_eq_of_lt hlt).symm

-- 08: div
@[expose] def sEnv08 :=
  sDef sEnv07 "s_div" (.arrow .nat (.arrow .nat .nat))
    (.lam (.lam (.ite (sApp2 (.const (.succ .zero)) v0 .zero) .zero
      (sApp3 (.const .zero) v1 v1 v0))))

theorem sem08_div (a b : Nat) : sEnv08.sem.1 a b = a / b := by
  rw [sEnv08, sem_defn_fst]
  have hrBeq : SRef.get (.succ .zero) sEnv07.sem = sEnv06.sem.1 := by
    rw [sEnv07, sRef_succ_sem, sEnv06, sRef_zero_sem]
  have hrAux : SRef.get .zero sEnv07.sem = sEnv07.sem.1 := by rw [sEnv07, sRef_zero_sem]
  change (match SRef.get (.succ .zero) sEnv07.sem b 0 with
    | true => 0 | false => SRef.get .zero sEnv07.sem a a b) = a / b
  rw [hrBeq, hrAux, sem06_beq]
  cases b with
  | zero => exact (Nat.div_zero a).symm
  | succ k =>
    have h0 : Nat.beq (k + 1) 0 = false := rfl
    rw [h0]; exact sem07_divAux a a (k + 1) (Nat.succ_pos k) (Nat.le_refl a)

-- 09: mod
@[expose] def sEnv09 :=
  sDef sEnv08 "s_mod" (.arrow .nat (.arrow .nat .nat))
    (.lam (.lam (.ite (sApp2 (.const (.succ (.succ .zero))) v0 .zero) v1
      (sApp2 (.const (.succ (.succ (.succ (.succ (.succ .zero)))))) v1
        (sApp2 (.const (.succ (.succ (.succ (.succ .zero))))) v0
          (sApp2 (.const .zero) v1 v0))))))

theorem sem09_mod (a b : Nat) : sEnv09.sem.1 a b = a % b := by
  rw [sEnv09, sem_defn_fst]
  have hrBeq : SRef.get (.succ (.succ .zero)) sEnv08.sem = sEnv06.sem.1 := by
    rw [sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_zero_sem]
  have hrSub :
      SRef.get (.succ (.succ (.succ (.succ (.succ .zero))))) sEnv08.sem = sEnv03.sem.1 := by
    rw [sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem,
      sEnv04, sRef_succ_sem, sEnv03, sRef_zero_sem]
  have hrMul : SRef.get (.succ (.succ (.succ (.succ .zero)))) sEnv08.sem = sEnv04.sem.1 := by
    rw [sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem,
      sEnv04, sRef_zero_sem]
  have hrDiv : SRef.get .zero sEnv08.sem = sEnv08.sem.1 := by rw [sEnv08, sRef_zero_sem]
  change (match SRef.get (.succ (.succ .zero)) sEnv08.sem b 0 with
    | true => a
    | false => SRef.get (.succ (.succ (.succ (.succ (.succ .zero))))) sEnv08.sem a
        (SRef.get (.succ (.succ (.succ (.succ .zero)))) sEnv08.sem b
          (SRef.get .zero sEnv08.sem a b))) = a % b
  rw [hrBeq, hrSub, hrMul, hrDiv, sem06_beq, sem03_sub, sem04_mul, sem08_div]
  cases b with
  | zero => simp
  | succ k =>
    have h0 : Nat.beq (k + 1) 0 = false := rfl
    rw [h0]; dsimp only
    exact Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact (Nat.div_add_mod a (k + 1)).symm)

-- 10: pow2
@[expose] def sEnv10 :=
  sDef sEnv09 "s_pow2" (.arrow .nat .nat)
    (sNatRecFun (sLit 1)
      (.lam (.lam (sApp2
        (.const (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        v0 v0))))

theorem sem10_pow2 (k : Nat) : sEnv10.sem.1 k = 2 ^ k := by
  rw [sEnv10, sem_defn_fst]
  have hrAdd : SRef.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      sEnv09.sem = sEnv01.sem.1 := by
    rw [sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem,
      sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem, sEnv03, sRef_succ_sem, sEnv02, sRef_succ_sem,
      sEnv01, sRef_zero_sem]
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [sNatRecFun_eval_succ]
    change SRef.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      sEnv09.sem _ _ = 2 ^ (j + 1)
    rw [hrAdd, sem01_add, ih, Nat.pow_succ, Nat.mul_two]; rfl

-- 11: shl
@[expose] def sEnv11 :=
  sDef sEnv10 "s_shl" (.arrow .nat (.arrow .nat .nat))
    (.lam (.lam (sApp2 (.const (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) v1
      (.app (.const .zero) v0))))

theorem sem11_shl (a b : Nat) : sEnv11.sem.1 a b = Nat.shiftLeft a b := by
  rw [sEnv11, sem_defn_fst]
  have hrMul : SRef.get (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) sEnv10.sem =
      sEnv04.sem.1 := by
    rw [sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem,
      sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_zero_sem]
  have hrPow : SRef.get .zero sEnv10.sem = sEnv10.sem.1 := by rw [sEnv10, sRef_zero_sem]
  change SRef.get (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) sEnv10.sem a
    (SRef.get .zero sEnv10.sem b) = Nat.shiftLeft a b
  rw [hrMul, hrPow, sem04_mul, sem10_pow2]; exact (Nat.shiftLeft_eq a b).symm

-- 12: shr
@[expose] def sEnv12 :=
  sDef sEnv11 "s_shr" (.arrow .nat (.arrow .nat .nat))
    (.lam (.lam (sApp2 (.const (.succ (.succ (.succ .zero)))) v1
      (.app (.const (.succ .zero)) v0))))

theorem sem12_shr (a b : Nat) : sEnv12.sem.1 a b = Nat.shiftRight a b := by
  rw [sEnv12, sem_defn_fst]
  have hrDiv : SRef.get (.succ (.succ (.succ .zero))) sEnv11.sem = sEnv08.sem.1 := by
    rw [sEnv11, sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_zero_sem]
  have hrPow : SRef.get (.succ .zero) sEnv11.sem = sEnv10.sem.1 := by
    rw [sEnv11, sRef_succ_sem, sEnv10, sRef_zero_sem]
  change SRef.get (.succ (.succ (.succ .zero))) sEnv11.sem a
    (SRef.get (.succ .zero) sEnv11.sem b) = Nat.shiftRight a b
  rw [hrDiv, hrPow, sem08_div, sem10_pow2]; exact (Nat.shiftRight_eq_div_pow a b).symm

-- 13: bitAux (op=0: land, op=1: lor, op>=2: xor)
@[expose] def sBitAuxBody {sig : List SConst}
    (rAdd rMul rDiv rMod : SRef sig (.arrow .nat (.arrow .nat .nat)))
    (rBeq : SRef sig (.arrow .nat (.arrow .nat .bool))) :
    STerm sig [] (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat .nat)))) :=
  .lam (sNatRecFun (.lam (.lam .zero))
    (.lam (.lam (.lam (.lam
      (sLet (sApp2 (.const rBeq) (sApp2 (.const rMod) v1 (sLit 2)) (sLit 1))
        (sLet (sApp2 (.const rBeq) (sApp2 (.const rMod) v1 (sLit 2)) (sLit 1))
          (sLet (.ite (sApp2 (.const rBeq) v6 .zero)
              (.ite (sAnd v1 v0) (sLit 1) .zero)
              (.ite (sApp2 (.const rBeq) v6 (sLit 1))
                (.ite (sOr v1 v0) (sLit 1) .zero)
                (.ite v1 (.ite v0 .zero (sLit 1)) (.ite v0 (sLit 1) .zero))))
            (sApp2 (.const rAdd) v0
              (sApp2 (.const rMul) (sLit 2)
                (sApp2 v5 (sApp2 (.const rDiv) v4 (sLit 2))
                  (sApp2 (.const rDiv) v3 (sLit 2)))))))))))))

@[expose] def sEnv13 :=
  sDef sEnv12 "s_bitAux" (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat .nat))))
    (sBitAuxBody
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.succ (.succ (.succ (.succ .zero))))
      (.succ (.succ (.succ .zero)))
      (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))

@[expose] def bitOpSpec (op a b : Nat) : Nat :=
  if op = 0 then Nat.land a b else if op = 1 then Nat.lor a b else Nat.xor a b

private theorem bitOpSpec_step (op a b : Nat) :
    let ba := Nat.beq (a % 2) 1
    let bb := Nat.beq (b % 2) 1
    let bit :=
      if op = 0 then (if ba && bb then 1 else 0)
      else if op = 1 then (if ba || bb then 1 else 0)
      else (if ba then (if bb then 0 else 1) else (if bb then 1 else 0))
    bit + 2 * bitOpSpec op (a / 2) (b / 2) = bitOpSpec op a b := by
  dsimp only
  apply Nat.eq_of_testBit_eq
  intro i
  have hbitLt :
      (if op = 0 then (if (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1) = true then 1 else 0)
      else if op = 1 then (if (Nat.beq (a % 2) 1 || Nat.beq (b % 2) 1) = true then 1 else 0)
      else if Nat.beq (a % 2) 1 = true then if Nat.beq (b % 2) 1 = true then 0 else 1
           else if Nat.beq (b % 2) 1 = true then 1 else 0) < 2 := by
    split <;> (try split) <;> (try split) <;> (try split) <;> omega
  cases i with
  | zero =>
    rw [Nat.testBit_zero]
    have hmod : ∀ x m, x < 2 → (x + 2 * m) % 2 = x := fun x m hx => by omega
    rw [hmod _ _ hbitLt]
    have htb : ∀ n : Nat, n.testBit 0 = Nat.beq (n % 2) 1 := fun n => by
      rw [Nat.testBit_zero]
      cases h : n % 2 with
      | zero => rfl
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; rfl
    unfold bitOpSpec
    split
    · change _ = (a &&& b).testBit 0
      rw [Nat.testBit_and, htb a, htb b]
      cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
    · split
      · change _ = (a ||| b).testBit 0
        rw [Nat.testBit_or, htb a, htb b]
        cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
      · change _ = (a ^^^ b).testBit 0
        rw [Nat.testBit_xor, htb a, htb b]
        cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
  | succ j =>
    have hdiv : ∀ x m, x < 2 → (x + 2 * m) / 2 = m := fun x m hx => by omega
    rw [Nat.testBit_succ, hdiv _ _ hbitLt]
    unfold bitOpSpec
    split
    · change ((a / 2) &&& (b / 2)).testBit j = (a &&& b).testBit (j + 1)
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
    · split
      · change ((a / 2) ||| (b / 2)).testBit j = (a ||| b).testBit (j + 1)
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
      · change ((a / 2) ^^^ (b / 2)).testBit j = (a ^^^ b).testBit (j + 1)
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem sBitAuxBody_eval {sig : List SConst} (sem : SConstSem sig)
    (rAdd rMul rDiv rMod : SRef sig (.arrow .nat (.arrow .nat .nat)))
    (rBeq : SRef sig (.arrow .nat (.arrow .nat .bool)))
    (hAdd : rAdd.get sem = Nat.add) (hMul : rMul.get sem = Nat.mul)
    (hDiv : rDiv.get sem = Nat.div) (hMod : rMod.get sem = Nat.mod)
    (hBeq : rBeq.get sem = Nat.beq)
    (op fuel a b : Nat) (hle : a + b ≤ fuel) :
    (sBitAuxBody rAdd rMul rDiv rMod rBeq).eval sem () op fuel a b = bitOpSpec op a b := by
  induction fuel generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    have h0 : (sBitAuxBody rAdd rMul rDiv rMod rBeq).eval sem () op 0 0 0 = 0 := by
      unfold sBitAuxBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
    rw [h0]; unfold bitOpSpec; split <;> (try split) <;> rfl
  | succ k ih =>
    have hStep0 :
        (sBitAuxBody rAdd rMul rDiv rMod rBeq).eval sem () op (k + 1) a b =
        (let ba := rBeq.get sem (rMod.get sem a 2) 1
         let bb := rBeq.get sem (rMod.get sem b 2) 1
         let bit :=
           match rBeq.get sem op 0 with
           | true =>
             match (match ba with | true => bb | false => false) with | true => 1 | false => 0
           | false =>
             match rBeq.get sem op 1 with
             | true =>
               match (match ba with | true => true | false => bb) with | true => 1 | false => 0
             | false =>
               match ba with
               | true => match bb with | true => 0 | false => 1
               | false => match bb with | true => 1 | false => 0
         rAdd.get sem bit (rMul.get sem 2
           ((sBitAuxBody rAdd rMul rDiv rMod rBeq).eval sem () op k
             (rDiv.get sem a 2) (rDiv.get sem b 2)))) := by
      unfold sBitAuxBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    have hStep :
        (sBitAuxBody rAdd rMul rDiv rMod rBeq).eval sem () op (k + 1) a b =
        (let ba := Nat.beq (a % 2) 1
         let bb := Nat.beq (b % 2) 1
         let bit :=
           if op = 0 then (if ba && bb then 1 else 0)
           else if op = 1 then (if ba || bb then 1 else 0)
           else (if ba then (if bb then 0 else 1) else (if bb then 1 else 0))
         bit + 2 * (sBitAuxBody rAdd rMul rDiv rMod rBeq).eval sem () op k (a / 2) (b / 2)) := by
      rw [hStep0, hAdd, hMul, hDiv, hMod, hBeq]; dsimp only
      cases op with
      | zero =>
        simp only [↓reduceIte]
        cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
      | succ op' =>
        cases op' with
        | zero =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
        | succ op'' =>
          have h0 : Nat.beq (op'' + 2) 0 = false := rfl
          have h1 : Nat.beq (op'' + 2) 1 = false := rfl
          have hne0 : ¬ (op'' + 2 = 0) := by omega
          have hne1 : ¬ (op'' + 2 = 1) := by omega
          simp only [h0, h1, hne0, hne1, ↓reduceIte]
          cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;> rfl
    rw [hStep, ih (a / 2) (b / 2) (by omega)]
    exact bitOpSpec_step op a b

theorem sem13_bitAux (op fuel a b : Nat) (hle : a + b ≤ fuel) :
    sEnv13.sem.1 op fuel a b = bitOpSpec op a b := by
  rw [sEnv13, sem_defn_fst]
  exact sBitAuxBody_eval sEnv12.sem
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.succ (.succ (.succ (.succ .zero))))
    (.succ (.succ (.succ .zero)))
    (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
    (by
      rw [sEnv12, sRef_succ_sem, sEnv11, sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09,
        sRef_succ_sem, sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem,
        sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem, sEnv03, sRef_succ_sem, sEnv02, sRef_succ_sem,
        sEnv01, sRef_zero_sem]
      exact funext fun x => funext fun y => sem01_add x y)
    (by
      rw [sEnv12, sRef_succ_sem, sEnv11, sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09,
        sRef_succ_sem, sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem,
        sEnv05, sRef_succ_sem, sEnv04, sRef_zero_sem]
      exact funext fun x => funext fun y => sem04_mul x y)
    (by
      rw [sEnv12, sRef_succ_sem, sEnv11, sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09,
        sRef_succ_sem, sEnv08, sRef_zero_sem]
      exact funext fun x => funext fun y => sem08_div x y)
    (by
      rw [sEnv12, sRef_succ_sem, sEnv11, sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09,
        sRef_zero_sem]
      exact funext fun x => funext fun y => sem09_mod x y)
    (by
      rw [sEnv12, sRef_succ_sem, sEnv11, sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09,
        sRef_succ_sem, sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem, sEnv06, sRef_zero_sem]
      exact funext fun x => funext fun y => sem06_beq x y)
    op fuel a b hle

-- 14: bitOp
@[expose] def sEnv14 :=
  sDef sEnv13 "s_bitOp" (.arrow .nat (.arrow .nat (.arrow .nat .nat)))
    (.lam (.lam (.lam (sApp4 (.const .zero) v2
      (sApp2 (.const (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        (.succ .zero))))))))))))) v1 v0) v1 v0))))

theorem sem14_bitOp (op a b : Nat) : sEnv14.sem.1 op a b = bitOpSpec op a b := by
  rw [sEnv14, sem_defn_fst]
  have hrAux : SRef.get .zero sEnv13.sem = sEnv13.sem.1 := by rw [sEnv13, sRef_zero_sem]
  have hrAdd : SRef.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))) sEnv13.sem = sEnv01.sem.1 := by
    rw [sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11, sRef_succ_sem, sEnv10,
      sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem, sEnv07, sRef_succ_sem,
      sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem, sEnv03, sRef_succ_sem,
      sEnv02, sRef_succ_sem, sEnv01, sRef_zero_sem]
  change SRef.get .zero sEnv13.sem op
    (SRef.get (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ .zero)))))))))))) sEnv13.sem a b) a b = bitOpSpec op a b
  rw [hrAux, hrAdd, sem01_add]; exact sem13_bitAux op (a + b) a b (Nat.le_refl _)

/-! ### Polymorphic Arithmetic Reference Bundle (`ArithRefs`) -/

structure ArithRefs (sig : List SConst) where
  add : SRef sig (.arrow .nat (.arrow .nat .nat))
  pred : SRef sig (.arrow .nat .nat)
  sub : SRef sig (.arrow .nat (.arrow .nat .nat))
  mul : SRef sig (.arrow .nat (.arrow .nat .nat))
  ble : SRef sig (.arrow .nat (.arrow .nat .bool))
  beq : SRef sig (.arrow .nat (.arrow .nat .bool))
  div : SRef sig (.arrow .nat (.arrow .nat .nat))
  mod : SRef sig (.arrow .nat (.arrow .nat .nat))
  pow2 : SRef sig (.arrow .nat .nat)
  shl : SRef sig (.arrow .nat (.arrow .nat .nat))
  shr : SRef sig (.arrow .nat (.arrow .nat .nat))
  bitOp : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat .nat)))

abbrev sU32Mod {sig Γ} (A : ArithRefs sig) : STerm sig Γ .nat := .app (.const A.pow2) (sLit 32)
abbrev sU64Mod {sig Γ} (A : ArithRefs sig) : STerm sig Γ .nat := .app (.const A.pow2) (sLit 64)

@[expose] def ArithRefs.succ {c : SConst} {sig : List SConst} (A : ArithRefs sig) :
    ArithRefs (c :: sig) where
  add := .succ A.add
  pred := .succ A.pred
  sub := .succ A.sub
  mul := .succ A.mul
  ble := .succ A.ble
  beq := .succ A.beq
  div := .succ A.div
  mod := .succ A.mod
  pow2 := .succ A.pow2
  shl := .succ A.shl
  shr := .succ A.shr
  bitOp := .succ A.bitOp

structure ArithSpec {sig : List SConst} (A : ArithRefs sig) (sem : SConstSem sig) : Prop where
  add : A.add.get sem = fun a b => a + b
  pred : A.pred.get sem = fun n => n - 1
  sub : A.sub.get sem = fun a b => a - b
  mul : A.mul.get sem = fun a b => a * b
  ble : A.ble.get sem = Nat.ble
  beq : A.beq.get sem = Nat.beq
  div : A.div.get sem = fun a b => a / b
  mod : A.mod.get sem = fun a b => a % b
  pow2 : A.pow2.get sem = fun k => 2 ^ k
  shl : A.shl.get sem = Nat.shiftLeft
  shr : A.shr.get sem = Nat.shiftRight
  bitOp : A.bitOp.get sem = bitOpSpec

theorem ArithSpec.succ {c : SConst} {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    {v : c.ty.denote} (h : ArithSpec A sem) : ArithSpec A.succ (v, sem) :=
  ⟨h.add, h.pred, h.sub, h.mul, h.ble, h.beq, h.div, h.mod, h.pow2, h.shl, h.shr, h.bitOp⟩

theorem ArithSpec.step {sig : List SConst} {A : ArithRefs sig}
    {prev : SDefEnv sig} {nm : String} {τ : STy} {body : STerm sig [] τ}
    (h : ArithSpec A prev.sem) : ArithSpec A.succ (sDef prev nm τ body).sem := by
  rw [sem_defn_eq]; exact h.succ

@[expose] def arithRefs14 : ArithRefs (sigOf sEnv14) where
  add := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    (.succ .zero))))))))))))
  pred := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
    .zero)))))))))))
  sub := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  mul := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  ble := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  beq := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  div := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
  mod := .succ (.succ (.succ (.succ (.succ .zero))))
  pow2 := .succ (.succ (.succ (.succ .zero)))
  shl := .succ (.succ (.succ .zero))
  shr := .succ (.succ .zero)
  bitOp := .zero

theorem arithSpec14 : ArithSpec arithRefs14 sEnv14.sem := by
  refine
    { add := ?_, pred := ?_, sub := ?_, mul := ?_, ble := ?_, beq := ?_,
      div := ?_, mod := ?_, pow2 := ?_, shl := ?_, shr := ?_, bitOp := ?_ }
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem,
      sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem,
      sEnv03, sRef_succ_sem, sEnv02, sRef_succ_sem, sEnv01, sRef_zero_sem]
    exact funext fun a => funext fun b => sem01_add a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem,
      sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem,
      sEnv03, sRef_succ_sem, sEnv02, sRef_zero_sem]
    exact funext sem02_pred
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem,
      sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_succ_sem,
      sEnv03, sRef_zero_sem]
    exact funext fun a => funext fun b => sem03_sub a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem,
      sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_succ_sem, sEnv04, sRef_zero_sem]
    exact funext fun a => funext fun b => sem04_mul a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem,
      sEnv07, sRef_succ_sem, sEnv06, sRef_succ_sem, sEnv05, sRef_zero_sem]
    exact funext fun a => funext fun b => sem05_ble a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_succ_sem,
      sEnv07, sRef_succ_sem, sEnv06, sRef_zero_sem]
    exact funext fun a => funext fun b => sem06_beq a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_succ_sem, sEnv08, sRef_zero_sem]
    exact funext fun a => funext fun b => sem08_div a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_succ_sem, sEnv09, sRef_zero_sem]
    exact funext fun a => funext fun b => sem09_mod a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11,
      sRef_succ_sem, sEnv10, sRef_zero_sem]
    exact funext sem10_pow2
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_succ_sem, sEnv11, sRef_zero_sem]
    exact funext fun a => funext fun b => sem11_shl a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_succ_sem, sEnv13, sRef_succ_sem, sEnv12, sRef_zero_sem]
    exact funext fun a => funext fun b => sem12_shr a b
  · dsimp only [arithRefs14]
    rw [sEnv14, sRef_zero_sem]
    exact funext fun o => funext fun a => funext fun b => sem14_bitOp o a b

/-! ## 3. Group B & C: `List Nat` & `NatBytesCore` Wire Codec (`sEnv15`..`sEnv26`) -/

-- 15: listLenNat
@[expose] def sEnv15 :=
  sDef sEnv14 "s_listLenNat" (.arrow (.list .nat) .nat)
    (sListRecFun .zero (.lam (.lam (.lam (.succ v0)))))

theorem sem15_listLenNat (xs : List Nat) : sEnv15.sem.1 xs = xs.length := by
  rw [sEnv15, sem_defn_fst]
  induction xs with
  | nil => rfl
  | cons _ tl ih => exact congrArg Nat.succ ih

-- 16: listAppNat
@[expose] def sEnv16 :=
  sDef sEnv15 "s_listAppNat" (.arrow (.list .nat) (.arrow (.list .nat) (.list .nat)))
    (.lam (.lam (.listRec v0 (.lam (.lam (.lam (.cons v2 v0)))) v1)))

theorem sem16_listAppNat (xs ys : List Nat) : sEnv16.sem.1 xs ys = xs ++ ys := by
  rw [sEnv16, sem_defn_fst]
  induction xs with
  | nil => rfl
  | cons h tl ih => exact congrArg (List.cons h) ih

-- 17: listRepZero
@[expose] def sEnv17 :=
  sDef sEnv16 "s_listRepZero" (.arrow .nat (.list .nat))
    (sNatRecFun .nil (.lam (.lam (.cons .zero v0))))

theorem sem17_listRepZero (n : Nat) : sEnv17.sem.1 n = List.replicate n 0 := by
  rw [sEnv17, sem_defn_fst]
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact congrArg (List.cons 0) ih

-- 18: listDropNat
@[expose] def sEnv18 :=
  sDef sEnv17 "s_listDropNat" (.arrow .nat (.arrow (.list .nat) (.list .nat)))
    (sNatRecFun (.lam v0)
      (.lam (.lam (.lam (.listRec .nil (.lam (.lam (.lam (.app v4 v1)))) v0)))))

theorem sem18_listDropNat (n : Nat) (xs : List Nat) : sEnv18.sem.1 n xs = xs.drop n := by
  rw [sEnv18, sem_defn_fst]
  induction n generalizing xs with
  | zero => rfl
  | succ k ih => cases xs with | nil => rfl | cons _ tl => exact ih tl

-- 19: listTakeNat
@[expose] def sEnv19 :=
  sDef sEnv18 "s_listTakeNat" (.arrow .nat (.arrow (.list .nat) (.list .nat)))
    (sNatRecFun (.lam .nil)
      (.lam (.lam (.lam (.listRec .nil (.lam (.lam (.lam (.cons v2 (.app v4 v1))))) v0)))))

theorem sem19_listTakeNat (n : Nat) (xs : List Nat) : sEnv19.sem.1 n xs = xs.take n := by
  rw [sEnv19, sem_defn_fst]
  induction n generalizing xs with
  | zero => rfl
  | succ k ih => cases xs with | nil => rfl | cons hd tl => exact congrArg (List.cons hd) (ih tl)

-- 20: nthNat
@[expose] def sEnv20 :=
  sDef sEnv19 "s_nthNat" (.arrow (.list .nat) (.arrow .nat .nat))
    (sListRecFun (.lam .zero)
      (.lam (.lam (.lam (.lam (.natRec v3 (.lam (.lam (.app v3 v1))) v0))))))

theorem sem20_nthNat (xs : List Nat) (i : Nat) : sEnv20.sem.1 xs i = nthNat xs i := by
  rw [sEnv20, sem_defn_fst]
  induction xs generalizing i with
  | nil => rfl
  | cons _ tl ih => cases i with | zero => rfl | succ j => exact ih j

-- 21: setNat
@[expose] def sEnv21 :=
  sDef sEnv20 "s_setNat" (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))
    (sListRecFun (.lam (.lam .nil))
      (.lam (.lam (.lam (.lam (.lam
        (.natRec (.cons v0 v3) (.lam (.lam (.cons v6 (sApp2 v4 v1 v2)))) v1)))))))

theorem sem21_setNat (xs : List Nat) (i v : Nat) : sEnv21.sem.1 xs i v = setNat xs i v := by
  rw [sEnv21, sem_defn_fst]
  induction xs generalizing i with
  | nil => rfl
  | cons hd tl ih => cases i with | zero => rfl | succ j => exact congrArg (List.cons hd) (ih j)

-- 22: sizedBytesLenAux (n, k, acc)
@[expose] def sSizedBytesLenAuxBody {sig : List SConst} (A : ArithRefs sig) :
    STerm sig [] (.arrow .nat (.arrow .nat (.arrow .nat .nat))) :=
  .lam (sNatRecFun (.lam v0)
    (.lam (.lam (.lam
      (.natRec .zero
        (.lam (.lam
          (sLet (sApp2 (.const A.shl) (sLit 1) v4)
            (sLet (.ite (sApp2 (.const A.ble) (sLit 1)
                (sApp2 (.const A.shr) v6
                  (sApp2 (.const A.mul) (sLit 8) (sApp2 (.const A.add) v3 v0))))
                (sApp2 (.const A.add) v3 v0) v3)
              (.app v5 v0))))) v3)))))

theorem sSizedBytesLenAuxBody_eval {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    (hA : ArithSpec A sem) (n k acc : Nat) :
    (sSizedBytesLenAuxBody A).eval sem () n k acc = sizedBytesLenAux n acc k := by
  induction k generalizing acc with
  | zero =>
    unfold sSizedBytesLenAuxBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
  | succ k' ih =>
    cases n with
    | zero =>
      unfold sSizedBytesLenAuxBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    | succ n' =>
      have hStep0 :
          (sSizedBytesLenAuxBody A).eval sem () (n' + 1) (k' + 1) acc =
          (let step := A.shl.get sem 1 k'
           let acc' :=
             match A.ble.get sem 1
               (A.shr.get sem (n' + 1) (A.mul.get sem 8 (A.add.get sem acc step))) with
             | true => A.add.get sem acc step
             | false => acc
           (sSizedBytesLenAuxBody A).eval sem () (n' + 1) k' acc') := by
        unfold sSizedBytesLenAuxBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
      rw [hStep0, hA.shl, hA.ble, hA.shr, hA.mul, hA.add]
      dsimp only
      rw [ih]
      have hDef : sizedBytesLenAux (n' + 1) acc (k' + 1) =
          sizedBytesLenAux (n' + 1)
            (if Nat.ble 1 (Nat.shiftRight (n' + 1) (8 * (acc + Nat.shiftLeft 1 k'))) then
              acc + Nat.shiftLeft 1 k' else acc) k' := rfl
      rw [hDef]
      cases Nat.ble 1 (Nat.shiftRight (n' + 1) (8 * (acc + Nat.shiftLeft 1 k'))) <;> rfl

@[expose] def arithRefs21 : ArithRefs (sigOf sEnv21) :=
  arithRefs14.succ.succ.succ.succ.succ.succ.succ

theorem arithSpec21 : ArithSpec arithRefs21 sEnv21.sem :=
  arithSpec14.step.step.step.step.step.step.step

@[expose] def sEnv22 :=
  sDef sEnv21 "s_sizedBytesLenAux" (.arrow .nat (.arrow .nat (.arrow .nat .nat)))
    (sSizedBytesLenAuxBody arithRefs21)

theorem sem22_sizedBytesLenAux (n k acc : Nat) :
    sEnv22.sem.1 n k acc = sizedBytesLenAux n acc k := by
  rw [sEnv22, sem_defn_fst]
  exact sSizedBytesLenAuxBody_eval arithSpec21 n k acc

-- 23: sizedBytesLen?
@[expose] def sSizedBytesLenBody {sig : List SConst} (A : ArithRefs sig)
    (rAux : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat .nat)))) :
    STerm sig [] (.arrow .nat (.prod .bool .nat)) :=
  .lam (sLet (sApp3 (.const rAux) v0 (sLit 28) .zero)
    (.ite (sApp2 (.const A.beq) (sApp2 (.const A.shr) v1 (sApp2 (.const A.mul) (sLit 8) v0))
        (sLit 1))
      (.mkPair .btrue v0) (.mkPair .bfalse .zero)))

theorem sSizedBytesLenBody_eval {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    {rAux : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat .nat)))}
    (hA : ArithSpec A sem) (hAux : ∀ n k a, rAux.get sem n k a = sizedBytesLenAux n a k)
    (n : Nat) :
    (sSizedBytesLenBody A rAux).eval sem () n = encOpt 0 (sizedBytesLen? n) := by
  have hUnf :
      (sSizedBytesLenBody A rAux).eval sem () n =
      (let len := rAux.get sem n 28 0
       match A.beq.get sem (A.shr.get sem n (A.mul.get sem 8 len)) 1 with
       | true => (true, len)
       | false => (false, 0)) := rfl
  rw [hUnf, hAux, hA.beq, hA.shr, hA.mul]
  unfold sizedBytesLen?; dsimp only
  cases Nat.beq (Nat.shiftRight n (8 * sizedBytesLenAux n 0 28)) 1 <;> rfl

@[expose] def sEnv23 :=
  sDef sEnv22 "s_sizedBytesLen" (.arrow .nat (.prod .bool .nat))
    (sSizedBytesLenBody arithRefs21.succ .zero)

theorem sem23_sizedBytesLen (n : Nat) : sEnv23.sem.1 n = encOpt 0 (sizedBytesLen? n) := by
  rw [sEnv23, sem_defn_fst]
  exact sSizedBytesLenBody_eval arithSpec21.step
    (fun m k a => by rw [sRef_zero_sem]; exact sem22_sizedBytesLenAux m k a) n

-- 24: decodeBytesNatAux (k, n)
@[expose] def sDecodeBytesNatAuxBody {sig : List SConst} (A : ArithRefs sig) :
    STerm sig [] (.arrow .nat (.arrow .nat (.list .nat))) :=
  sNatRecFun (.lam .nil)
    (.lam (.lam (.lam
      (.cons (sApp2 (.const A.mod) v0 (.app (.const A.pow2) (sLit 8)))
        (.app v1 (sApp2 (.const A.div) v0 (.app (.const A.pow2) (sLit 8))))))))

theorem sDecodeBytesNatAuxBody_eval {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    (hA : ArithSpec A sem) (k n : Nat) :
    (sDecodeBytesNatAuxBody A).eval sem () k n = decodeBytesNatAux n k := by
  induction k generalizing n with
  | zero =>
    unfold sDecodeBytesNatAuxBody; rw [sNatRecFun_eval_zero]; rfl
  | succ k' ih =>
    have hStep0 :
        (sDecodeBytesNatAuxBody A).eval sem () (k' + 1) n =
        A.mod.get sem n (A.pow2.get sem 8) ::
          (sDecodeBytesNatAuxBody A).eval sem () k' (A.div.get sem n (A.pow2.get sem 8)) := by
      unfold sDecodeBytesNatAuxBody; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hA.mod, hA.div, hA.pow2, ih]; rfl

@[expose] def sEnv24 :=
  sDef sEnv23 "s_decodeBytesNatAux" (.arrow .nat (.arrow .nat (.list .nat)))
    (sDecodeBytesNatAuxBody arithRefs21.succ.succ)

theorem sem24_decodeBytesNatAux (k n : Nat) : sEnv24.sem.1 k n = decodeBytesNatAux n k := by
  rw [sEnv24, sem_defn_fst]
  exact sDecodeBytesNatAuxBody_eval arithSpec21.step.step k n

-- 25: encodeBytesNat
@[expose] def sEncodeBytesNatBody {sig : List SConst} (A : ArithRefs sig)
    (rLen : SRef sig (.arrow (.list .nat) .nat)) :
    STerm sig [] (.arrow (.list .nat) .nat) :=
  .lam (sApp2 (.const A.add)
    (.app (sListRecFun .zero
      (.lam (.lam (.lam
        (sApp2 (.const A.add) (sApp2 (.const A.mod) v2 (.app (.const A.pow2) (sLit 8)))
          (sApp2 (.const A.mul) (.app (.const A.pow2) (sLit 8)) v0)))))) v0)
    (sApp2 (.const A.shl) (sLit 1)
      (sApp2 (.const A.mul) (sLit 8) (.app (.const rLen) v0))))

theorem sEncodeBytesNatBody_eval {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    {rLen : SRef sig (.arrow (.list .nat) .nat)}
    (hA : ArithSpec A sem) (hLen : ∀ xs, rLen.get sem xs = xs.length) (bs : List Nat) :
    (sEncodeBytesNatBody A rLen).eval sem () bs = encodeBytesNat bs := by
  have hUnf :
      (sEncodeBytesNatBody A rLen).eval sem () bs =
      A.add.get sem
        (sListRec 0 (fun b _ ih =>
          A.add.get sem (A.mod.get sem b (A.pow2.get sem 8))
            (A.mul.get sem (A.pow2.get sem 8) ih)) bs)
        (A.shl.get sem 1 (A.mul.get sem 8 (rLen.get sem bs))) := rfl
  rw [hUnf, hA.add, hA.mod, hA.mul, hA.pow2, hA.shl, hLen]
  dsimp only
  have hLe : ∀ l : List Nat, sListRec 0 (fun b _ ih => b % 2 ^ 8 + 2 ^ 8 * ih) l =
      littleEndianNat l := by
    intro l
    induction l with
    | nil => rfl
    | cons b tl ih => change b % 2 ^ 8 + 2 ^ 8 * _ = _; rw [ih]; rfl
  rw [hLe bs]; rfl

@[expose] def sEnv25 :=
  sDef sEnv24 "s_encodeBytesNat" (.arrow (.list .nat) .nat)
    (sEncodeBytesNatBody arithRefs21.succ.succ.succ
      (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))

theorem sem25_encodeBytesNat (bs : List Nat) : sEnv25.sem.1 bs = encodeBytesNat bs := by
  rw [sEnv25, sem_defn_fst]
  exact sEncodeBytesNatBody_eval arithSpec21.step.step.step
    (fun xs => by
      rw [sRef_succ_sem, sRef_succ_sem, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20,
        sRef_succ_sem, sEnv19, sRef_succ_sem, sEnv18, sRef_succ_sem, sEnv17, sRef_succ_sem,
        sEnv16, sRef_succ_sem, sEnv15, sRef_zero_sem]
      exact sem15_listLenNat xs) bs

-- 26: readWord64
@[expose] def sReadWord64Body {sig : List SConst} (A : ArithRefs sig) :
    STerm sig [] (.arrow .nat (.arrow .nat .nat)) :=
  .lam (.lam (sApp2 (.const A.mod)
    (sApp2 (.const A.shr) v1 (sApp2 (.const A.mul) (sLit 64) v0)) (sU64Mod A)))

theorem sReadWord64Body_eval {sig : List SConst} {A : ArithRefs sig} {sem : SConstSem sig}
    (hA : ArithSpec A sem) (prog idx : Nat) :
    (sReadWord64Body A).eval sem () prog idx = readWord64 prog idx := by
  have hUnf :
      (sReadWord64Body A).eval sem () prog idx =
      A.mod.get sem (A.shr.get sem prog (A.mul.get sem 64 idx)) (A.pow2.get sem 64) := rfl
  rw [hUnf, hA.mod, hA.shr, hA.mul, hA.pow2]; rfl

@[expose] def sEnv26 :=
  sDef sEnv25 "s_readWord64" (.arrow .nat (.arrow .nat .nat))
    (sReadWord64Body arithRefs21.succ.succ.succ.succ)

theorem sem26_readWord64 (prog idx : Nat) : sEnv26.sem.1 prog idx = readWord64 prog idx := by
  rw [sEnv26, sem_defn_fst]
  exact sReadWord64Body_eval arithSpec21.step.step.step.step prog idx

/-! ### Polymorphic Standard Library Reference Bundle (`LibRefs`) -/

structure LibRefs (sig : List SConst) extends ArithRefs sig where
  listLenNat : SRef sig (.arrow (.list .nat) .nat)
  listAppNat : SRef sig (.arrow (.list .nat) (.arrow (.list .nat) (.list .nat)))
  listRepZero : SRef sig (.arrow .nat (.list .nat))
  listDropNat : SRef sig (.arrow .nat (.arrow (.list .nat) (.list .nat)))
  listTakeNat : SRef sig (.arrow .nat (.arrow (.list .nat) (.list .nat)))
  nthNat : SRef sig (.arrow (.list .nat) (.arrow .nat .nat))
  setNat : SRef sig (.arrow (.list .nat) (.arrow .nat (.arrow .nat (.list .nat))))
  sizedBytesLen : SRef sig (.arrow .nat (.prod .bool .nat))
  decodeBytesNatAux : SRef sig (.arrow .nat (.arrow .nat (.list .nat)))
  encodeBytesNat : SRef sig (.arrow (.list .nat) .nat)
  readWord64 : SRef sig (.arrow .nat (.arrow .nat .nat))

@[expose] def LibRefs.succ {c : SConst} {sig : List SConst} (L : LibRefs sig) :
    LibRefs (c :: sig) where
  toArithRefs := L.toArithRefs.succ
  listLenNat := .succ L.listLenNat
  listAppNat := .succ L.listAppNat
  listRepZero := .succ L.listRepZero
  listDropNat := .succ L.listDropNat
  listTakeNat := .succ L.listTakeNat
  nthNat := .succ L.nthNat
  setNat := .succ L.setNat
  sizedBytesLen := .succ L.sizedBytesLen
  decodeBytesNatAux := .succ L.decodeBytesNatAux
  encodeBytesNat := .succ L.encodeBytesNat
  readWord64 := .succ L.readWord64

structure LibSpec {sig : List SConst} (L : LibRefs sig) (sem : SConstSem sig) : Prop
    extends ArithSpec L.toArithRefs sem where
  listLenNat : L.listLenNat.get sem = List.length
  listAppNat : L.listAppNat.get sem = List.append
  listRepZero : L.listRepZero.get sem = (fun n => List.replicate n 0)
  listDropNat : L.listDropNat.get sem = (fun n xs => xs.drop n)
  listTakeNat : L.listTakeNat.get sem = (fun n xs => xs.take n)
  nthNat : L.nthNat.get sem = Accel.nthNat
  setNat : L.setNat.get sem = Accel.setNat
  sizedBytesLen : L.sizedBytesLen.get sem = (fun n => encOpt 0 (sizedBytesLen? n))
  decodeBytesNatAux : L.decodeBytesNatAux.get sem = (fun k n => NatBytesCore.decodeBytesNatAux n k)
  encodeBytesNat : L.encodeBytesNat.get sem = NatBytesCore.encodeBytesNat
  readWord64 : L.readWord64.get sem = NatBytesCore.readWord64

theorem LibSpec.succ {c : SConst} {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {v : c.ty.denote} (h : LibSpec L sem) : LibSpec L.succ (v, sem) :=
  ⟨h.toArithSpec.succ, h.listLenNat, h.listAppNat, h.listRepZero, h.listDropNat, h.listTakeNat,
   h.nthNat, h.setNat, h.sizedBytesLen, h.decodeBytesNatAux, h.encodeBytesNat, h.readWord64⟩

theorem LibSpec.step {sig : List SConst} {L : LibRefs sig}
    {prev : SDefEnv sig} {nm : String} {τ : STy} {body : STerm sig [] τ}
    (h : LibSpec L prev.sem) : LibSpec L.succ (sDef prev nm τ body).sem := by
  rw [sem_defn_eq]; exact h.succ

@[expose] def libRefs26 : LibRefs (sigOf sEnv26) where
  toArithRefs := arithRefs21.succ.succ.succ.succ.succ
  listLenNat :=
    .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  listAppNat := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  listRepZero := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  listDropNat := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  listTakeNat := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  nthNat := .succ (.succ (.succ (.succ (.succ (.succ .zero)))))
  setNat := .succ (.succ (.succ (.succ (.succ .zero))))
  sizedBytesLen := .succ (.succ (.succ .zero))
  decodeBytesNatAux := .succ (.succ .zero)
  encodeBytesNat := .succ .zero
  readWord64 := .zero

theorem libSpec26 : LibSpec libRefs26 sEnv26.sem := by
  refine
    { toArithSpec := arithSpec21.step.step.step.step.step
    , listLenNat := ?_, listAppNat := ?_, listRepZero := ?_, listDropNat := ?_,
      listTakeNat := ?_, nthNat := ?_, setNat := ?_, sizedBytesLen := ?_,
      decodeBytesNatAux := ?_, encodeBytesNat := ?_, readWord64 := ?_ }
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20, sRef_succ_sem,
      sEnv19, sRef_succ_sem, sEnv18, sRef_succ_sem, sEnv17, sRef_succ_sem, sEnv16, sRef_succ_sem,
      sEnv15, sRef_zero_sem]
    exact funext sem15_listLenNat
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20, sRef_succ_sem,
      sEnv19, sRef_succ_sem, sEnv18, sRef_succ_sem, sEnv17, sRef_succ_sem, sEnv16, sRef_zero_sem]
    exact funext fun a => funext fun b => sem16_listAppNat a b
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20, sRef_succ_sem,
      sEnv19, sRef_succ_sem, sEnv18, sRef_succ_sem, sEnv17, sRef_zero_sem]
    exact funext sem17_listRepZero
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20, sRef_succ_sem,
      sEnv19, sRef_succ_sem, sEnv18, sRef_zero_sem]
    exact funext fun n => funext fun xs => sem18_listDropNat n xs
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20, sRef_succ_sem,
      sEnv19, sRef_zero_sem]
    exact funext fun n => funext fun xs => sem19_listTakeNat n xs
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_succ_sem, sEnv20, sRef_zero_sem]
    exact funext fun xs => funext fun i => sem20_nthNat xs i
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23,
      sRef_succ_sem, sEnv22, sRef_succ_sem, sEnv21, sRef_zero_sem]
    exact funext fun xs => funext fun i => funext fun v => sem21_setNat xs i v
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_succ_sem, sEnv23, sRef_zero_sem]
    exact funext sem23_sizedBytesLen
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_succ_sem, sEnv24, sRef_zero_sem]
    exact funext fun k => funext fun n => sem24_decodeBytesNatAux k n
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_succ_sem, sEnv25, sRef_zero_sem]
    exact funext sem25_encodeBytesNat
  · dsimp only [libRefs26]
    rw [sEnv26, sRef_zero_sem]
    exact funext fun p => funext fun i => sem26_readWord64 p i

/-! ## 4. Group D: `LQB0` Wire Decoder (`sEnv27`..`sEnv29`) -/

-- 27: decodeInstrs
@[expose] def sDecodeInstrsBody {sig : List SConst} (L : LibRefs sig) :
    STerm sig [] (.arrow .nat (.arrow .nat (.arrow .nat (.list tyInstr0)))) :=
  .lam (sNatRecFun (.lam .nil)
    (.lam (.lam (.lam
      (sLet (sApp2 (.const L.readWord64) v3 v0)
        (sLet (.app (.const L.pow2) (sLit 8))
          (.cons
            (.mkPair (sApp2 (.const L.mod) v1 v0)
              (.mkPair (sApp2 (.const L.mod) (sApp2 (.const L.shr) v1 (sLit 8)) v0)
                (.mkPair (sApp2 (.const L.mod) (sApp2 (.const L.shr) v1 (sLit 16)) v0)
                  (.mkPair (sApp2 (.const L.mod) (sApp2 (.const L.shr) v1 (sLit 24)) v0)
                    (sApp2 (.const L.mod) (sApp2 (.const L.shr) v1 (sLit 32))
                      (sU32Mod L.toArithRefs))))))
            (.app v3 (.succ v2)))))))))

theorem sDecodeInstrsBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    (hL : LibSpec L sem) (prog count wordIdx : Nat) :
    (sDecodeInstrsBody L).eval sem () prog count wordIdx =
      (decodeInstrs prog wordIdx count).map encInstr0 := by
  induction count generalizing wordIdx with
  | zero =>
    unfold sDecodeInstrsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
  | succ c ih =>
    have hStep0 :
        (sDecodeInstrsBody L).eval sem () prog (c + 1) wordIdx =
        (let w := L.readWord64.get sem prog wordIdx
         let c256 := L.pow2.get sem 8
         (L.mod.get sem w c256,
          (L.mod.get sem (L.shr.get sem w 8) c256,
           (L.mod.get sem (L.shr.get sem w 16) c256,
            (L.mod.get sem (L.shr.get sem w 24) c256,
             L.mod.get sem (L.shr.get sem w 32) (L.pow2.get sem 32))))) ::
         (sDecodeInstrsBody L).eval sem () prog c (wordIdx + 1)) := by
      unfold sDecodeInstrsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hL.readWord64, hL.pow2, hL.mod, hL.shr, ih]
    rfl

@[expose] def sEnv27 :=
  sDef sEnv26 "s_decodeInstrs" (.arrow .nat (.arrow .nat (.arrow .nat (.list tyInstr0))))
    (sDecodeInstrsBody libRefs26)

theorem sem27_decodeInstrs (prog count wordIdx : Nat) :
    sEnv27.sem.1 prog count wordIdx = (decodeInstrs prog wordIdx count).map encInstr0 := by
  rw [sEnv27, sem_defn_fst]
  exact sDecodeInstrsBody_eval libSpec26 prog count wordIdx

-- 28: decodeFns
@[expose] def sDecodeFnsBody {sig : List SConst} (L : LibRefs sig)
    (rDecInstrs : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat (.list tyInstr0))))) :
    STerm sig []
      (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat
        (.prod .bool (.prod (.list tyFlatFn0) .nat)))))) :=
  .lam (.lam (sNatRecFun
    (.lam (.mkPair .btrue (.mkPair .nil v0)))
    (.lam (.lam (.lam
      (.ite (sApp2 (.const L.ble) (.succ v0) v3)
        (sLet (sApp2 (.const L.readWord64) v4 v0)
          (sLet (sApp2 (.const L.mod) v0 (.app (.const L.pow2) (sLit 8)))
            (sLet (sApp2 (.const L.mod) (sApp2 (.const L.shr) v1 (sLit 8))
                (.app (.const L.pow2) (sLit 8)))
              (sLet (sApp2 (.const L.mod) (sApp2 (.const L.shr) v2 (sLit 16))
                  (.app (.const L.pow2) (sLit 16)))
                (sLet (sApp2 (.const L.mod) (sApp2 (.const L.shr) v3 (sLit 32))
                    (sU32Mod L.toArithRefs))
                  (.ite (sAnd (sApp2 (.const L.beq) v1 .zero)
                      (sApp2 (.const L.ble) v0 (sApp2 (.const L.sub) v8 (.succ v5))))
                    (sLet (sApp3 (.const rDecInstrs) v9 v0 (.succ v5))
                      (sLet (.app v7 (sApp2 (.const L.add) (.succ v6) v1))
                        (.ite (.fst v0)
                          (.mkPair .btrue (.mkPair
                            (.cons (.mkPair v5 (.mkPair v4 v1)) (.fst (.snd v0)))
                            (.snd (.snd v0))))
                          (.mkPair .bfalse (.mkPair .nil .zero)))))
                    (.mkPair .bfalse (.mkPair .nil .zero))))))))
        (.mkPair .bfalse (.mkPair .nil .zero))))))))

theorem sDecodeFnsBody_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rDecInstrs : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat (.list tyInstr0))))}
    (hL : LibSpec L sem)
    (hDI : ∀ p c w, rDecInstrs.get sem p c w = (decodeInstrs p w c).map encInstr0)
    (prog totalWords remFns wordIdx : Nat) :
    (sDecodeFnsBody L rDecInstrs).eval sem () prog totalWords remFns wordIdx =
      encOpt ([], 0) ((decodeFns prog wordIdx totalWords remFns).map
        fun (fs, e) => (fs.map encFlatFn0, e)) := by
  induction remFns generalizing wordIdx with
  | zero =>
    unfold sDecodeFnsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_zero]; rfl
  | succ r ih =>
    have hStep0 :
        (sDecodeFnsBody L rDecInstrs).eval sem () prog totalWords (r + 1) wordIdx =
        (match L.ble.get sem (wordIdx + 1) totalWords with
         | true =>
           let hdr := L.readWord64.get sem prog wordIdx
           let numArgs := L.mod.get sem hdr (L.pow2.get sem 8)
           let numRegs := L.mod.get sem (L.shr.get sem hdr 8) (L.pow2.get sem 8)
           let reserved := L.mod.get sem (L.shr.get sem hdr 16) (L.pow2.get sem 16)
           let codeLen := L.mod.get sem (L.shr.get sem hdr 32) (L.pow2.get sem 32)
           match (match L.beq.get sem reserved 0 with
             | true => L.ble.get sem codeLen (L.sub.get sem totalWords (wordIdx + 1))
             | false => false) with
           | true =>
             let code := rDecInstrs.get sem prog codeLen (wordIdx + 1)
             let res := (sDecodeFnsBody L rDecInstrs).eval sem () prog totalWords r
               (L.add.get sem (wordIdx + 1) codeLen)
             match res.1 with
             | true => (true, ((numArgs, (numRegs, code)) :: res.2.1, res.2.2))
             | false => (false, ([], 0))
           | false => (false, ([], 0))
         | false => (false, ([], 0))) := by
      unfold sDecodeFnsBody; simp only [STerm.eval]; rw [sNatRecFun_eval_succ]; rfl
    rw [hStep0, hL.ble, hL.readWord64, hL.mod, hL.pow2, hL.shr, hL.beq, hL.sub, hL.add]
    have hDef : decodeFns prog wordIdx totalWords (r + 1) =
        if Nat.ble (wordIdx + 1) totalWords then
          let hdr := readWord64 prog wordIdx
          let numArgs := hdr % 256
          let numRegs := (Nat.shiftRight hdr 8) % 256
          let reserved := (Nat.shiftRight hdr 16) % 65536
          let codeLen := (Nat.shiftRight hdr 32) % u32Mod
          if Nat.beq reserved 0 && Nat.ble codeLen (totalWords - (wordIdx + 1)) then
            let code := decodeInstrs prog (wordIdx + 1) codeLen
            match decodeFns prog (wordIdx + 1 + codeLen) totalWords r with
            | some (rest, endIdx) => some ({ numArgs, numRegs, code } :: rest, endIdx)
            | none => none
          else none
        else none := rfl
    rw [hDef]; dsimp only
    cases Nat.ble (wordIdx + 1) totalWords with
    | false => rfl
    | true =>
      dsimp only
      have h256 : (2 ^ 8 : Nat) = 256 := rfl
      have h65536 : (2 ^ 16 : Nat) = 65536 := rfl
      have h32 : (2 ^ 32 : Nat) = u32Mod := rfl
      rw [h256, h65536, h32]
      cases Nat.beq ((Nat.shiftRight (readWord64 prog wordIdx) 16) % 65536) 0 with
      | false => rfl
      | true =>
        dsimp only
        cases Nat.ble ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
            (totalWords - (wordIdx + 1)) with
        | false => rfl
        | true =>
          dsimp only
          rw [hDI, ih]
          cases decodeFns prog
              (wordIdx + 1 + (Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
              totalWords r <;> rfl

@[expose] def sEnv28 :=
  sDef sEnv27 "s_decodeFns"
    (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat
      (.prod .bool (.prod (.list tyFlatFn0) .nat))))))
    (sDecodeFnsBody libRefs26.succ .zero)

theorem sem28_decodeFns (prog totalWords remFns wordIdx : Nat) :
    sEnv28.sem.1 prog totalWords remFns wordIdx =
      encOpt ([], 0) ((decodeFns prog wordIdx totalWords remFns).map
        fun (fs, e) => (fs.map encFlatFn0, e)) := by
  rw [sEnv28, sem_defn_fst]
  exact sDecodeFnsBody_eval libSpec26.step
    (fun p c w => by rw [sRef_zero_sem]; exact sem27_decodeInstrs p c w)
    prog totalWords remFns wordIdx

-- 29: decodeMod0
@[expose] def sDecodeMod0Body {sig : List SConst} (L : LibRefs sig)
    (rDecFns : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat
      (.prod .bool (.prod (.list tyFlatFn0) .nat))))))) :
    STerm sig [] (.arrow .nat (.prod .bool tyFlatMod0)) :=
  .lam (sLet (.app (.const L.sizedBytesLen) v0)
    (.ite (.fst v0)
      (sLet (.snd v0)
        (.ite (sApp2 (.const L.beq) (sApp2 (.const L.mod) v0 (sLit 8)) .zero)
          (sLet (sApp2 (.const L.div) v0 (sLit 8))
            (.ite (sApp2 (.const L.ble) (sLit 2) v0)
              (sLet (sApp2 (.const L.readWord64) v3 .zero)
                (sLet (sApp2 (.const L.readWord64) v4 (sLit 1))
                  (sLet (.app (.const L.pow2) (sLit 8))
                    (sLet (sApp2 (.const L.add) (sLit 76)
                        (sApp2 (.const L.mul) v0
                          (sApp2 (.const L.add) (sLit 81)
                            (sApp2 (.const L.mul) v0
                              (sApp2 (.const L.add) (sLit 66)
                                (sApp2 (.const L.mul) v0 (sLit 65)))))))
                      (.ite (sApp2 (.const L.beq)
                          (sApp2 (.const L.mod) v3 (sU32Mod L.toArithRefs)) v0)
                        (sLet (sApp4 (.const rDecFns) v7 v4
                            (sApp2 (.const L.mod) (sApp2 (.const L.shr) v3 (sLit 32))
                              (sU32Mod L.toArithRefs))
                            (sLit 2))
                          (.ite (sAnd (.fst v0) (sApp2 (.const L.beq) (.snd (.snd v0)) v5))
                            (.mkPair .btrue (.mkPair
                              (sApp2 (.const L.mod) v3 (sU32Mod L.toArithRefs))
                              (.mkPair
                                (sApp2 (.const L.mod) (sApp2 (.const L.shr) v3 (sLit 32))
                                  (sU32Mod L.toArithRefs))
                                (.fst (.snd v0)))))
                            (.mkPair .bfalse sDefFlatMod0)))
                        (.mkPair .bfalse sDefFlatMod0))))))
              (.mkPair .bfalse sDefFlatMod0)))
          (.mkPair .bfalse sDefFlatMod0)))
      (.mkPair .bfalse sDefFlatMod0)))

theorem sDecodeMod0Body_eval {sig : List SConst} {L : LibRefs sig} {sem : SConstSem sig}
    {rDecFns : SRef sig (.arrow .nat (.arrow .nat (.arrow .nat (.arrow .nat
      (.prod .bool (.prod (.list tyFlatFn0) .nat))))))}
    (hL : LibSpec L sem)
    (hDF : ∀ p tw rf wi, rDecFns.get sem p tw rf wi =
      encOpt ([], 0) ((decodeFns p wi tw rf).map fun (fs, e) => (fs.map encFlatFn0, e)))
    (prog : Nat) :
    (sDecodeMod0Body L rDecFns).eval sem () prog =
      encOpt defFlatMod0 ((decodeMod0 prog).map encFlatMod0) := by
  have hUnf :
      (sDecodeMod0Body L rDecFns).eval sem () prog =
      (let sb := L.sizedBytesLen.get sem prog
       match sb.1 with
       | true =>
         let byteLen := sb.2
         match L.beq.get sem (L.mod.get sem byteLen 8) 0 with
         | true =>
           let totalWords := L.div.get sem byteLen 8
           match L.ble.get sem 2 totalWords with
           | true =>
             let w0 := L.readWord64.get sem prog 0
             let w1 := L.readWord64.get sem prog 1
             let c256 := L.pow2.get sem 8
             let mag := L.add.get sem 76 (L.mul.get sem c256
               (L.add.get sem 81 (L.mul.get sem c256
                 (L.add.get sem 66 (L.mul.get sem c256 65)))))
             match L.beq.get sem (L.mod.get sem w0 (L.pow2.get sem 32)) mag with
             | true =>
               let df := rDecFns.get sem prog totalWords
                 (L.mod.get sem (L.shr.get sem w0 32) (L.pow2.get sem 32)) 2
               match (match df.1 with
                 | true => L.beq.get sem df.2.2 totalWords | false => false) with
               | true =>
                 (true, (L.mod.get sem w1 (L.pow2.get sem 32),
                   (L.mod.get sem (L.shr.get sem w1 32) (L.pow2.get sem 32), df.2.1)))
               | false => (false, defFlatMod0)
             | false => (false, defFlatMod0)
           | false => (false, defFlatMod0)
         | false => (false, defFlatMod0)
       | false => (false, defFlatMod0)) := rfl
  rw [hUnf, hL.sizedBytesLen, hL.beq, hL.mod, hL.div, hL.ble, hL.readWord64, hL.pow2, hL.add,
    hL.mul, hL.shr]
  dsimp only; unfold decodeMod0
  cases sizedBytesLen? prog with
  | none => rfl
  | some byteLen =>
    dsimp only [encOpt]
    cases Nat.beq (byteLen % 8) 0 with
    | false => rfl
    | true =>
      cases Nat.ble 2 (byteLen / 8) with
      | false => rfl
      | true =>
        have hMag : 76 + 2 ^ 8 * (81 + 2 ^ 8 * (66 + 2 ^ 8 * 65)) = lqb0Magic := rfl
        have h32 : (2 ^ 32 : Nat) = u32Mod := rfl
        rw [hMag, h32]
        cases Nat.beq (readWord64 prog 0 % u32Mod) lqb0Magic with
        | false => rfl
        | true =>
          dsimp only; rw [hDF]
          cases decodeFns prog 2 (byteLen / 8)
              ((Nat.shiftRight (readWord64 prog 0) 32) % u32Mod) with
          | none => rfl
          | some p =>
            dsimp only [Option.map, encOpt]
            cases Nat.beq p.2 (byteLen / 8) <;> rfl

@[expose] def sEnv29 :=
  sDef sEnv28 "s_decodeMod0" (.arrow .nat (.prod .bool tyFlatMod0))
    (sDecodeMod0Body libRefs26.succ.succ .zero)

theorem sem29_decodeMod0 (prog : Nat) :
    sEnv29.sem.1 prog = encOpt defFlatMod0 ((decodeMod0 prog).map encFlatMod0) := by
  rw [sEnv29, sem_defn_fst]
  exact sDecodeMod0Body_eval libSpec26.step.step
    (fun p tw rf wi => by rw [sRef_zero_sem]; exact sem28_decodeFns p tw rf wi) prog

end

/-! ## `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 arithSpec14
#assert_std3 libSpec26
#assert_std3 sem29_decodeMod0

end LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Prog
