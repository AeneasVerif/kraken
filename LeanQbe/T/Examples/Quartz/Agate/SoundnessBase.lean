/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.Interval
public import LeanQbe.T.Examples.Quartz.Agate.Syntax
public import LeanQbe.T.Examples.Quartz.Agate.Lower
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Agate End-to-End Compiler Soundness & Automatic Well-Formedness (`Agate.Soundness`)

Zero-TCB (`<= std3`, `0` sorry) generic correctness proofs for the Agate compiler:
- `compileAgate_sound`: For every Agate `AFns a b` compiled to `FlatQFns a b`, interpreting the
  compiled Quartz `QFns` in Quartz's exact `BitVec` semantics yields the **exact mathematical
    value**
  of `AFns.interp` (`Nat`/`Int` + `BitVec`).
- `compileAgate_wf`: Every compiled Agate `AFns a b` is automatically parametrically well-formed
  (`QFns.Wf`) via `DbWf.FlatQFns.toPhoas_rel`.
- `compileAgateBody_sound` / `compileAgateBody_rel`: Same guarantees for modular top-level bodies
  (e.g. `AgateSoc`) calling external compiled `QFns` submodules.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

public section

/-! ## 1. Synchronized Variable-Environment Relation (`EnvRel`) -/

/-- Value-level correspondence between `AVarEnv`, Quartz `FlatVarEnv QType.interp`, and `LEnv`. -/
inductive EnvRel : AVarEnv → FlatVarEnv QType.interp → LEnv → Prop where
  | nil : EnvRel [] [] []
  | consBase {t : QType} {v : t.interp}
      {envA : AVarEnv} {envQ : FlatVarEnv QType.interp} {envL : LEnv}
      (h : EnvRel envA envQ envL) :
      EnvRel (⟨.base t, v⟩ :: envA) (⟨t, v⟩ :: envQ) (.base t :: envL)
  | consNat {n : Nat} {r : Interval} {m : ValMode} {bv : BitVec m.width}
      {envA : AVarEnv} {envQ : FlatVarEnv QType.interp} {envL : LEnv}
      (hr : r.contains (n : Int)) (hm : m.ok bv (n : Int))
      (h : EnvRel envA envQ envL) :
      EnvRel (⟨.nat, n⟩ :: envA) (⟨.bits m.width, bv⟩ :: envQ) (.math .nat r m :: envL)
  | consInt {z : Int} {r : Interval} {m : ValMode} {bv : BitVec m.width}
      {envA : AVarEnv} {envQ : FlatVarEnv QType.interp} {envL : LEnv}
      (hr : r.contains z) (hm : m.ok bv z)
      (h : EnvRel envA envQ envL) :
      EnvRel (⟨.int, z⟩ :: envA) (⟨.bits m.width, bv⟩ :: envQ) (.math .int r m :: envL)

/-- Result soundness relation for `Lowered t`. -/
@[expose] def LoweredOk (envQ : FlatVarEnv QType.interp) (envF : AFnEnv) :
    {t : AType} → Lowered t → t.interp → Prop
  | .base _, fe, v => (fe.toPhoas envQ envF).interp = v
  | .nat,    ml, n =>
    ml.rng.contains (n : Int) ∧ ml.mode.ok (ml.expr.toPhoas envQ envF).interp (n : Int)
  | .int,    ml, z =>
    ml.rng.contains z ∧ ml.mode.ok (ml.expr.toPhoas envQ envF).interp z

/-- Extended result soundness relation for `ELowered t`. -/
@[expose] def ELoweredOk (envQ : FlatVarEnv QType.interp) (envF : AFnEnv) :
    {t : AType} → ELowered t → t.interp → Prop
  | .base _, fe, v => (fe.toPhoas envQ envF).interp = v
  | .nat,    ml, n =>
    ml.rng.contains (n : Int) ∧ ml.mode.ok (ml.expr.toPhoas envQ envF).interp (n : Int)
  | .int,    ml, z =>
    ml.rng.contains z ∧ ml.mode.ok (ml.expr.toPhoas envQ envF).interp z

/-! ## 2. Basic Lookup, Coercion, & Helper Lemmas -/

theorem lookupFlatCall_interp (envF : AFnEnv) (fidx : Nat) {a t : QType}
    (arg : QExpr QType.interp QType.interpFn a) :
    (lookupFlatCall (t := t) envF fidx arg).interp = lookupACall envF fidx arg.interp := by
  induction envF generalizing fidx with
  | nil => rfl
  | cons hd tl ih =>
    cases fidx with
    | zero =>
      change (if ha : hd.1.1 = a then
        if ht : hd.1.2 = t then QExpr.call (ha ▸ ht ▸ hd.2) arg else QExpr.const t.default
        else QExpr.const t.default).interp = _
      by_cases ha : hd.1.1 = a
      · subst ha
        by_cases ht : hd.1.2 = t
        · subst ht; simp [lookupACall, QExpr.interp]
        · simp [ht, lookupACall, QExpr.interp]
      · simp [ha, lookupACall, QExpr.interp]
    | succ n => exact ih n

theorem lookup_base {envA envQ envL} (h : EnvRel envA envQ envL)
    (idx : Nat) (t : QType) (hlu : lookupLEnv envL idx = some (.base t)) :
    (lookupFlatVar envQ idx t).interp = lookupAVar envA idx (.base t) := by
  induction h generalizing idx with
  | nil => simp [lookupLEnv] at hlu
  | @consBase t' v _ _ _ _ ih =>
    cases idx with
    | zero =>
      simp [lookupLEnv] at hlu; subst hlu
      simp [lookupFlatVar, lookupAVar, QExpr.interp]
    | succ n => exact ih n hlu
  | consNat _ _ _ ih =>
    cases idx with
    | zero => simp [lookupLEnv] at hlu
    | succ n => exact ih n hlu
  | consInt _ _ _ ih =>
    cases idx with
    | zero => simp [lookupLEnv] at hlu
    | succ n => exact ih n hlu

theorem lookup_nat {envA envQ envL} (h : EnvRel envA envQ envL)
    (idx : Nat) (r : Interval) (m : ValMode)
    (hlu : lookupLEnv envL idx = some (.math .nat r m)) :
    r.contains (lookupAVar envA idx .nat : Int) ∧
    m.ok (lookupFlatVar envQ idx (.bits m.width)).interp (lookupAVar envA idx .nat : Int) := by
  induction h generalizing idx with
  | nil => simp [lookupLEnv] at hlu
  | consBase _ ih =>
    cases idx with
    | zero => simp [lookupLEnv] at hlu
    | succ n => exact ih n hlu
  | @consNat n r' m' bv _ _ _ hr hm _ ih =>
    cases idx with
    | zero =>
      simp [lookupLEnv] at hlu
      rcases hlu with ⟨rfl, rfl⟩
      simpa [lookupFlatVar, lookupAVar, QExpr.interp] using And.intro hr hm
    | succ k => exact ih k hlu
  | consInt _ _ _ ih =>
    cases idx with
    | zero => simp [lookupLEnv] at hlu
    | succ k => exact ih k hlu

theorem lookup_int {envA envQ envL} (h : EnvRel envA envQ envL)
    (idx : Nat) (r : Interval) (m : ValMode)
    (hlu : lookupLEnv envL idx = some (.math .int r m)) :
    r.contains (lookupAVar envA idx .int) ∧
    m.ok (lookupFlatVar envQ idx (.bits m.width)).interp (lookupAVar envA idx .int) := by
  induction h generalizing idx with
  | nil => simp [lookupLEnv] at hlu
  | consBase _ ih =>
    cases idx with
    | zero => simp [lookupLEnv] at hlu
    | succ n => exact ih n hlu
  | consNat _ _ _ ih =>
    cases idx with
    | zero => simp [lookupLEnv] at hlu
    | succ k => exact ih k hlu
  | @consInt z r' m' bv _ _ _ hr hm _ ih =>
    cases idx with
    | zero =>
      simp [lookupLEnv] at hlu
      rcases hlu with ⟨rfl, rfl⟩
      simpa [lookupFlatVar, lookupAVar, QExpr.interp] using And.intro hr hm
    | succ k => exact ih k hlu

theorem mkResize_interp (envQ : FlatVarEnv QType.interp) (envF : AFnEnv)
    (s : Bool) {w1 : Nat} (w2 : Nat) (e : FlatQExpr (.bits w1)) :
    ((mkResize s w2 e).toPhoas envQ envF).interp = resizeBv s w2 (e.toPhoas envQ envF).interp := by
  unfold mkResize
  by_cases h : w1 = w2
  · subst h
    simp only [↓reduceDIte, resizeBv]
    cases s <;> simp
  · simp only [h, ↓reduceDIte]
    cases s <;> rfl

theorem setWidth_ofInt_le {k1 k : Nat} (hle : k ≤ k1) (v : Int) :
    (BitVec.ofInt k1 v).setWidth k = BitVec.ofInt k v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hd1 : ((2 ^ k1 : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k1; omega
  have hd2 : ((2 ^ k : Nat) : Int) ≠ 0 := by have := Nat.two_pow_pos k; omega
  have h1 := Int.emod_nonneg v hd1
  have h2 := Int.emod_nonneg v hd2
  have hdiv : ((2 ^ k : Nat) : Int) ∣ ((2 ^ k1 : Nat) : Int) := by
    refine ⟨((2 ^ (k1 - k) : Nat) : Int), ?_⟩
    rw [← Int.natCast_mul, ← Nat.pow_add, Nat.add_sub_cancel' hle]
  have hm : (v % ((2 ^ k1 : Nat) : Int)) % ((2 ^ k : Nat) : Int) = v % ((2 ^ k : Nat) : Int) :=
    Int.emod_emod_of_dvd v hdiv
  have hz : (((v % ((2 ^ k1 : Nat) : Int)).toNat % 2 ^ k : Nat) : Int) =
            (v % ((2 ^ k1 : Nat) : Int)) % ((2 ^ k : Nat) : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg h1]
  omega

theorem coerceExact_sound {envQ envF} {w : Nat} {ml : MathLowered} {fe : FlatQExpr (.bits w)}
    {v : Int} (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp v)
    (hok : coerceExact w ml = .ok fe) :
    (fe.toPhoas envQ envF).interp = BitVec.ofInt w v := by
  rcases ml with ⟨r, mode, expr⟩
  cases mode with
  | exact w1 s1 =>
    simp only [coerceExact, Except.ok.injEq] at hok
    subst hok
    rw [mkResize_interp]
    simp only [ValMode.ok] at hm
    rw [← hm, ofInt_decodeBv_eq_resizeBv]
  | mod k1 => simp [coerceExact] at hok

theorem coerceMod_sound {envQ envF} {k : Nat} {ml : MathLowered} {fe : FlatQExpr (.bits k)}
    {v : Int} (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp v)
    (hok : coerceMod k ml = .ok fe) :
    (fe.toPhoas envQ envF).interp = BitVec.ofInt k v := by
  rcases ml with ⟨r, mode, expr⟩
  cases mode with
  | exact w1 s1 =>
    simp only [coerceMod, Except.ok.injEq] at hok
    subst hok
    rw [mkResize_interp]
    simp only [ValMode.ok] at hm
    rw [← hm, ofInt_decodeBv_eq_resizeBv]
  | mod k1 =>
    simp only [coerceMod] at hok
    simp only [ValMode.ok] at hm
    by_cases h1 : k1 = k
    · subst h1
      simp only [↓reduceDIte, Except.ok.injEq] at hok
      subst hok; exact hm
    · simp only [h1, ↓reduceDIte] at hok
      by_cases hle : k ≤ k1
      · simp only [hle, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        change ((expr.toPhoas envQ envF).interp).setWidth k = BitVec.ofInt k v
        rw [hm]; exact setWidth_ofInt_le hle v
      · simp [hle] at hok

theorem cast_flat_interp {w1 w2 : Nat} (h : w1 = w2)
    (envQ : FlatVarEnv QType.interp) (envF : AFnEnv) (e : FlatQExpr (.bits w1)) :
    ((h ▸ e).toPhoas envQ envF).interp = (e.toPhoas envQ envF).interp.cast h := by
  subst h; rfl

theorem flat_bind_resize_interp {w1 w2 : Nat} (h : String) (s : Bool)
    (envQ : FlatVarEnv QType.interp) (envF : AFnEnv) (e : FlatQEExpr (.bits w1)) :
    ((FlatQEExpr.bind h e (.ret (.unop (.resize s (m :=
      w2)) (.var (.bits w1) 0)))).toPhoas envQ envF).interp =
    resizeBv s w2 (e.toPhoas envQ envF).interp := by
  change (QUnop.resize s (m := w2)).interp
    ((if h' : QType.bits w1 = QType.bits w1 then QExpr.var (h' ▸ (e.toPhoas envQ envF).interp)
      else QExpr.const (QType.bits w1).default).interp) = _
  simp only [↓reduceDIte]
  cases s <;> rfl

theorem coerceEExact_sound {envQ envF} {w : Nat} {ml : MathELowered}
    {fe : FlatQEExpr (.bits w)} {v : Int}
    (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp v)
    (hok : coerceEExact w ml = .ok fe) :
    (fe.toPhoas envQ envF).interp = BitVec.ofInt w v := by
  rcases ml with ⟨r, mode, expr⟩
  cases mode with
  | exact w1 s1 =>
    simp only [coerceEExact] at hok
    simp only [ValMode.ok] at hm
    by_cases h : w1 = w
    · subst h
      simp only [↓reduceDIte, Except.ok.injEq] at hok
      subst hok
      have := ofInt_decodeBv_eq_resizeBv s1 w1 (expr.toPhoas envQ envF).interp
      rw [hm] at this
      cases s1 <;> simpa [resizeBv] using this.symm
    · simp only [h, ↓reduceDIte, Except.ok.injEq] at hok
      subst hok
      rw [flat_bind_resize_interp, ← hm, ofInt_decodeBv_eq_resizeBv]
  | mod _ => simp [coerceEExact] at hok

theorem coerceEMod_sound {envQ envF} {k : Nat} {ml : MathELowered}
    {fe : FlatQEExpr (.bits k)} {v : Int}
    (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp v)
    (hok : coerceEMod k ml = .ok fe) :
    (fe.toPhoas envQ envF).interp = BitVec.ofInt k v := by
  rcases ml with ⟨r, mode, expr⟩
  cases mode with
  | exact w1 s1 =>
    simp only [coerceEMod] at hok
    simp only [ValMode.ok] at hm
    by_cases h : w1 = k
    · subst h
      simp only [↓reduceDIte, Except.ok.injEq] at hok
      subst hok
      have := ofInt_decodeBv_eq_resizeBv s1 w1 (expr.toPhoas envQ envF).interp
      rw [hm] at this
      cases s1 <;> simpa [resizeBv] using this.symm
    · simp only [h, ↓reduceDIte, Except.ok.injEq] at hok
      subst hok
      rw [flat_bind_resize_interp, ← hm, ofInt_decodeBv_eq_resizeBv]
  | mod k1 =>
    simp only [coerceEMod] at hok
    simp only [ValMode.ok] at hm
    by_cases h : k1 = k
    · subst h
      simp only [↓reduceDIte, Except.ok.injEq] at hok
      subst hok; exact hm
    · simp only [h, ↓reduceDIte] at hok
      by_cases hle : k ≤ k1
      · simp only [hle, ↓reduceIte, Except.ok.injEq] at hok
        subst hok
        rw [flat_bind_resize_interp, hm]
        exact setWidth_ofInt_le hle v
      · simp [hle] at hok

theorem mkConstMath_sound (envQ : FlatVarEnv QType.interp) (envF : AFnEnv)
    (c : Int) (d : Demand) :
    (mkConstMath c d).rng.contains c ∧
    (mkConstMath c d).mode.ok ((mkConstMath c d).expr.toPhoas envQ envF).interp c := by
  cases d with
  | mod k => exact ⟨Interval.contains_const c, rfl⟩
  | exact => exact ⟨Interval.contains_const c, decodeBv_ofInt_interval (Interval.contains_const c)⟩

theorem isConst_eq {r : Interval} {c v : Int}
    (hc : r.isConst? = some c) (hv : r.contains v) : v = c := by
  unfold Interval.isConst? at hc
  split at hc
  · rename_i h
    simp only [Option.some.injEq] at hc
    have h1 : r.lo = r.hi := beq_iff_eq.mp h
    have := hv.1; have := hv.2; omega
  · simp at hc

theorem exactPow2_sound {n k : Nat} (h : exactPow2? n = some k) : n = 2 ^ k := by
  unfold exactPow2? at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · rename_i hpow
      simp only [Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp hpow).symm
    · simp at h

/-! ## 3. Branch-Sensitive Environment Refinement Soundness (`refineLEnv_sound`) -/

theorem updateLEnvInterval_nat {envA envQ envL} (h : EnvRel envA envQ envL)
    (idx : Nat) (f : Interval → Option Interval)
    (hf : ∀ r, r.contains (lookupAVar envA idx .nat : Int) →
               ∃ r', f r = some r' ∧ r'.contains (lookupAVar envA idx .nat : Int)) :
    ∃ envL', updateLEnvInterval envL idx .nat f = some envL' ∧ EnvRel envA envQ envL' := by
  induction h generalizing idx with
  | nil => exact ⟨[], rfl, .nil⟩
  | consBase h ih =>
    cases idx with
    | zero => exact ⟨_, rfl, .consBase h⟩
    | succ n =>
      obtain ⟨tl', htl, hr⟩ := ih n hf
      exact ⟨_, by simp [updateLEnvInterval, htl], .consBase hr⟩
  | consNat hr hm h ih =>
    cases idx with
    | zero =>
      obtain ⟨r', hfr, hr'⟩ := hf _ (by simpa [lookupAVar] using hr)
      refine ⟨_, ?_, .consNat (by simpa [lookupAVar] using hr') hm h⟩
      simp [updateLEnvInterval, hfr]
    | succ n =>
      obtain ⟨tl', htl, hrel⟩ := ih n hf
      exact ⟨_, by simp [updateLEnvInterval, htl], .consNat hr hm hrel⟩
  | consInt hr hm h ih =>
    cases idx with
    | zero => exact ⟨_, by simp [updateLEnvInterval], .consInt hr hm h⟩
    | succ n =>
      obtain ⟨tl', htl, hrel⟩ := ih n hf
      exact ⟨_, by simp [updateLEnvInterval, htl], .consInt hr hm hrel⟩

theorem updateLEnvInterval_int {envA envQ envL} (h : EnvRel envA envQ envL)
    (idx : Nat) (f : Interval → Option Interval)
    (hf : ∀ r, r.contains (lookupAVar envA idx .int) →
               ∃ r', f r = some r' ∧ r'.contains (lookupAVar envA idx .int)) :
    ∃ envL', updateLEnvInterval envL idx .int f = some envL' ∧ EnvRel envA envQ envL' := by
  induction h generalizing idx with
  | nil => exact ⟨[], rfl, .nil⟩
  | consBase h ih =>
    cases idx with
    | zero => exact ⟨_, rfl, .consBase h⟩
    | succ n =>
      obtain ⟨tl', htl, hr⟩ := ih n hf
      exact ⟨_, by simp [updateLEnvInterval, htl], .consBase hr⟩
  | consNat hr hm h ih =>
    cases idx with
    | zero => exact ⟨_, by simp [updateLEnvInterval], .consNat hr hm h⟩
    | succ n =>
      obtain ⟨tl', htl, hrel⟩ := ih n hf
      exact ⟨_, by simp [updateLEnvInterval, htl], .consNat hr hm hrel⟩
  | consInt hr hm h ih =>
    cases idx with
    | zero =>
      obtain ⟨r', hfr, hr'⟩ := hf _ (by simpa [lookupAVar] using hr)
      refine ⟨_, ?_, .consInt (by simpa [lookupAVar] using hr') hm h⟩
      simp [updateLEnvInterval, hfr]
    | succ n =>
      obtain ⟨tl', htl, hrel⟩ := ih n hf
      exact ⟨_, by simp [updateLEnvInterval, htl], .consInt hr hm hrel⟩

theorem bv1_not_ne_zero (b : BitVec 1) : ((~~~b) != 0#1) = !(b != 0#1) := by
  revert b; decide

theorem bv1_and_ne_zero (a b : BitVec 1) : ((a &&& b) != 0#1) = ((a != 0#1) && (b != 0#1)) := by
  revert a b; decide

theorem bv1_or_ne_zero (a b : BitVec 1) : ((a ||| b) != 0#1) = ((a != 0#1) || (b != 0#1)) := by
  revert a b; decide

theorem ofBool_ne_zero (b : Bool) : (BitVec.ofBool b != 0#1) = b := by
  cases b <;> decide

theorem asNatVar_interp {envA envF} {e : AExpr .nat} {idx : Nat}
    (h : asNatVar? e = some idx) : e.interp envA envF = lookupAVar envA idx .nat := by
  cases e <;> simp [asNatVar?] at h; subst h; rfl

theorem asNatLit_interp {envA envF} {e : AExpr .nat} {k : Nat}
    (h : asNatLit? e = some k) : e.interp envA envF = k := by
  cases e <;> simp [asNatLit?] at h; subst h; rfl

theorem asIntVar_interp {envA envF} {e : AExpr .int} {idx : Nat}
    (h : asIntVar? e = some idx) : e.interp envA envF = lookupAVar envA idx .int := by
  cases e <;> simp [asIntVar?] at h; subst h; rfl

theorem asIntLit_interp {envA envF} {e : AExpr .int} {k : Int}
    (h : asIntLit? e = some k) : e.interp envA envF = k := by
  cases e <;> simp [asIntLit?] at h; subst h; rfl

theorem refineNatCmp_sound {envA envQ envL envF} (h : EnvRel envA envQ envL)
    (kind : Nat) (truth : Bool) (a b : AExpr .nat)
    (hc : (if kind == 0 then (a.interp envA envF == b.interp envA envF)
           else if kind == 1 then decide (a.interp envA envF < b.interp envA envF)
           else decide (a.interp envA envF ≤ b.interp envA envF)) = truth) :
    ∃ envL', refineNatCmp envL kind truth a b = some envL' ∧ EnvRel envA envQ envL' := by
  unfold refineNatCmp
  cases ha : asNatVar? a with
  | some idx =>
    cases hb : asNatLit? b with
    | some k =>
      rw [asNatVar_interp ha, asNatLit_interp hb] at hc
      dsimp only
      by_cases h0 : kind == 0
      · simp only [h0, ↓reduceIte] at hc ⊢
        cases truth
        · have hne : lookupAVar envA idx .nat ≠ k := fun heq => by simp [heq] at hc
          exact updateLEnvInterval_nat h idx _ (fun r hr => Interval.refineNe_sound hr (fun h' =>
            hne (Int.ofNat.inj h')))
        · have heq : lookupAVar envA idx .nat = k := beq_iff_eq.mp hc
          exact updateLEnvInterval_nat h idx _ (fun r hr =>
            Interval.refineEq_sound hr (congrArg Int.ofNat heq))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        by_cases h1 : kind == 1
        · simp only [h1, ↓reduceIte] at hc ⊢
          cases truth
          · have hnot : ¬ (lookupAVar envA idx .nat < k) := decide_eq_false_iff_not.mp hc
            exact updateLEnvInterval_nat h idx _ (fun r hr =>
              Interval.refineGe_sound hr (Int.ofNat_le.mpr (Nat.le_of_not_lt hnot)))
          · have hlt : lookupAVar envA idx .nat < k := decide_eq_true_eq.mp hc
            exact updateLEnvInterval_nat h idx _ (fun r hr =>
              Interval.refineLt_sound hr (Int.ofNat_lt.mpr hlt))
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          cases truth
          · have hnot : ¬ (lookupAVar envA idx .nat ≤ k) := decide_eq_false_iff_not.mp hc
            exact updateLEnvInterval_nat h idx _ (fun r hr =>
              Interval.refineGt_sound hr (Int.ofNat_lt.mpr (Nat.lt_of_not_le hnot)))
          · have hle : lookupAVar envA idx .nat ≤ k := decide_eq_true_eq.mp hc
            exact updateLEnvInterval_nat h idx _ (fun r hr =>
              Interval.refineLe_sound hr (Int.ofNat_le.mpr hle))
    | none =>
      have hna : asNatLit? a = none := by cases a <;> simp [asNatVar?, asNatLit?] at ha ⊢
      exact ⟨envL, by simp [hna], h⟩
  | none =>
    cases ha2 : asNatLit? a with
    | some k =>
      cases hb2 : asNatVar? b with
      | some idx =>
        rw [asNatLit_interp ha2, asNatVar_interp hb2] at hc
        dsimp only
        by_cases h0 : kind == 0
        · simp only [h0, ↓reduceIte] at hc ⊢
          cases truth
          · have hne : lookupAVar envA idx .nat ≠ k := fun heq => by simp [heq] at hc
            exact updateLEnvInterval_nat h idx _ (fun r hr => Interval.refineNe_sound hr (fun h' =>
              hne (Int.ofNat.inj h')))
          · have heq : k = lookupAVar envA idx .nat := beq_iff_eq.mp hc
            exact updateLEnvInterval_nat h idx _ (fun r hr =>
              Interval.refineEq_sound hr (congrArg Int.ofNat heq.symm))
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          by_cases h1 : kind == 1
          · simp only [h1, ↓reduceIte] at hc ⊢
            cases truth
            · have hnot : ¬ (k < lookupAVar envA idx .nat) := decide_eq_false_iff_not.mp hc
              exact updateLEnvInterval_nat h idx _ (fun r hr =>
                Interval.refineLe_sound hr (Int.ofNat_le.mpr (Nat.le_of_not_lt hnot)))
            · have hlt : k < lookupAVar envA idx .nat := decide_eq_true_eq.mp hc
              exact updateLEnvInterval_nat h idx _ (fun r hr =>
                Interval.refineGt_sound hr (Int.ofNat_lt.mpr hlt))
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
            cases truth
            · have hnot : ¬ (k ≤ lookupAVar envA idx .nat) := decide_eq_false_iff_not.mp hc
              exact updateLEnvInterval_nat h idx _ (fun r hr =>
                Interval.refineLt_sound hr (Int.ofNat_lt.mpr (Nat.lt_of_not_le hnot)))
            · have hle : k ≤ lookupAVar envA idx .nat := decide_eq_true_eq.mp hc
              exact updateLEnvInterval_nat h idx _ (fun r hr =>
                Interval.refineGe_sound hr (Int.ofNat_le.mpr hle))
      | none => exact ⟨envL, rfl, h⟩
    | none => exact ⟨envL, rfl, h⟩

theorem refineIntCmp_sound {envA envQ envL envF} (h : EnvRel envA envQ envL)
    (kind : Nat) (truth : Bool) (a b : AExpr .int)
    (hc : (if kind == 0 then (a.interp envA envF == b.interp envA envF)
           else if kind == 1 then decide (a.interp envA envF < b.interp envA envF)
           else decide (a.interp envA envF ≤ b.interp envA envF)) = truth) :
    ∃ envL', refineIntCmp envL kind truth a b = some envL' ∧ EnvRel envA envQ envL' := by
  unfold refineIntCmp
  cases ha : asIntVar? a with
  | some idx =>
    cases hb : asIntLit? b with
    | some k =>
      rw [asIntVar_interp ha, asIntLit_interp hb] at hc
      dsimp only
      by_cases h0 : kind == 0
      · simp only [h0, ↓reduceIte] at hc ⊢
        cases truth
        · have hne : lookupAVar envA idx .int ≠ k := fun heq => by simp [heq] at hc
          exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineNe_sound hr hne)
        · have heq : lookupAVar envA idx .int = k := beq_iff_eq.mp hc
          exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineEq_sound hr heq)
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        by_cases h1 : kind == 1
        · simp only [h1, ↓reduceIte] at hc ⊢
          cases truth
          · have hnot : ¬ (lookupAVar envA idx .int < k) := decide_eq_false_iff_not.mp hc
            exact updateLEnvInterval_int h idx _ (fun r hr =>
              Interval.refineGe_sound hr (Int.not_lt.mp hnot))
          · have hlt : lookupAVar envA idx .int < k := decide_eq_true_eq.mp hc
            exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineLt_sound hr hlt)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          cases truth
          · have hnot : ¬ (lookupAVar envA idx .int ≤ k) := decide_eq_false_iff_not.mp hc
            exact updateLEnvInterval_int h idx _ (fun r hr =>
              Interval.refineGt_sound hr (Int.not_le.mp hnot))
          · have hle : lookupAVar envA idx .int ≤ k := decide_eq_true_eq.mp hc
            exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineLe_sound hr hle)
    | none =>
      have hna : asIntLit? a = none := by cases a <;> simp [asIntVar?, asIntLit?] at ha ⊢
      exact ⟨envL, by simp [hna], h⟩
  | none =>
    cases ha2 : asIntLit? a with
    | some k =>
      cases hb2 : asIntVar? b with
      | some idx =>
        rw [asIntLit_interp ha2, asIntVar_interp hb2] at hc
        dsimp only
        by_cases h0 : kind == 0
        · simp only [h0, ↓reduceIte] at hc ⊢
          cases truth
          · have hne : lookupAVar envA idx .int ≠ k := fun heq => by simp [heq] at hc
            exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineNe_sound hr hne)
          · have heq : k = lookupAVar envA idx .int := beq_iff_eq.mp hc
            exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineEq_sound hr heq.symm)
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc ⊢
          by_cases h1 : kind == 1
          · simp only [h1, ↓reduceIte] at hc ⊢
            cases truth
            · have hnot : ¬ (k < lookupAVar envA idx .int) := decide_eq_false_iff_not.mp hc
              exact updateLEnvInterval_int h idx _ (fun r hr =>
                Interval.refineLe_sound hr (by omega))
            · have hlt : k < lookupAVar envA idx .int := decide_eq_true_eq.mp hc
              exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineGt_sound hr hlt)
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc ⊢
            cases truth
            · have hnot : ¬ (k ≤ lookupAVar envA idx .int) := decide_eq_false_iff_not.mp hc
              exact updateLEnvInterval_int h idx _ (fun r hr =>
                Interval.refineLt_sound hr (by omega))
            · have hle : k ≤ lookupAVar envA idx .int := decide_eq_true_eq.mp hc
              exact updateLEnvInterval_int h idx _ (fun r hr => Interval.refineGe_sound hr hle)
      | none => exact ⟨envL, rfl, h⟩
    | none => exact ⟨envL, rfl, h⟩

theorem refineLEnvAux_sound {t : AType} (c : AExpr t) :
    ∀ {envA envQ envL envF} (ht : t = .base .bool) (truth : Bool),
      EnvRel envA envQ envL →
      (((ht ▸ c).interp envA envF) != 0#1) = truth →
      ∃ envL', refineLEnvAux envL truth c = some envL' ∧ EnvRel envA envQ envL' := by
  induction c with
  | const b =>
    intro envA envQ envL envF ht truth h hc
    cases ht
    simp only [AExpr.interp] at hc
    exact ⟨envL, by change (if (b != 0#1) == truth then some envL else none) = _; simp [hc], h⟩
  | qUnop op c1 ih =>
    intro envA envQ envL envF ht truth h hc
    cases op with
    | not =>
      rename_i n
      have hn : n = 1 := by injection ht with h1; injection h1
      subst hn; cases ht
      simp only [AExpr.interp, QUnop.interp, bv1_not_ne_zero] at hc
      have hc1 : (c1.interp envA envF != 0#1) = !truth := by cases truth <;> simp_all
      exact ih rfl (!truth) h hc1
    | isZero | opp | resize _ | left | right | slice _ _ =>
      exact ⟨envL, rfl, h⟩
  | qBinop op c1 c2 ih1 ih2 =>
    intro envA envQ envL envF ht truth h hc
    cases op with
    | and =>
      rename_i n
      have hn : n = 1 := by injection ht with h1; injection h1
      subst hn; cases ht
      simp only [AExpr.interp, QBinop.interp, bv1_and_ne_zero] at hc
      cases truth with
      | false => exact ⟨envL, rfl, h⟩
      | true =>
        have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
        obtain ⟨env1, h1, hrel1⟩ := ih1 rfl true h hc1
        obtain ⟨env2, h2, hrel2⟩ := ih2 rfl true hrel1 hc2
        refine ⟨env2, ?_, hrel2⟩
        change (match refineLEnvAux envL true c1 with
                | some e1 => refineLEnvAux e1 true c2
                | none => none) = some env2
        rw [h1]; exact h2
    | or =>
      rename_i n
      have hn : n = 1 := by injection ht with h1; injection h1
      subst hn; cases ht
      simp only [AExpr.interp, QBinop.interp, bv1_or_ne_zero] at hc
      cases truth with
      | true => exact ⟨envL, rfl, h⟩
      | false =>
        have ⟨hc1, hc2⟩ := Bool.or_eq_false_iff.mp hc
        obtain ⟨env1, h1, hrel1⟩ := ih1 rfl false h hc1
        obtain ⟨env2, h2, hrel2⟩ := ih2 rfl false hrel1 hc2
        refine ⟨env2, ?_, hrel2⟩
        change (match refineLEnvAux envL false c1 with
                | some e1 => refineLEnvAux e1 false c2
                | none => none) = some env2
        rw [h1]; exact h2
    | add | sub | xor | slu | sru | srs | mul | eqBits | compare _ _ | mkPair | app =>
      exact ⟨envL, rfl, h⟩
  | natEq a b _ _ =>
    intro envA envQ envL envF ht truth h hc; cases ht
    simp only [AExpr.interp, ofBool_ne_zero] at hc
    exact refineNatCmp_sound h 0 truth a b (by simpa using hc)
  | natLt a b _ _ =>
    intro envA envQ envL envF ht truth h hc; cases ht
    simp only [AExpr.interp, ofBool_ne_zero] at hc
    exact refineNatCmp_sound h 1 truth a b (by simpa using hc)
  | natLe a b _ _ =>
    intro envA envQ envL envF ht truth h hc; cases ht
    simp only [AExpr.interp, ofBool_ne_zero] at hc
    exact refineNatCmp_sound h 2 truth a b (by simpa using hc)
  | intEq a b _ _ =>
    intro envA envQ envL envF ht truth h hc; cases ht
    simp only [AExpr.interp, ofBool_ne_zero] at hc
    exact refineIntCmp_sound h 0 truth a b (by simpa using hc)
  | intLt a b _ _ =>
    intro envA envQ envL envF ht truth h hc; cases ht
    simp only [AExpr.interp, ofBool_ne_zero] at hc
    exact refineIntCmp_sound h 1 truth a b (by simpa using hc)
  | intLe a b _ _ =>
    intro envA envQ envL envF ht truth h hc; cases ht
    simp only [AExpr.interp, ofBool_ne_zero] at hc
    exact refineIntCmp_sound h 2 truth a b (by simpa using hc)
  | natLit _ | intLit _ | var _ _ | toNat _ | toInt _ | natToInt _
  | ofNat _ _ | ofInt _ _ | fitU _ _ | fitS _ _ | clampU _ _ | clampS _ _
  | natAdd _ _ | natSub _ _ | natMul _ _ | natMin _ _ | natMax _ _
  | natDivPow2 _ _ | natModPow2 _ _ | natShlConst _ _
  | intAdd _ _ | intSub _ _ | intMul _ _ | intMin _ _ | intMax _ _
  | intNeg _ | intNatAbs _ | intEdivPow2 _ _ | intEmodPow2 _ _ | intShlConst _ _
  | get _ _ _ | getNat _ _ | shNat _ _ _ | ite _ _ _ | call _ _ =>
    intro envA envQ envL envF _ _ h _
    exact ⟨envL, rfl, h⟩

theorem refineLEnv_sound {envA envQ envL envF} (h : EnvRel envA envQ envL)
    (c : AExpr (.base .bool)) (truth : Bool)
    (hc : (c.interp envA envF != 0#1) = truth) :
    ∃ envL', refineLEnv envL c truth = some envL' ∧ EnvRel envA envQ envL' :=
  refineLEnvAux_sound c rfl truth h hc

/-! ## 4. Operator Lowering Soundness Lemmas -/

theorem lowerShlConstVal_sound {envQ envF} {maxW k : Nat} {d : Demand}
    {ml res : MathLowered} {v : Int}
    (hr : ml.rng.contains v) (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp v)
    (hok : lowerShlConstVal maxW k d ml = .ok res) :
    res.rng.contains (v * ((2 ^ k : Nat) : Int)) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (v * ((2 ^ k : Nat) : Int)) := by
  have hr' : (ml.rng.shlConst k).contains (v * ((2 ^ k : Nat) : Int)) :=
    Interval.contains_shlConst k hr
  unfold lowerShlConstVal at hok
  dsimp only at hok
  cases hc : (ml.rng.shlConst k).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    have hvc : v * ((2 ^ k : Nat) : Int) = c := isConst_eq hc hr'
    rw [hvc]; exact mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    by_cases hk0 : k = 0
    · subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok
      subst hok; simpa using And.intro hr hm
    · have hbeq : (k == 0) = false := beq_false_of_ne hk0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hok
      cases d with
      | mod m =>
        by_cases hkm : k < m
        · simp only [hkm, ↓reduceDIte] at hok
          cases hcm : coerceMod (m - k) ml with
          | error _ => simp [hcm] at hok
          | ok fe =>
            simp only [hcm, Except.ok.injEq] at hok; subst hok
            refine ⟨hr', ?_⟩
            have hfe := coerceMod_sound hm hcm
            have hsum : k + (m - k) = m := by omega
            rw [cast_flat_interp hsum]
            change (((fe.toPhoas envQ envF).interp ++
              0#k).cast (Nat.add_comm (m - k) k)).cast hsum = _
            rw [hfe, BitVec.cast_cast]
            exact app_zero_mod k m hkm v
        · simp only [hkm, ↓reduceDIte, Except.ok.injEq] at hok; subst hok
          refine ⟨hr', ?_⟩
          change 0#m = BitVec.ofInt m (v * ((2 ^ k : Nat) : Int))
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_zero, BitVec.toNat_ofInt]
          have hdiv : ((2 ^ m : Nat) : Int) ∣ v * ((2 ^ k : Nat) : Int) := by
            refine ⟨v * ((2 ^ (k - m) : Nat) : Int), ?_⟩
            have h1 : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← Nat.pow_add,
              Nat.add_sub_cancel' (by omega)]
            rw [h1, Int.natCast_mul, Int.mul_left_comm]
          rw [Int.emod_eq_zero_of_dvd hdiv]; rfl
      | exact =>
        by_cases hgt : k > maxW
        · simp [hgt] at hok
        · simp only [hgt, ↓reduceIte] at hok
          cases hcw : checkWidth maxW (ml.rng.shlConst k) with
          | error _ => simp [hcw] at hok
          | ok _ =>
            simp only [hcw] at hok
            rcases ml with ⟨r0, mode, expr⟩
            cases mode with
            | mod _ => simp at hok
            | exact w1 s1 =>
              by_cases hle : k + w1 ≤ maxW
              · simp only [hle, ↓reduceIte, Except.ok.injEq] at hok; subst hok
                refine ⟨hr', ?_⟩
                simp only [ValMode.ok] at hm ⊢
                change decodeBv (k + w1) s1 (((expr.toPhoas envQ envF).interp ++
                  0#k).cast (Nat.add_comm w1 k)) = _
                rw [app_zero_exact k w1 s1, hm]
              · simp [hle] at hok

theorem lowerAddSub_sound {envQ envF} {maxW : Nat} {isSub : Bool} {d : Demand}
    {a b res : MathLowered} {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerAddSub maxW isSub d a b = .ok res) :
    res.rng.contains (if isSub then va - vb else va + vb) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (if isSub then va - vb else va + vb) := by
  have hr : (if isSub then a.rng.intSub b.rng else a.rng.add b.rng).contains
            (if isSub then va - vb else va + vb) := by
    cases isSub
    · exact Interval.contains_add hra hrb
    · exact Interval.contains_intSub hra hrb
  unfold lowerAddSub at hok
  dsimp only at hok
  cases hc : (if isSub then a.rng.intSub b.rng else a.rng.add b.rng).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    rw [isConst_eq hc hr]; exact mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    cases d with
    | mod k =>
      cases hca : coerceMod k a with
      | error _ => simp [hca] at hok
      | ok fa =>
        cases hcb : coerceMod k b with
        | error _ => simp [hca, hcb] at hok
        | ok fb =>
          simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
          refine ⟨hr, ?_⟩
          have hfa := coerceMod_sound hma hca
          have hfb := coerceMod_sound hmb hcb
          cases isSub
          · change (fa.toPhoas envQ envF).interp + (fb.toPhoas envQ envF).interp =
            BitVec.ofInt k (va + vb)
            rw [hfa, hfb, ofInt_add_hom]
          · change (fa.toPhoas envQ envF).interp - (fb.toPhoas envQ envF).interp =
            BitVec.ofInt k (va - vb)
            rw [hfa, hfb, ofInt_sub_hom]
    | exact =>
      cases hcw : checkWidth maxW (if isSub then a.rng.intSub b.rng else a.rng.add b.rng) with
      | error _ => simp [hcw] at hok
      | ok _ =>
        simp only [hcw] at hok
        cases hca : coerceExact (if isSub then a.rng.intSub b.rng else a.rng.add b.rng).width a with
        | error _ => simp [hca] at hok
        | ok fa =>
          cases hcb : coerceExact (if isSub then a.rng.intSub b.rng
            else a.rng.add b.rng).width b with
          | error _ => simp [hca, hcb] at hok
          | ok fb =>
            simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
            refine ⟨hr, ?_⟩
            have hfa := coerceExact_sound hma hca
            have hfb := coerceExact_sound hmb hcb
            cases isSub
            · change decodeBv _ _ ((fa.toPhoas envQ envF).interp + (fb.toPhoas envQ envF).interp) =
              _
              rw [hfa, hfb, ofInt_add_hom]
              exact decodeBv_ofInt_interval hr
            · change decodeBv _ _ ((fa.toPhoas envQ envF).interp - (fb.toPhoas envQ envF).interp) =
              _
              rw [hfa, hfb, ofInt_sub_hom]
              exact decodeBv_ofInt_interval hr

theorem lowerMulGeneral_sound {envQ envF} {maxW : Nat} {d : Demand}
    {a b res : MathLowered} {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerMulGeneral maxW d a b = .ok res) :
    res.rng.contains (va * vb) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (va * vb) := by
  have hr : (a.rng.mul b.rng).contains (va * vb) := Interval.contains_mul hra hrb
  unfold lowerMulGeneral at hok
  dsimp only at hok
  cases d with
  | mod k =>
    cases hca : coerceMod k a with
    | error _ => simp [hca] at hok
    | ok fa =>
      cases hcb : coerceMod k b with
      | error _ => simp [hca, hcb] at hok
      | ok fb =>
        simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
        refine ⟨hr, ?_⟩
        change BitVec.ofNat k ((fa.toPhoas envQ envF).interp.toNat * (fb.toPhoas envQ
          envF).interp.toNat) = _
        rw [coerceMod_sound hma hca, coerceMod_sound hmb hcb, ofNat_mul_ofInt]
  | exact =>
    cases hcw : checkWidth maxW (a.rng.mul b.rng) with
    | error _ => simp [hcw] at hok
    | ok _ =>
      simp only [hcw] at hok
      cases hca : coerceExact (a.rng.mul b.rng).width a with
      | error _ => simp [hca] at hok
      | ok fa =>
        cases hcb : coerceExact (a.rng.mul b.rng).width b with
        | error _ => simp [hca, hcb] at hok
        | ok fb =>
          simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
          refine ⟨hr, ?_⟩
          change decodeBv _ _ (BitVec.ofNat _ ((fa.toPhoas envQ envF).interp.toNat * (fb.toPhoas
            envQ envF).interp.toNat)) = _
          rw [coerceExact_sound hma hca, coerceExact_sound hmb hcb, ofNat_mul_ofInt]
          exact decodeBv_ofInt_interval hr

theorem lowerMul_sound {envQ envF} {maxW : Nat} {d : Demand}
    {a b res : MathLowered} {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerMul maxW d a b = .ok res) :
    res.rng.contains (va * vb) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (va * vb) := by
  have hr : (a.rng.mul b.rng).contains (va * vb) := Interval.contains_mul hra hrb
  unfold lowerMul at hok
  dsimp only at hok
  cases hc : (a.rng.mul b.rng).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    rw [isConst_eq hc hr]; exact mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    cases hcb : b.rng.isConst? with
    | some cb =>
      simp only [hcb] at hok
      have hvb : vb = cb := isConst_eq hcb hrb
      subst hvb
      by_cases h0 : vb = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        simpa using mkConstMath_sound envQ envF 0 d
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h1 : vb = 1
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
          simpa using And.intro hra hma
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hpos : vb > 0
          · simp only [hpos, ↓reduceIte] at hok
            cases hp2 : exactPow2? vb.toNat with
            | some k =>
              simp only [hp2] at hok
              have hvbe : vb = ((2 ^ k : Nat) : Int) := by have := exactPow2_sound hp2; omega
              rw [hvbe]; exact lowerShlConstVal_sound hra hma hok
            | none => simp only [hp2] at hok; exact lowerMulGeneral_sound hra hma hrb hmb hok
          · simp only [hpos, ↓reduceIte] at hok; exact lowerMulGeneral_sound hra hma hrb hmb hok
    | none =>
      simp only [hcb] at hok
      cases hca : a.rng.isConst? with
      | some ca =>
        simp only [hca] at hok
        have hva : va = ca := isConst_eq hca hra
        subst hva
        by_cases h0 : va = 0
        · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
          simpa using mkConstMath_sound envQ envF 0 d
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases h1 : va = 1
          · subst h1; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            simpa using And.intro hrb hmb
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hok
            by_cases hpos : va > 0
            · simp only [hpos, ↓reduceIte] at hok
              cases hp2 : exactPow2? va.toNat with
              | some k =>
                simp only [hp2] at hok
                have hvae : va = ((2 ^ k : Nat) : Int) := by have := exactPow2_sound hp2; omega
                rw [hvae, Int.mul_comm]; exact lowerShlConstVal_sound hrb hmb hok
              | none => simp only [hp2] at hok; exact lowerMulGeneral_sound hra hma hrb hmb hok
            · simp only [hpos, ↓reduceIte] at hok; exact lowerMulGeneral_sound hra hma hrb hmb hok
      | none => simp only [hca] at hok; exact lowerMulGeneral_sound hra hma hrb hmb hok

theorem cmp_bv_eq {w : Nat} {s : Bool} {x y : BitVec w} {vx vy : Int}
    (hx : decodeBv w s x = vx) (hy : decodeBv w s y = vy) :
    (x == y) = (vx == vy) ∧
    (if s then x.slt y else x.ult y) = decide (vx < vy) ∧
    (if s then x.sle y else x.ule y) = decide (vx ≤ vy) := by
  cases s
  · simp only [decodeBv, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx, ← hy]
      by_cases h : x = y
      · subst h; simp
      · have hne : x.toNat ≠ y.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
        simp [beq_false_of_ne h, beq_false_of_ne (show (x.toNat : Int) ≠ (y.toNat : Int) by omega)]
    · rw [BitVec.ult_eq_decide, ← hx, ← hy]; simp
    · rw [BitVec.ule_eq_decide, ← hx, ← hy]; simp
  · simp only [decodeBv, ↓reduceIte] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx, ← hy]
      by_cases h : x = y
      · subst h; simp
      · have hne : x.toInt ≠ y.toInt := fun h' => h (BitVec.eq_of_toInt_eq h')
        simp [beq_false_of_ne h, beq_false_of_ne hne]
    · rw [BitVec.slt_eq_decide, ← hx, ← hy]
    · rw [BitVec.sle_eq_decide, ← hx, ← hy]

theorem lowerCmpGeneral_sound {envQ envF} {kind : Nat} {a b : MathLowered}
    {fe : FlatQExpr .bool} {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerCmpGeneral kind a b = .ok fe) :
    (fe.toPhoas envQ envF).interp =
      BitVec.ofBool (if kind == 0 then (va == vb) else if kind == 1 then decide (va < vb)
        else decide (va ≤ vb)) := by
  unfold lowerCmpGeneral at hok
  dsimp only at hok
  cases hca : coerceExact (a.rng.join b.rng).width a with
  | error _ => simp [hca] at hok
  | ok fa =>
    cases hcb : coerceExact (a.rng.join b.rng).width b with
    | error _ => simp [hca, hcb] at hok
    | ok fb =>
      simp only [hca, hcb] at hok
      have hda : decodeBv (a.rng.join b.rng).width (a.rng.join b.rng).isSigned (fa.toPhoas envQ
        envF).interp = va := by
        rw [coerceExact_sound hma hca]
        exact decodeBv_ofInt_interval (Interval.contains_join_left hra)
      have hdb : decodeBv (a.rng.join b.rng).width (a.rng.join b.rng).isSigned (fb.toPhoas envQ
        envF).interp = vb := by
        rw [coerceExact_sound hmb hcb]
        exact decodeBv_ofInt_interval (Interval.contains_join_right hrb)
      have ⟨heq, hlt, hle⟩ := cmp_bv_eq hda hdb
      by_cases h0 : kind == 0
      · simp only [h0, ↓reduceIte, Except.ok.injEq] at hok ⊢; subst hok
        change BitVec.ofBool ((fa.toPhoas envQ envF).interp == (fb.toPhoas envQ envF).interp) = _
        rw [heq]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases h1 : kind == 1
        · simp only [h1, ↓reduceIte, Except.ok.injEq] at hok ⊢; subst hok
          cases hs : (a.rng.join b.rng).isSigned <;> simp [hs] at hlt
          · change BitVec.ofBool ((fa.toPhoas envQ envF).interp.ult (fb.toPhoas envQ envF).interp) =
            _; rw [hlt]
          · change BitVec.ofBool ((fa.toPhoas envQ envF).interp.slt (fb.toPhoas envQ envF).interp) =
            _; rw [hlt]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok ⊢; subst hok
          cases hs : (a.rng.join b.rng).isSigned <;> simp [hs] at hle
          · change BitVec.ofBool ((fa.toPhoas envQ envF).interp.ule (fb.toPhoas envQ envF).interp) =
            _; rw [hle]
          · change BitVec.ofBool ((fa.toPhoas envQ envF).interp.sle (fb.toPhoas envQ envF).interp) =
            _; rw [hle]

theorem lowerCmp_sound {envQ envF} {kind : Nat} {a b : MathLowered} {fe : FlatQExpr .bool}
    {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerCmp kind a b = .ok fe) :
    (fe.toPhoas envQ envF).interp =
      BitVec.ofBool (if kind == 0 then (va == vb) else if kind == 1 then decide (va < vb)
        else decide (va ≤ vb)) := by
  have ha1 := hra.1; have ha2 := hra.2; have hb1 := hrb.1; have hb2 := hrb.2
  unfold lowerCmp at hok
  by_cases h0 : kind == 0
  · simp only [h0, ↓reduceIte] at hok ⊢
    by_cases hdisj : (decide (a.rng.hi < b.rng.lo) || decide (b.rng.hi < a.rng.lo)) = true
    · simp only [hdisj, ↓reduceIte, Except.ok.injEq] at hok; subst hok
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdisj
      have hne : va ≠ vb := by omega
      simp [beq_false_of_ne hne]; rfl
    · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hce : ((a.rng.lo == a.rng.hi) && (b.rng.lo == b.rng.hi) && (a.rng.lo == b.rng.lo)) =
        true
      · simp only [hce, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hce
        have heq : va = vb := by omega
        subst heq; simp; rfl
      · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hok
        simpa using lowerCmpGeneral_sound hra hma hrb hmb hok
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h1 : kind == 1
    · simp only [h1, ↓reduceIte] at hok ⊢
      by_cases hlt1 : a.rng.hi < b.rng.lo
      · simp only [hlt1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        have : va < vb := by omega
        simp [this]; rfl
      · simp only [hlt1, ↓reduceIte] at hok
        by_cases hge1 : a.rng.lo ≥ b.rng.hi
        · simp only [hge1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
          have : ¬ (va < vb) := by omega
          simp [this]; rfl
        · simp only [hge1, ↓reduceIte] at hok
          simpa using lowerCmpGeneral_sound hra hma hrb hmb hok
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hle1 : a.rng.hi ≤ b.rng.lo
      · simp only [hle1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        have : va ≤ vb := by omega
        simp [this]; rfl
      · simp only [hle1, ↓reduceIte] at hok
        by_cases hgt1 : a.rng.lo > b.rng.hi
        · simp only [hgt1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
          have : ¬ (va ≤ vb) := by omega
          simp [this]; rfl
        · simp only [hgt1, ↓reduceIte] at hok
          simpa using lowerCmpGeneral_sound hra hma hrb hmb hok

theorem lowerMinMaxGeneral_sound {envQ envF} {maxW : Nat} {isMax : Bool}
    {a b res : MathLowered} {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerMinMaxGeneral maxW isMax a b = .ok res) :
    res.rng.contains (if isMax then max va vb else min va vb) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (if isMax then max va vb else min va vb) := by
  have hr : (if isMax then a.rng.maxI b.rng else a.rng.minI b.rng).contains
            (if isMax then max va vb else min va vb) := by
    cases isMax
    · exact Interval.contains_min hra hrb
    · exact Interval.contains_max hra hrb
  unfold lowerMinMaxGeneral at hok
  dsimp only at hok
  cases hcw : checkWidth maxW (a.rng.join b.rng) with
  | error _ => simp [hcw] at hok
  | ok _ =>
    simp only [hcw] at hok
    cases hca : coerceExact (a.rng.join b.rng).width a with
    | error _ => simp [hca] at hok
    | ok fa =>
      cases hcb : coerceExact (a.rng.join b.rng).width b with
      | error _ => simp [hca, hcb] at hok
      | ok fb =>
        simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
        refine ⟨hr, ?_⟩
        have hda : decodeBv (a.rng.join b.rng).width (a.rng.join b.rng).isSigned (fa.toPhoas envQ
          envF).interp = va := by
          rw [coerceExact_sound hma hca]
          exact decodeBv_ofInt_interval (Interval.contains_join_left hra)
        have hdb : decodeBv (a.rng.join b.rng).width (a.rng.join b.rng).isSigned (fb.toPhoas envQ
          envF).interp = vb := by
          rw [coerceExact_sound hmb hcb]
          exact decodeBv_ofInt_interval (Interval.contains_join_right hrb)
        have ⟨_, _, hle1⟩ := cmp_bv_eq hda hdb
        have ⟨_, _, hle2⟩ := cmp_bv_eq hdb hda
        cases isMax
        · simp only [Bool.false_eq_true, ↓reduceIte, ValMode.ok]
          change decodeBv _ _
            (if ((QBinop.compare (a.rng.join b.rng).isSigned .le).interp
                   (fa.toPhoas envQ envF).interp (fb.toPhoas envQ envF).interp) != 0#1
             then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) = min va vb
          have hcmp : ((QBinop.compare (a.rng.join b.rng).isSigned .le).interp
              (fa.toPhoas envQ envF).interp (fb.toPhoas envQ envF).interp != 0#1) =
                decide (va ≤ vb) := by
            cases hs : (a.rng.join b.rng).isSigned <;> simp [hs] at hle1
            · simp [QBinop.interp, ofBool_ne_zero, hle1]
            · simp [QBinop.interp, ofBool_ne_zero, hle1]
          rw [hcmp]
          by_cases h : va ≤ vb
          · simp [h, hda]; omega
          · simp [h, hdb]; omega
        · simp only [↓reduceIte, ValMode.ok]
          change decodeBv _ _
            (if ((QBinop.compare (a.rng.join b.rng).isSigned .ge).interp
                   (fa.toPhoas envQ envF).interp (fb.toPhoas envQ envF).interp) != 0#1
             then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) = max va vb
          have hcmp : ((QBinop.compare (a.rng.join b.rng).isSigned .ge).interp
              (fa.toPhoas envQ envF).interp (fb.toPhoas envQ envF).interp != 0#1) =
                decide (vb ≤ va) := by
            cases hs : (a.rng.join b.rng).isSigned <;> simp [hs] at hle2
            · simp [QBinop.interp, ofBool_ne_zero, hle2]
            · simp [QBinop.interp, ofBool_ne_zero, hle2]
          rw [hcmp]
          by_cases h : vb ≤ va
          · simp [h, hda]; omega
          · simp [h, hdb]; omega

theorem lowerMinMax_sound {envQ envF} {maxW : Nat} {isMax : Bool}
    {a b res : MathLowered} {va vb : Int}
    (hra : a.rng.contains va) (hma : a.mode.ok (a.expr.toPhoas envQ envF).interp va)
    (hrb : b.rng.contains vb) (hmb : b.mode.ok (b.expr.toPhoas envQ envF).interp vb)
    (hok : lowerMinMax maxW isMax a b = .ok res) :
    res.rng.contains (if isMax then max va vb else min va vb) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (if isMax then max va vb else min va vb) := by
  have ha1 := hra.1; have ha2 := hra.2; have hb1 := hrb.1; have hb2 := hrb.2
  have hr : (if isMax then a.rng.maxI b.rng else a.rng.minI b.rng).contains
            (if isMax then max va vb else min va vb) := by
    cases isMax
    · exact Interval.contains_min hra hrb
    · exact Interval.contains_max hra hrb
  unfold lowerMinMax at hok
  dsimp only at hok
  cases hc : (if isMax then a.rng.maxI b.rng else a.rng.minI b.rng).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    rw [isConst_eq hc hr]; exact mkConstMath_sound envQ envF c .exact
  | none =>
    simp only [hc] at hok
    cases isMax
    · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases h1 : a.rng.hi ≤ b.rng.lo
      · simp only [h1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        have : min va vb = va := by omega
        rw [this]; exact ⟨hra, hma⟩
      · simp only [h1, ↓reduceIte] at hok
        by_cases h2 : b.rng.hi ≤ a.rng.lo
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at hok; subst hok
          have : min va vb = vb := by omega
          rw [this]; exact ⟨hrb, hmb⟩
        · simp only [h2, ↓reduceIte] at hok
          exact lowerMinMaxGeneral_sound hra hma hrb hmb hok
    · simp only [↓reduceIte] at hok ⊢
      by_cases h1 : a.rng.lo ≥ b.rng.hi
      · simp only [h1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        have : max va vb = va := by omega
        rw [this]; exact ⟨hra, hma⟩
      · simp only [h1, ↓reduceIte] at hok
        by_cases h2 : b.rng.lo ≥ a.rng.hi
        · simp only [h2, ↓reduceIte, Except.ok.injEq] at hok; subst hok
          have : max va vb = vb := by omega
          rw [this]; exact ⟨hrb, hmb⟩
        · simp only [h2, ↓reduceIte] at hok
          exact lowerMinMaxGeneral_sound hra hma hrb hmb hok

/-! ## 5. Shift & Width Helpers -/

theorem bv_shl_const {w k : Nat} (hk : k < w) (x : BitVec w) :
    (((x.extractLsb' 0 (w - k) ++ 0#k).cast (Nat.add_comm (w - k) k)).cast (by omega : k + (w - k) =
      w)) =
    x <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_zero, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.shiftLeft_eq, Nat.or_zero, BitVec.toNat_shiftLeft]
  have hpow : 2 ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← Nat.pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt hk)]
  rw [hpow, Nat.mul_mod_mul_right]

theorem bv_lshr_const {w k : Nat} (x : BitVec w) :
    x.extractLsb' k w = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  have hlt : x.toNat >>> k < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  exact Nat.mod_eq_of_lt hlt

theorem bv_ashr_const_lt {w k : Nat} (hk : k < w) (x : BitVec w) :
    (x.extractLsb' k (w - k)).signExtend w = x.sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h1 : i < w - k
  · simp [h1, show k + i < w by omega, hi]
  · simp only [h1, ↓reduceIte]
    have hmsb : (x.extractLsb' k (w - k)).msb = x.msb := by
      simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb',
        show w - k - 1 < w - k by omega, decide_true, Bool.true_and]
      have : k + (w - k - 1) = w - 1 := by omega
      rw [this]
    have h2 : ¬ (k + i < w) := by omega
    rw [hmsb]; simp [h2, hi]

theorem bv_ashr_const_ge {w k : Nat} (hw : 0 < w) (hk : w ≤ k) (x : BitVec w) :
    (x.extractLsb' (w - 1) 1).signExtend w = x.sshiftRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight]
  simp only [hi, decide_true, Bool.true_and]
  have h2 : ¬ (k + i < w) := by omega
  simp only [h2, ↓reduceIte]
  have hmsb : (x.extractLsb' (w - 1) 1).msb = x.msb := by
    simp [BitVec.msb_eq_getLsbD_last]
  by_cases hi0 : i < 1
  · have : i = 0 := by omega
    subst this; simp [BitVec.msb_eq_getLsbD_last, show ¬ (w ≤ 0) by omega]
  · simp [hi0, hmsb, hi]

theorem bv_shift_ge_eq {w s : Nat} (kind : AShiftKind) (hw : 0 < w) (hs : w ≤ s) (x : BitVec w) :
    kind.eval x s = match kind with
      | .ashr => (x.extractLsb' (w - 1) 1).signExtend w
      | _ => 0#w := by
  cases kind
  · simp only [AShiftKind.eval]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_shiftLeft, show ¬ (s ≤ i) by omega]
  · simp only [AShiftKind.eval]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    exact BitVec.getLsbD_of_ge x (s + i) (by omega)
  · exact (bv_ashr_const_ge hw hs x).symm

theorem nat_lt_pow_width {r : Interval} {n : Nat} (hr : r.contains (n : Int)) :
    n < 2 ^ r.width := by
  unfold Interval.width
  by_cases hneg : r.lo < 0
  · simp only [hneg, ↓reduceIte]
    have hb := in_signed_bounds_minSignedWidth hneg hr.1 hr.2
    have hpos := minSignedWidth_pos r.lo r.hi
    have h2 : 2 ^ (minSignedWidth r.lo r.hi - 1) ≤ 2 ^ minSignedWidth r.lo r.hi :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · simp only [hneg, ↓reduceIte]
    have hlt := lt_two_pow_minUnsignedWidth r.hi.toNat
    have := hr.2; have := r.hle; omega

theorem nat_lt_pow_max {w1 w2 n : Nat} (h : n < 2 ^ w1) : n < 2 ^ max w1 w2 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))

theorem decode_ofInt_nat_lt {w n : Nat} (h : n < 2 ^ w) :
    (BitVec.ofInt w (n : Int)).toNat = n := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem decodeBv_ofInt_signed_max {r : Interval} {w : Nat} {v : Int}
    (hlo : r.lo < 0) (hw : r.width ≤ w) (hv : r.contains v) :
    decodeBv w true (BitVec.ofInt w v) = v := by
  have hrw : r.width = minSignedWidth r.lo r.hi := by simp [Interval.width, hlo]
  have hb := in_signed_bounds_minSignedWidth hlo hv.1 hv.2
  have hpos := minSignedWidth_pos r.lo r.hi
  have hle : 2 ^ (minSignedWidth r.lo r.hi - 1) ≤ 2 ^ (w - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact decodeBv_ofInt_signed (by omega) (by omega) (by omega)

end

end LeanQbe.T.Examples.Quartz.Agate
