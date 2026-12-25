/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import ArchFloatHardwareEquiv.Core
public import Soundness.X86
public import X86Float.Theory.Env
public import X86Float.CmpPred

@[expose] public section

/-!
# ArchFloatHardwareEquiv.X64

Exact functional equality and WP (`↔`) corollaries between `X64Eval` / `X64ParamFloat` /
`X64DefaultFloat` and `X86Float` (`x86Policy`, `SSE`, `EnvOps`).
-/

namespace ArchFloatHardwareEquiv.X64

open IEEEFloat IEEEFloat.Spec IEEEFloat.RatPow IEEEFloat.Grid
open NondetFloatCore (Val Ideal)
open NondetFloatCore renaming Bits → CoreBits
open ArchFloatCore (zeroSign isTinyAfter isSqrtTinyAfter SqrtRoundsMode)
open SpecEval Soundness.Bridge Soundness.X86 X86Float

/-! ## 1. Configuration Translation & Policy / NaN Bridges -/

def toCfg (env : Env) : X64ParamFloat.Cfg := ⟨toMode env.mode, env.daz, env.ftz⟩

@[simp] theorem toCfg_default : toCfg Env.default = .default := rfl

def toPolicyCfg (rm : RoundingMode) : X64ParamFloat.Cfg := ⟨toMode rm, false, false⟩

@[simp] theorem toPolicyCfg_nearestEven : toPolicyCfg .nearestEven = .default := rfl

@[simp] theorem x86Policy_flushInput (f : Format) :
    (x86Policy.flushInput f).isSome = false := rfl

@[simp] theorem x86Policy_flushOutput (f : Format) :
    (x86Policy.flushOutput f).isSome = false := rfl

@[simp] theorem x86Policy_tininess : x86Policy.tininess = .afterRounding := rfl

@[simp] theorem x86Policy_fmaZeroInfQNaN : x86Policy.fmaZeroInfQNaN = false := rfl

@[simp] theorem x86IntIndefinite_eq (w : Nat) :
    X64ParamFloat.intIndefinite w = intIndefinite w := rfl

@[simp] theorem x86Policy_intInvalid {f : Format} (signed : Bool) (w : Nat) (a : Bits f) :
    (x86Policy.intInvalid signed w a).1 = X64ParamFloat.intIndefinite w := rfl

section PolicyBridges

variable {f : Format} [hf : f.IsWF]

theorem x86DefaultNaN_eq : X64ParamFloat.defaultNaN f.toCore = ofIEEE (NaN.default f) :=
  x86DefaultNaN_toCore

private theorem find?_ofIEEE (ops : List (Bits f)) :
    (ops.map ofIEEE).find? CoreBits.isNaN = (ops.find? Bits.isNaN).map ofIEEE := by
  rw [List.find?_map, show CoreBits.isNaN ∘ ofIEEE = Bits.isNaN from funext isNaN_toCore]

theorem x86PropagateNaN_eq (ops : List (Bits f)) :
    X64ParamFloat.propagateNaN (ops.map ofIEEE) =
      (NaN.propagate ops).map (fun r => ofIEEE r.1) := by
  unfold X64ParamFloat.propagateNaN NaN.propagate
  rw [find?_ofIEEE]
  cases ops.find? Bits.isNaN with
  | none => rfl
  | some _ => simp [NaN.quiet, quiet_toCore]

theorem x86NaN1_eq (a : Bits f) :
    X64ParamFloat.propagateNaN [ofIEEE a] =
      (x86Policy.nan.nan1 a).map (fun r => ofIEEE r.1) :=
  x86PropagateNaN_eq [a]

theorem x86NaN2_eq (a b : Bits f) :
    X64ParamFloat.propagateNaN [ofIEEE a, ofIEEE b] =
      (x86Policy.nan.nan2 a b).map (fun r => ofIEEE r.1) :=
  x86PropagateNaN_eq [a, b]

theorem x86NaN3_eq (x y z : Bits f) :
    X64ParamFloat.propagateNaN [ofIEEE x, ofIEEE y, ofIEEE z] =
      (x86Policy.nan.nan3 x y z).map (fun r => ofIEEE r.1) :=
  x86PropagateNaN_eq [x, y, z]

omit f hf in
theorem x86ConvertNaN_eq {src dst : Format} [src.IsWF] [dst.IsWF] (a : Bits src) :
    ArchFloatCore.Bits.convertNaN src.toCore dst.toCore (ofIEEE a) =
      ofIEEE (x86Policy.nan.convert src dst a).1 :=
  convertNaN_toCore a

/-! ### Private Helpers -/

private theorem ofIEEE_eq {g : Format} [g.IsWF] {a b : Bits g} {x}
    (h1 : x = ofIEEE a) (h2 : ofIEEE b = x) : a = b :=
  congrArg CoreBits.raw (h1.symm.trans h2.symm)

omit hf in
private theorem fin_rat_sign {s : Bool} {be m} :
    if s then (Value.finite s be m : Value f).rat ≤ 0
    else 0 ≤ (Value.finite s be m : Value f).rat := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a := (Value.finite s be m : Value f).sig))
    (Rat.le_of_lt (two_zpow_pos (Value.finite s be m : Value f).qexp))
  cases s <;> simp only [Value.rat, Value.toRat?_finite, Option.getD_some, Value.signRat,
    Bool.false_eq_true, ↓reduceIte, Rat.one_mul] <;> grind

omit hf in
private theorem fin_pos_of_ne {be m} (h : (Value.finite false be m : Value f).rat ≠ 0) :
    0 < (Value.finite false be m : Value f).rat := by
  have := fin_rat_sign (f := f) (s := false) (be := be) (m := m)
  grind

omit hf in
private theorem fin_isZero_eq {s : Bool} {be m} :
    (Value.finite s be m : Value f).isZero =
      decide ((Value.finite s be m : Value f).rat = 0) := by
  simp only [Value.isZero, Value.cls, Value.rat, Value.toRat?_finite, Option.getD_some]
  by_cases h : be = 0 ∧ m = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [Value.sig]
  · have hs : 0 < (Value.finite s be m : Value f).sig := by
      cases be with
      | zero =>
        simp [Value.sig] at h ⊢
        omega
      | succ _ =>
        simp [Value.sig]
        exact Nat.add_pos_left (Nat.two_pow_pos _) _
    have := Rat.mul_pos (Rat.natCast_pos.mpr hs)
      (two_zpow_pos (Value.finite s be m : Value f).qexp)
    cases be <;> cases m <;> cases s <;> simp [Value.signRat] at h ⊢ <;> grind

private theorem sameSign_zero {s : Bool} {x y : Rat}
    (hx : if s then x ≤ 0 else 0 ≤ x) (hy : if s then y ≤ 0 else 0 ≤ y) (h0 : x + y = 0) :
    x = 0 ∧ y = 0 := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx hy <;> grind

private theorem mul_sign {sa sb : Bool} {x y : Rat}
    (hx : if sa then x ≤ 0 else 0 ≤ x) (hy : if sb then y ≤ 0 else 0 ≤ y) :
    if sa ^^ sb then x * y ≤ 0 else 0 ≤ x * y := by
  have := Rat.mul_nonneg (a := if sa then -x else x) (b := if sb then -y else y)
    (by cases sa <;> simp_all <;> grind) (by cases sb <;> simp_all <;> grind)
  cases sa <;> cases sb <;> simp_all <;> grind

omit hf in
private theorem inf_isZero {s} : (Value.inf s : Value f).isZero = false := rfl

omit hf in
private theorem sumZeroSign_eq (rm) {sa sb ba ma bb mb}
    (h0 : (Value.finite sa ba ma : Value f).rat + (Value.finite sb bb mb : Value f).rat = 0) :
    Spec.sumZeroSign f rm (.finite sa ba ma) (.finite sb bb mb) =
      zeroSign (toMode rm) (if sa = sb then some sb else none) := by
  unfold Spec.sumZeroSign
  by_cases hs : sa = sb
  · subst hs
    obtain ⟨hx, hy⟩ := sameSign_zero fin_rat_sign fin_rat_sign h0
    simp [fin_isZero_eq, hx, hy, Value.sign, zeroSign]
  · simp [hs, Value.sign, zeroSign, toMode_eq_rdn_iff]

private theorem policy_fin_eq (rm q zs ozs) (hz : q = 0 → zs = zeroSign (toMode rm) ozs) :
    ofIEEE (x86Policy.finite f rm q zs).1 =
      roundsWithFlushEval f.toCore (toMode rm) false false q ozs := by
  have h1 : (x86Policy.finite f rm q zs).1 =
      (x86Policy.finite f rm q (zeroSign (toMode rm) ozs)).1 := by
    by_cases hq : q = 0
    · rw [hz hq]
    · simp [Policy.finite, hq]
  rw [h1]
  exact policy_finite_eq_roundsWithFlushEval x86Policy rm q ozs

omit hf in
private theorem fin_neg_rat {s : Bool} {be m} :
    (Value.finite (!s) be m : Value f).rat = -(Value.finite s be m : Value f).rat := by
  cases s <;>
    simp [Value.rat, Value.toRat?_finite, Value.sig, Value.qexp, Value.signRat] <;> grind

private theorem val_neg {g : Format} [g.IsWF] (a : Bits g) :
    (ofIEEE a).neg.val = match (ofIEEE a).val with
      | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q) := by
  rw [neg_toCore]
  cases hd : decode a with
  | nan _ _ =>
    simp [val_nan, Bits.isNaN, RoundInterval.decode_neg, hd, Value.isNaN, Value.negate]
  | inf _ =>
    rw [val_inf hd, val_inf (by rw [RoundInterval.decode_neg, hd]; rfl)]
  | finite _ _ _ =>
    rw [val_toCore_finite a hd, val_toCore_finite _ (by rw [RoundInterval.decode_neg, hd]; rfl),
      fin_neg_rat]

private theorem val_neg_widen (a : Bits f) :
    letI := format_wide_isWF f
    (ofIEEE (EnvOps.widen a)).neg.val = (ofIEEE a).neg.val := by
  letI := format_wide_isWF f
  rw [val_neg, val_widen, ← val_neg]

private theorem zero_of_isZero {a : Bits f} {s be m}
    (hd : decode a = .finite s be m) (hz : (Value.finite s be m : Value f).isZero = true) :
    a = Spec.zero f s := by
  cases be <;> cases m <;> simp [Value.isZero, Value.cls] at hz
  exact decode_injective (hd.trans (Spec.decode_zero hf.wf s).symm)

private theorem bne_eq_xor (a b : Bool) : (a != b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

private theorem isNaN_of_isQNaN {g : Format} [g.IsWF] {x : Bits g} (h : x.isQNaN = true) :
    x.isNaN = true := by
  rw [← isNaN_toCore]
  exact (Bool.and_eq_true_iff.mp ((isQNaN_toCore x).trans h)).1

omit hf in
private def noNaN : List (Bits f) → Prop
  | [] => True
  | a :: r => a.isNaN = false ∧ noNaN r

private theorem withNaN_pol (ops : List (Bits f)) (k m) (hk : noNaN ops → k = ofIEEE m.1) :
    X64Eval.withNaN (ops.map ofIEEE) k =
      ofIEEE (match NaN.propagate ops with | some r => r | none => m).1 := by
  unfold X64Eval.withNaN
  rw [x86PropagateNaN_eq]
  cases hnan : NaN.propagate ops with
  | some _ => rfl
  | none =>
    apply hk
    unfold NaN.propagate at hnan
    cases hfnd : ops.find? Bits.isNaN with
    | some _ => simp [hfnd] at hnan
    | none =>
      have h := fun x hx => Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfnd x hx)
      clear hnan hfnd hk
      induction ops with
      | nil => trivial
      | cons a _ ih => exact ⟨h a (by simp), ih fun x hx => h x (by simp [hx])⟩

/-! ## 2. Exact Functional Equality for `X86Float.x86Policy` & `X86Float.SSE` -/

section PolicyProofs
open Lean (mkIdent)

local macro "pol_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp_all [noNaN, Bits.isNaN, Value.isNaN, X64Eval.realize, realizeModeEval,
    inf_toCore, x86DefaultNaN_eq, NaN.invalid, $ls,*])

local macro "pol_prep" op:ident "[" xs:ident,* "]" : tactic => do
  let xs := xs.getElems
  let xOp := mkIdent (`X64Eval ++ op.getId)
  let sEq := mkIdent (`SSE ++ .mkSimple (op.getId.toString ++ "_eq_cases"))
  let rws ← xs.mapM fun x => `(tactic| rw [val_decode $x])
  `(tactic| (
    unfold $xOp:ident
    simp only [toPolicyCfg, bits_flush_false, $sEq:ident]
    refine withNaN_pol [$xs,*] _ _ fun _ => ?_
    try rw [val_neg]
    $[$rws:tactic]*))

variable (rm : RoundingMode)

section BinPolicy
variable (a b : Bits f)

theorem policy_add_eq :
    X64Eval.add (toPolicyCfg rm) (ofIEEE a) (ofIEEE b) =
      ofIEEE (Spec.add x86Policy f rm a b).1 := by
  pol_prep add [a, b]
  cases hda : decode a <;> cases hdb : decode b <;> pol_simp [Val.add]
  · exact (policy_fin_eq (f := f) rm _ _ _ (sumZeroSign_eq rm)).symm
  · rename_i sa sb
    by_cases hs : sa = sb <;> simp [hs]

theorem policy_sub_eq :
    X64Eval.sub (toPolicyCfg rm) (ofIEEE a) (ofIEEE b) =
      ofIEEE (Spec.sub x86Policy f rm a b).1 := by
  pol_prep sub [a, b]
  cases hda : decode a <;> cases hdb : decode b <;> pol_simp [Val.add]
  · rename_i sa ba ma sb bb mb
    rw [show (Value.finite sa ba ma : Value f).rat + -(Value.finite sb bb mb : Value f).rat =
        (Value.finite sa ba ma : Value f).rat - (Value.finite sb bb mb : Value f).rat by grind]
    exact (policy_fin_eq (f := f) rm _ _ _ fun h0 =>
      sumZeroSign_eq rm (by rw [fin_neg_rat]; grind)).symm
  · cases ‹Bool› <;> cases ‹Bool› <;> simp

theorem policy_mul_eq :
    X64Eval.mul (toPolicyCfg rm) (ofIEEE a) (ofIEEE b) =
      ofIEEE (Spec.mul x86Policy f rm a b).1 := by
  pol_prep mul [a, b]
  rw [← Ref.decode_sign (a := a), ← Ref.decode_sign (a := b)]
  cases hda : decode a <;> cases hdb : decode b <;>
    pol_simp [inf_isZero, fin_isZero_eq, Value.sign, bne_eq_xor, Val.mul, Val.exact]
  · exact (policy_fin_eq (f := f) rm _ _ _ fun _ => rfl).symm
  · rw [← hda]
    by_cases hz : (decode a).rat = 0 <;> simp [hz, Bool.xor_comm]
  · rw [← hdb]
    by_cases hz : (decode b).rat = 0 <;> simp [hz]

theorem policy_div_eq :
    X64Eval.div (toPolicyCfg rm) (ofIEEE a) (ofIEEE b) =
      ofIEEE (Spec.div x86Policy f rm a b).1 := by
  pol_prep div [a, b]
  rw [← Ref.decode_sign (a := a), ← Ref.decode_sign (a := b)]
  cases hda : decode a <;> cases hdb : decode b <;>
    pol_simp [Value.sign, fin_isZero_eq, bne_eq_xor, Val.div, Val.exact]
  · rw [← hda, ← hdb]
    by_cases hzb : (decode b).rat = 0
    · by_cases hza : (decode a).rat = 0 <;> simp [hzb, hza]
    · simp only [hzb, ↓reduceIte]
      exact (policy_fin_eq (f := f) rm _ _ _ fun _ => rfl).symm
  · simp only [roundsWithFlushEval, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (zero_eq_roundsModeEval rm _).symm

end BinPolicy

theorem policy_sqrt_eq (a : Bits f) :
    X64Eval.sqrt (toPolicyCfg rm) (ofIEEE a) = ofIEEE (Spec.sqrt x86Policy f rm a).1 := by
  pol_prep sqrt [a]
  cases hda : decode a <;> pol_simp [fin_isZero_eq, Value.sign, Val.sqrt]
  · rename_i s be m
    by_cases hz : (Value.finite s be m : Value f).rat = 0
    · simp only [hz, ↓reduceIte, roundsWithFlushEval, Bool.false_and, Bool.false_eq_true]
      rw [zero_of_isZero hda (by simp [fin_isZero_eq, hz])]
      exact (zero_eq_roundsModeEval rm (some s)).symm
    · cases s
      · have h := sqrtPosP_eq_sqrtRoundsWithFlushEval x86Policy rm (hda ▸ fin_pos_of_ne hz)
        simp only [x86Policy_flushOutput, x86Policy_tininess, hda] at h
        simp only [hz, ↓reduceIte]
        exact h.symm
      · simp [hz]
  · cases ‹Bool› <;> simp

theorem policy_fma_eq (x y z : Bits f) :
    X64Eval.fma (toPolicyCfg rm) (ofIEEE x) (ofIEEE y) (ofIEEE z) =
      ofIEEE (Spec.fma x86Policy f rm x y z).1 := by
  pol_prep fma [x, y, z]
  cases hdx : decode x <;> cases hdy : decode y <;> cases hdz : decode z <;>
    pol_simp [Value.isInf, inf_isZero, fin_isZero_eq, Value.sign, bne_eq_xor, Val.mul, Val.add]
  · rename_i sx _ _ sy _ _ sz _ _
    exact (policy_fin_eq (f := f) rm _ _ _ fun h0 => by
      by_cases hs : (sx ^^ sy) = sz
      · rw [← hs] at h0 ⊢
        obtain ⟨hp, hz⟩ := sameSign_zero (mul_sign fin_rat_sign fin_rat_sign) fin_rat_sign h0
        simp [hp, hz, zeroSign]
      · simp [hs, zeroSign, toMode_eq_rdn_iff]).symm
  all_goals try (first
    | (rw [← hdx]; by_cases h : (decode x).rat = 0)
    | (rw [← hdy]; by_cases h : (decode y).rat = 0))
  all_goals
    (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> simp_all

theorem policy_ofInt_eq (n : Int) :
    X64Eval.ofInt (f := f.toCore) (toPolicyCfg rm) n =
      ofIEEE (Spec.ofInt x86Policy f rm n).1 := by
  unfold X64Eval.ofInt X64Eval.ofRat X64Eval.realize
  simp only [toPolicyCfg, realizeModeEval, SSE.ofInt_eq_finite]
  exact (policy_fin_eq rm n false (some false) fun _ => rfl).symm

private theorem compare_eq (cfg env) (hd : cfg.daz = env.daz) (signaling) (a b : Bits f) :
    X64Eval.compare cfg (ofIEEE a) (ofIEEE b) =
      (Spec.compare x86Policy f signaling (EnvOps.daz env a) (EnvOps.daz env b)).1.toOrdering := by
  unfold X64Eval.compare Spec.compare Policy.unpack2
  simp [hd, x86Policy, ← daz_eq_flush, val_cmp_eq_cmp]

theorem policy_compare_eq (signaling : Bool) (a b : Bits f) :
    X64Eval.compare (toPolicyCfg rm) (ofIEEE a) (ofIEEE b) =
      (Spec.compare x86Policy f signaling a b).1.toOrdering :=
  compare_eq (toPolicyCfg rm) .default rfl signaling a b

theorem policy_cmpPred_eq (p : CmpPred) (a b : Bits f) :
    X64Eval.cmpPred (toPolicyCfg rm) (cmpPredToCore p) (ofIEEE a) (ofIEEE b) =
      CmpPred.spec x86Policy f p a b := by
  unfold X64Eval.cmpPred
  rw [policy_compare_eq rm false a b, CmpPred.spec_eq_holds,
    CmpPred.rel_of_noFlush x86Policy f rfl]
  exact cmpPred_holds_eq p (Spec.cmp f a b)

theorem policy_toInt_eq (w : Nat) (a : Bits f) :
    X64Eval.toInt (toPolicyCfg rm) w (ofIEEE a) = (Spec.toInt x86Policy f rm true w a).1 := by
  by_cases hw : w = 0
  · subst hw
    apply BitVec.eq_of_toNat_eq
    omega
  · simpa [X64Eval.toInt, toPolicyCfg, x86Policy, x86IntIndefinite_eq] using
      (toInt_eq_toIntCoreEval x86Policy rm true (fun _ => hw) a).symm

theorem policy_toIntTrunc_eq (w : Nat) (a : Bits f) :
    X64Eval.toIntTrunc (toPolicyCfg rm) w (ofIEEE a) =
      (Spec.toInt x86Policy f .towardZero true w a).1 := by
  simpa [X64Eval.toIntTrunc, X64Eval.toInt, toPolicyCfg, toMode] using
    policy_toInt_eq .towardZero w a

end PolicyProofs

omit f hf in
theorem policy_convert_eq {src dst : Format} [src.IsWF] [dst.IsWF]
    (rm : RoundingMode) (a : Bits src) :
    X64Eval.convert (toPolicyCfg rm) (ofIEEE a) =
      ofIEEE (Spec.convert x86Policy rm src dst a).1 := by
  unfold X64Eval.convert X64Eval.convertWith
  simp only [toPolicyCfg, bits_flush_false, isNaN_toCore, SSE.convert_eq_cases, val_decode]
  cases hda : decode a <;>
    simp [Bits.isNaN, hda, Value.isNaN, convertNaN_toCore, Val.exact,
      realizeModeEval, inf_toCore, Spec.inf, Value.sign]
  exact (policy_fin_eq (f := dst) rm _ _ _ fun _ => rfl).symm

theorem copysign_eq (x y : Bits f) :
    X64Eval.copysign (ofIEEE x) (ofIEEE y) = ofIEEE (C.copysign x y) :=
  copysign_toCore x y

/-! ## 3. Exact Functional Equality for `X86Float.EnvOps` (All 65,536 MXCSR States) -/

omit hf in
theorem rounded_ok_eq {w : Format} {env : Env}
    {narrow : Bits f × Flags} {wide : Bits w × Flags} {res fl}
    (hok : EnvOps.rounded env narrow wide = .ok res fl) :
    res = if env.ftz && EnvOps.tinyWide f wide.1 then Spec.zero f narrow.1.sign else narrow.1 := by
  rcases narrow with ⟨_, _⟩
  unfold EnvOps.rounded at hok
  dsimp only at hok
  repeat (split at hok; · cases hok)
  split at hok <;> (split at hok; · cases hok) <;> (cases hok; simp_all [Spec.zero])

omit hf in
theorem rounded_allMasked_isOk {w : Format} {env : Env}
    (hm : env.masks = ⟨true, true, true, true, true, true⟩)
    (narrow : Bits f × Flags) (wide : Bits w × Flags) :
    ∃ r fl, EnvOps.rounded env narrow wide = .ok r fl := by
  unfold EnvOps.rounded EnvOps.preFault
  simp only [hm, Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split <;> exact ⟨_, _, rfl⟩

theorem unrounded_allMasked_eq {α : Type} {env : Env}
    (hm : env.masks = ⟨true, true, true, true, true, true⟩) (p : α × Flags) :
    EnvOps.unrounded env p = .ok p.1 p.2 := by
  simp [EnvOps.unrounded, EnvOps.preFault, hm]

omit hf in
private theorem tinyWide_nan {w} {r : Bits w} (h : r.isNaN = true) :
    EnvOps.tinyWide f r = false := by
  unfold EnvOps.tinyWide
  cases hd : decode r <;> simp [Bits.isNaN, hd, Value.isNaN, Value.toRat?] at h ⊢

private theorem isNaN_widen (a : Bits f) : (EnvOps.widen a).isNaN = a.isNaN := by
  letI := format_wide_isWF f
  rw [Bool.eq_iff_iff, ← isNaN_toCore, ← isNaN_toCore, bits_isNaN_iff_val_eq_nan,
    bits_isNaN_iff_val_eq_nan, val_widen]

private theorem rat_widen (a : Bits f) : (decode (EnvOps.widen a)).rat = (decode a).rat := by
  letI := format_wide_isWF f
  have hv := val_widen a
  rw [val_decode, val_decode] at hv
  cases hdw : decode (EnvOps.widen a) <;> cases hda : decode a <;>
    rw [hdw, hda] at hv <;> simp [Value.rat, Value.toRat?] at hv ⊢
  exact hv.2

omit hf in
private theorem rounded_wide_nan {w} {env : Env} {narrow : Bits f × Flags}
    {wide : Bits w × Flags} {res fl}
    (hok : EnvOps.rounded env narrow wide = .ok res fl) (hnan : wide.1.isNaN = true) :
    res = narrow.1 := by
  rw [rounded_ok_eq hok, tinyWide_nan hnan]
  simp

private theorem sqrtPos_sign (rm) {a : Bits f} (hpos : 0 < (decode a).rat) :
    (Spec.sqrtPosWith .afterRounding f rm (decode a).rat).1.sign = false := by
  have h := sqrtPosWith_sqrtRoundsMode .afterRounding rm hpos
  cases hv : (ofIEEE (Spec.sqrtPosWith .afterRounding f rm (decode a).rat).1).val with
  | fin s _ =>
    cases s with
    | false => rw [← sign_toCore, bits_val_sign_eq hv]
    | true => simp [SqrtRoundsMode, hv] at h
  | _ => simp [SqrtRoundsMode, hv] at h

private theorem wide_emin_le (g : Format) [hg : g.IsWF] :
    g.wide.emin ≤ 2 * (g.emin - g.fracBits) ∧ g.wide.emin ≤ g.emin - g.fracBits ∧
    g.wide.emin ≤ g.emin - g.fracBits - g.emax - 1 := by
  have := hg.wf.1
  have := hg.wf.2
  have := emin_nonpos (f := g)
  have hL := Nat.pow_le_pow_right (n := 2) (by decide)
    (show 1 ≤ Nat.log2 g.p by rw [Nat.le_log2 (by lia)]; lia)
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ g.e - 1 by lia)
  have := (Nat.log2_lt (by lia : g.p ≠ 0)).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ] at this
  have : g.wide.bias + 1 = 4 * 2 ^ (g.e - 1) * 2 ^ Nat.log2 g.p := by
    unfold Format.bias Format.wide
    rw [Nat.sub_add_cancel Nat.one_le_two_pow,
      show g.e + 2 + Nat.log2 g.p - 1 = (g.e - 1) + 2 + Nat.log2 g.p by lia,
      Nat.pow_add, Nat.pow_add]
    lia
  have : g.bias + 1 = 2 ^ (g.e - 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have := Nat.mul_le_mul_left (2 * 2 ^ (g.e - 1)) hL
  have := Nat.mul_le_mul_right (2 ^ Nat.log2 g.p) (show 4 ≤ 2 * 2 ^ (g.e - 1) by lia)
  unfold Format.emin Format.emax Format.fracBits
  lia

private theorem convWide_emin_le (src dst : Format) [src.IsWF] [dst.IsWF] :
    (Format.convWide src dst).emin ≤ src.emin - src.fracBits := by
  have := (wide_emin_le src).2.1
  have : src.wide.e ≤ (Format.convWide src dst).e := by unfold Format.convWide; lia
  have := Nat.pow_le_pow_right (n := 2) (by decide)
    (show src.wide.e - 1 ≤ (Format.convWide src dst).e - 1 by lia)
  unfold Format.emin Format.bias at *
  lia

private theorem val_fin_grid {g : Format} [g.IsWF] {a : Bits g} {s q}
    (hv : (ofIEEE a).val = .fin s q) :
    ∃ k : Int, q = (k : Rat) * (2 : Rat) ^ (g.emin - g.fracBits) := by
  rw [val_decode] at hv
  cases hd : decode a <;> rw [hd] at hv <;> cases hv
  rename_i be m
  let e := g.emin - (g.fracBits : Int)
  have hle : e ≤ (Value.finite s be m : Value g).qexp := by unfold e Value.qexp Format.emin; lia
  let sig : Int := ((Value.finite s be m : Value g).sig *
    2 ^ ((Value.finite s be m : Value g).qexp - e).toNat : Nat)
  refine ⟨if s then -sig else sig, ?_⟩
  simp only [Value.rat, Value.toRat?_finite, Option.getD_some]
  rw [pow_shift e _ hle]
  cases s <;> simp [Value.signRat, sig, Rat.intCast_natCast, e] <;> grind

private theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  have h1 : ∀ a b : Rat, 0 ≤ a → (a * b).abs = a * b.abs := fun a b ha => by
    rcases Rat.le_total (a := 0) (b := b) with hb | hb
    · rw [Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (Rat.mul_nonneg ha hb)]
    · have := Rat.mul_nonneg ha (show 0 ≤ -b by grind)
      rw [Rat.abs_of_nonpos hb, Rat.abs_of_nonpos (by grind)]
      grind
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · rw [Rat.abs_of_nonneg hx, h1 x y hx]
  · rw [Rat.abs_of_nonpos hx, show x * y = -((-x) * y) by grind, Rat.abs_neg,
      h1 (-x) y (by grind)]

private theorem zpow_abs_ge {k E : Int} (hne : (k : Rat) * (2 : Rat) ^ E ≠ 0) :
    (2 : Rat) ^ E ≤ ((k : Rat) * (2 : Rat) ^ E).abs := by
  have hp := two_zpow_pos E
  have hk : (1 : Rat) ≤ (k : Rat).abs := by
    have : k ≠ 0 := fun h => by subst h; simp at hne
    rcases Int.le_total 0 k with h | h
    · rw [Rat.abs_of_nonneg (by exact_mod_cast h)]
      exact_mod_cast (by lia : (1 : Int) ≤ k)
    · rw [Rat.abs_of_nonpos (by exact_mod_cast h)]
      exact_mod_cast (by lia : (1 : Int) ≤ -k)
  rw [rat_abs_mul, Rat.abs_of_nonneg (Rat.le_of_lt hp)]
  simpa using Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt hp)

private theorem zpow_le_abs {wE E k : Int} {q : Rat}
    (hle : wE ≤ E) (heq : q = (k : Rat) * (2 : Rat) ^ E) (h0 : q ≠ 0) :
    (2 : Rat) ^ wE ≤ q.abs :=
  Rat.le_trans (two_zpow_le hle) (heq ▸ zpow_abs_ge (heq ▸ h0))

private def WideBound (f w : Format) : Ideal → Prop
  | .fin q _ => q ≠ 0 → (2 : Rat) ^ w.emin ≤ q.abs
  | .sqrt x => w.emin ≤ f.emin - f.fracBits ∧
      ∃ (a : Bits f) (aw : Bits w), 0 < x ∧ (decode a).rat = x ∧ (decode aw).rat = x
  | _ => True

private theorem rounded_realize {w : Format} [hw : w.IsWF]
    (hwp : w.p = f.p) (env ideal) {narrow wide res fl}
    (hok : EnvOps.rounded env narrow wide = .ok res fl)
    (hN : X64Eval.realize f.toCore (toPolicyCfg env.mode) ideal = ofIEEE narrow.1)
    (hW : X64Eval.realize w.toCore (toPolicyCfg env.mode) ideal = ofIEEE wide.1)
    (hb : WideBound f w ideal) :
    X64Eval.realize f.toCore (toCfg env) ideal = ofIEEE res := by
  rw [rounded_ok_eq hok]
  cases hftz : env.ftz
  · simpa [X64Eval.realize, toCfg, toPolicyCfg, hftz] using hN
  · simp only [X64Eval.realize, toCfg, toPolicyCfg, hftz, Bool.true_and] at hN hW ⊢
    cases ideal with
    | nan =>
      simp only [realizeModeEval, x86DefaultNaN_eq] at hN hW ⊢
      rw [tinyWide_nan (ofIEEE_eq hW rfl ▸
        isNaN_of_isQNaN (x86Policy_admissible (f := w)).defaultNaN_isQNaN)]
      simpa using hN
    | inf s =>
      simp only [realizeModeEval, inf_toCore] at hN hW ⊢
      have : EnvOps.tinyWide f wide.1 = false := by
        rw [ofIEEE_eq hW rfl, EnvOps.tinyWide, Spec.inf,
          decode_encode (v := Value.inf s) trivial]
        rfl
      simpa [this] using hN
    | fin q zs =>
      simp only [realizeModeEval, roundsWithFlushEval, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte] at hN hW ⊢
      by_cases hq : q = 0
      · subst hq
        have : EnvOps.tinyWide f wide.1 = false := by
          rw [ofIEEE_eq hW (zero_eq_roundsModeEval env.mode zs), EnvOps.tinyWide,
            Spec.decode_zero hw.wf]
          simp [Value.toRat?_finite, Value.sig]
        simpa [this, isTinyAfter] using hN
      · rw [ofIEEE_eq hW (roundBits_eq_roundsModeEval env.mode hq zs),
          tinyWide_roundBits_eq_isTinyAfter hwp env.mode hq (hb hq),
          show narrow.1.sign = decide (q < 0) by
            rw [ofIEEE_eq hN (roundBits_eq_roundsModeEval env.mode hq zs), roundBits_def,
              ← Ref.decode_sign, decode_encode (round_valid hf.wf env.mode q),
              round_sign hf.wf env.mode hq]]
        cases isTinyAfter f.toCore (toMode env.mode) q <;> simp [hN, zero_toCore]
    | sqrt _ =>
      obtain ⟨he_le, a, aw, hpos, rfl, haw⟩ := hb
      simp only [realizeModeEval, sqrtRoundsWithFlushEval, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte] at hN hW ⊢
      rw [ofIEEE_eq hW
          (haw ▸ sqrtPosWith_eq_sqrtRoundsModeEval .afterRounding env.mode (haw.symm ▸ hpos)),
        tinyWide_sqrtPosWith_eq_isSqrtTinyAfter hwp he_le env.mode hpos haw,
        show narrow.1.sign = false by
          rw [ofIEEE_eq hN (sqrtPosWith_eq_sqrtRoundsModeEval .afterRounding env.mode hpos)]
          exact sqrtPos_sign env.mode hpos]
      cases isSqrtTinyAfter f.toCore (toMode env.mode) (decode a).rat <;> simp [hN, zero_toCore]

private theorem rounded_withNaN (env) (ops : List (Bits f)) (ideal) {narrow wide res fl}
    (hok : EnvOps.rounded env narrow wide = .ok res fl)
    (hN : X64Eval.withNaN (ops.map ofIEEE) (X64Eval.realize f.toCore (toPolicyCfg env.mode) ideal) =
      ofIEEE narrow.1)
    (hW : letI := format_wide_isWF f
      X64Eval.withNaN ((ops.map EnvOps.widen).map ofIEEE)
        (X64Eval.realize f.wide.toCore (toPolicyCfg env.mode) ideal) = ofIEEE wide.1)
    (hb : WideBound f f.wide ideal) :
    X64Eval.withNaN (ops.map ofIEEE) (X64Eval.realize f.toCore (toCfg env) ideal) = ofIEEE res := by
  letI := format_wide_isWF f
  unfold X64Eval.withNaN X64ParamFloat.propagateNaN at hN hW ⊢
  rw [find?_ofIEEE] at hN hW ⊢
  rw [List.find?_map, show Bits.isNaN ∘ EnvOps.widen = Bits.isNaN from funext isNaN_widen] at hW
  cases hfnd : ops.find? Bits.isNaN with
  | none =>
    simp only [hfnd, Option.map_none] at hN hW ⊢
    exact rounded_realize (f := f) (w := f.wide) rfl env ideal hok hN hW hb
  | some a =>
    simp only [hfnd, Option.map_some] at hN hW ⊢
    rw [rounded_wide_nan hok (by
      rw [← isNaN_toCore, ← hW, quiet_toCore, isNaN_toCore]
      exact Bits.isNaN_quiet (format_wide_isWF f).wf
        ((isNaN_widen a).trans (List.find?_some hfnd)))]
    exact hN

private theorem wideBound_add (x y : Bits f) :
    WideBound f f.wide ((ofIEEE x).val.add (ofIEEE y).val) := by
  cases hvx : (ofIEEE x).val <;> cases hvy : (ofIEEE y).val <;>
    dsimp only [Val.add, WideBound] <;> try trivial
  · rename_i sx sy
    by_cases h : sx = sy <;> simp [h]
  · intro h0
    obtain ⟨kx, rfl⟩ := val_fin_grid hvx
    obtain ⟨ky, rfl⟩ := val_fin_grid hvy
    exact zpow_le_abs (wide_emin_le f).2.1 (k := kx + ky) (by rw [Rat.intCast_add]; grind) h0

section EnvOpsProofs
open Lean (mkIdent)

local macro "env_prep " op:ident "[" xs:ident,* "]" : tactic => do
  let xs := xs.getElems
  let eOp := mkIdent (`EnvOps ++ op.getId); let xOp := mkIdent (`X64Eval ++ op.getId)
  let (env, hok, f) := (mkIdent `env, mkIdent `hok, mkIdent `f)
  let gens ← xs.mapM fun x =>
    `(tactic| generalize EnvOps.daz $env $(⟨x.raw⟩) = $(⟨x.raw⟩) at $hok:ident ⊢)
  `(tactic| (
    letI := format_wide_isWF $f; unfold $eOp:ident at $hok:ident; unfold $xOp:ident
    simp only [toCfg, ← daz_eq_flush]; $[$gens:tactic]*))

local macro "env_simp " op:ident hN:ident hW:ident : tactic => do
  let xOp := mkIdent (`X64Eval ++ op.getId)
  `(tactic| (
    unfold $xOp:ident at $hN:ident $hW:ident
    simp only [toPolicyCfg, bits_flush_false] at $hN:ident $hW:ident
    simp only [val_widen, val_neg_widen] at $hW:ident))

local macro "env_lift " op:ident "[" xs:ident,* "]" : tactic => do
  let xs := xs.getElems; let pEq := mkIdent (.mkSimple ("policy_" ++ op.getId.toString ++ "_eq"))
  let ws ← xs.mapM fun x => `(EnvOps.widen $x)
  let (e, h, f) := (mkIdent `env, mkIdent `hok, mkIdent `f)
  `(tactic| (
    env_prep $op [$xs,*]
    have hN := $pEq:ident ($e).mode $xs*; have hW := $pEq:ident (f := ($f).wide) ($e).mode $ws*
    env_simp $op hN hW; refine rounded_withNaN $e [$xs,*] _ $h hN hW ?_))

variable (env : Env)

section BinEnvOps
variable (a b : Bits f)

theorem envOps_add_eq {r fl} (hok : EnvOps.add f env a b = .ok r fl) :
    X64Eval.add (toCfg env) (ofIEEE a) (ofIEEE b) = ofIEEE r := by
  env_lift add [a, b]
  exact wideBound_add a b

theorem envOps_sub_eq {r fl} (hok : EnvOps.sub f env a b = .ok r fl) :
    X64Eval.sub (toCfg env) (ofIEEE a) (ofIEEE b) = ofIEEE r := by
  env_lift sub [a, b]
  exact neg_toCore b ▸ wideBound_add a (Spec.neg f b)

theorem envOps_mul_eq {r fl} (hok : EnvOps.mul f env a b = .ok r fl) :
    X64Eval.mul (toCfg env) (ofIEEE a) (ofIEEE b) = ofIEEE r := by
  env_lift mul [a, b]
  cases hvx : (ofIEEE a).val <;> cases hvy : (ofIEEE b).val <;>
    dsimp only [Val.mul, Val.exact, WideBound] <;> try trivial
  · rename_i _ _ qy
    by_cases h : qy = 0 <;> simp [h]
  · rename_i _ qx _
    by_cases h : qx = 0 <;> simp [h]
  · intro h0
    obtain ⟨kx, rfl⟩ := val_fin_grid hvx
    obtain ⟨ky, rfl⟩ := val_fin_grid hvy
    let e := f.emin - (f.fracBits : Int)
    exact zpow_le_abs (wide_emin_le f).1 (k := kx * ky)
      (by rw [Rat.intCast_mul, show 2 * e = e + e by lia, two_zpow_add]; grind) h0

theorem envOps_div_eq {r fl} (hok : EnvOps.div f env a b = .ok r fl) :
    X64Eval.div (toCfg env) (ofIEEE a) (ofIEEE b) = ofIEEE r := by
  env_lift div [a, b]
  cases hvx : (ofIEEE a).val <;> cases hvy : (ofIEEE b).val <;>
    dsimp only [Val.div, WideBound] <;> try trivial
  · simp
  · rename_i _ qx _ qy
    by_cases hqy : qy = 0
    · by_cases hqx : qx = 0 <;> simp [hqy, hqx]
    · simp only [hqy, ↓reduceIte, val_exact_fin]
      intro h0
      let e := f.emin - (f.fracBits : Int)
      obtain ⟨kx, hkx⟩ := val_fin_grid hvx
      have hy : qy.abs < (2 : Rat) ^ (f.emax + 1) :=
        Std.lt_of_le_of_lt (toCore_maxFinite (f := f) ▸
          Soundness.Bridge.representable_abs_le_maxFinite ⟨ofIEEE b, by simp [CoreBits.toRat?,
              hvy]⟩)
          (maxFiniteRat_lt hf.wf)
      refine Rat.le_trans (two_zpow_le (wide_emin_le f).2.2)
        (Rat.le_of_mul_le_mul_right ?_ (abs_pos_of_ne hqy))
      have h1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hy)
        (Rat.le_of_lt (two_zpow_pos (e - f.emax - 1)))
      rw [← two_zpow_add, show e - f.emax - 1 + (f.emax + 1) = e by lia] at h1
      rw [← rat_abs_mul, Rat.div_mul_cancel hqy]
      exact Rat.le_trans h1
        (hkx ▸ zpow_abs_ge (hkx ▸ fun h => h0 (by rw [h, Rat.div_def, Rat.zero_mul])))

end BinEnvOps

theorem envOps_sqrt_eq (a : Bits f) {r fl} (hok : EnvOps.sqrt f env a = .ok r fl) :
    X64Eval.sqrt (toCfg env) (ofIEEE a) = ofIEEE r := by
  env_lift sqrt [a]
  cases hvx : (ofIEEE a).val with
  | nan => trivial
  | inf s => cases s <;> trivial
  | fin s q =>
    by_cases hq : q = 0
    · simp [Val.sqrt, hq, WideBound]
    · cases s
      · simp only [Val.sqrt, hq, ↓reduceIte, WideBound]
        rw [val_decode] at hvx
        cases hd : decode a <;> rw [hd] at hvx <;> cases hvx
        exact ⟨(wide_emin_le f).2.1, a, EnvOps.widen a, fin_pos_of_ne hq,
          by rw [hd], (rat_widen a).trans (by rw [hd])⟩
      · simp [Val.sqrt, hq, WideBound]

theorem envOps_fma_eq (x y z : Bits f) {r fl} (hok : EnvOps.fma f env x y z = .ok r fl) :
    X64Eval.fma (toCfg env) (ofIEEE x) (ofIEEE y) (ofIEEE z) = ofIEEE r := by
  env_lift fma [x, y, z]
  cases hm : (ofIEEE x).val.mul (ofIEEE y).val <;> cases hvc : (ofIEEE z).val <;>
    dsimp only [Val.add, WideBound] <;> try trivial
  · rename_i s1 s2
    by_cases h : s1 = s2 <;> simp [h]
  · rename_i _ _ _ qc
    intro h0
    cases hva : (ofIEEE x).val <;> cases hvb : (ofIEEE y).val <;> simp [hva, hvb, Val.mul] at hm
    all_goals try (split at hm <;> cases hm)
    rcases hm with ⟨_, rfl⟩
    rename_i _ qa _ qb
    obtain ⟨ka, hka⟩ := val_fin_grid hva
    obtain ⟨kb, hkb⟩ := val_fin_grid hvb
    obtain ⟨kc, hkc⟩ := val_fin_grid hvc
    let e := f.emin - (f.fracBits : Int)
    let d := (-e).toNat
    have hd : (2 : Rat) ^ e = ((2 ^ d : Nat) : Rat) * (2 : Rat) ^ (2 * e) := by
      rw [← pow_add_nat]
      congr 1
      have := emin_nonpos (f := f)
      lia
    exact zpow_le_abs (wide_emin_le f).1 (k := ka * kb + kc * (2 ^ d : Nat)) (by
      rw [hd] at hkc
      rw [hka, hkb, hkc, show 2 * e = e + e by lia, two_zpow_add,
        Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
      generalize (2 : Rat) ^ e = P
      grind) h0

theorem envOps_ofInt_eq (n : Int) {r fl} (hok : EnvOps.ofInt f env n = .ok r fl) :
    X64Eval.ofInt (f := f.toCore) (toCfg env) n = ofIEEE r := by
  letI := format_intWide_isWF f n
  unfold EnvOps.ofInt at hok
  unfold X64Eval.ofInt X64Eval.ofRat
  exact rounded_realize (f := f) (w := f.intWide n) rfl env (.fin (n : Rat) (some false)) hok
    (policy_ofInt_eq env.mode n) (policy_ofInt_eq (f := f.intWide n) env.mode n) fun h0 =>
    zpow_le_abs (emin_nonpos (f := f.intWide n)) (E := 0) (k := n) (by simp [Rat.zpow_zero]) h0

theorem envOps_toInt_eq (w : Nat) (a : Bits f) :
    X64Eval.toInt (toCfg env) w (ofIEEE a) =
      (Spec.toInt x86Policy f env.mode true w (EnvOps.daz env a)).1 := by
  unfold X64Eval.toInt
  simp only [toCfg, ← daz_eq_flush]
  exact policy_toInt_eq env.mode w (EnvOps.daz env a)

theorem envOps_cvtt_eq (w : Nat) (a : Bits f) {r fl} (hok : EnvOps.cvtt f env w a = .ok r fl) :
    X64Eval.toIntTrunc (toCfg env) w (ofIEEE a) = r := by
  rw [unrounded_ok_eq hok]
  unfold X64Eval.toIntTrunc
  simp only [toCfg, ← daz_eq_flush]
  exact policy_toIntTrunc_eq .towardZero w (EnvOps.daz env a)

end EnvOpsProofs

omit f hf in
theorem envOps_convert_eq {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (a : Bits src) {r fl} (hok : EnvOps.convert src dst env a = .ok r fl) :
    X64Eval.convert (toCfg env) (ofIEEE a) = ofIEEE r := by
  let w := Format.convWide src dst
  letI : w.IsWF := format_convWide_isWF src dst
  unfold EnvOps.convert at hok
  unfold X64Eval.convert X64Eval.convertWith
  simp only [toCfg, ← daz_eq_flush]
  generalize EnvOps.daz env a = x at hok ⊢
  have hN := policy_convert_eq (dst := dst) env.mode x
  have hW := policy_convert_eq (dst := w) env.mode x
  unfold X64Eval.convert X64Eval.convertWith at hN hW
  simp only [toPolicyCfg, bits_flush_false, isNaN_toCore] at hN hW ⊢
  cases hx : x.isNaN with
  | true =>
    simp only [hx, ↓reduceIte] at hN ⊢
    rw [rounded_wide_nan hok (by
      have hq := x86_convert_qnan src w x hx
      rw [SSE.convert_eq_cases]
      cases hd : decode x <;> simp [Bits.isNaN, hd, Value.isNaN] at hx ⊢
      exact isNaN_of_isQNaN hq)]
    exact hN
  | false =>
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hN hW ⊢
    refine rounded_realize (f := dst) (w := w) rfl env (ofIEEE x).val.exact hok hN hW ?_
    cases hvx : (ofIEEE x).val with
    | fin _ _ =>
      intro h0
      obtain ⟨_, hq⟩ := val_fin_grid hvx
      exact zpow_le_abs (convWide_emin_le src dst) hq h0
    | _ => trivial

private theorem minMax_eq (isMax cfg env) (hd : cfg.daz = env.daz) (a b : Bits f) :
    X64Eval.minMax cfg isMax (ofIEEE a) (ofIEEE b) =
      ofIEEE (if isMax then (SSE.max f (EnvOps.daz env a) (EnvOps.daz env b)).1
              else (SSE.min f (EnvOps.daz env a) (EnvOps.daz env b)).1) := by
  unfold X64Eval.minMax SSE.max SSE.min
  simp only [hd, ← daz_eq_flush, val_cmp_eq_cmp]
  cases isMax <;> cases Spec.cmp f (EnvOps.daz env a) (EnvOps.daz env b) <;> rfl

/-! ## 4. Exact WP `↔` Corollaries for `X64ParamFloat` & `X64DefaultFloat` -/

section WPCorollaries
open Lean (mkIdent)

local macro "mk_arith_wp " op:ident xs:ident* : command => do
  let s := op.getId.toString
  let n p q := mkIdent (.mkSimple (p ++ s ++ q))
  let c ns := mkIdent (ns ++ op.getId)
  let wp := mkIdent (`X64Eval ++ .mkSimple (s ++ "_wp_iff"))
  let dwp := mkIdent (`X64Eval ++ .mkSimple ("default_" ++ s ++ "_wp_iff"))
  let eEq := n "envOps_" "_eq"
  let pEq := n "policy_" "_eq"
  let ofXs ← xs.mapM fun x => `(ofIEEE $x)
  `(
    theorem $(n "x64Param_" "_iff") (env) ($xs*) {r fl}
        (hok : $(c `EnvOps) f env $xs* = .ok r fl) (Q) :
        $(c `X64ParamFloat) (toCfg env) $ofXs* Q ↔ Q (ofIEEE r) :=
      ($wp (toCfg env) $ofXs* Q).trans ($eEq env $xs* hok ▸ Iff.rfl)
    theorem $(n "x64Param_policy_" "_iff") (rm) ($xs*) (Q) :
        $(c `X64ParamFloat) (toPolicyCfg rm) $ofXs* Q ↔
          Q (ofIEEE ($(c `Spec) x86Policy f rm $xs*).1) :=
      ($wp (toPolicyCfg rm) $ofXs* Q).trans ($pEq rm $xs* ▸ Iff.rfl)
    theorem $(n "x64Default_" "_iff") ($xs*) (Q) :
        $(c `X64DefaultFloat) $ofXs* Q ↔
          Q (ofIEEE ($(c `Spec) x86Policy f .nearestEven $xs*).1) :=
      ($dwp $ofXs* Q).trans ($pEq .nearestEven $xs* ▸ Iff.rfl)
  )

mk_arith_wp add a b
mk_arith_wp sub a b
mk_arith_wp mul a b
mk_arith_wp div a b
mk_arith_wp sqrt a
mk_arith_wp fma x y z

local macro "mk_fmadd " op:ident a:ident b:ident c:ident " => "
    x:ident y:ident z:ident : command => do
  let s := op.getId.toString
  let n p q := mkIdent (.mkSimple (p ++ s ++ q))
  let q ns := mkIdent (ns ++ op.getId)
  let oa ← `(ofIEEE $a)
  let ob ← `(ofIEEE $b)
  let oc ← `(ofIEEE $c)
  `(
    theorem $(n "policy_" "_eq") (rm) ($a $b $c) :
        $(q `X64Eval) (toPolicyCfg rm) $oa $ob $oc =
          ofIEEE ($(q `SSE) f rm $a $b $c).1 :=
      policy_fma_eq rm $x $y $z
    theorem $(n "envOps_" "_eq") (env) ($a $b $c) {r fl}
        (hok : EnvOps.fma f env $x $y $z = .ok r fl) :
        $(q `X64Eval) (toCfg env) $oa $ob $oc = ofIEEE r :=
      envOps_fma_eq env $x $y $z hok
    theorem $(n "x64Param_" "_iff") (env) ($a $b $c) {r fl}
        (hok : EnvOps.fma f env $x $y $z = .ok r fl) (Q) :
        $(q `X64ParamFloat) (toCfg env) $oa $ob $oc Q ↔ Q (ofIEEE r) :=
      x64Param_fma_iff env $x $y $z hok Q
    theorem $(n "x64Param_policy_" "_iff") (rm) ($a $b $c) (Q) :
        $(q `X64ParamFloat) (toPolicyCfg rm) $oa $ob $oc Q ↔
          Q (ofIEEE ($(q `SSE) f rm $a $b $c).1) :=
      x64Param_policy_fma_iff rm $x $y $z Q
    theorem $(n "x64Default_" "_iff") ($a $b $c) (Q) :
        $(q `X64DefaultFloat) $oa $ob $oc Q ↔
          Q (ofIEEE ($(q `SSE) f .nearestEven $a $b $c).1) :=
      x64Default_fma_iff $x $y $z Q
  )

mk_fmadd fmadd132 a b c => a c b
mk_fmadd fmadd213 a b c => b a c
mk_fmadd fmadd231 a b c => b c a

local macro "mk_minmax " op:ident flg:term : command => do
  let s := op.getId.toString
  let n p q := mkIdent (.mkSimple (p ++ s ++ q))
  let c ns := mkIdent (ns ++ op.getId)
  let tSse := n "sse_" "_eq"
  let tEnv := n "envOps_" "_eq"
  let oa ← `(ofIEEE a)
  let ob ← `(ofIEEE b)
  `(
    theorem $tSse (rm) (a b) :
        $(c `X64Eval) (toPolicyCfg rm) $oa $ob = ofIEEE ($(c `SSE) f a b).1 :=
      minMax_eq $flg (toPolicyCfg rm) .default rfl a b
    theorem $tEnv (env) (a b) {r fl} (hok : $(c `EnvOps) f env a b = .ok r fl) :
        $(c `X64Eval) (toCfg env) $oa $ob = ofIEEE r :=
      unrounded_ok_eq hok ▸ minMax_eq $flg (toCfg env) env rfl a b
    theorem $(n "x64Param_" "_iff") (env) (a b) {r fl}
        (hok : $(c `EnvOps) f env a b = .ok r fl) (Q) :
        $(c `X64ParamFloat) (toCfg env) $oa $ob Q ↔ Q (ofIEEE r) :=
      $tEnv env a b hok ▸ Iff.rfl
    theorem $(n "x64Param_policy_" "_iff") (rm) (a b) (Q) :
        $(c `X64ParamFloat) (toPolicyCfg rm) $oa $ob Q ↔ Q (ofIEEE ($(c `SSE) f a b).1) :=
      $tSse rm a b ▸ Iff.rfl
    theorem $(n "x64Default_" "_iff") (a b) (Q) :
        $(c `X64DefaultFloat) $oa $ob Q ↔ Q (ofIEEE ($(c `SSE) f a b).1) :=
      $tSse .nearestEven a b ▸ Iff.rfl
  )

mk_minmax min false
mk_minmax max true

local macro "mk_comi " op:ident sig:term : command => do
  let s := op.getId.toString
  let n p q := mkIdent (.mkSimple (p ++ s ++ q))
  let eOp := mkIdent (`EnvOps ++ op.getId)
  let tEnv := n "envOps_" "_eq"
  let tPred := n "envOps_cmpPred_" "_eq"
  let oa ← `(ofIEEE a)
  let ob ← `(ofIEEE b)
  `(
    theorem $tEnv (env) (a b) {c fl} (hok : $eOp f env a b = .ok c fl) :
        X64Eval.compare (toCfg env) $oa $ob = c.toOrdering :=
      unrounded_ok_eq hok ▸ compare_eq (toCfg env) env rfl $sig a b
    theorem $tPred (env) (p) (a b) {c fl} (hok : $eOp f env a b = .ok c fl) :
        X64Eval.cmpPred (toCfg env) (cmpPredToCore p) $oa $ob = p.holds c := by
      unfold X64Eval.cmpPred
      rw [$tEnv:term env a b hok, cmpPred_holds_eq]
    theorem $(n "x64Param_compare_" "_iff") (env) (a b) {c fl}
        (hok : $eOp f env a b = .ok c fl) (Q) :
        X64ParamFloat.compare (toCfg env) $oa $ob Q ↔ Q c.toOrdering :=
      $tEnv env a b hok ▸ Iff.rfl
    theorem $(n "x64Param_cmpPred_" "_iff") (env) (p) (a b) {c fl}
        (hok : $eOp f env a b = .ok c fl) (Q) :
        X64ParamFloat.cmpPred (toCfg env) (cmpPredToCore p) $oa $ob Q ↔ Q (p.holds c) :=
      $tPred env p a b hok ▸ Iff.rfl
  )

mk_comi ucomi false
mk_comi comi true

local macro "mk_bit_wp " op:ident eqThm:ident xs:ident* " => " rhs:term : command => do
  let s := op.getId.toString
  let n p q := mkIdent (.mkSimple (p ++ s ++ q))
  let c ns := mkIdent (ns ++ op.getId)
  let ofXs ← xs.mapM fun x => `(ofIEEE $x)
  `(
    theorem $(n "x64Param_" "_iff") ($xs* : Bits f) (Q) :
        $(c `X64ParamFloat) $ofXs* Q ↔ Q (ofIEEE $rhs) := $eqThm $xs* ▸ Iff.rfl
    theorem $(n "x64Default_" "_iff") ($xs* : Bits f) (Q) :
        $(c `X64DefaultFloat) $ofXs* Q ↔ Q (ofIEEE $rhs) := $eqThm $xs* ▸ Iff.rfl
  )

theorem neg_eq (a : Bits f) : X64Eval.neg (ofIEEE a) = ofIEEE (Spec.neg f a) := neg_toCore a

theorem abs_eq (a : Bits f) : X64Eval.abs (ofIEEE a) = ofIEEE (Spec.abs f a) := abs_toCore a

mk_bit_wp neg neg_eq a => Spec.neg f a
mk_bit_wp abs abs_eq a => Spec.abs f a
mk_bit_wp copysign copysign_eq x y => C.copysign x y

local macro "mk_pol_def " op:ident bs:bracketedBinder* " | " eArgs:term,* " | "
    pArgs:term,* " | " rhs:term : command => do
  let s := op.getId.toString
  let n p q := mkIdent (.mkSimple (p ++ s ++ q))
  let c ns := mkIdent (ns ++ op.getId)
  let pEq := n "policy_" "_eq"
  let wp := mkIdent (`X64Eval ++ .mkSimple (s ++ "_wp_iff"))
  let dwp := mkIdent (`X64Eval ++ .mkSimple ("default_" ++ s ++ "_wp_iff"))
  let eAs := eArgs.getElems
  let pAs := pArgs.getElems
  `(
    theorem $(n "x64Param_policy_" "_iff") (rm) $bs* (Q) :
        $(c `X64ParamFloat) (toPolicyCfg rm) $eAs* Q ↔ Q $rhs :=
      ($wp (toPolicyCfg rm) $eAs* Q).trans ($pEq rm $pAs* ▸ Iff.rfl)
    theorem $(n "x64Default_" "_iff") $bs* (Q) :
        $(c `X64DefaultFloat) $eAs* Q ↔ Q $rhs :=
      ($dwp $eAs* Q).trans ($pEq .nearestEven $pAs* ▸ Iff.rfl)
  )

mk_pol_def compare (signaling) (a b) | ofIEEE a, ofIEEE b | signaling, a, b |
  (Spec.compare x86Policy f signaling a b).1.toOrdering

mk_pol_def cmpPred (p) (a b) | cmpPredToCore p, ofIEEE a, ofIEEE b | p, a, b |
  CmpPred.spec x86Policy f p a b

mk_pol_def toIntTrunc (w) (a) | w, ofIEEE a | w, a |
  (Spec.toInt x86Policy f .towardZero true w a).1

end WPCorollaries

omit f hf in
theorem x64Param_convert_iff {src dst : Format} [src.IsWF] [dst.IsWF]
    (env a) {r fl} (hok : EnvOps.convert src dst env a = .ok r fl) (Q) :
    X64ParamFloat.convert (toCfg env) (ofIEEE a) Q ↔ Q (ofIEEE r) :=
  (X64Eval.convert_wp_iff (toCfg env) _ Q).trans (envOps_convert_eq env a hok ▸ Iff.rfl)

omit f hf in
theorem x64Param_policy_convert_iff {src dst : Format} [src.IsWF] [dst.IsWF] (rm a Q) :
    X64ParamFloat.convert (toPolicyCfg rm) (ofIEEE a) Q ↔
      Q (ofIEEE (Spec.convert x86Policy rm src dst a).1) :=
  (X64Eval.convert_wp_iff (toPolicyCfg rm) _ Q).trans
    (policy_convert_eq (dst := dst) rm a ▸ Iff.rfl)

omit f hf in
theorem x64Default_convert_iff {src dst : Format} [src.IsWF] [dst.IsWF] (a Q) :
    X64DefaultFloat.convert (ofIEEE a) Q ↔
      Q (ofIEEE (Spec.convert x86Policy .nearestEven src dst a).1) :=
  (X64Eval.default_convert_wp_iff _ Q).trans
    (policy_convert_eq (dst := dst) .nearestEven a ▸ Iff.rfl)

theorem x64Param_ofInt_iff (env n) {r fl} (hok : EnvOps.ofInt f env n = .ok r fl) (Q) :
    X64ParamFloat.ofInt (f := f.toCore) (toCfg env) n Q ↔ Q (ofIEEE r) :=
  (X64Eval.ofRat_wp_iff (toCfg env) n Q).trans (envOps_ofInt_eq env n hok ▸ Iff.rfl)

theorem x64Param_policy_ofInt_iff (rm n Q) :
    X64ParamFloat.ofInt (f := f.toCore) (toPolicyCfg rm) n Q ↔
      Q (ofIEEE (Spec.ofInt x86Policy f rm n).1) :=
  (X64Eval.ofRat_wp_iff (toPolicyCfg rm) n Q).trans (policy_ofInt_eq (f := f) rm n ▸ Iff.rfl)

theorem x64Default_ofInt_iff (n Q) :
    X64DefaultFloat.ofInt (f := f.toCore) n Q ↔
      Q (ofIEEE (Spec.ofInt x86Policy f .nearestEven n).1) :=
  (X64Eval.default_ofRat_wp_iff n Q).trans (policy_ofInt_eq (f := f) .nearestEven n ▸ Iff.rfl)

theorem x64Param_toInt_iff (env w a Q) :
    X64ParamFloat.toInt (toCfg env) w (ofIEEE a) Q ↔
      Q (Spec.toInt x86Policy f env.mode true w (EnvOps.daz env a)).1 :=
  (X64Eval.toInt_wp_iff (toCfg env) w _ Q).trans (envOps_toInt_eq env w a ▸ Iff.rfl)

theorem x64Param_policy_toInt_iff (rm w a Q) :
    X64ParamFloat.toInt (toPolicyCfg rm) w (ofIEEE a) Q ↔
      Q (Spec.toInt x86Policy f rm true w a).1 :=
  (X64Eval.toInt_wp_iff (toPolicyCfg rm) w _ Q).trans (policy_toInt_eq rm w a ▸ Iff.rfl)

theorem x64Default_toInt_iff (w a Q) :
    X64DefaultFloat.toInt w (ofIEEE a) Q ↔
      Q (Spec.toInt x86Policy f .nearestEven true w a).1 :=
  (X64Eval.default_toInt_wp_iff w _ Q).trans (policy_toInt_eq .nearestEven w a ▸ Iff.rfl)

theorem x64Param_toIntTrunc_iff (env w a) {r fl} (hok : EnvOps.cvtt f env w a = .ok r fl) (Q) :
    X64ParamFloat.toIntTrunc (toCfg env) w (ofIEEE a) Q ↔ Q r :=
  (X64Eval.toIntTrunc_wp_iff (toCfg env) w _ Q).trans (envOps_cvtt_eq env w a hok ▸ Iff.rfl)

end PolicyBridges

end ArchFloatHardwareEquiv.X64

end
