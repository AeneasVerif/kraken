/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import ArchFloatHardwareEquiv.Core
public import IEEEFloat.Theory.BitFields

@[expose] public section

/-! Exact equivalence between `RV64GCParamFloat`/`RV64GCDefaultFloat` and `IEEEFloat.Spec
rv64gcPolicy`. -/

namespace ArchFloatHardwareEquiv.RV64GC

open IEEEFloat Soundness.Bridge SpecEval

local notation "CBits" => NondetFloatCore.Bits
local notation "Cfg" => RV64GCParamFloat.Cfg

def canonicalQNaN (f : Format) : Bits f :=
  encode (Value.nan false (Value.quietBit f))

def rv64gcNaNRules : NaNRules where
  nan1 a := if a.isNaN then some (canonicalQNaN _, { invalid := a.isSNaN }) else none
  nan2 a b :=
    if a.isNaN || b.isNaN then some (canonicalQNaN _, { invalid := a.isSNaN || b.isSNaN }) else none
  nan3 x y z :=
    if x.isNaN || y.isNaN || z.isNaN then
      some (canonicalQNaN _, { invalid := x.isSNaN || y.isSNaN || z.isSNaN })
    else none
  defaultNaN := canonicalQNaN
  convert _ dst a := (canonicalQNaN dst, { invalid := a.isSNaN })

theorem rv64gcNaNRules_lawful : rv64gcNaNRules.Lawful where
  nan1_none _ h := by simp [rv64gcNaNRules, h]
  nan2_none _ _ ha hb := by simp [rv64gcNaNRules, ha, hb]
  nan3_none _ _ _ hx hy hz := by simp [rv64gcNaNRules, hx, hy, hz]
  defaultNaN_isNaN f hf := by
    have hv : (Value.nan false (Value.quietBit f) : Value f).Valid :=
      ⟨Nat.two_pow_pos _,
        Nat.pow_lt_pow_right (by decide) (by have := hf.2; unfold Format.fracBits; lia)⟩
    simp [rv64gcNaNRules, canonicalQNaN, Bits.isNaN, decode_encode hv, Value.isNaN]

def rv64gcSaturate {f : Format} (signed : Bool) (w : Nat) (a : Bits f) : BitVec w × Flags :=
  (if !a.isNaN && a.sign then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
   else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w), { invalid :=
       true })

def rv64gcPolicy : Policy where
  nan := rv64gcNaNRules
  fmaZeroInfQNaN := true
  tininess := .afterRounding
  denormalOperand := false
  flushInput _ := none
  flushOutput _ := none
  exactTinyUnderflow := false
  convertHook _ _ _ _ := none
  intInvalid := rv64gcSaturate

local notation "P" => rv64gcPolicy

abbrev toRM (cfg : Cfg) : RoundingMode := ofMode cfg.rm

@[simp] theorem toRM_default : toRM .default = .nearestEven := rfl

section Helpers
variable {f : Format} [hf : f.IsWF]

theorem canonicalQNaN_toCore : RV64GCParamFloat.canonicalQNaN f.toCore = ofIEEE (canonicalQNaN f) :=
  defaultNaN_toCore false

theorem saturate_toCore (signed : Bool) (w : Nat) (a : Bits f) :
    RV64GCParamFloat.saturate signed w (ofIEEE a) = (rv64gcSaturate signed w a).1 := by
  unfold RV64GCParamFloat.saturate rv64gcSaturate; rw [isNaN_toCore, sign_toCore]; cases signed <;>
      rfl

theorem rv64gc_finite_eq (cfg : Cfg) (q : Rat) (zs : Option Bool) :
    roundsWithFlushEval f.toCore cfg.rm false true q zs =
      ofIEEE (rv64gcPolicy.finite f (toRM cfg) q (ArchFloatCore.zeroSign cfg.rm zs)).1 := by
  have h := policy_finite_eq_roundsWithFlushEval (f := f) P (toRM cfg) q zs
  rw [toMode_ofMode] at h; exact h.symm

theorem rv64gc_sqrtPosP_eq (cfg : Cfg) {a : Bits f} (hpos : 0 < (decode a).rat) :
    sqrtRoundsWithFlushEval f.toCore cfg.rm false true (decode a).rat =
      ofIEEE (Spec.sqrtPosP P f (toRM cfg) (decode a).rat).1 := by
  have h := sqrtPosP_eq_sqrtRoundsWithFlushEval (f := f) P (toRM cfg) hpos
  rw [toMode_ofMode] at h; exact h.symm

omit hf in private theorem rv_fi : rv64gcPolicy.flushInput f = none := rfl
omit hf in private theorem rv_nan1 (a : Bits f) :
    rv64gcPolicy.nan.nan1 a =
      if (decode a).isNaN then some (canonicalQNaN f, { invalid := a.isSNaN }) else none := rfl
omit hf in private theorem rv_nan2 (a b : Bits f) :
    rv64gcPolicy.nan.nan2 a b =
      if (decode a).isNaN || (decode b).isNaN then
        some (canonicalQNaN f, { invalid := a.isSNaN || b.isSNaN }) else none := rfl
omit hf in private theorem rv_nan3 (x y z : Bits f) :
    rv64gcPolicy.nan.nan3 x y z =
      if (decode x).isNaN || (decode y).isNaN || (decode z).isNaN then
        some (canonicalQNaN f, { invalid := x.isSNaN || y.isSNaN || z.isSNaN }) else none := rfl
omit hf in private theorem rv_inv : rv64gcPolicy.invalid f = (canonicalQNaN f, { invalid :=
    true }) := rfl
omit hf in private theorem rv_den (xs : List (Bits f)) : rv64gcPolicy.denormalFlag f xs = {} := rfl
omit hf in private theorem bne_xor (a b : Bool) : (a != b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl
omit hf in private theorem inf_isZero (s : Bool) : (Value.inf s : Value f).isZero = false := rfl

omit hf in
private theorem fin_isZero {s : Bool} {be m : Nat} :
    (Value.finite s be m : Value f).isZero = decide ((Value.finite s be m : Value f).rat = 0) := by
  have h0 : ∀ n : Nat, (0 : Rat) ≤ n := fun _ => Rat.natCast_nonneg
  have hp2 : (0 : Rat) < 2 ^ f.fracBits := by exact_mod_cast Nat.two_pow_pos f.fracBits
  cases be <;> cases m <;>
    simp [Value.isZero, Value.cls, Value.rat, Value.toRat?_finite, Value.sig, Rat.mul_eq_zero,
      Rat.ne_of_gt (RatPow.two_zpow_pos _), Value.signRat_ne_zero] <;>
    grind

omit hf in
private theorem fin_sign {s : Bool} {be m : Nat} :
    0 ≤ Value.signRat s * (Value.finite s be m : Value f).rat := by
  simp only [Value.rat, Value.toRat?_finite, Option.getD_some, ← Rat.mul_assoc,
    Value.signRat_mul_self, Rat.one_mul]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (RatPow.two_zpow_pos _))

omit hf in
private theorem sign_mul {a b : Rat} {sa sb : Bool}
    (ha : 0 ≤ Value.signRat sa * a) (hb : 0 ≤ Value.signRat sb * b) :
    0 ≤ Value.signRat (sa ^^ sb) * (a * b) := by
  have := Rat.mul_nonneg ha hb
  cases sa <;> cases sb <;> simp [Value.signRat] at this ⊢ <;> grind

private theorem rv_fin_zs (cfg : Cfg) (q : Rat) (zs : Option Bool) (z : Bool)
    (hz : q = 0 → z = ArchFloatCore.zeroSign cfg.rm zs) :
    roundsWithFlushEval f.toCore cfg.rm false true q zs = ofIEEE (rv64gcPolicy.finite f (toRM cfg)
        q z).1 := by
  rw [rv64gc_finite_eq]; unfold Policy.finite; split <;> simp_all

omit hf in
private theorem zs_add (cfg : Cfg) {p q : Rat} {sp sq : Bool}
    (hp : 0 ≤ Value.signRat sp * p) (hq : 0 ≤ Value.signRat sq * q) (h : p + q = 0) :
    (if decide (p = 0) && decide (q = 0) && (sp == sq) then sp else toRM cfg == .down) =
      ArchFloatCore.zeroSign cfg.rm (if sp = sq then some sp else none) := by
  have hr : (toRM cfg == .down) = (cfg.rm == .rdn) := by rcases cfg with ⟨rm⟩; cases rm <;> rfl
  cases sp <;> cases sq <;> simp [ArchFloatCore.zeroSign, Value.signRat, hr] at hp hq ⊢ <;>
    by_cases hp0 : p = 0 <;> simp_all <;> grind

omit hf in
private theorem sub_add_neg (rm : RoundingMode) (a b : Bits f) :
    (Spec.sub P f rm a b).1 = (Spec.add P f rm a (Spec.neg f b)).1 := by
  unfold Spec.sub Spec.add Policy.unpack2
  simp only [rv_fi, rv_nan2, rv_inv, rv_den, Spec.decode_neg]
  cases decode a <;> cases decode b <;> try simp [Value.isNaN]
  · rename_i _ _ _ sb bb mb
    have hneg : (Value.finite (!sb) bb mb : Value f).rat = -(Value.finite sb bb mb : Value
        f).rat := by
      cases sb <;> simp [Value.rat, Value.toRat?_finite, Value.sig, Value.qexp, Value.signRat] <;>
          grind
    rw [hneg]; congr 2; grind
  · rename_i sa sb; cases sa <;> cases sb <;> rfl

end Helpers

section Ops
variable {f : Format} [hf : f.IsWF]

local macro "opC" op:ident "(" bs:bracketedBinder* ")" "[" as:term,* "]"
    ":" rhs:term "," qt:term ":=" ep:term ";;" wp:term : command => do
  let id := op.getId.eraseMacroScopes; let s := id.toString
  let mk n := Lean.mkIdent (.mkSimple n)
  let en := mk s!"{s}_eq"; let pn := mk s!"param_{s}_iff"; let dn := mk s!"default_{s}_iff"
  let ef := Lean.mkIdent (`SpecEval.RV64GCEval ++ id)
  let pf := Lean.mkIdent (`RV64GCParamFloat ++ id)
  let df := Lean.mkIdent (`RV64GCDefaultFloat ++ id)
  let cfg := mk "cfg"
  let rec sub (r : Lean.Syntax) : Lean.Syntax → Lean.Syntax
    | s@(.ident _ _ n _) => if n.eraseMacroScopes == `rm then r else s
    | .node i k a => .node i k (a.map (sub r))
    | s => s
  let rhsP : Lean.TSyntax `term := ⟨sub (← `(toRM $cfg)).raw rhs.raw⟩
  let rhsD : Lean.TSyntax `term := ⟨sub (← `(.nearestEven)).raw rhs.raw⟩
  `(theorem $en ($cfg : Cfg) $bs* : $ef (f := f.toCore) $cfg $as* = $rhsP := $ep
    theorem $pn ($cfg : Cfg) $bs* (Q : $qt → Prop) : $pf (f := f.toCore) $cfg $as* Q ↔ Q $rhsP := by
      rw [← $en:term]; · exact $wp Q
      all_goals assumption
    theorem $dn $bs* (Q : $qt → Prop) : $df (f := f.toCore) $as* Q ↔ Q $rhsD := by
      first | exact (RV64GCEval.default_realize_eq _ _ Q).trans ($pn .default ..)
            | (apply $pn .default; assumption))

local syntax "opN " ident "(" bracketedBinder* ")" "[" term,* "]" ":" term "," term ":=" term (";;"
    term)? : command
local macro_rules
  | `(opN $op ($bs*) [$as,*] : $rhs, $qt := $ep $[;; $wp?]?) => do
    let id := op.getId.eraseMacroScopes; let s := id.toString
    let mk n := Lean.mkIdent (.mkSimple n)
    let en := mk s!"{s}_eq"; let pn := mk s!"param_{s}_iff"; let dn := mk s!"default_{s}_iff"
    let ef := Lean.mkIdent (`SpecEval.RV64GCEval ++ id)
    let pf := Lean.mkIdent (`RV64GCParamFloat ++ id)
    let df := Lean.mkIdent (`RV64GCDefaultFloat ++ id)
    let w ← match wp? with | some w => `($w Q) | none => `(Iff.rfl)
    `(theorem $en $bs* : $ef $as* = $rhs := $ep
      theorem $pn $bs* (Q : $qt → Prop) : $pf $as* Q ↔ Q $rhs := by
        rw [← $en:term]; · exact $w
        all_goals assumption
      theorem $dn $bs* (Q : $qt → Prop) : $df $as* Q ↔ Q $rhs := by
        rw [← $en:term]; · exact $w
        all_goals assumption)

opC fadd ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.add P f rm a b).1, CBits f.toCore := by
  unfold RV64GCEval.fadd RV64GCEval.realize realizeModeEval Spec.add Policy.unpack2
  simp only [rv_fi, rv_nan2, rv_inv, rv_den, canonicalQNaN_toCore]
  rw [val_decode a, val_decode b]
  cases decode a <;> cases decode b <;>
    simp only [Value.isNaN, NondetFloatCore.Val.add, Bool.or_self, Bool.or_true, Bool.true_or,
      Bool.false_eq_true, ↓reduceIte, inf_toCore]
  · exact rv_fin_zs cfg _ _ _ fun h => by
      simpa [Spec.sumZeroSign, fin_isZero, Value.sign] using zs_add cfg fin_sign fin_sign h
  · rename_i sa sb; cases sa <;> cases sb <;> simp
  ;; RV64GCEval.fadd_wp_iff cfg _ _

opC fsub ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.sub P f rm a b).1, CBits f.toCore := by
  rw [sub_add_neg, ← fadd_eq, RV64GCEval.fsub, RV64GCEval.fadd, neg_toCore]
  ;; RV64GCEval.fsub_wp_iff cfg _ _

opC fmul ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.mul P f rm a b).1, CBits f.toCore := by
  unfold RV64GCEval.fmul RV64GCEval.realize realizeModeEval Spec.mul Policy.unpack2
  simp only [rv_fi, rv_nan2, rv_inv, rv_den, canonicalQNaN_toCore]
  rw [val_decode a, val_decode b, ← Ref.decode_sign a, ← Ref.decode_sign b]
  cases decode a <;> cases decode b <;>
    simp only [Value.isNaN, Value.sign, inf_isZero, fin_isZero, NondetFloatCore.Val.mul,
      NondetFloatCore.Val.exact, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte, bne_xor, inf_toCore]
  · exact rv64gc_finite_eq cfg _ (some _)
  all_goals simp only [apply_ite]; split <;> simp_all [Bool.xor_comm]
  ;; RV64GCEval.fmul_wp_iff cfg _ _

opC fdiv ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.div P f rm a b).1, CBits f.toCore := by
  unfold RV64GCEval.fdiv RV64GCEval.realize realizeModeEval Spec.div Policy.unpack2
  simp only [rv_fi, rv_nan2, rv_inv, rv_den, canonicalQNaN_toCore]
  rw [val_decode a, val_decode b, ← Ref.decode_sign a, ← Ref.decode_sign b]
  cases decode a <;> cases decode b <;>
    simp only [Value.isNaN, Value.sign, fin_isZero, NondetFloatCore.Val.div,
      NondetFloatCore.Val.exact, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte, bne_xor, inf_toCore]
  · simp only [apply_ite]; split
    · split <;> simp_all
    · simp_all; exact rv64gc_finite_eq cfg _ (some _)
  · rw [rv64gc_finite_eq cfg 0 (some _)]; rfl
  ;; RV64GCEval.fdiv_wp_iff cfg _ _

opC fsqrt ((a : Bits f)) [(ofIEEE a)] :
    ofIEEE (Spec.sqrt P f rm a).1, CBits f.toCore := by
  unfold RV64GCEval.fsqrt RV64GCEval.realize realizeModeEval Spec.sqrt Policy.unpack1
  simp only [rv_fi, rv_nan1, rv_inv, rv_den, canonicalQNaN_toCore]
  rw [val_decode a]
  cases ha : decode a with
  | nan _ _ => simp [Value.isNaN, NondetFloatCore.Val.sqrt]
  | inf sa => cases sa <;> simp [Value.isNaN, NondetFloatCore.Val.sqrt, inf_toCore]
  | finite sa ba ma =>
    simp only [Value.isNaN, Value.sign, NondetFloatCore.Val.sqrt, Bool.false_eq_true, ↓reduceIte,
      fin_isZero]
    by_cases h0 : (Value.finite (f := f) sa ba ma).rat = 0
    · have hz : a.isZero = true := by simp [Bits.isZero, ha, fin_isZero, h0]
      have h0' := Spec.eq_zero_of_isZero hf.wf hz; rw [← Ref.decode_sign, ha] at h0'
      simp only [h0, decide_true, ↓reduceIte]; rw [rv64gc_finite_eq cfg 0 (some sa), h0']; rfl
    · cases sa
      · have hpos : 0 < (decode a).rat := by
          have := fin_sign (f := f) (s := false) (be := ba) (m := ma)
          simp [Value.signRat] at this; grind
        simpa [ha, h0] using rv64gc_sqrtPosP_eq cfg hpos
      · simp [h0]
  ;; RV64GCEval.fsqrt_wp_iff cfg _

opC fmadd ((x y z : Bits f)) [(ofIEEE x), (ofIEEE y), (ofIEEE z)] :
    ofIEEE (Spec.fma P f rm x y z).1, CBits f.toCore := by
  have hnan : ∀ (c : Bool) (a b : Flags),
      (bif c then (canonicalQNaN f, a) else (canonicalQNaN f, b)).1 = canonicalQNaN f := by
    intro c _ _; cases c <;> rfl
  unfold RV64GCEval.fmadd RV64GCEval.realize Spec.fma Policy.unpack3
  simp only [rv_fi, rv_nan3, rv_inv, rv_den, canonicalQNaN_toCore]
  rw [val_decode x, val_decode y, val_decode z]
  cases decode x <;> cases decode y <;> cases decode z <;>
    simp only [Value.isNaN, Value.isInf, Value.sign, inf_isZero, fin_isZero,
      NondetFloatCore.Val.mul, Bool.or_self, Bool.or_true, Bool.or_false,
      Bool.false_or, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, hnan, bne_xor]
  · simp only [NondetFloatCore.Val.add, realizeModeEval]
    exact rv_fin_zs cfg _ _ _ fun h => by
      simpa [fin_isZero, bne_xor] using zs_add cfg (sign_mul fin_sign fin_sign) fin_sign h
  all_goals
    try (rw [apply_ite (NondetFloatCore.Val.add · _),
        apply_ite (realizeModeEval f.toCore cfg.rm false true _)]; split)
    all_goals simp_all [NondetFloatCore.Val.add, realizeModeEval, Bool.xor_comm, inf_toCore]
    all_goals split <;> grind
  ;; RV64GCEval.fmadd_wp_iff cfg _ _ _

opC fmsub ((x y z : Bits f)) [(ofIEEE x), (ofIEEE y), (ofIEEE z)] :
    ofIEEE (Spec.fma P f rm x y (Spec.neg f z)).1, CBits f.toCore := by
  rw [RV64GCEval.fmsub, neg_toCore z, fmadd_eq] ;; RV64GCEval.fmadd_wp_iff cfg _ _ _

opC fnmsub ((x y z : Bits f)) [(ofIEEE x), (ofIEEE y), (ofIEEE z)] :
    ofIEEE (Spec.fma P f rm (Spec.neg f x) y z).1, CBits f.toCore := by
  rw [RV64GCEval.fnmsub, neg_toCore x, fmadd_eq] ;; RV64GCEval.fmadd_wp_iff cfg _ _ _

opC fnmadd ((x y z : Bits f)) [(ofIEEE x), (ofIEEE y), (ofIEEE z)] :
    ofIEEE (Spec.fma P f rm (Spec.neg f x) y (Spec.neg f z)).1, CBits f.toCore := by
  rw [RV64GCEval.fnmadd, neg_toCore x, neg_toCore z, fmadd_eq] ;; RV64GCEval.fmadd_wp_iff cfg _ _ _

opN fsgnj ((x y : Bits f)) [(ofIEEE x), (ofIEEE y)] :
    ofIEEE (C.copysign x y), CBits f.toCore := copysign_toCore x y

opN fsgnjn ((x y : Bits f)) [(ofIEEE x), (ofIEEE y)] :
    ofIEEE (C.copysign x (Spec.neg f y)), CBits f.toCore := by
  rw [RV64GCEval.fsgnjn, neg_toCore y, copysign_toCore]

opN fsgnjx ((x y : Bits f)) [(ofIEEE x), (ofIEEE y)] :
    ofIEEE (if y.sign then Spec.neg f x else x), CBits f.toCore := by
  unfold RV64GCEval.fsgnjx; rw [sign_toCore y]; cases y.sign <;> simp [neg_toCore]

opN fneg ((a : Bits f)) [(ofIEEE a)] : ofIEEE (Spec.neg f a), CBits f.toCore := neg_toCore a
opN fabs ((a : Bits f)) [(ofIEEE a)] : ofIEEE (Spec.abs f a), CBits f.toCore := abs_toCore a

theorem fcvt_eq {src dst : Format} [src.IsWF] [dst.IsWF] (cfg : Cfg) (a : Bits src) :
    RV64GCEval.fcvt (dst := dst.toCore) cfg (ofIEEE a) =
      ofIEEE (Spec.convert P (toRM cfg) src dst a).1 := by
  unfold RV64GCEval.fcvt RV64GCEval.realize realizeModeEval Spec.convert Policy.unpack1
  simp only [rv_fi, canonicalQNaN_toCore,
    show rv64gcPolicy.convertHook (toRM cfg) src dst a = none from rfl,
    show rv64gcPolicy.nan.convert src dst a = (canonicalQNaN dst, { invalid := a.isSNaN }) from rfl]
  rw [val_decode a]
  cases decode a with
  | nan _ _ => rfl
  | inf sa => exact inf_toCore sa
  | finite sa _ _ => exact rv64gc_finite_eq cfg _ (some sa)

theorem param_fcvt_iff {src dst : Format} [src.IsWF] [dst.IsWF] (cfg : Cfg) (a : Bits src)
    (Q : CBits dst.toCore → Prop) :
    RV64GCParamFloat.fcvt (dst := dst.toCore) cfg (ofIEEE a) Q ↔
      Q (ofIEEE (Spec.convert P (toRM cfg) src dst a).1) :=
  (RV64GCEval.fcvt_wp_iff cfg _ Q).trans (fcvt_eq (dst := dst) cfg a ▸ Iff.rfl)

theorem default_fcvt_iff {src dst : Format} [src.IsWF] [dst.IsWF] (a : Bits src)
    (Q : CBits dst.toCore → Prop) :
    RV64GCDefaultFloat.fcvt (dst := dst.toCore) (ofIEEE a) Q ↔
      Q (ofIEEE (Spec.convert P .nearestEven src dst a).1) :=
  (RV64GCEval.default_realize_eq _ _ Q).trans (param_fcvt_iff .default a Q)

opC ofRat ((q : Rat)) [q] : ofIEEE (rv64gcPolicy.finite f rm q false).1, CBits f.toCore :=
  rv64gc_finite_eq cfg q (some false) ;; RV64GCEval.ofRat_wp_iff cfg q

opC ofInt ((n : Int)) [n] : ofIEEE (Spec.ofInt P f rm n).1, CBits f.toCore :=
  ofRat_eq cfg n ;; RV64GCEval.ofRat_wp_iff cfg n

opN minMax ((max : Bool) (a b : Bits f)) [max, (ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.minMaxNumber754 P f max a b).1, CBits f.toCore := by
  unfold RV64GCEval.minMax Spec.minMaxNumber754 Policy.unpack2
  simp only [rv_fi, rv_nan2, canonicalQNaN_toCore]
  rw [isNaN_toCore a, isNaN_toCore b, val_cmp_eq_cmp a b, sign_toCore a, sign_toCore b]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> try (simp_all [Bits.isNaN]; done)
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold Spec.minMaxSel
  cases hcmp : Spec.cmp f a b with
  | unordered => rcases (Spec.cmp_unordered_iff a b).mp hcmp with h | h <;> simp_all
  | lt | gt =>
    have hnz : (a.isZero && b.isZero) = false := by
      cases haz : a.isZero <;> cases hbz : b.isZero <;> try rfl
      exact absurd (Spec.cmp_of_isZero haz hbz) (by simp [hcmp])
    simp only [Spec.Cmp.toOrdering, hnz, Bool.false_eq_true, ↓reduceIte]; cases max <;> rfl
  | eq =>
    rcases (Spec.cmp_eq_iff a b).mp hcmp with ⟨_, _, ⟨_, hda, hdb⟩ | ⟨hfa, hfb, hrat⟩⟩
    · rw [Spec.Cmp.toOrdering, val_decode a, hda,
        show a.isZero = false by simp [Bits.isZero, hda, inf_isZero],
        decode_injective (hda.trans hdb.symm)]; cases max <;> rfl
    · have hda := Spec.decode_eq_of_isFinite hfa
      rw [Spec.Cmp.toOrdering, val_decode a, hda]
      by_cases hq0 : (decode a).rat = 0
      · have haz := Spec.isZero_of_rat_eq_zero hfa hq0
        have hbz := Spec.isZero_of_rat_eq_zero hfb (hrat.symm.trans hq0)
        have haeq := Spec.eq_zero_of_isZero hf.wf haz
        have hbeq := Spec.eq_zero_of_isZero hf.wf hbz
        simp only [← hda, hq0, beq_self_eq_true, ↓reduceIte, haz, hbz, Bool.and_self, zero_toCore]
        cases max <;> cases has : a.sign <;> cases hbs : b.sign <;> rw [haeq, hbeq, has, hbs] <;>
            rfl
      · have hs : (decode a).sign = (decode b).sign := by
          rw [Ref.decode_sign, Ref.decode_sign, Spec.sign_eq_of_rat_ne_zero hq0,
            Spec.sign_eq_of_rat_ne_zero (hrat ▸ hq0), hrat]
        have htb : (decode b).toRat? = some (decode a).rat := by
          rw [hrat, Spec.decode_eq_of_isFinite hfb]; rfl
        have hab := decode_injective (Value.eq_of_toRat?_eq hf.wf (decode_valid a) (decode_valid b)
          (r := (decode a).rat) (by rw [hda]; rfl) htb hs)
        simp only [← hda, beq_eq_false_iff_ne.mpr hq0, Spec.isZero_of_rat_ne_zero hq0,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hab]; cases max <;> rfl
  ;; RV64GCEval.minMax_wp_iff max _ _

opN fmin ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.minimumNumber P f a b).1, CBits f.toCore :=
  minMax_eq false a b ;; RV64GCEval.minMax_wp_iff false _ _

opN fmax ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    ofIEEE (Spec.maximumNumber P f a b).1, CBits f.toCore :=
  minMax_eq true a b ;; RV64GCEval.minMax_wp_iff true _ _

opN compare ((signaling : Bool) (a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    (Spec.compare P f signaling a b).1.toOrdering, Option Ordering := val_cmp_eq_cmp a b

opN cmpPred ((p : CmpPred) (a b : Bits f)) [(cmpPredToCore p), (ofIEEE a), (ofIEEE b)] :
    CmpPred.spec P f p a b, Bool := by
  rw [CmpPred.spec_eq_holds, CmpPred.rel_of_noFlush P f rfl, ← cmpPred_holds_eq, ← val_cmp_eq_cmp];
      rfl

opN feq ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] : (Spec.eq P f a b).1, Bool := cmpPred_eq .eq a b
opN flt ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] : (Spec.lt P f a b).1, Bool := cmpPred_eq .lt a b
opN fle ((a b : Bits f)) [(ofIEEE a), (ofIEEE b)] : (Spec.le P f a b).1, Bool := cmpPred_eq .le a b

opC toInt ((signed : Bool) {w : Nat} (hw : signed = true → w ≠ 0) (a : Bits f))
    [signed, w, (ofIEEE a)] : (Spec.toInt P f rm signed w a).1, BitVec w := by
  have h := toInt_eq_toIntCoreEval (f := f) P (toRM cfg) signed hw a
  rw [toMode_ofMode, show (rv64gcPolicy.flushInput f).isSome = false from rfl,
      bits_flush_false] at h
  have hs : (fun b : CBits f.toCore => (rv64gcPolicy.intInvalid signed w b.raw).1) =
      RV64GCParamFloat.saturate signed w := funext fun b => (saturate_toCore signed w b.raw).symm
  rw [hs] at h; exact h.symm
  ;; RV64GCEval.toInt_wp_iff cfg signed w _

opN toIntTrunc ((signed : Bool) {w : Nat} (hw : signed = true → w ≠ 0) (a : Bits f))
    [signed, w, (ofIEEE a)] : (Spec.toInt P f .towardZero signed w a).1, BitVec w :=
  toInt_eq { rm := .rtz } signed hw a ;; RV64GCEval.toIntTrunc_wp_iff signed w _

end Ops

end ArchFloatHardwareEquiv.RV64GC

end
