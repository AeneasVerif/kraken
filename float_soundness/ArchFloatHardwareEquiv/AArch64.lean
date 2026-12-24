/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import ArchFloatHardwareEquiv.Core
public import AArch64Float.Spec.Ops
public import AArch64Float.CmpPred
public import AArch64Float.EnvOps
import AArch64Float.Theory.Policy

@[expose] public section

/-! Exact functional & WP equivalence between `AArch64ParamFloat`/`AArch64DefaultFloat` and
`AArch64Float.Spec`. -/

namespace ArchFloatHardwareEquiv.AArch64

open IEEEFloat IEEEFloat.RatPow ArchFloatCore SpecEval Soundness.Bridge AArch64Float
open AArch64ParamFloat (Cfg flushes)
open AArch64Eval (realize)
open NondetFloatCore (Val)
open NondetFloatCore renaming Bits → CBits

local notation "P" => aarch64Policy

/-! ## 1. FPCR Environment Translation (`toCfg`) -/

def toCfg (env : Env) : Cfg := ⟨toMode env.mode, env.fz, env.fz16, env.dn⟩

@[simp] theorem toCfg_default : toCfg .default = .default := rfl
@[simp] theorem toCfg_fz16_false (env : Env) :
    toCfg { env with fz16 := false } = { toCfg env with fz16 := false } := rfl
@[simp] theorem toCfg_dn (env : Env) : (toCfg env).dn = env.dn := rfl

private theorem bne_xor (a b : Bool) : (a != b) = (a ^^ b) := by cases a <;> cases b <;> rfl

/-! ## 2. Policy & Primitive Bridges -/

section Helpers

variable {f : Format} [hf : f.IsWF]

theorem isBinary16_toCore :
    (f.toCore.exponentBits == 5 && f.toCore.mantissaBitsWithoutImplicit == 10) =
      decide (f = .binary16) := by
  cases f with | mk e p =>
  have := hf.wf.2; rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Format.toCore,
    Format.fracBits, Format.binary16, Format.mk.injEq]; omega

theorem flushInput_isSome_eq (env : Env) :
    ((P env).flushInput f).isSome = flushes (toCfg env) f.toCore := by
  unfold aarch64Policy basePolicy AArch64Float.flushInput flushes; dsimp only;
      rw [isBinary16_toCore]
  by_cases h : f = .binary16 <;>
    simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, toCfg]
  · cases env.fz16 <;> rfl
  · cases env.fz <;> rfl

theorem flushOutput_isSome_eq (env : Env) :
    ((P env).flushOutput f).isSome = flushes (toCfg env) f.toCore := by
  rw [← flushInput_isSome_eq env]
  unfold aarch64Policy basePolicy AArch64Float.flushOutput AArch64Float.flushInput; dsimp only
  split; · cases env.fz16 <;> rfl
  · cases env.fz <;> rfl

theorem fcvtPolicy_flushInput_isSome_eq (env : Env) :
    ((fcvtPolicy env).flushInput f).isSome = flushes { toCfg env with fz16 := false } f.toCore :=
  flushInput_isSome_eq { env with fz16 := false }

theorem fcvtPolicy_flushOutput_isSome_eq (env : Env) :
    ((fcvtPolicy env).flushOutput f).isSome = flushes { toCfg env with fz16 := false } f.toCore :=
  flushOutput_isSome_eq { env with fz16 := false }

theorem processNaN_toCore (dn : Bool) (a : Bits f) :
    AArch64ParamFloat.processNaN dn (ofIEEE a) = ofIEEE (AArch64Float.processNaN dn a) := by
  cases dn; exact quiet_toCore a; exact a64DefaultNaN_toCore

theorem selectNaN_toCore (dn : Bool) (ops : List (Bits f)) :
    AArch64ParamFloat.selectNaN dn (ops.map ofIEEE) =
      (AArch64Float.selectNaN dn ops).map (fun r => ofIEEE r.1) := by
  unfold AArch64ParamFloat.selectNaN AArch64Float.selectNaN
  have h {p q} (hp : ∀ x : Bits f, q (ofIEEE x) = p x) :
      (ops.map ofIEEE).find? q = (ops.find? p).map ofIEEE := by
    rw [List.find?_map, show q ∘ ofIEEE = p from funext hp]
  rw [h isSNaN_toCore, h isNaN_toCore]
  cases ops.find? Bits.isSNaN with
  | some _ => simp [processNaN_toCore]
  | none => cases ops.find? Bits.isNaN <;> simp [processNaN_toCore]

theorem a64NaN1_toCore (env : Env) (a : Bits f) :
    AArch64ParamFloat.selectNaN env.dn [ofIEEE a] = ((P env).nan.nan1 a).map (fun r =>
        ofIEEE r.1) :=
  selectNaN_toCore env.dn [a]

theorem a64NaN2_toCore (env : Env) (a b : Bits f) :
    AArch64ParamFloat.selectNaN env.dn [ofIEEE a, ofIEEE b] =
      ((P env).nan.nan2 a b).map (fun r => ofIEEE r.1) :=
  selectNaN_toCore env.dn [a, b]

theorem a64NaN3_toCore (env : Env) (x y z : Bits f) :
    AArch64ParamFloat.selectNaN env.dn [ofIEEE z, ofIEEE x, ofIEEE y] =
      ((P env).nan.nan3 x y z).map (fun r => ofIEEE r.1) :=
  selectNaN_toCore env.dn [z, x, y]

theorem a64ConvertNaN_eq {src dst : Format} [src.IsWF] [dst.IsWF] (dn : Bool) (a : Bits src) :
    AArch64ParamFloat.convertNaN dn src.toCore dst.toCore (ofIEEE a) =
      ofIEEE (AArch64Float.convertNaN dn src dst a).1 :=
  a64ConvertNaN_toCore dn a

theorem a64IntInvalid_toCore (signed : Bool) (w : Nat) (a : Bits f) :
    AArch64ParamFloat.saturate signed w (ofIEEE a) = (AArch64Float.saturate signed w a).1 := by
  unfold AArch64ParamFloat.saturate AArch64Float.saturate
  rw [isNaN_toCore, sign_toCore]; cases signed <;> simp

/-! ### Private Helpers -/

private def flBits (Q : Policy) (a : Bits f) : Bits f :=
  match Q.flushInput f with | none => a | some fl => (flushIn fl a).1

private theorem of_flBits (Q : Policy) (a : Bits f) :
    ofIEEE (flBits Q a) = (ofIEEE a).flush (Q.flushInput f).isSome := by
  unfold flBits; cases Q.flushInput f with
  | none => exact (bits_flush_false _).symm
  | some fl => exact (flush_true_toCore fl a).symm

omit hf in
private theorem unpack1_fst {α : Type} (Q : Policy) (a : Bits f) (k : Bits f → α × Flags) :
    (Q.unpack1 a k).1 = (k (flBits Q a)).1 := by
  unfold Policy.unpack1 flBits; cases Q.flushInput f <;> rfl

omit hf in
private theorem unpack2_fst {α : Type} (Q : Policy) (a b : Bits f) (k : Bits f → Bits f →
    α × Flags) :
    (Q.unpack2 a b k).1 = (k (flBits Q a) (flBits Q b)).1 := by
  unfold Policy.unpack2 flBits; cases Q.flushInput f <;> rfl

omit hf in
private theorem unpack3_fst {α : Type} (Q : Policy) (x y z : Bits f)
    (k : Bits f → Bits f → Bits f → α × Flags) :
    (Q.unpack3 x y z k).1 = (k (flBits Q x) (flBits Q y) (flBits Q z)).1 := by
  unfold Policy.unpack3 flBits; cases Q.flushInput f <;> rfl

private theorem flBits_ns (env : Env) {flO : Flags} (hfo : (P env).flushOutput f = some flO)
    (a : Bits f) : (flBits (P env) a).isSubnormal = false := by
  have h1 := (flushInput_isSome_eq (f := f) env).trans (flushOutput_isSome_eq (f := f) env).symm
  cases hfi : (P env).flushInput f with
  | none => simp [hfi, hfo] at h1
  | some _ =>
    unfold flBits flushIn; rw [hfi]; cases hs : a.isSubnormal
    · simp [hs]
    · simp only [↓reduceIte, Bits.isSubnormal]
      exact congrArg Value.isSubnormal (Spec.decode_zero hf.wf a.sign)

private theorem rlz_inf (env : Env) (s : Bool) :
    realize f.toCore (toCfg env) (.inf s) = ofIEEE (Spec.inf f s) := inf_toCore s

private theorem rlz_nan (env : Env) :
    realize f.toCore (toCfg env) .nan = ofIEEE ((P env).invalid f).1 := a64DefaultNaN_toCore

private theorem rlz_fin (env : Env) (q : Rat) (zs : Option Bool) (b : Bool)
    (hz : q = 0 → b = zeroSign (toMode env.mode) zs) :
    realize f.toCore (toCfg env) (.fin q zs) = ofIEEE ((P env).finite f env.mode q b).1 := by
  change roundsWithFlushEval f.toCore (toMode env.mode) _ ((P env).tininess == .beforeRounding) q
      zs = _
  rw [← flushOutput_isSome_eq env, ← policy_finite_eq_roundsWithFlushEval (f :=
      f) (P env) env.mode q zs]
  unfold Policy.finite; split <;> simp_all

omit hf in private theorem inf_isZero (s : Bool) : (Value.inf s : Value f).isZero = false := rfl
omit hf in private theorem nan_isZero (s : Bool) (m : Nat) : (Value.nan s m : Value f).isZero =
    false := by
  simp only [Value.isZero, Value.cls]; split <;> rfl

omit hf in
private theorem fin_isZero {s : Bool} {be m : Nat} :
    (Value.finite s be m : Value f).isZero = decide ((Value.finite s be m : Value f).rat = 0) := by
  have hq := Rat.ne_of_gt (two_zpow_pos (Value.finite s be m : Value f).qexp)
  have hs := Value.signRat_ne_zero s
  have hp : (0 : Rat) < 2 ^ f.fracBits := by exact_mod_cast Nat.two_pow_pos f.fracBits
  cases be <;> cases m <;>
    simp [Value.isZero, Value.cls, Value.rat, Value.toRat?_finite, Value.sig, Rat.mul_eq_zero, hq,
        hs]
  all_goals exact (decide_eq_false (by grind [Rat.natCast_nonneg])).symm

omit hf in
private theorem fin_sign {s : Bool} {be m : Nat} :
    0 ≤ Value.signRat s * (Value.finite s be m : Value f).rat := by
  simp only [Value.rat, Value.toRat?_finite, Option.getD_some, ← Rat.mul_assoc,
    Value.signRat_mul_self, Rat.one_mul]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (two_zpow_pos _))

omit hf in
private theorem sign_mul {a b : Rat} {sa sb : Bool}
    (ha : 0 ≤ Value.signRat sa * a) (hb : 0 ≤ Value.signRat sb * b) :
    0 ≤ Value.signRat (sa ^^ sb) * (a * b) := by
  have := Rat.mul_nonneg ha hb
  cases sa <;> cases sb <;> simp [Value.signRat] at this ⊢ <;> grind

omit hf in
private theorem zs_add (rm : RoundingMode) {p q : Rat} {sp sq : Bool}
    (hp : 0 ≤ Value.signRat sp * p) (hq : 0 ≤ Value.signRat sq * q) (h : p + q = 0) :
    (if decide (p = 0) && decide (q = 0) && (sp == sq) then sq else rm == .down) =
      zeroSign (toMode rm) (if sp = sq then some sq else none) := by
  cases sp <;> cases sq <;> simp [zeroSign, Value.signRat, toMode_eq_rdn_iff] at hp hq ⊢ <;> grind

omit hf in
private theorem sumZS_eq (rm : RoundingMode) {sa sb : Bool} {ba ma bb mb : Nat}
    (h : (Value.finite sa ba ma : Value f).rat + (Value.finite sb bb mb : Value f).rat = 0) :
    Spec.sumZeroSign f rm (.finite sa ba ma) (.finite sb bb mb) =
      zeroSign (toMode rm) (if sa = sb then some sb else none) := by
  have := zs_add rm (fin_sign (f := f)) (fin_sign (f := f)) h
  simp [Spec.sumZeroSign, fin_isZero, Value.sign]; grind

omit hf in
private theorem noNaN {dn : Bool} {ops : List (Bits f)}
    (h : AArch64Float.selectNaN dn ops = none) (a : Bits f) (ha : a ∈ ops) : a.isNaN = false := by
  unfold AArch64Float.selectNaN at h
  cases hs : ops.find? Bits.isSNaN <;> simp [hs] at h
  cases hn : ops.find? Bits.isNaN <;> simp [hn] at h
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hn a ha)

/-! ## 3. Functional & WP Equivalences -/

section Ops
open Lean

local macro "a64_unpack2a" : tactic => do
  let (e, a, b, a', b', fa, fb) :=
    (mkIdent `env, mkIdent `a, mkIdent `b, mkIdent `a', mkIdent `b', mkIdent `hfa, mkIdent `hfb)
  `(tactic| (
    unfold AArch64Eval.withNaN; dsimp only
    rw [unpack2_fst, ← flushInput_isSome_eq $e, ← of_flBits, ← of_flBits]
    generalize $fa : flBits (P $e) $a = $a'; generalize $fb : flBits (P $e) $b = $b'))

local macro "a64_unpack2" : tactic => do
  let (e, a', b', ha, hb) := (mkIdent `env, mkIdent `a', mkIdent `b', mkIdent `ha, mkIdent `hb)
  `(tactic| (
    a64_unpack2a; rw [toCfg_dn, a64NaN2_toCore $e $a' $b']
    cases hn : (P $e).nan.nan2 $a' $b'; rotate_left; · rfl
    simp only [Option.map_none]
    have $ha := noNaN hn $a' (by simp); have $hb := noNaN hn $b' (by simp)))

local macro "mk_a64" nm:ident op:ident wp:ident "(" bs:bracketedBinder* ")" "[" args:term,* "]"
    ":" qt:term ":=" rhs:term "|" ePrf:term : command => do
  let S := Name.mkSimple; let I := mkIdent
  let s := nm.getId.eraseMacroScopes.toString
  let oid := op.getId.eraseMacroScopes
  let ws := wp.getId.eraseMacroScopes.toString
  let env := I `env
  let (en, pn, dn) := (I (S s!"{s}_eq"), I (S s!"param_{s}_wp_iff"), I (S s!"default_{s}_wp_iff"))
  let (ef, pf, df) := (I (`AArch64Eval ++ oid), I (`AArch64ParamFloat ++ oid),
      I (`AArch64DefaultFloat ++ oid))
  let (wpf, dwpf) := (I (`AArch64Eval ++ S s!"{ws}_wp_iff"),
      I (`AArch64Eval ++ S s!"default_{ws}_wp_iff"))
  `(theorem $en ($env : Env) $bs* : $ef (toCfg $env) $args* = $rhs := $ePrf
    theorem $pn ($env : Env) $bs* (Q : $qt → Prop) : $pf (toCfg $env) $args* Q ↔ Q $rhs :=
      ($wpf (toCfg $env) ..).trans (by
        change Q ($ef (toCfg $env) $args*) ↔ _; rw [← $en:term]; all_goals assumption)
    theorem $dn $bs* (Q : $qt → Prop) : $df $args* Q ↔ Q (let $env : Env := .default; $rhs) :=
      ($dwpf ..).trans (by
        change Q ($ef (toCfg .default) $args*) ↔ _; rw [← $en:term]; all_goals assumption))

local macro "mk_a64" nm:ident "(" bs:bracketedBinder* ")" "[" args:term,* "]"
    ":" qt:term ":=" rhs:term "|" ePrf:term : command =>
  `(mk_a64 $nm $nm $nm ($bs*) [$args,*] : $qt := $rhs | $ePrf)

local macro "mk_bin" op:ident wp:ident ":=" ePrf:term : command => do
  let sf := mkIdent (`Spec ++ op.getId.eraseMacroScopes)
  let (env, a, b) := (mkIdent `env, mkIdent `a, mkIdent `b)
  `(mk_a64 $op $op $wp (($a $b : Bits f)) [(ofIEEE $a), (ofIEEE $b)] : CBits f.toCore :=
      ofIEEE ($sf f $env $a $b).1 | $ePrf)

local macro "mk_bin" op:ident ":=" ePrf:term : command => `(mk_bin $op $op := $ePrf)

mk_bin fadd := by
  unfold AArch64Eval.fadd Spec.fadd Spec.add; a64_unpack2
  rw [val_decode a', val_decode b']
  cases hda : decode a' <;> cases hdb : decode b' <;>
    simp_all [Bits.isNaN, Value.isNaN, Val.add, rlz_inf]
  · exact rlz_fin env _ _ _ (sumZS_eq env.mode)
  · rename_i sa sb; cases sa <;> cases sb <;> simp [rlz_inf, rlz_nan]

mk_bin fsub := by
  unfold AArch64Eval.fsub Spec.fsub Spec.sub; a64_unpack2
  rw [neg_toCore b', val_decode a', val_decode (Spec.neg f b'), Spec.decode_neg]
  cases hda : decode a' <;> cases hdb : decode b' <;>
    simp_all [Bits.isNaN, Value.isNaN, Val.add, rlz_inf]
  · rename_i sa bea ma sb beb mb
    rw [show (Value.finite sa bea ma : Value f).rat - (Value.finite sb beb mb : Value f).rat =
        (Value.finite sa bea ma : Value f).rat + (Value.finite (!sb) beb mb : Value f).rat by
      cases sb <;> simp only [Value.rat, Value.toRat?, Option.getD_some, Value.sig, Value.qexp,
        Value.signRat, Bool.not_false, Bool.not_true] <;> grind]
    exact rlz_fin env _ _ _ (sumZS_eq env.mode)
  · rename_i sa sb; cases sa <;> cases sb <;> simp [rlz_inf, rlz_nan]

mk_bin fmul := by
  unfold AArch64Eval.fmul Spec.fmul Spec.mul; a64_unpack2
  rw [val_decode a', val_decode b', ← Ref.decode_sign a', ← Ref.decode_sign b']
  cases hda : decode a' <;> cases hdb : decode b' <;>
    simp_all [Bits.isNaN, Value.isNaN, Value.sign, inf_isZero, fin_isZero, Val.mul, bne_xor]
  · exact rlz_fin env _ _ _ fun _ => rfl
  all_goals try split
  all_goals simp_all [Val.exact, rlz_inf, rlz_nan, Bool.xor_comm]

mk_bin fnmul := by
  unfold AArch64Eval.fnmul Spec.fnmul Spec.fneg; rw [fmul_eq env a b, neg_toCore]

mk_bin fdiv := by
  unfold AArch64Eval.fdiv Spec.fdiv Spec.div; a64_unpack2
  rw [val_decode a', val_decode b', ← Ref.decode_sign a', ← Ref.decode_sign b']
  cases hda : decode a' <;> cases hdb : decode b' <;>
    simp_all [Bits.isNaN, Value.isNaN, Value.sign, fin_isZero, Val.div, bne_xor]
  · split
    · split <;> simp_all [Val.exact, rlz_inf, rlz_nan]
    · simp_all [Val.exact]; exact rlz_fin env _ _ _ fun _ => rfl
  · simpa [Val.exact, Policy.finite, Spec.zero, zeroSign] using rlz_fin env 0 (some _) _ fun _ =>
      rfl
  · exact rlz_inf env _
  · exact rlz_nan env

mk_a64 fsqrt ((a : Bits f)) [(ofIEEE a)] : CBits f.toCore := ofIEEE (Spec.fsqrt f env a).1 | by
  unfold AArch64Eval.fsqrt AArch64Eval.withNaN Spec.fsqrt Spec.sqrt; dsimp only
  rw [unpack1_fst, ← flushInput_isSome_eq env, ← of_flBits]
  generalize flBits (P env) a = a'; rw [toCfg_dn, a64NaN1_toCore env a']
  cases hn : (P env).nan.nan1 a' with
  | some _ => rfl
  | none =>
    have := noNaN hn a' (by simp); rw [val_decode a']
    cases hda : decode a' with
    | nan _ _ => simp_all [Bits.isNaN, Value.isNaN]
    | inf s => cases s <;> simp [Val.sqrt, rlz_inf, rlz_nan]
    | finite s be m =>
      simp only [Option.map_none, Val.sqrt, Value.sign, fin_isZero]
      split
      · have h0 := Spec.eq_zero_of_isZero hf.wf (a := a') (by simp [Bits.isZero, fin_isZero, *])
        rw [← Ref.decode_sign, hda] at h0; simp only [*, decide_true, ↓reduceIte]
        simpa [Policy.finite, Spec.zero, Value.sign] using rlz_fin env 0 (some s) s fun _ => rfl
      · cases s
        · have hpos : 0 < (decode a').rat := by
            have := fin_sign (f := f) (s := false) (be := be) (m :=
                m); simp [Value.signRat] at this; grind
          simp only [*, decide_false, Bool.false_eq_true, ↓reduceIte, realize, realizeModeEval]
          rw [← flushOutput_isSome_eq env, ← hda]
          exact (sqrtPosP_eq_sqrtRoundsWithFlushEval (P env) env.mode hpos).symm
        · simp [*, rlz_nan]

local macro "mk_fma" op:ident ":=" ePrf:term : command => do
  let sf := mkIdent (`Spec ++ op.getId.eraseMacroScopes)
  let (env, x, y, z) := (mkIdent `env, mkIdent `x, mkIdent `y, mkIdent `z)
  `(mk_a64 $op $op fmadd (($x $y $z : Bits f)) [(ofIEEE $x), (ofIEEE $y),
      (ofIEEE $z)] : CBits f.toCore :=
      ofIEEE ($sf f $env $x $y $z).1 | $ePrf)

mk_fma fmadd := by
  unfold AArch64Eval.fmadd Spec.fmadd Spec.fma; dsimp only
  rw [unpack3_fst, ← flushInput_isSome_eq env, ← of_flBits, ← of_flBits, ← of_flBits]
  generalize flBits (P env) x = x'; generalize flBits (P env) y = y';
      generalize flBits (P env) z = z'
  rw [toCfg_dn, a64NaN3_toCore env x' y' z']
  cases hn : (P env).nan.nan3 x' y' z' with
  | some r =>
    simp only [Option.map_some, isQNaN_toCore, isNaN_toCore,
      show (P env).fmaZeroInfQNaN = true from rfl, Bool.true_and]
    have h0 (q : Rat) : (q == 0) = decide (q = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [val_decode x', val_decode y']
    cases decode x' <;> cases decode y' <;>
        simp [Value.isInf, inf_isZero, nan_isZero, fin_isZero, h0]
    all_goals split <;> first | rfl | exact rlz_nan env
  | none =>
    have := noNaN hn x' (by simp); have := noNaN hn y' (by simp); have := noNaN hn z' (by simp)
    rw [val_decode x', val_decode y', val_decode z']
    cases hdx : decode x' <;> cases hdy : decode y' <;> cases hdz : decode z' <;>
      simp_all [Bits.isNaN, Value.isNaN, Value.isInf, Value.sign, inf_isZero, fin_isZero, Val.mul,
          bne_xor]
    · exact rlz_fin env _ _ _ fun h => by
        simpa [fin_isZero, bne_xor] using zs_add env.mode (sign_mul fin_sign fin_sign) fin_sign h
    all_goals try split
    all_goals simp_all [Val.add, rlz_inf, rlz_nan, Bool.xor_comm]
    all_goals (split <;> simp_all [rlz_inf, rlz_nan, eq_comm])

mk_fma fmsub := by unfold AArch64Eval.fmsub Spec.fmsub Spec.fneg; rw [neg_toCore x, fmadd_eq]
mk_fma fnmadd := by
  unfold AArch64Eval.fnmadd Spec.fnmadd Spec.fneg; rw [neg_toCore x, neg_toCore z, fmadd_eq]
mk_fma fnmsub := by unfold AArch64Eval.fnmsub Spec.fnmsub Spec.fneg; rw [neg_toCore z, fmadd_eq]

theorem fneg_eq (a : Bits f) : AArch64Eval.fneg (ofIEEE a) = ofIEEE (Spec.fneg f a) := neg_toCore a
theorem param_fneg_wp_iff (a : Bits f) (Q : CBits f.toCore → Prop) :
    AArch64ParamFloat.fneg (ofIEEE a) Q ↔ Q (ofIEEE (Spec.fneg f a)) := neg_toCore a ▸ Iff.rfl
theorem default_fneg_wp_iff (a : Bits f) (Q : CBits f.toCore → Prop) :
    AArch64DefaultFloat.fneg (ofIEEE a) Q ↔ Q (ofIEEE (Spec.fneg f a)) := neg_toCore a ▸ Iff.rfl

theorem fabs_eq (a : Bits f) : AArch64Eval.fabs (ofIEEE a) = ofIEEE (Spec.fabs f a) := abs_toCore a
theorem param_fabs_wp_iff (a : Bits f) (Q : CBits f.toCore → Prop) :
    AArch64ParamFloat.fabs (ofIEEE a) Q ↔ Q (ofIEEE (Spec.fabs f a)) := abs_toCore a ▸ Iff.rfl
theorem default_fabs_wp_iff (a : Bits f) (Q : CBits f.toCore → Prop) :
    AArch64DefaultFloat.fabs (ofIEEE a) Q ↔ Q (ofIEEE (Spec.fabs f a)) := abs_toCore a ▸ Iff.rfl

private theorem cvt_eq {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (a : Bits src) (hh : (P env).convertHook env.mode src dst a = none) :
    (let a' := (ofIEEE a).flush (flushes (toCfg env) src.toCore)
     if a'.isNaN then AArch64ParamFloat.convertNaN env.dn src.toCore dst.toCore a'
     else realize dst.toCore (toCfg env) a'.val) =
      ofIEEE (Spec.convert (P env) env.mode src dst a).1 := by
  unfold Spec.convert; rw [hh, unpack1_fst, ← flushInput_isSome_eq env, ← of_flBits]
  generalize flBits (P env) a = a'; dsimp only; rw [isNaN_toCore a', val_decode a']
  cases hda : decode a' <;> simp only [Bits.isNaN, hda, Value.isNaN, Bool.false_eq_true,
      ↓reduceIte, Val.exact, Value.sign]
  · exact rlz_fin (f := dst) env _ _ _ fun _ => rfl
  · exact rlz_inf env _
  · exact a64ConvertNaN_eq env.dn a'

theorem fcvt_eq {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (hahp : env.ahp = false) (a : Bits src) :
    AArch64Eval.fcvt (toCfg env) (ofIEEE a) = ofIEEE (Spec.fcvt env src dst a).1 :=
  cvt_eq { env with fz16 := false } a (by simp [aarch64Policy, hahp])

theorem param_fcvt_wp_iff {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (hahp : env.ahp = false) (a : Bits src) (Q : CBits dst.toCore → Prop) :
    AArch64ParamFloat.fcvt (toCfg env) (ofIEEE a) Q ↔ Q (ofIEEE (Spec.fcvt env src dst a).1) :=
  (AArch64Eval.fcvt_wp_iff (toCfg env) (ofIEEE a) Q).trans (fcvt_eq (dst :=
      dst) env hahp a ▸ Iff.rfl)

theorem default_fcvt_wp_iff {src dst : Format} [src.IsWF] [dst.IsWF]
    (a : Bits src) (Q : CBits dst.toCore → Prop) :
    AArch64DefaultFloat.fcvt (ofIEEE a) Q ↔ Q (ofIEEE (Spec.fcvt .default src dst a).1) :=
  (AArch64Eval.default_fcvt_wp_iff (ofIEEE a) Q).trans (fcvt_eq (dst :=
      dst) .default rfl a ▸ Iff.rfl)

mk_a64 bfcvt ((a : Bits .binary32)) [(ofIEEE a)] : CBits Format.bfloat16.toCore :=
    ofIEEE (Spec.bfcvt env a).1 |
  cvt_eq (src := .binary32) (dst := .bfloat16) env a
    (by simp [aarch64Policy, ahpHook, Format.bfloat16, Format.binary32, Format.binary16])

mk_a64 ofRat ((q : Rat)) [q] : CBits f.toCore :=
    ofIEEE ((P env).finite f env.mode q false).1 | rlz_fin env q (some false) false fun _ => rfl

mk_a64 ofInt ofInt ofRat ((n : Int)) [n] : CBits f.toCore :=
    ofIEEE (Spec.ofInt (P env) f env.mode n).1 | ofRat_eq env n

mk_a64 scvtf ofInt ofRat ({w : Nat} (x : BitVec w)) [x.toInt] : CBits f.toCore :=
    ofIEEE (Spec.scvtf f env x).1 | ofInt_eq env x.toInt

mk_a64 ucvtf ofInt ofRat ({w : Nat} (x : BitVec w)) [(x.toNat : Int)] : CBits f.toCore :=
    ofIEEE (Spec.ucvtf f env x).1 | ofInt_eq env x.toNat

mk_a64 minMax ((max : Bool) (a b : Bits f)) [max, (ofIEEE a), (ofIEEE b)] :
    CBits f.toCore := ofIEEE (Spec.minMax f env max a b).1 | by
  unfold AArch64Eval.minMax Spec.minMax; a64_unpack2; unfold Spec.minMaxCore; dsimp only
  rw [show ((ofIEEE a').val.cmp (ofIEEE b').val == some (if max then .gt else .lt)) =
      (bif max then Spec.cmp f a' b' == .gt else Spec.cmp f a' b' == .lt) by
    rw [val_cmp_eq_cmp]; cases max <;> cases Spec.cmp f a' b' <;> rfl]
  generalize (bif max then Spec.cmp f a' b' == .gt else Spec.cmp f a' b' == .lt) = c
  have ⟨r, hr1, hr2, hrm⟩ : ∃ r, (if c = true then ofIEEE a' else ofIEEE b') = ofIEEE r ∧
      (if c = true then a' else b') = r ∧ (r = a' ∨ r = b') := by
    cases c
    · exact ⟨b', rfl, rfl, Or.inr rfl⟩
    · exact ⟨a', rfl, rfl, Or.inl rfl⟩
  rw [hr1, hr2, val_decode r]
  have hr_nn : r.isNaN = false := hrm.elim (· ▸ ha) (· ▸ hb)
  cases hdr : decode r with
  | nan _ _ => simp [Bits.isNaN, hdr, Value.isNaN] at hr_nn
  | inf _ => simp [Value.isInf]
  | finite s be m =>
    simp only [Value.isInf, Bool.false_eq_true, ↓reduceIte, fin_isZero]
    generalize hq : (Value.finite s be m : Value f).rat = q
    by_cases hq0 : q = 0
    · simp only [hq0, beq_self_eq_true, decide_true, ↓reduceIte, sign_toCore, zero_toCore];
        cases max <;> rfl
    · simp only [beq_eq_false_iff_ne.mpr hq0, Bool.false_eq_true, ↓reduceIte]
      have hround : (roundBits f env.mode q).1 = r := by
        simpa [hdr, hq] using congrArg Prod.fst
          (roundBits_rat hf.wf env.mode r (by simp [hdr, Value.isFinite]) (by rwa [hdr, hq]))
      congr 1; unfold Policy.finite Policy.roundBits Policy.round
      simp only [hq0, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hfo : (P env).flushOutput f with
      | none =>
        dsimp only
        cases (P env).exactTinyUnderflow && (P env).isTiny f env.mode q <;>
          (simp only [roundWith_eq]; exact hround.symm)
      | some flO =>
        have hge := normal_abs_ge_minNormal
          (hrm.elim (· ▸ hfa ▸ flBits_ns env hfo a) (· ▸ hfb ▸ flBits_ns env hfo b))
          (by unfold CBits.toRat?; rw [val_decode r, hdr]; exact congrArg some hq) hq0
        have hnt : isTinyWith (P env).tininess f env.mode q = false :=
          decide_eq_false (by unfold Rat.abs at hge; split at hge <;> grind)
        simp only [hnt, Bool.false_eq_true, and_false, ↓reduceIte, roundWith_eq]; exact hround.symm

mk_bin fmin minMax := minMax_eq env false a b
mk_bin fmax minMax := minMax_eq env true a b

mk_a64 minMaxNum ((max : Bool) (a b : Bits f)) [max, (ofIEEE a), (ofIEEE b)] :
    CBits f.toCore := ofIEEE (Spec.minMaxNum f env max a b).1 | by
  unfold AArch64Eval.minMaxNum Spec.minMaxNum
  rw [isQNaN_toCore a, isQNaN_toCore b, inf_toCore max]
  cases a.isQNaN <;> cases b.isQNaN <;> exact minMax_eq env max _ _

mk_bin fminnm minMaxNum := minMaxNum_eq env false a b
mk_bin fmaxnm minMaxNum := minMaxNum_eq env true a b

mk_a64 compare ((signaling : Bool) (a b : Bits f)) [(ofIEEE a), (ofIEEE b)] :
    Option Ordering := (Spec.compare (P env) f signaling a b).1.toOrdering | by
  unfold AArch64Eval.compare Spec.compare; dsimp only
  rw [unpack2_fst, ← flushInput_isSome_eq env, ← of_flBits, ← of_flBits]
  exact val_cmp_eq_cmp _ _

local macro "mk_fcmp" op:ident sig:term : command => do
  let id := op.getId.eraseMacroScopes; let s := id.toString; let S := Name.mkSimple
  let sf := mkIdent (`Spec ++ id)
  let en := mkIdent (S s!"{s}_eq"); let cn := mkIdent (S s!"cmpPred_{s}_eq")
  let (env, a, b) := (mkIdent `env, mkIdent `a, mkIdent `b)
  `(mk_a64 $op compare compare (($a $b : Bits f)) [(ofIEEE $a), (ofIEEE $b)] : Option Ordering :=
      (cmpOfNZCV ($sf f $env $a $b).1).toOrdering | by
        unfold $sf Spec.fpCompare; rw [cmpOfNZCV_nzcv]; exact compare_eq $env $sig $a $b
    theorem $cn ($env : Env) (p : IEEEFloat.CmpPred) ($a $b : Bits f) :
        AArch64Eval.cmpPred (toCfg $env) (cmpPredToCore p) (ofIEEE $a) (ofIEEE $b) =
          p.holds (cmpOfNZCV ($sf f $env $a $b).1) := by
      unfold AArch64Eval.cmpPred; rw [$en:term $env $a $b, cmpPred_holds_eq])

mk_fcmp fcmp false
mk_fcmp fcmpe true

mk_a64 cmpPred ((p : IEEEFloat.CmpPred) (a b : Bits f))
    [(cmpPredToCore p), (ofIEEE a), (ofIEEE b)] : Bool :=
    IEEEFloat.CmpPred.spec (P env) f p a b | by
  unfold AArch64Eval.cmpPred; rw [compare_eq env false a b, cmpPred_holds_eq,
      IEEEFloat.CmpPred.spec_eq_holds]; rfl

mk_a64 toFixed ((rm : RoundingMode) (signed : Bool) {w : Nat} (hw : signed = true →
    w ≠ 0) (a : Bits f))
    [(toMode rm), signed, w, (ofIEEE a)] : BitVec w := (Spec.toFixed f env rm signed w a).1 | by
  unfold AArch64Eval.toFixed Spec.toFixed
  rw [toInt_eq_toIntCoreEval (P env) rm signed hw a, flushInput_isSome_eq env]
  congr 1; exact funext fun b => a64IntInvalid_toCore signed w b.raw

local macro "mk_fcvt" c:ident rm:term : command => do
  let S := Name.mkSimple; let I := mkIdent
  let cs := c.getId.eraseMacroScopes.toString
  let (sn, un) := (I (S s!"fcvt{cs}s"), I (S s!"fcvt{cs}u"))
  let (ssf, usf) := (I (`Spec ++ S s!"fcvt{cs}s"), I (`Spec ++ S s!"fcvt{cs}u"))
  let (env, w, hw, a) := (I `env, I `w, I `hw, I `a)
  `(mk_a64 $sn $sn toFixed ({$w : Nat} ($hw : $w ≠ 0) ($a : Bits f)) [$w,
      (ofIEEE $a)] : BitVec $w :=
      ($ssf f $env $w $a).1 | toFixed_eq $env $rm true (fun _ => $hw) $a
    mk_a64 $un $un toFixed (($w : Nat) ($a : Bits f)) [$w, (ofIEEE $a)] : BitVec $w :=
      ($usf f $env $w $a).1 | toFixed_eq $env $rm false (by simp) $a)

mk_fcvt z .towardZero
mk_fcvt n .nearestEven
mk_fcvt a .nearestAway
mk_fcvt m .down
mk_fcvt p .up

end Ops

/-! ## 4. Non-Trapping `AArch64Float.EnvOps` Transfer -/

theorem eq_of_finish_ok {α : Type} {impl : TrapImpl} {env : Env}
    {flushed : Bool} {r : α × Flags} {x : α} {fl : Flags}
    (hok : finish impl env flushed r = .ok x fl) : x = r.1 :=
  (hok ▸ finish_permitted impl env flushed r).2.1

end Helpers

end ArchFloatHardwareEquiv.AArch64

end
