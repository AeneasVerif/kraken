/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Soundness.Policy
public import IEEEFloat.C.Permitted
public import IEEEFloat.Core.LeanFloat
public import IEEEFloat.Core.LeanFloatCompare
public import IEEEFloat.Core.LeanFloatInt
public import IEEEFloat.Core.LeanFloatSInt
public import IEEEFloat.Core.OfScientific

public section

/-!
# Soundness for C11 Annex F (`IEEEFloat.C.Permitted`) & Lean Core `Float`/`Float32`

Proves every C11 Annex F operation and Lean core `Float` (`binary64`) / `Float32` (`binary32`)
operation sound against both `NondetFloat` (`*_gradual_sound`) and `NondetMaybeFlushFloat`
(`*_sound`, via lattice refinement).
-/

namespace Soundness.CoreAndC

open IEEEFloat IEEEFloat.Spec IEEEFloat.C IEEEFloat.Core Soundness.Bridge
open NondetFloatCore (Ideal WP minMaxCore minMaxNumCore)
open NondetFloatCore renaming Bits → CoreBits

/-! ## Section 1: `IEEEFloat.C.refPolicy` & `QuietRel` Transfer -/

private theorem refQNaN_valid {f : Format} (hf : f.WF) (s : Bool) :
    (Value.nan s (Value.quietBit f) : Value f).Valid :=
  ⟨Nat.two_pow_pos _,
    Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; lia)⟩

private theorem refQNaN_isQNaN {f : Format} (hf : f.WF) (s : Bool) : (refQNaN f s).isQNaN = true :=
    by
  have hpos : 0 < Value.quietBit f := Nat.two_pow_pos _
  simp [refQNaN, Bits.isQNaN, decode_encode (refQNaN_valid hf s), Value.isQNaN, Value.cls,
      Nat.div_self hpos]

private theorem refQNaN_isNaN {f : Format} (hf : f.WF) (s : Bool) : (refQNaN f s).isNaN = true := by
  simp [refQNaN, Bits.isNaN, decode_encode (refQNaN_valid hf s), Value.isNaN]

theorem refPolicy_admissible {f : Format} [hf : f.IsWF] : PolicyAdmissible refPolicy f := by
  refine ⟨refNaN_lawful, ?_, ?_, ?_, refQNaN_isQNaN hf.wf false⟩ <;>
    (intros
     exact ⟨_, _, by simp only [refPolicy, refNaN, *, ↓reduceIte]; rfl, refQNaN_isQNaN hf.wf _⟩)

theorem refPolicy_coreCompatible (f : Format) [hf : f.IsWF] : refPolicy.CoreCompatible f := by
  refine ⟨rfl, rfl, refNaN_lawful, ?_, ?_, ?_⟩ <;>
    (intros; simp only [refPolicy, refNaN, *, ↓reduceIte, Option.map_some, refQNaN_isNaN hf.wf])

private theorem quietRel_allows_realize_gen {f : Format} [f.IsWF]
    {R : Ideal → WP (CoreBits f.toCore)} {ideal : Ideal} {x r : Bits f}
    (hnan : ∀ Q, (R .nan) Q → ∀ y, y.isQNaN = true → Q y)
    (hnonNaN : ideal ≠ .nan → (R ideal) (·.val ≠ .nan))
    (hq : QuietRel r x) (hx : (R ideal).Allows (ofIEEE x)) : (R ideal).Allows (ofIEEE r) := by
  cases hxn : x.isNaN
  · exact hq.1 hxn ▸ hx
  · cases ideal with
    | nan => exact fun Q hQ => hnan Q hQ _ ((isQNaN_toCore r).trans (hq.2 hxn))
    | _ => exact absurd (val_nan hxn) (hx _ (hnonNaN (by intro h; cases h)))

/-- `QuietRel` preserves gradual `NondetFloat.realize`. -/
theorem quietRel_allows_realize_gradual {f : Format} [f.IsWF] {ideal : Ideal}
    {x r : Bits f} (hq : QuietRel r x) (hx : (NondetFloat.realize f.toCore ideal).Allows (ofIEEE
        x)) :
    (NondetFloat.realize f.toCore ideal).Allows (ofIEEE r) :=
  quietRel_allows_realize_gen (fun _ h => h) (fun hne => by
    cases ideal with
    | nan => exact absurd rfl hne
    | inf _ => simp [NondetFloat.realize, inf_toCore, val_inf (a := inf f _) (decode_encode (v :=
        Value.inf _) trivial)]
    | fin _ _ => exact fun _ h hv => by rw [NondetFloat.Rounds, hv] at h; exact h
    | sqrt _ => exact fun _ ⟨_, hv, _⟩ => by simp [hv]) hq hx

theorem quietRel_allows_realize {f : Format} [f.IsWF] {ideal : Ideal}
    {x r : Bits f} (hq : QuietRel r x) (hx : (NondetMaybeFlushFloat.realize f.toCore ideal).Allows
        (ofIEEE x)) :
    (NondetMaybeFlushFloat.realize f.toCore ideal).Allows (ofIEEE r) :=
  quietRel_allows_realize_gen (fun _ h => h) (fun hne => by
    cases ideal with
    | nan => exact absurd rfl hne
    | inf _ => simp [NondetMaybeFlushFloat.realize, inf_toCore, val_inf (a :=
        inf f _) (decode_encode (v := Value.inf _) trivial)]
    | fin _ _ => exact fun _ h hv => by rw [NondetMaybeFlushFloat.Rounds, hv] at h; exact h
    | sqrt _ => exact fun _ ⟨_, hv, _⟩ => by simp [hv]) hq hx

section Helpers
variable {f : Format} [f.IsWF]

private theorem cBin_gradual_sound {op : BinOp} {ideal : Ideal} {a b r : Bits f}
    (ha : a.isSNaN = false) (hb : b.isSNaN = false) (hperm : BinOp.Permitted op a b r)
    (hx : PolicyAdmissible refPolicy f → refPolicy.flushInput f = none →
        refPolicy.flushOutput f = none →
      (NondetFloat.realize f.toCore ideal).Allows (ofIEEE (op.ref f a b)))
    (hzt : op.zeroTie a b = false := by rfl) :
    (NondetFloat.realize f.toCore ideal).Allows (ofIEEE r) :=
  quietRel_allows_realize_gradual
    (by simpa [BinOp.Permitted, BinOp.PermittedBy, ha, hb, hzt] using hperm)
    (hx refPolicy_admissible rfl rfl)

private theorem canon_qrel (x : Bits f) : QuietRel (canon x) x :=
  (QuietRel.of_not_isSNaN (isSNaN_canon x)).of_agree (isNaN_canon x) canon_of_not_isNaN

private theorem core_canon_gradual {W : WP (CoreBits f.toCore)} {x r : Bits f}
    (heq : refPolicy.CoreCompatible f → r = canon x) (h : W.Allows (ofIEEE x))
    (hW : ∀ Q (c : CoreBits f.toCore), c.isQNaN = true → W Q → W (fun y => y.isNaN = true → Q c)) :
    W.Allows (ofIEEE r) := fun Q hQ => by
  rw [heq (refPolicy_coreCompatible f)]
  cases hrn : x.isNaN
  · rw [canon_of_not_isNaN hrn]; exact h Q hQ
  · exact h _ (hW Q _ ((isQNaN_toCore _).trans ((canon_qrel x).2 hrn)) hQ) ((isNaN_toCore x).trans
      hrn)

private theorem core_arith_gradual {ideal : Ideal} {x : RoundingMode → Bits f} {r : Bits f}
    (hx : PolicyAdmissible refPolicy f → refPolicy.flushInput f = none →
        refPolicy.flushOutput f = none →
      ∀ rm, (NondetFloat.realize f.toCore ideal).Allows (ofIEEE (x rm)))
    (heq : refPolicy.CoreCompatible f → r = canon (x .nearestEven)) :
    (NondetFloat.realize f.toCore ideal).Allows (ofIEEE r) :=
  heq (refPolicy_coreCompatible f) ▸
    quietRel_allows_realize_gradual (canon_qrel _) (hx refPolicy_admissible rfl rfl .nearestEven)

private theorem core_minMax_gradual (max : Bool) {a b r : Bits f}
    (heq : refPolicy.CoreCompatible f → r = canon (minMax754 refPolicy f max a b).1) :
    (NondetFloat.minMax max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  core_canon_gradual heq (gradual_minMax754_sound refPolicy_admissible rfl max a b) fun Q c hc
      hQ => by
    unfold NondetFloat.minMax minMaxCore NondetFloat.compare at hQ ⊢; simp only [id_eq] at hQ ⊢
    by_cases hnan : ((ofIEEE a).isNaN || (ofIEEE b).isNaN) = true
    · simp only [hnan, ↓reduceIte] at hQ ⊢; exact fun _ _ _ => hQ c hc
    · simp only [hnan] at hQ ⊢
      have ha : (ofIEEE a).isNaN = false := by cases h : (ofIEEE a).isNaN <;> simp_all
      have hb : (ofIEEE b).isNaN = false := by cases h : (ofIEEE b).isNaN <;> simp_all
      cases (ofIEEE a).val.cmp (ofIEEE b).val with
      | none => simp_all
      | some o => cases o <;> cases max <;> simp_all

private theorem core_minMaxNum_gradual (max : Bool) {a b r : Bits f}
    (heq : refPolicy.CoreCompatible f → r = canon (minMaxNumber754 refPolicy f max a b).1) :
    (NondetFloat.minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  core_canon_gradual heq (gradual_minMaxNumber754_sound refPolicy_admissible rfl max a b) fun Q c
      hc hQ => by
    unfold NondetFloat.minMaxNum minMaxNumCore NondetFloat.compare at hQ ⊢;
        simp only [id_eq] at hQ ⊢
    cases ha : (ofIEEE a).isNaN <;> cases hb : (ofIEEE b).isNaN <;>
      simp only [ha, hb, Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true,
          ↓reduceIte] at hQ ⊢
    · cases (ofIEEE a).val.cmp (ofIEEE b).val with
      | none => simp_all
      | some o => cases o <;> cases max <;> simp_all
    · exact ⟨fun h => by simp at h, fun hs _ _ _ => hQ.2 hs c hc⟩
    · exact ⟨fun h => by simp at h, fun hs _ _ _ => hQ.2 hs c hc⟩
    · exact fun _ _ _ => hQ c hc

private theorem core_cmp_gradual (p : CmpPred) {a b : Bits f} {r : Bool}
    (heq : refPolicy.flushInput f = none → r = CmpPred.spec refPolicy f p a b) :
    (NondetFloat.cmpPred (cmpPredToCore p) (ofIEEE a) (ofIEEE b)).Allows r :=
  heq rfl ▸ gradual_cmpPred_sound (P := refPolicy) rfl p a b

private theorem core_ofInt_gradual {n : Int} {r : Bits f}
    (heq : refPolicy.flushOutput f = none → r = (Spec.ofInt refPolicy f .nearestEven n).1) :
    (NondetFloat.ofInt (f := f.toCore) n).Allows (ofIEEE r) :=
  heq rfl ▸ gradual_ofInt_sound (P := refPolicy) rfl .nearestEven n

private def satPolicy : Policy :=
  { refPolicy with
    intInvalid := fun signed w a =>
      (if a.isNaN then 0
       else if a.sign then (bif signed then BitVec.ofInt w (-(2 ^ (w - 1) : Int)) else 0)
       else (bif signed then BitVec.ofNat w (2 ^ (w - 1) - 1) else BitVec.allOnes w), {}) }

private theorem core_toInt_gradual {signed : Bool} {w : Nat} {a : Bits f} {r : BitVec w}
    (heq : satPolicy.flushInput f = none → satPolicy.SaturatingInt f →
      r = (Spec.toInt satPolicy f .towardZero signed w a).1) :
    (NondetFloat.toIntTrunc signed w (ofIEEE a)).Allows r :=
  heq rfl (fun _ _ _ => rfl) ▸ gradual_toInt_trunc_sound (P := satPolicy) rfl signed w a

end Helpers

/-! ## Section 2: C11 Annex F (`IEEEFloat.C.Permitted`) Soundness -/

section C11
variable {f : Format} [hf : f.IsWF]

local macro "mk_c11_binop" gName:ident sName:ident opTag:ident gOp:ident sOp:ident gradThm:ident
    lift:ident : command => `(
  theorem $gName {a b r : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false)
      (hperm : BinOp.Permitted $opTag a b r) : ($gOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
    cBin_gradual_sound ha hb hperm ($gradThm · · · .nearestEven a b)
  theorem $sName {a b r : Bits f} (ha : a.isSNaN = false) (hb : b.isSNaN = false)
      (hperm : BinOp.Permitted $opTag a b r) : ($sOp (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
    $lift ($gName ha hb hperm))

mk_c11_binop c_add_permitted_gradual_sound c_add_permitted_sound BinOp.add NondetFloat.add
    NondetMaybeFlushFloat.add
  gradual_add_sound add_gradual_to_maybeFlush
mk_c11_binop c_sub_permitted_gradual_sound c_sub_permitted_sound BinOp.sub NondetFloat.sub
    NondetMaybeFlushFloat.sub
  gradual_sub_sound sub_gradual_to_maybeFlush
mk_c11_binop c_mul_permitted_gradual_sound c_mul_permitted_sound BinOp.mul NondetFloat.mul
    NondetMaybeFlushFloat.mul
  gradual_mul_sound mul_gradual_to_maybeFlush
mk_c11_binop c_div_permitted_gradual_sound c_div_permitted_sound BinOp.div NondetFloat.div
    NondetMaybeFlushFloat.div
  gradual_div_sound div_gradual_to_maybeFlush

theorem c_sqrt_permitted_gradual_sound {a r : Bits f} (ha : a.isSNaN = false)
    (hperm : UnOp.Permitted .sqrt a r) : (NondetFloat.sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  quietRel_allows_realize_gradual
    (by simpa [UnOp.Permitted, UnOp.PermittedBy, UnOp.isExact, UnOp.ref, ha] using hperm)
    (gradual_sqrt_sound refPolicy_admissible rfl rfl .nearestEven a)

theorem c_sqrt_permitted_sound {a r : Bits f} (ha : a.isSNaN = false)
    (hperm : UnOp.Permitted .sqrt a r) : (NondetMaybeFlushFloat.sqrt (ofIEEE a)).Allows (ofIEEE
        r) :=
  sqrt_gradual_to_maybeFlush (c_sqrt_permitted_gradual_sound ha hperm)

theorem c_fma_permitted_gradual_sound {x y z r : Bits f}
    (hx : x.isSNaN = false) (hy : y.isSNaN = false) (hz : z.isSNaN = false)
    (hperm : FmaPermitted x y z r) : (NondetFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows
        (ofIEEE r) :=
  quietRel_allows_realize_gradual
    (by simpa [FmaPermitted, FmaPermittedBy, fmaRef, hx, hy, hz] using hperm)
    (gradual_fma_sound refPolicy_admissible rfl rfl .nearestEven x y z)

theorem c_fma_permitted_sound {x y z r : Bits f}
    (hx : x.isSNaN = false) (hy : y.isSNaN = false) (hz : z.isSNaN = false)
    (hperm : FmaPermitted x y z r) :
    (NondetMaybeFlushFloat.fma (ofIEEE x) (ofIEEE y) (ofIEEE z)).Allows (ofIEEE r) :=
  fma_gradual_to_maybeFlush (c_fma_permitted_gradual_sound hx hy hz hperm)

omit f hf in
theorem c_convert_permitted_gradual_sound {src dst : Format} [src.IsWF] [hdst : dst.IsWF]
    (hne : src ≠ dst) {a : Bits src} {r : Bits dst} (ha : a.isSNaN = false)
    (hperm : ConvertPermitted src dst a r) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  quietRel_allows_realize_gradual
    (by simpa [ConvertPermitted, ConvertPermittedBy, convertRef, hne, ha] using hperm)
    (gradual_convert_sound (P := refPolicy) rfl rfl (fun _ _ =>
        refQNaN_isQNaN hdst.wf _) .nearestEven a rfl)

omit f hf in
theorem c_convert_permitted_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (hne : src ≠ dst) {a : Bits src} {r : Bits dst} (ha : a.isSNaN = false)
    (hperm : ConvertPermitted src dst a r) :
    (NondetMaybeFlushFloat.convert (src := src.toCore) (dst :=
        dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  convert_gradual_to_maybeFlush (c_convert_permitted_gradual_sound hne ha hperm)

theorem c_toInt_permitted_gradual_sound {signed : Bool} {w : Nat} {a : Bits f} {r : BitVec w} {fl :
    Flags}
    (ha : a.isSNaN = false) (hperm : ToIntPermitted signed w a r fl) :
    (NondetFloat.toIntTrunc signed w (ofIEEE a)).Allows r := by
  let P : Policy := { refPolicy with intInvalid := fun _ w' _ =>
      (if h : w' = w then h ▸ r else 0#w', {}) }
  have heq : (Spec.toInt P f .towardZero signed w a).1 = r := by
    simp only [ToIntPermitted, ha, Bool.false_eq_true, ↓reduceIte] at hperm
    have h2 := hperm.2; simp only [Spec.toInt, Policy.unpack1, P, refPolicy, toIntRound?_towardZero]
    split at h2 <;> simp_all
  exact heq ▸ gradual_toInt_trunc_sound (P := P) rfl signed w a

theorem c_toInt_permitted_sound {signed : Bool} {w : Nat} {a : Bits f} {r : BitVec w} {fl : Flags}
    (ha : a.isSNaN = false) (hperm : ToIntPermitted signed w a r fl) :
    (NondetMaybeFlushFloat.toIntTrunc signed w (ofIEEE a)).Allows r :=
  toIntBy_gradual_to_maybeFlush (c_toInt_permitted_gradual_sound ha hperm)

end C11

/-! ## Section 3: Lean Core `Float` (`binary64`) and `Float32` (`binary32`) Soundness -/

/-- View a Lean core `Float` as a `NondetFloatCore.F64`. -/
abbrev ofFloat (x : Float) : CoreBits Format.binary64.toCore := ofIEEE (f :=
    Format.binary64) x.toBits.toBitVec

/-- View a Lean core `Float32` as a `NondetFloatCore.F32`. -/
abbrev ofFloat32 (x : Float32) : CoreBits Format.binary32.toCore := ofIEEE (f :=
    Format.binary32) x.toBits.toBitVec

local macro "mk_core_arith_quad" g64:ident s64:ident g32:ident s32:ident
    gop:ident sop:ident f64op:ident f32op:ident c64:ident c32:ident gradThm:ident lift:ident :
        command => `(
  theorem $g64 (a b : Float) : ($gop (ofFloat a) (ofFloat b)).Allows (ofFloat ($f64op a b)) :=
    core_arith_gradual ($gradThm · · · · _ _) ($c64 · a b)
  theorem $s64 (a b : Float) : ($sop (ofFloat a) (ofFloat b)).Allows (ofFloat ($f64op a b)) :=
    $lift ($g64 a b)
  theorem $g32 (a b : Float32) : ($gop (ofFloat32 a) (ofFloat32 b)).Allows (ofFloat32 ($f32op a
      b)) :=
    core_arith_gradual ($gradThm · · · · _ _) ($c32 · a b)
  theorem $s32 (a b : Float32) : ($sop (ofFloat32 a) (ofFloat32 b)).Allows (ofFloat32 ($f32op a
      b)) :=
    $lift ($g32 a b))

local macro "mk_core_minmax_quad" g64:ident s64:ident g32:ident s32:ident
    gop:ident sop:ident helper:ident flag:ident f64op:ident f32op:ident c64:ident c32:ident
        lift:ident : command => `(
  theorem $g64 (a b : Float) : ($gop $flag id (ofFloat a) (ofFloat b)).Allows (ofFloat ($f64op a
      b)) :=
    $helper $flag ($c64 · a b)
  theorem $s64 (a b : Float) : ($sop $flag id (ofFloat a) (ofFloat b)).Allows (ofFloat ($f64op a
      b)) :=
    $lift ($g64 a b)
  theorem $g32 (a b : Float32) : ($gop $flag id (ofFloat32 a) (ofFloat32 b)).Allows (ofFloat32
      ($f32op a b)) :=
    $helper $flag ($c32 · a b)
  theorem $s32 (a b : Float32) : ($sop $flag id (ofFloat32 a) (ofFloat32 b)).Allows (ofFloat32
      ($f32op a b)) :=
    $lift ($g32 a b))

local macro "mk_core_cmp_quad" g64:ident s64:ident g32:ident s32:ident
    pred:ident pCore:ident f64op:ident f32op:ident c64:ident c32:ident : command => `(
  theorem $g64 (a b : Float) : (NondetFloat.cmpPred $pCore (ofFloat a) (ofFloat b)).Allows ($f64op
      a b) :=
    core_cmp_gradual $pred ($c64 · a b)
  theorem $s64 (a b : Float) : (NondetMaybeFlushFloat.cmpPred $pCore (ofFloat a)
      (ofFloat b)).Allows ($f64op a b) :=
    cmpPred_gradual_to_maybeFlush ($g64 a b)
  theorem $g32 (a b : Float32) : (NondetFloat.cmpPred $pCore (ofFloat32 a) (ofFloat32 b)).Allows
      ($f32op a b) :=
    core_cmp_gradual $pred ($c32 · a b)
  theorem $s32 (a b : Float32) : (NondetMaybeFlushFloat.cmpPred $pCore (ofFloat32 a) (ofFloat32
      b)).Allows ($f32op a b) :=
    cmpPred_gradual_to_maybeFlush ($g32 a b))

local macro "mk_core_ofInt_quad" g64:ident s64:ident g32:ident s32:ident
    inTy:ident toI:ident f64op:ident f32op:ident c64:ident c32:ident : command => `(
  theorem $g64 (n : $inTy) : (NondetFloat.ofInt (f :=
      Format.binary64.toCore) ($toI n)).Allows (ofFloat ($f64op n)) :=
    core_ofInt_gradual ($c64 · n)
  theorem $s64 (n : $inTy) : (NondetMaybeFlushFloat.ofInt (f :=
      Format.binary64.toCore) ($toI n)).Allows (ofFloat ($f64op n)) :=
    ofInt_gradual_to_maybeFlush ($g64 n)
  theorem $g32 (n : $inTy) : (NondetFloat.ofInt (f :=
      Format.binary32.toCore) ($toI n)).Allows (ofFloat32 ($f32op n)) :=
    core_ofInt_gradual ($c32 · n)
  theorem $s32 (n : $inTy) : (NondetMaybeFlushFloat.ofInt (f :=
      Format.binary32.toCore) ($toI n)).Allows (ofFloat32 ($f32op n)) :=
    ofInt_gradual_to_maybeFlush ($g32 n))

local macro "mk_core_toInt_quad" g64:ident s64:ident g32:ident s32:ident
    signed:ident w:num f64op:ident f32op:ident c64:ident c32:ident : command => `(
  theorem $g64 (a : Float) : (NondetFloat.toIntTrunc $signed $w (ofFloat a)).Allows ($f64op
      a).toBitVec :=
    core_toInt_gradual ($c64 · · a)
  theorem $s64 (a : Float) : (NondetMaybeFlushFloat.toIntTrunc $signed $w (ofFloat a)).Allows
      ($f64op a).toBitVec :=
    toIntBy_gradual_to_maybeFlush ($g64 a)
  theorem $g32 (a : Float32) : (NondetFloat.toIntTrunc $signed $w (ofFloat32 a)).Allows ($f32op
      a).toBitVec :=
    core_toInt_gradual ($c32 · · a)
  theorem $s32 (a : Float32) : (NondetMaybeFlushFloat.toIntTrunc $signed $w (ofFloat32 a)).Allows
      ($f32op a).toBitVec :=
    toIntBy_gradual_to_maybeFlush ($g32 a))

mk_core_arith_quad float_add_gradual_sound float_add_sound float32_add_gradual_sound
    float32_add_sound
  NondetFloat.add NondetMaybeFlushFloat.add HAdd.hAdd HAdd.hAdd float64_add float32_add
      gradual_add_sound add_gradual_to_maybeFlush
mk_core_arith_quad float_sub_gradual_sound float_sub_sound float32_sub_gradual_sound
    float32_sub_sound
  NondetFloat.sub NondetMaybeFlushFloat.sub HSub.hSub HSub.hSub float64_sub float32_sub
      gradual_sub_sound sub_gradual_to_maybeFlush
mk_core_arith_quad float_mul_gradual_sound float_mul_sound float32_mul_gradual_sound
    float32_mul_sound
  NondetFloat.mul NondetMaybeFlushFloat.mul HMul.hMul HMul.hMul float64_mul float32_mul
      gradual_mul_sound mul_gradual_to_maybeFlush
mk_core_arith_quad float_div_gradual_sound float_div_sound float32_div_gradual_sound
    float32_div_sound
  NondetFloat.div NondetMaybeFlushFloat.div HDiv.hDiv HDiv.hDiv float64_div float32_div
      gradual_div_sound div_gradual_to_maybeFlush

local macro "mk_core_sqrt_fma_of" ty:ident fmt:ident ofF:ident
    sqG:ident sqS:ident sqOp:ident sqC:ident
    fmaG:ident fmaS:ident fmaOp:ident fmaC:ident
    oiG:ident oiS:ident oiOp:ident oiC:ident
    onG:ident onS:ident onOp:ident onC:ident : command => `(
  theorem $sqG (a : $ty) : (NondetFloat.sqrt ($ofF a)).Allows ($ofF ($sqOp a)) :=
    core_arith_gradual (gradual_sqrt_sound · · · · _) ($sqC · a)
  theorem $sqS (a : $ty) : (NondetMaybeFlushFloat.sqrt ($ofF a)).Allows ($ofF ($sqOp a)) :=
    sqrt_gradual_to_maybeFlush ($sqG a)
  theorem $fmaG (x y z : $ty) : (NondetFloat.fma ($ofF x) ($ofF y) ($ofF z)).Allows ($ofF ($fmaOp x
      y z)) :=
    core_arith_gradual (gradual_fma_sound · · · · _ _ _) ($fmaC · x y z)
  theorem $fmaS (x y z : $ty) : (NondetMaybeFlushFloat.fma ($ofF x) ($ofF y) ($ofF z)).Allows ($ofF
      ($fmaOp x y z)) :=
    fma_gradual_to_maybeFlush ($fmaG x y z)
  theorem $oiG (n : Int) : (NondetFloat.ofInt (f := ($fmt).toCore) n).Allows ($ofF ($oiOp n)) :=
    core_ofInt_gradual ($oiC · n)
  theorem $oiS (n : Int) : (NondetMaybeFlushFloat.ofInt (f :=
      ($fmt).toCore) n).Allows ($ofF ($oiOp n)) :=
    ofInt_gradual_to_maybeFlush ($oiG n)
  theorem $onG (n : Nat) : (NondetFloat.ofInt (f := ($fmt).toCore) n).Allows ($ofF ($onOp n)) :=
    core_ofInt_gradual ($onC · n)
  theorem $onS (n : Nat) : (NondetMaybeFlushFloat.ofInt (f :=
      ($fmt).toCore) n).Allows ($ofF ($onOp n)) :=
    ofInt_gradual_to_maybeFlush ($onG n))

mk_core_sqrt_fma_of Float Format.binary64 ofFloat
  float_sqrt_gradual_sound float_sqrt_sound Float.sqrt float64_sqrt
  float_fma_gradual_sound float_fma_sound Float.fma float64_fma
  float_ofInt_gradual_sound float_ofInt_sound Float.ofInt float64_ofInt
  float_ofNat_gradual_sound float_ofNat_sound Float.ofNat float64_ofNat_spec
mk_core_sqrt_fma_of Float32 Format.binary32 ofFloat32
  float32_sqrt_gradual_sound float32_sqrt_sound Float32.sqrt float32_sqrt
  float32_fma_gradual_sound float32_fma_sound Float32.fma float32_fma
  float32_ofInt_gradual_sound float32_ofInt_sound Float32.ofInt float32_ofInt
  float32_ofNat_gradual_sound float32_ofNat_sound Float32.ofNat float32_ofNat_spec

mk_core_minmax_quad float_minimum_gradual_sound float_minimum_sound float32_minimum_gradual_sound
    float32_minimum_sound
  NondetFloat.minMax NondetMaybeFlushFloat.minMax core_minMax_gradual false Float.minimum
      Float32.minimum float64_minimum float32_minimum minMax_gradual_to_maybeFlush
mk_core_minmax_quad float_maximum_gradual_sound float_maximum_sound float32_maximum_gradual_sound
    float32_maximum_sound
  NondetFloat.minMax NondetMaybeFlushFloat.minMax core_minMax_gradual true Float.maximum
      Float32.maximum float64_maximum float32_maximum minMax_gradual_to_maybeFlush
mk_core_minmax_quad float_minimumNumber_gradual_sound float_minimumNumber_sound
    float32_minimumNumber_gradual_sound float32_minimumNumber_sound
  NondetFloat.minMaxNum NondetMaybeFlushFloat.minMaxNum core_minMaxNum_gradual false
      Float.minimumNumber Float32.minimumNumber float64_minimumNumber float32_minimumNumber
      minMaxNum_gradual_to_maybeFlush
mk_core_minmax_quad float_maximumNumber_gradual_sound float_maximumNumber_sound
    float32_maximumNumber_gradual_sound float32_maximumNumber_sound
  NondetFloat.minMaxNum NondetMaybeFlushFloat.minMaxNum core_minMaxNum_gradual true
      Float.maximumNumber Float32.maximumNumber float64_maximumNumber float32_maximumNumber
      minMaxNum_gradual_to_maybeFlush

mk_core_cmp_quad float_lt_gradual_sound float_lt_sound float32_lt_gradual_sound float32_lt_sound
  CmpPred.lt NondetFloatCore.CmpPred.lt Float.lt Float32.lt float64_lt float32_lt
mk_core_cmp_quad float_le_gradual_sound float_le_sound float32_le_gradual_sound float32_le_sound
  CmpPred.le NondetFloatCore.CmpPred.le Float.le Float32.le float64_le float32_le
mk_core_cmp_quad float_beq_gradual_sound float_beq_sound float32_beq_gradual_sound float32_beq_sound
  CmpPred.eq NondetFloatCore.CmpPred.eq Float.beq Float32.beq float64_beq float32_beq

mk_core_ofInt_quad int32_toFloat_gradual_sound int32_toFloat_sound int32_toFloat32_gradual_sound
    int32_toFloat32_sound
  Int32 Int32.toInt Int32.toFloat Int32.toFloat32 ofInt32_toFloat ofInt32_toFloat32
mk_core_ofInt_quad int64_toFloat_gradual_sound int64_toFloat_sound int64_toFloat32_gradual_sound
    int64_toFloat32_sound
  Int64 Int64.toInt Int64.toFloat Int64.toFloat32 ofInt64_toFloat ofInt64_toFloat32
mk_core_ofInt_quad uint32_toFloat_gradual_sound uint32_toFloat_sound uint32_toFloat32_gradual_sound
    uint32_toFloat32_sound
  UInt32 UInt32.toNat UInt32.toFloat UInt32.toFloat32 ofUInt32_toFloat ofUInt32_toFloat32
mk_core_ofInt_quad uint64_toFloat_gradual_sound uint64_toFloat_sound uint64_toFloat32_gradual_sound
    uint64_toFloat32_sound
  UInt64 UInt64.toNat UInt64.toFloat UInt64.toFloat32 ofUInt64_toFloat ofUInt64_toFloat32

mk_core_toInt_quad float_toInt32_gradual_sound float_toInt32_sound float32_toInt32_gradual_sound
    float32_toInt32_sound
  true 32 Float.toInt32 Float32.toInt32 float64_toInt32 float32_toInt32
mk_core_toInt_quad float_toInt64_gradual_sound float_toInt64_sound float32_toInt64_gradual_sound
    float32_toInt64_sound
  true 64 Float.toInt64 Float32.toInt64 float64_toInt64 float32_toInt64
mk_core_toInt_quad float_toUInt32_gradual_sound float_toUInt32_sound float32_toUInt32_gradual_sound
    float32_toUInt32_sound
  false 32 Float.toUInt32 Float32.toUInt32 float64_toUInt32 float32_toUInt32
mk_core_toInt_quad float_toUInt64_gradual_sound float_toUInt64_sound float32_toUInt64_gradual_sound
    float32_toUInt64_sound
  false 64 Float.toUInt64 Float32.toUInt64 float64_toUInt64 float32_toUInt64

end Soundness.CoreAndC
