/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Kraken.Float.RNEPortaFloat
public import Kraken.Float.ArchFloatLattice
public import Kraken.Float.SpecEval

/-!
# RNEPortaFloatLattice: Lattice, 3-ISA Refinement, Hardware Soundness, & Tightness

Proof suite connecting `RNEPortaFloat` to `NondetFloat`, all 6 concrete ISA models (`X64*`,
`AArch64*`, `RV64GC*`), `SpecEval` evaluators, and hardware models (`X86Float.EnvOps`,
`AArch64Float.Spec`, `IEEEFloat.Spec rv64gcPolicy`).
-/

public section

namespace RNEPortaFloatLattice

open Float.Model
open NondetFloatCore (Bits F16 BF16 F32 F64 F128 binary16 bfloat16 binary128
  Val Ideal WP Representable BracketsOn SignOk
  emin emax minNormal maxFinite ratTrunc IntRnd InRange CmpPred qnan)
open NondetExactBridge FloatModelLattice ArchFloatCore ArchFloatLattice
open SpecEval (magBits magVal maxFinMag magBits_val magBits_toRat? magBits_of_fin
  magVal_nonneg magVal_strictMono magBits_parity_succ
  roundsModeEval roundsMode_iff_eq sqrtRoundsModeEval sqrtRoundsMode_iff_eq
  intRoundModeEval intRoundMode_iff_eq)

/-! ## Section 1: Exact Alignment with `ArchFloatCore` `.rne` & `SpecEval` -/

theorem halfMaxUlp_eq (f : Format) :
    RNEPortaFloat.halfMaxUlp f = ArchFloatCore.halfMaxUlp f := rfl

theorem signRNE_iff_signExact_rne (q : Rat) (zs : Option Bool) (s : Bool) :
    s = RNEPortaFloat.signRNE q zs ↔ ArchFloatCore.SignExact .rne q zs s := Iff.rfl

theorem overflows_iff_overflowsToInf_rne (f : Format) (q : Rat) :
    RNEPortaFloat.Overflows f q ↔ ArchFloatCore.OverflowsToInf f .rne q := Iff.rfl

theorem rounds_iff_roundsMode_rne (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    RNEPortaFloat.Rounds f q zs r ↔ ArchFloatCore.RoundsMode f .rne q zs r := by
  unfold RNEPortaFloat.Rounds ArchFloatCore.RoundsMode
  cases r.val with
  | nan | inf _ => exact Iff.rfl
  | fin _ rv =>
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun y yv hy => let ⟨a, b⟩ := h3 yv ⟨y, hy⟩; ⟨a, fun e => b e.symm⟩⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun y ⟨b, hb⟩ => let ⟨a, c⟩ := h3 b y hb; ⟨a, fun e => c e.symm⟩⟩⟩

theorem rounds_iff_eval (f : Format) (q : Rat) (zs : Option Bool) (r : Bits f) :
    RNEPortaFloat.Rounds f q zs r ↔ r = roundsModeEval f .rne q zs :=
  (rounds_iff_roundsMode_rne f q zs r).trans (roundsMode_iff_eq f .rne q zs r)

theorem sqrtRounds_iff_sqrtRoundsMode_rne (f : Format) (x : Rat) (r : Bits f) :
    RNEPortaFloat.SqrtRounds f x r ↔ ArchFloatCore.SqrtRoundsMode f .rne x r := by
  unfold RNEPortaFloat.SqrtRounds ArchFloatCore.SqrtRoundsMode
  cases r.val with
  | fin s rv =>
    cases s with
    | true => exact Iff.rfl
    | false =>
      refine and_congr_right fun _ => ⟨fun h y yv hy hy0 => ?_, fun h y ⟨b, hb⟩ hy0 => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := h yv ⟨y, hy⟩ hy0
        exact ⟨fun l => ⟨h1 l, h3 (by grind)⟩, fun g => ⟨h2 g, h3 (by grind)⟩⟩
      · obtain ⟨h1, h2⟩ := h b y hb hy0
        exact ⟨fun l => (h1 l).1, fun g => (h2 g).1, fun _ hm =>
          if l : y < rv then (h1 l).2 hm else (h2 (by grind)).2 hm⟩
  | _ => exact Iff.rfl

theorem sqrtRounds_iff_eval {f : Format} {x : Rat} (hx0 : 0 < x)
    (hxMax : x ≤ maxFinite f * maxFinite f) (r : Bits f) :
    RNEPortaFloat.SqrtRounds f x r ↔ r = sqrtRoundsModeEval f .rne x :=
  (sqrtRounds_iff_sqrtRoundsMode_rne f x r).trans (sqrtRoundsMode_iff_eq f .rne hx0 hxMax r)

theorem intRoundRNE_eq_eval (q : Rat) :
    RNEPortaFloat.intRoundRNE q = intRoundModeEval .rne q := by
  unfold RNEPortaFloat.intRoundRNE intRoundModeEval
  have hfl : (q.floor : Rat) ≤ q := Rat.le_floor_iff.mp (Int.le_refl _)
  have hcl : q ≤ (q.ceil : Rat) := Rat.ceil_le_iff.mp (Int.le_refl _)
  by_cases heq : (q.floor : Rat) = q
  · have hce : q.ceil = q.floor := by
      have := Rat.ceil_le_iff.mpr (by rw [heq]; exact Rat.le_refl)
      have := Rat.intCast_le_intCast.mp (by grind : (q.floor : Rat) ≤ (q.ceil : Rat)); omega
    dsimp only; rw [hce, heq, Rat.sub_self]; simp [show (0 : Rat) < 1 / 2 by grind]
  · have hce : q.ceil = q.floor + 1 := by
      have := Rat.ceil_le_iff.mpr (Rat.le_of_lt (by simpa [Rat.intCast_add] using Rat.lt_floor_add_one q : q < ((q.floor + 1 : Int) : Rat)))
      have : q.floor < q.ceil := by by_cases hle : q.ceil ≤ q.floor; have := Rat.intCast_le_intCast.mpr hle; grind; omega
      omega
    dsimp only; simp only [hce, Rat.intCast_add, Rat.intCast_one]
    split <;> split <;> first | rfl | grind | (split <;> split <;> first | rfl | grind)

theorem intRoundRNE_iff_intRoundMode_rne (q : Rat) (t : Int) :
    t = RNEPortaFloat.intRoundRNE q ↔ ArchFloatCore.IntRoundMode .rne q t := by
  rw [intRoundRNE_eq_eval]; exact (intRoundMode_iff_eq .rne q t).symm

/-! ## Section 2: `RNEPortaFloat` Implements `NondetFloat` & Exact `minMax` Join -/

theorem rnePorta_rounds_imp_nondetFloat {f : Format} {q : Rat} {zs : Option Bool} {r : Bits f}
    (h : RNEPortaFloat.Rounds f q zs r) : NondetFloat.Rounds f q zs r :=
  roundsMode_imp_nondetFloat ((rounds_iff_roundsMode_rne f q zs r).mp h)

theorem rnePorta_sqrtRounds_imp_nondetFloat {f : Format} {x : Rat} {r : Bits f}
    (h : RNEPortaFloat.SqrtRounds f x r) : NondetFloat.SqrtRounds f x r :=
  sqrtRoundsMode_imp_nondetFloat ((sqrtRounds_iff_sqrtRoundsMode_rne f x r).mp h)

theorem rnePorta_intRoundRNE_imp_dyn (q : Rat) : IntRnd.dyn q (RNEPortaFloat.intRoundRNE q) :=
  intRoundMode_imp_dyn ((intRoundRNE_iff_intRoundMode_rne q _).mp rfl)

theorem nondetFloat_imp_rnePorta_realize {f : Format} (id : Ideal) (Q : Bits f → Prop)
    (h : NondetFloat.realize f id Q) : RNEPortaFloat.realize f id Q := by
  cases id with
  | nan | inf _ => exact h
  | fin _ _ => exact fun r hr => h r (rnePorta_rounds_imp_nondetFloat hr)
  | sqrt _ => exact fun r hr => h r (rnePorta_sqrtRounds_imp_nondetFloat hr)

local syntax "nondet_imp_rne" ("[" ident,+ ":" bracketedBinder* "|" ident* "=>" term "]")* : command
local macro_rules
  | `(nondet_imp_rne $[[$ops,* : $bs* | $args* => $pfs]]*) => do
    let mut cmds := #[]
    for h : i in [:ops.size] do
      for op in ops[i].getElems do
        let id := op.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"nondetFloat_imp_rnePorta_{id}"
        let s := Lean.mkIdent (`NondetFloat ++ id); let d := Lean.mkIdent (`RNEPortaFloat ++ id)
        let b := bs[i]!; let a := args[i]!; let pf := pfs[i]!
        cmds := cmds.push <| ← `(theorem $n $b:bracketedBinder* (h : $s $a:ident*) : $d $a:ident* := $pf h)
    return Lean.mkNullNode cmds

nondet_imp_rne
  [add, sub, mul, nmul, div : {f : Format} (a b : Bits f) (Q : Bits f → Prop) | a b Q => nondetFloat_imp_rnePorta_realize _ Q]
  [sqrt : {f : Format} (a : Bits f) (Q : Bits f → Prop) | a Q => nondetFloat_imp_rnePorta_realize _ Q]
  [fma : {f : Format} (x y z : Bits f) (Q : Bits f → Prop) | x y z Q => nondetFloat_imp_rnePorta_realize _ Q]
  [convert : {src dst : Format} (a : Bits src) (Q : Bits dst → Prop) | a Q => nondetFloat_imp_rnePorta_realize _ Q]
  [ofRat : {f : Format} (q : Rat) (Q : Bits f → Prop) | q Q => nondetFloat_imp_rnePorta_realize _ Q]
  [ofInt : {f : Format} (n : Int) (Q : Bits f → Prop) | n Q => nondetFloat_imp_rnePorta_realize _ Q]

local syntax "nondet_imp_rne_pure" ("[" ident,+ ":" bracketedBinder* "|" ident* "|" ident "]")* : command
local macro_rules
  | `(nondet_imp_rne_pure $[[$ops,* : $bs* | $args* | $Q]]*) => do
    let mut cmds := #[]
    for h : i in [:ops.size] do
      for op in ops[i].getElems do
        let id := op.getId.eraseMacroScopes
        let n := Lean.mkIdent <| .mkSimple s!"nondetFloat_imp_rnePorta_{id}"
        let s := Lean.mkIdent (`NondetFloat ++ id); let d := Lean.mkIdent (`RNEPortaFloat ++ id)
        let b := bs[i]!; let a := args[i]!; let q := Q[i]!
        cmds := cmds.push <| ← `(theorem $n $b:bracketedBinder* (h : $s $a:ident* $q) : $q ($d $a:ident*) := h)
    return Lean.mkNullNode cmds

nondet_imp_rne_pure
  [neg, abs : {f : Format} (a : Bits f) (Q : Bits f → Prop) | a | Q]
  [copysign : {f : Format} (x y : Bits f) (Q : Bits f → Prop) | x y | Q]
  [compare : {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) | a b | Q]
  [cmpPred : {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) | p a b | Q]

theorem nondetFloat_imp_rnePorta_toIntOpt {f : Format} (lo hi : Int) (a : Bits f)
    (Q : Option Int → Prop) (h : NondetFloat.toIntOpt lo hi a Q) : Q (RNEPortaFloat.toIntOpt lo hi a) := by
  unfold RNEPortaFloat.toIntOpt; unfold NondetFloat.toIntOpt at h; cases hq : a.toRat? <;> simpa [hq] using h

private theorem nondetFloat_toIntBy_imp_opt {f : Format} {rndR : IntRnd} {rndF : Rat → Int}
    (hrnd : ∀ q, rndR q (rndF q)) (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop)
    (h : NondetFloat.toIntBy rndR signed w a Q) :
    (RNEPortaFloat.toIntBy? rndF signed w a).elim (∀ r, Q r) Q := by
  unfold RNEPortaFloat.toIntBy?; unfold NondetFloat.toIntBy at h
  cases hq : a.toRat? with
  | none => simpa [hq] using h
  | some q => simp only [hq, Option.bind_some] at h ⊢; have ht := h (rndF q) (hrnd q); split <;> rename_i hr <;> simpa [hr] using ht

theorem nondetFloat_imp_rnePorta_toInt {f : Format} (signed : Bool) (w : Nat) (a : Bits f)
    (Q : BitVec w → Prop) (h : NondetFloat.toInt signed w a Q) : RNEPortaFloat.toInt signed w a Q :=
  nondetFloat_toIntBy_imp_opt rnePorta_intRoundRNE_imp_dyn signed w a Q h

theorem nondetFloat_imp_rnePorta_toIntTrunc {f : Format} (signed : Bool) (w : Nat) (a : Bits f)
    (Q : BitVec w → Prop) (h : NondetFloat.toIntTrunc signed w a Q) : RNEPortaFloat.toIntTrunc signed w a Q :=
  nondetFloat_toIntBy_imp_opt (rndR := .trunc) (fun _ => rfl) signed w a Q h

private theorem cmp_nan_l {f : Format} {a b : Bits f} (ha : a.isNaN = true) :
    a.val.cmp b.val = none := by rw [(bits_isNaN_iff_val_eq_nan a).mp ha]; rfl

private theorem cmp_nan_r {f : Format} {a b : Bits f} (hb : b.isNaN = true) :
    a.val.cmp b.val = none := by rw [(bits_isNaN_iff_val_eq_nan b).mp hb]; cases a.val <;> rfl

/-- `RNEPortaFloat.minMax` is the exact join of `NondetFloat`'s three min/max semantics:
IEEE `minimum`/`maximum`, `minimumNumber`/`maximumNumber`, and x86 SSE `minss`/`maxss`. -/
theorem rnePorta_minMax_iff_nondetFloat_join {f : Format} (max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) :
    RNEPortaFloat.minMax max a b Q ↔
      NondetFloat.minMax max id a b Q ∧
      NondetFloat.minMaxNum max id a b Q ∧
      NondetFloat.minMaxSSE max a b Q := by
  unfold RNEPortaFloat.minMax RNEPortaFloat.compare NondetFloat.minMax NondetFloat.minMaxNum
    NondetFloat.minMaxSSE NondetFloatCore.minMaxCore NondetFloatCore.minMaxNumCore
    NondetFloatCore.minMaxSSECore NondetFloat.compare
  have hnone : (none == some (if max then Ordering.gt else Ordering.lt)) = false := rfl
  cases ha : a.isNaN <;> cases hb : b.isNaN <;>
    simp only [Bool.and_self, Bool.and_false, Bool.false_and, Bool.or_self, Bool.or_true,
      Bool.true_or, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, id, true_implies,
      false_implies, and_true]
  · cases a.val.cmp b.val with
    | none => exact ⟨fun h => ⟨h, h, h.2⟩, fun ⟨h, _, _⟩ => h⟩
    | some o => cases o <;> cases max <;>
        exact ⟨fun h => by first | exact ⟨h, h, h⟩ | exact ⟨h, h, h.2⟩, fun ⟨h, _, _⟩ => h⟩
  · rw [cmp_nan_r hb, hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨hq, hb', ha'⟩ => ⟨hq, ⟨ha', fun _ => hq⟩, hb'⟩, fun ⟨hq, ha', hb'⟩ => ⟨hq, hb', ha'.1⟩⟩
  · rw [cmp_nan_l ha, hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨hq, hb'⟩ => ⟨hq, ⟨hb', fun _ => hq⟩, hb'⟩, fun ⟨hq, _, hb'⟩ => ⟨hq, hb'⟩⟩
  · rw [cmp_nan_l ha, hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun ⟨hq, hb'⟩ => ⟨hq, hq, hb'⟩, fun ⟨hq, _, hb'⟩ => ⟨hq, hb'⟩⟩

theorem rnePorta_minMax_imp_nondetFloat_minMax {f : Format} (max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) (h : RNEPortaFloat.minMax max a b Q) :
    NondetFloat.minMax max id a b Q := ((rnePorta_minMax_iff_nondetFloat_join max a b Q).mp h).1

theorem rnePorta_minMax_imp_nondetFloat_minMaxNum {f : Format} (max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) (h : RNEPortaFloat.minMax max a b Q) :
    NondetFloat.minMaxNum max id a b Q := ((rnePorta_minMax_iff_nondetFloat_join max a b Q).mp h).2.1

theorem rnePorta_minMax_imp_nondetFloat_minMaxSSE {f : Format} (max : Bool) (a b : Bits f)
    (Q : Bits f → Prop) (h : RNEPortaFloat.minMax max a b Q) :
    NondetFloat.minMaxSSE max a b Q := ((rnePorta_minMax_iff_nondetFloat_join max a b Q).mp h).2.2

/-! ## Section 3: All 3 Machine-Specific Models Implement `RNEPortaFloat` -/

/-! ### 3.0 Shared Realization, NaN-Handling, Negation, & `toInt` Bridges -/

private theorem realize_imp_mode {f : Format} {tb : Bool} {defNaN : Bits f}
    (hdef : defNaN.isQNaN = true) (id : Ideal) (Q : Bits f → Prop) (h : RNEPortaFloat.realize f id Q) :
    realizeMode f .rne false tb defNaN id Q := by
  cases id with
  | nan => exact h defNaN hdef
  | inf _ => exact h
  | fin q zs => exact fun r hr => h r ((rounds_iff_roundsMode_rne f q zs r).mpr (by simpa [RoundsWithFlush] using hr))
  | sqrt x => exact fun r hr => h r ((sqrtRounds_iff_sqrtRoundsMode_rne f x r).mpr (by simpa [SqrtRoundsWithFlush] using hr))

private theorem toIntBy?_imp_core {f : Format} {rnd : Rat → Int} {rm : Mode}
    (hrm : ∀ q t, IntRoundMode rm q t → t = rnd q) (signed : Bool) (w : Nat)
    (onInv : Bits f → BitVec w) (a : Bits f) (Q : BitVec w → Prop)
    (h : (RNEPortaFloat.toIntBy? rnd signed w a).elim (∀ r, Q r) Q) :
    toIntCore rm signed w onInv a Q := by
  unfold toIntCore; unfold RNEPortaFloat.toIntBy? Bits.toRat? at h
  cases hv : a.val with
  | nan | inf _ => simp only [hv, Option.bind_none, Option.elim_none] at h; exact h (onInv a)
  | fin _ q =>
    simp only [hv, Option.bind_some] at h; intro t ht; rw [hrm q t ht]
    split <;> rename_i hr <;> (simp only [hr, ↓reduceIte, Option.elim_some, Option.elim_none] at h; first | exact h | exact h (onInv a))

private theorem val_nan {f : Format} {a : Bits f} (h : a.isNaN = true) : a.val = .nan :=
  (bits_isNaN_iff_val_eq_nan a).mp h

private def valNeg : Val → Val
  | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q)

private theorem bits_val_neg {f : Format} (a : Bits f) : a.neg.val = valNeg a.val := by
  unfold Bits.val; rw [(bits_neg_fields a).1, (bits_neg_fields a).2.1, (bits_neg_fields a).2.2]
  split; · split <;> rfl
  · cases a.sign <;> simp [valNeg]

private theorem val_mul_neg_l (v1 v2 : Val) : (valNeg v1).mul v2 = valNeg (v1.mul v2) := by
  cases v1 with
  | nan => rfl
  | inf s =>
    cases v2 with
    | nan => rfl | inf t => cases s <;> cases t <;> rfl
    | fin t _ => simp only [valNeg, Val.mul]; split; rfl; cases s <;> cases t <;> rfl
  | fin s x =>
    cases v2 with
    | nan => rfl
    | inf t => simp only [valNeg, Val.mul]; by_cases hx : x = 0 <;> simp [hx, show ¬x = 0 → ¬-x = 0 by grind]
    | fin t _ => simp only [valNeg, Val.mul, Rat.neg_mul]; cases s <;> cases t <;> rfl

private theorem realize_valNeg {f : Format} (v : Val) (Q : Bits f → Prop)
    (h : RNEPortaFloat.realize f (Val.exact (valNeg v)) Q) :
    RNEPortaFloat.realize f (Val.exact v) (fun r => Q r.neg) := by
  cases v with
  | nan => exact fun r hr => h r.neg (by simpa [Bits.isQNaN, Bits.isNaN, bits_neg_fields] using hr)
  | inf s =>
    have hi : (Bits.inf f s).neg = Bits.inf f (!s) := by apply bits_ext_fields <;> simp [bits_neg_fields, bits_inf_fields]
    simpa [RNEPortaFloat.realize, Val.exact, valNeg, hi] using h
  | fin z q =>
    intro r hr; apply h r.neg
    have hsign : ∀ {s : Bool}, s = RNEPortaFloat.signRNE q (some z) → (!s) = RNEPortaFloat.signRNE (-q) (some (!z)) :=
      fun hs => by unfold RNEPortaFloat.signRNE at hs ⊢; grind
    have hovf : RNEPortaFloat.Overflows f (-q) ↔ RNEPortaFloat.Overflows f q := by
      unfold RNEPortaFloat.Overflows; grind [Rat.abs]
    unfold RNEPortaFloat.Rounds at hr ⊢; rw [bits_val_neg]
    cases hv : r.val with
    | nan => simp [hv] at hr
    | inf s => simp only [hv, valNeg] at hr ⊢; exact ⟨hsign hr.1, hovf.mpr hr.2⟩
    | fin s rv =>
      simp only [hv, valNeg] at hr ⊢
      refine ⟨hsign hr.1, fun ho => hr.2.1 (hovf.mp ho), fun y hy => ?_⟩
      have ⟨h1, h2⟩ := hr.2.2 (-y) (SpecEval.representable_neg_iff.mp hy)
      rw [(bits_neg_fields r).2.2]
      exact ⟨by grind [Rat.abs], fun _ _ => h2 (by grind [Rat.abs]) (by grind)⟩

private theorem ideal_nan2 {f : Format} (op : Val → Val → Ideal)
    (hl : ∀ v, op .nan v = .nan) (hr : ∀ v, op v .nan = .nan) {a b : Bits f}
    (h : ∃ x ∈ [a, b], x.isNaN = true) : op a.val b.val = .nan := by
  rcases h with ⟨_, hx, hn⟩; simp at hx; rcases hx with rfl | rfl
  · rw [val_nan hn, hl]
  · rw [val_nan hn, hr]

private theorem ideal_add_nan {f : Format} {a b : Bits f} (h : ∃ x ∈ [a, b], x.isNaN = true) :
    a.val.add b.val = .nan := ideal_nan2 Val.add (fun _ => rfl) (fun v => by cases v <;> rfl) h
private theorem ideal_sub_nan {f : Format} {a b : Bits f} (h : ∃ x ∈ [a, b], x.isNaN = true) :
    a.val.add b.neg.val = .nan :=
  bits_val_neg b ▸ ideal_nan2 (fun u v => u.add (valNeg v)) (fun _ => rfl) (fun v => by cases v <;> rfl) h
private theorem ideal_mul_nan {f : Format} {a b : Bits f} (h : ∃ x ∈ [a, b], x.isNaN = true) :
    Val.exact (a.val.mul b.val) = .nan :=
  ideal_nan2 (fun u v => Val.exact (u.mul v)) (fun _ => rfl) (fun v => by cases v <;> rfl) h
private theorem ideal_div_nan {f : Format} {a b : Bits f} (h : ∃ x ∈ [a, b], x.isNaN = true) :
    Val.exact (a.val.div b.val) = .nan :=
  ideal_nan2 (fun u v => Val.exact (u.div v)) (fun _ => rfl) (fun v => by cases v <;> rfl) h
private theorem ideal_sqrt_nan {f : Format} {a : Bits f} (h : ∃ x ∈ [a], x.isNaN = true) :
    a.val.sqrt = .nan := by rcases h with ⟨_, hx, hn⟩; simp at hx; subst hx; rw [val_nan hn]; rfl
private theorem ideal_fma_nan {f : Format} {x y z : Bits f} (h : ∃ u ∈ [x, y, z], u.isNaN = true) :
    (x.val.mul y.val).add z.val = .nan := by
  rcases h with ⟨_, hu, hn⟩; simp at hu
  rcases hu with rfl | rfl | rfl <;> rw [val_nan hn] <;>
    first | rfl | (cases x.val <;> rfl) | (cases x.val.mul y.val <;> rfl)

private theorem withNaN_imp {f : Format} {sel : List (Bits f) → Option (Bits f)}
    {ops : List (Bits f)} {id : Ideal} {rl : WP (Bits f)} {Q : Bits f → Prop}
    (hsel : ∀ {n}, sel ops = some n → n.isQNaN = true ∧ ∃ a ∈ ops, a.isNaN = true)
    (hnan : (∃ a ∈ ops, a.isNaN = true) → id = .nan)
    (hrl : RNEPortaFloat.realize f id Q → rl Q) (h : RNEPortaFloat.realize f id Q) :
    (match sel ops with | some n => Q n | none => rl Q) := by
  cases hp : sel ops with
  | some n => obtain ⟨hq, hex⟩ := hsel hp; exact (hnan hex ▸ h) n hq
  | none => exact hrl h

private theorem x64_nan_some {f : Format} {ops : List (Bits f)} {n : Bits f}
    (h : X64ParamFloat.propagateNaN ops = some n) : n.isQNaN = true ∧ ∃ a ∈ ops, a.isNaN = true := by
  unfold X64ParamFloat.propagateNaN at h
  cases hf : ops.find? Bits.isNaN with
  | none => simp [hf] at h
  | some a =>
    simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
    exact ⟨quiet_isQNaN (List.find?_some hf), a, List.mem_of_find?_eq_some hf, List.find?_some hf⟩

private theorem a64_nan_some {f : Format} {dn : Bool} {ops : List (Bits f)} {n : Bits f}
    (h : AArch64ParamFloat.selectNaN dn ops = some n) : n.isQNaN = true ∧ ∃ a ∈ ops, a.isNaN = true := by
  have hp : ∀ {a : Bits f}, a.isNaN = true → (AArch64ParamFloat.processNaN dn a).isQNaN = true :=
    fun ha => by unfold AArch64ParamFloat.processNaN; split; exact defaultNaN_isQNaN f false; exact quiet_isQNaN ha
  unfold AArch64ParamFloat.selectNaN at h
  cases hf1 : ops.find? Bits.isSNaN with
  | some a =>
    simp only [hf1, Option.some.injEq] at h; subst h
    have hs := List.find?_some hf1; simp only [Bits.isSNaN, Bool.and_eq_true] at hs
    exact ⟨hp hs.1, a, List.mem_of_find?_eq_some hf1, hs.1⟩
  | none =>
    simp only [hf1] at h
    cases hf2 : ops.find? Bits.isNaN with
    | none => simp [hf2] at h
    | some a =>
      simp only [hf2, Option.map_some, Option.some.injEq] at h; subst h
      exact ⟨hp (List.find?_some hf2), a, List.mem_of_find?_eq_some hf2, List.find?_some hf2⟩

private theorem a64_convNaN_qnan (dn : Bool) (src dst : Format) (a : Bits src) :
    (AArch64ParamFloat.convertNaN dn src dst a).isQNaN = true := by
  unfold AArch64ParamFloat.convertNaN; split; exact defaultNaN_isQNaN dst false; exact convertNaN_isQNaN src dst a

private theorem convert_ite_of {src dst : Format} {a : Bits src} {convNaN : Bits dst}
    {rl : (Bits dst → Prop) → Prop} {Q : Bits dst → Prop} (hconv : convNaN.isQNaN = true)
    (hnan : a.val = .nan → ∀ n : Bits dst, n.isQNaN = true → Q n) (hreal : rl Q) :
    if a.isNaN then Q convNaN else rl Q := by
  split; · rename_i hn; exact hnan (val_nan hn) _ hconv
  · exact hreal

/-! ### 3.1 x86-64 Refinements (`RNEPortaFloat → X64ParamFloat` & `X64DefaultFloat`) -/

section X64Refinements

local macro "mk_x64_refinements" : command => do
  let mut cmds := #[]
  let bCfg ← `(bracketedBinder| (cfg : X64ParamFloat.Cfg)); let bRm ← `(bracketedBinder| (hrm : cfg.rm = .rne))
  let bDaz ← `(bracketedBinder| (hdaz : cfg.daz = false)); let bFtz ← `(bracketedBinder| (hftz : cfg.ftz = false))
  let tCfg ← `(cfg); let tRm ← `(hrm); let tDaz ← `(hdaz); let tFtz ← `(hftz)
  let mkDefPf (op : String) (nr nu : Nat) : Lean.MacroM Lean.Term := do
    let iff := Lean.mkIdent <| .mkSimple s!"x64Default_iff_param_default_{op}"
    let prm := Lean.mkIdent <| .mkSimple s!"rnePorta_imp_x64Param_{op}"
    `(($iff $(Array.replicate nu (← `(_)))*).mpr ($prm .default $(Array.replicate nr (← `(rfl)))* $(Array.replicate nu (← `(_)))* h))
  for isDef in #[false, true] do
    let pfx := if isDef then "rnePorta_imp_x64Default" else "rnePorta_imp_x64Param"
    let dNs := if isDef then `X64DefaultFloat else `X64ParamFloat
    let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx}_{k}"
    let d (k : String) := Lean.mkIdent (dNs ++ .mkSimple k)
    let r (k : String) := Lean.mkIdent (`RNEPortaFloat ++ .mkSimple k)
    let cRF := if isDef then #[] else #[bCfg, bRm, bFtz]; let aRF := if isDef then #[] else #[tCfg, tRm, tFtz]
    let cRDF := if isDef then #[] else #[bCfg, bRm, bDaz, bFtz]; let aRDF := if isDef then #[] else #[tCfg, tRm, tDaz, tFtz]
    let cRD := if isDef then #[] else #[bCfg, bRm, bDaz]; let cD := if isDef then #[] else #[bCfg, bDaz]
    let aD := if isDef then #[] else #[tCfg, tDaz]; let cA := if isDef then #[] else #[tCfg]
    let hReal ← if isDef then `((x64Default_iff_param_default_realize _ _ _).mpr ($(Lean.mkIdent `rnePorta_imp_x64Param_realize) .default rfl rfl _ _ h))
      else `(by unfold X64ParamFloat.realize; rw [hrm, hftz]; exact realize_imp_mode (defaultNaN_isQNaN _ true) _ _ h)
    cmds := cmds.push <| ← `(theorem $(mk "realize") {f : Format} $cRF* (id : Ideal) (Q : Bits f → Prop) (h : $(r "realize") f id Q) : $(d "realize") f $cA* id Q := $hReal)
    for (op, hNan) in #[("add", `ideal_add_nan), ("sub", `ideal_sub_nan), ("mul", `ideal_mul_nan), ("div", `ideal_div_nan)] do
      let pf ← if isDef then mkDefPf op 3 3 else
        `(by unfold $(d op); simp only [hdaz, bits_flush_false]; exact withNaN_imp x64_nan_some $(Lean.mkIdent hNan) ($(mk "realize") cfg hrm hftz _ _) h)
      cmds := cmds.push <| ← `(theorem $(mk op) {f : Format} $cRDF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r op) a b Q) : $(d op) $cA* a b Q := $pf)
    let hSqrt ← if isDef then mkDefPf "sqrt" 3 2 else `(by unfold X64ParamFloat.sqrt; simp only [hdaz, bits_flush_false]; exact withNaN_imp x64_nan_some ideal_sqrt_nan ($(mk "realize") cfg hrm hftz _ _) h)
    let hFma ← if isDef then mkDefPf "fma" 3 4 else `(by unfold X64ParamFloat.fma; simp only [hdaz, bits_flush_false]; exact withNaN_imp x64_nan_some ideal_fma_nan ($(mk "realize") cfg hrm hftz _ _) h)
    let hConv ← if isDef then mkDefPf "convert" 3 2 else `(by unfold X64ParamFloat.convert X64ParamFloat.convertWith; simp only [hdaz, hftz, hrm, bits_flush_false]; exact convert_ite_of (convertNaN_isQNaN _ _ _) (fun hv => by unfold RNEPortaFloat.convert at h; rwa [hv] at h) (realize_imp_mode (defaultNaN_isQNaN _ true) _ _ h))
    let hToInt ← if isDef then mkDefPf "toInt" 2 3 else `(by unfold X64ParamFloat.toInt; rw [hrm, hdaz, bits_flush_false]; exact toIntBy?_imp_core (fun q t ht => (intRoundRNE_iff_intRoundMode_rne q t).mpr ht) true _ _ _ _ h)
    let hToIntT ← if isDef then mkDefPf "toIntTrunc" 1 3 else `(by unfold X64ParamFloat.toIntTrunc; rw [hdaz, bits_flush_false]; exact toIntBy?_imp_core (rm := .rtz) (fun _ _ ht => ht) true _ _ _ _ h)
    let hCmp ← if isDef then `(h) else `(by simpa [X64ParamFloat.compare, RNEPortaFloat.compare, hdaz, bits_flush_false] using h)
    let hMM ← if isDef then `(by simpa [X64DefaultFloat.minMax, X64ParamFloat.minMax, bits_flush_false] using $(Lean.mkIdent `rnePorta_imp_x64Param_minMax) .default rfl _ _ _ _ h)
      else `(by simpa [X64ParamFloat.minMax, NondetFloat.minMaxSSE, NondetFloatCore.minMaxSSECore, NondetFloat.compare, hdaz, bits_flush_false] using rnePorta_minMax_imp_nondetFloat_minMaxSSE _ _ _ _ h)
    cmds := cmds.push <| ← `(
      theorem $(mk "sqrt") {f : Format} $cRDF* (a : Bits f) (Q : Bits f → Prop) (h : $(r "sqrt") a Q) : $(d "sqrt") $cA* a Q := $hSqrt
      theorem $(mk "fma") {f : Format} $cRDF* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x y z Q) : $(d "fma") $cA* x y z Q := $hFma
      theorem $(mk "fmadd132") {f : Format} $cRDF* (a b c : Bits f) (Q : Bits f → Prop) (h : $(r "fma") a c b Q) : $(d "fmadd132") $cA* a b c Q := $(mk "fma") $aRDF* a c b Q h
      theorem $(mk "fmadd213") {f : Format} $cRDF* (a b c : Bits f) (Q : Bits f → Prop) (h : $(r "fma") b a c Q) : $(d "fmadd213") $cA* a b c Q := $(mk "fma") $aRDF* b a c Q h
      theorem $(mk "fmadd231") {f : Format} $cRDF* (a b c : Bits f) (Q : Bits f → Prop) (h : $(r "fma") b c a Q) : $(d "fmadd231") $cA* a b c Q := $(mk "fma") $aRDF* b c a Q h
      theorem $(mk "convert") {src dst : Format} $cRDF* (a : Bits src) (Q : Bits dst → Prop) (h : $(r "convert") a Q) : $(d "convert") $cA* a Q := $hConv
      theorem $(mk "neg") {f : Format} (a : Bits f) (Q : Bits f → Prop) (h : Q ($(r "neg") a)) : $(d "neg") a Q := h
      theorem $(mk "abs") {f : Format} (a : Bits f) (Q : Bits f → Prop) (h : Q ($(r "abs") a)) : $(d "abs") a Q := h
      theorem $(mk "copysign") {f : Format} (x y : Bits f) (Q : Bits f → Prop) (h : Q ($(r "copysign") x y)) : $(d "copysign") x y Q := h
      theorem $(mk "ofRat") {f : Format} $cRF* (q : Rat) (Q : Bits f → Prop) (h : $(r "ofRat") q Q) : $(d "ofRat") $cA* q Q := $(mk "realize") $aRF* _ Q h
      theorem $(mk "ofInt") {f : Format} $cRF* (n : Int) (Q : Bits f → Prop) (h : $(r "ofInt") n Q) : $(d "ofInt") $cA* n Q := $(mk "ofRat") $aRF* n Q h
      theorem $(mk "toInt") {f : Format} $cRD* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toInt") true w a Q) : $(d "toInt") $cA* w a Q := $hToInt
      theorem $(mk "toIntTrunc") {f : Format} $cD* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toIntTrunc") true w a Q) : $(d "toIntTrunc") $cA* w a Q := $hToIntT
      theorem $(mk "compare") {f : Format} $cD* (a b : Bits f) (Q : Option Ordering → Prop) (h : Q ($(r "compare") a b)) : $(d "compare") $cA* a b Q := $hCmp
      theorem $(mk "cmpPred") {f : Format} $cD* (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) (h : Q ($(r "cmpPred") p a b)) : $(d "cmpPred") $cA* p a b Q := $(mk "compare") $aD* a b _ h
      theorem $(mk "minMax") {f : Format} $cD* (max : Bool) (a b : Bits f) (Q : Bits f → Prop) (h : $(r "minMax") max a b Q) : $(d "minMax") $cA* max a b Q := $hMM
      theorem $(mk "min") {f : Format} $cD* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "min") a b Q) : $(d "min") $cA* a b Q := $(mk "minMax") $aD* false a b Q h
      theorem $(mk "max") {f : Format} $cD* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "max") a b Q) : $(d "max") $cA* a b Q := $(mk "minMax") $aD* true a b Q h)
  return ⟨Lean.mkNullNode cmds⟩

mk_x64_refinements

theorem rnePorta_toInt?_eq_some_imp_x64Eval {f : Format} (cfg : X64ParamFloat.Cfg)
    (hrm : cfg.rm = .rne) (hdaz : cfg.daz = false) (w : Nat) (a : Bits f) {r : BitVec w}
    (hr : RNEPortaFloat.toInt? true w a = some r) : SpecEval.X64Eval.toInt cfg w a = r :=
  (SpecEval.X64Eval.toInt_wp_iff cfg w a (· = r)).mp
    (rnePorta_imp_x64Param_toInt cfg hrm hdaz w a (· = r) (by simp [RNEPortaFloat.toInt, hr]))

theorem rnePorta_toIntTrunc?_eq_some_imp_x64Eval {f : Format} (cfg : X64ParamFloat.Cfg)
    (hdaz : cfg.daz = false) (w : Nat) (a : Bits f) {r : BitVec w}
    (hr : RNEPortaFloat.toIntTrunc? true w a = some r) : SpecEval.X64Eval.toIntTrunc cfg w a = r :=
  (SpecEval.X64Eval.toIntTrunc_wp_iff cfg w a (· = r)).mp
    (rnePorta_imp_x64Param_toIntTrunc cfg hdaz w a (· = r) (by simp [RNEPortaFloat.toIntTrunc, hr]))

end X64Refinements

/-! ### 3.2 AArch64 Refinements (`RNEPortaFloat → AArch64ParamFloat` & `AArch64DefaultFloat`) -/

section AArch64Refinements

private theorem a64_fl_false {cfg : AArch64ParamFloat.Cfg} (f : Format)
    (hfz : cfg.fz = false) (hfz16 : cfg.fz16 = false) : AArch64ParamFloat.flushes cfg f = false := by
  unfold AArch64ParamFloat.flushes; split <;> assumption

private theorem a64_nofl_eq {cfg : AArch64ParamFloat.Cfg}
    (hfz : cfg.fz = false) (hfz16 : cfg.fz16 = false) : { cfg with fz := false, fz16 := false } = cfg := by
  cases cfg; simp_all

private theorem a64_fmadd_imp {f : Format} (cfg : AArch64ParamFloat.Cfg)
    (hrm : cfg.rm = .rne) (hfz : cfg.fz = false) (hfz16 : cfg.fz16 = false)
    (x y z : Bits f) (Q : Bits f → Prop) (h : RNEPortaFloat.fma x y z Q) : AArch64ParamFloat.fmadd cfg x y z Q := by
  unfold AArch64ParamFloat.fmadd; simp only [a64_fl_false f hfz hfz16, bits_flush_false]
  cases hs : AArch64ParamFloat.selectNaN cfg.dn [z, x, y] with
  | some n =>
    obtain ⟨hq, u, hu, hnan⟩ := a64_nan_some hs; simp at hu
    have hEq := ideal_fma_nan (x := x) (y := y) (z := z) ⟨u, by rcases hu with rfl | rfl | rfl <;> simp, hnan⟩
    unfold RNEPortaFloat.fma at h; rw [hEq] at h
    exact (fun | true => h _ (defaultNaN_isQNaN f false) | false => h n hq : ∀ b : Bool, if b = true then Q _ else Q n) _
  | none =>
    unfold AArch64ParamFloat.realize; rw [hrm, a64_fl_false f hfz hfz16]
    exact realize_imp_mode (defaultNaN_isQNaN f false) _ Q h

local macro "mk_aarch64_refinements" : command => do
  let mut cmds := #[]
  let bCfg ← `(bracketedBinder| (cfg : AArch64ParamFloat.Cfg)); let bRm ← `(bracketedBinder| (hrm : cfg.rm = .rne))
  let bFz ← `(bracketedBinder| (hfz : cfg.fz = false)); let bFz16 ← `(bracketedBinder| (hfz16 : cfg.fz16 = false))
  let tCfg ← `(cfg); let tRm ← `(hrm); let tFz ← `(hfz); let tFz16 ← `(hfz16)
  let mkDefPf (op : String) (nr nu : Nat) : Lean.MacroM Lean.Term := do
    let iff := Lean.mkIdent <| .mkSimple s!"aarch64Default_iff_param_default_{op}"
    let prm := Lean.mkIdent <| .mkSimple s!"rnePorta_imp_aarch64Param_{op}"
    `(($iff $(Array.replicate nu (← `(_)))*).mpr ($prm .default $(Array.replicate nr (← `(rfl)))* $(Array.replicate nu (← `(_)))* h))
  for isDef in #[false, true] do
    let pfx := if isDef then "rnePorta_imp_aarch64Default" else "rnePorta_imp_aarch64Param"
    let dNs := if isDef then `AArch64DefaultFloat else `AArch64ParamFloat
    let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx}_{k}"
    let d (k : String) := Lean.mkIdent (dNs ++ .mkSimple k)
    let r (k : String) := Lean.mkIdent (`RNEPortaFloat ++ .mkSimple k)
    let cRFF := if isDef then #[] else #[bCfg, bRm, bFz, bFz16]; let aRFF := if isDef then #[] else #[tCfg, tRm, tFz, tFz16]
    let cRF := if isDef then #[] else #[bCfg, bRm, bFz]; let cFF := if isDef then #[] else #[bCfg, bFz, bFz16]
    let aFF := if isDef then #[] else #[tCfg, tFz, tFz16]; let cA := if isDef then #[] else #[tCfg]
    let hReal ← if isDef then `((aarch64Default_iff_param_default_realize _ _ _).mpr ($(Lean.mkIdent `rnePorta_imp_aarch64Param_realize) .default rfl rfl rfl _ _ h))
      else `(by unfold AArch64ParamFloat.realize; rw [hrm, a64_fl_false _ hfz hfz16]; exact realize_imp_mode (defaultNaN_isQNaN _ false) _ _ h)
    cmds := cmds.push <| ← `(theorem $(mk "realize") {f : Format} $cRFF* (id : Ideal) (Q : Bits f → Prop) (h : $(r "realize") f id Q) : $(d "realize") f $cA* id Q := $hReal)
    for (op, rop, hNan) in #[("fadd", "add", `ideal_add_nan), ("fsub", "sub", `ideal_sub_nan), ("fmul", "mul", `ideal_mul_nan), ("fdiv", "div", `ideal_div_nan)] do
      let pf ← if isDef then mkDefPf op 3 3 else
        `(by unfold $(d op); simp only [a64_fl_false _ hfz hfz16, bits_flush_false]; exact withNaN_imp a64_nan_some $(Lean.mkIdent hNan) ($(mk "realize") cfg hrm hfz hfz16 _ _) h)
      cmds := cmds.push <| ← `(theorem $(mk op) {f : Format} $cRFF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r rop) a b Q) : $(d op) $cA* a b Q := $pf)
    let hNmul ← if isDef then mkDefPf "fnmul" 3 3 else
      `(by unfold AArch64ParamFloat.fnmul AArch64ParamFloat.fmul; unfold RNEPortaFloat.nmul RNEPortaFloat.mul at h; rw [bits_val_neg, val_mul_neg_l] at h; simp only [a64_fl_false _ hfz hfz16, bits_flush_false]; exact withNaN_imp a64_nan_some ideal_mul_nan ($(mk "realize") cfg hrm hfz hfz16 _ _) (realize_valNeg _ _ h))
    let hSqrt ← if isDef then mkDefPf "fsqrt" 3 2 else `(by unfold AArch64ParamFloat.fsqrt; simp only [a64_fl_false _ hfz hfz16, bits_flush_false]; exact withNaN_imp a64_nan_some ideal_sqrt_nan ($(mk "realize") cfg hrm hfz hfz16 _ _) h)
    let hFmadd ← if isDef then mkDefPf "fmadd" 3 4 else `(a64_fmadd_imp cfg hrm hfz hfz16 _ _ _ _ h)
    let hFcvt ← if isDef then mkDefPf "fcvt" 2 2 else `(by unfold AArch64ParamFloat.fcvt; rw [a64_fl_false _ (cfg := { cfg with fz16 := false }) hfz rfl, bits_flush_false]; exact convert_ite_of (a64_convNaN_qnan cfg.dn _ _ _) (fun hv => by unfold RNEPortaFloat.convert at h; rwa [hv] at h) ($(mk "realize") { cfg with fz16 := false } hrm hfz rfl _ _ h))
    let hBfcvt ← if isDef then mkDefPf "bfcvt" 2 2 else
      `(by unfold AArch64ParamFloat.bfcvt; have h1 : AArch64ParamFloat.flushes cfg Format.binary32 = false := by simp [AArch64ParamFloat.flushes, hfz]
           have h2 : AArch64ParamFloat.flushes cfg bfloat16 = false := by simp [AArch64ParamFloat.flushes, hfz]
           rw [h1, bits_flush_false]; exact convert_ite_of (a64_convNaN_qnan cfg.dn Format.binary32 bfloat16 _) (fun hv => by unfold RNEPortaFloat.convert at h; rwa [hv] at h) (by unfold AArch64ParamFloat.realize; rw [hrm, h2]; exact realize_imp_mode (defaultNaN_isQNaN bfloat16 false) _ _ h))
    let hToInt ← if isDef then `((aarch64Default_iff_param_default_toFixed .rne _ _ _ _).mpr ($(Lean.mkIdent `rnePorta_imp_aarch64Param_toInt) .default rfl rfl _ _ _ _ h))
      else `(by unfold AArch64ParamFloat.toFixed; rw [a64_fl_false _ hfz hfz16, bits_flush_false]; exact toIntBy?_imp_core (fun q t ht => (intRoundRNE_iff_intRoundMode_rne q t).mpr ht) _ _ _ _ _ h)
    let hToIntT ← if isDef then `((aarch64Default_iff_param_default_toFixed .rtz _ _ _ _).mpr ($(Lean.mkIdent `rnePorta_imp_aarch64Param_toIntTrunc) .default rfl rfl _ _ _ _ h))
      else `(by unfold AArch64ParamFloat.toFixed; rw [a64_fl_false _ hfz hfz16, bits_flush_false]; exact toIntBy?_imp_core (rm := .rtz) (fun _ _ ht => ht) _ _ _ _ _ h)
    let hCmp ← if isDef then `(h) else `(by simpa [AArch64ParamFloat.compare, RNEPortaFloat.compare, a64_fl_false _ hfz hfz16, bits_flush_false] using h)
    let hMM ← if isDef then mkDefPf "minMax" 2 4 else `(by rw [← a64_nofl_eq hfz hfz16]; have hm := rnePorta_minMax_imp_nondetFloat_minMax _ _ _ _ h; cases ‹Bool›; exact float_imp_aarch64_noflush_fmin cfg _ _ _ hm; exact float_imp_aarch64_noflush_fmax cfg _ _ _ hm)
    let hMMN ← if isDef then mkDefPf "minMaxNum" 2 4 else `(by rw [← a64_nofl_eq hfz hfz16]; have hm := rnePorta_minMax_imp_nondetFloat_minMaxNum _ _ _ _ h; cases ‹Bool›; exact float_imp_aarch64_noflush_fminnm cfg _ _ _ hm; exact float_imp_aarch64_noflush_fmaxnm cfg _ _ _ hm)
    cmds := cmds.push <| ← `(
      theorem $(mk "fnmul") {f : Format} $cRFF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "nmul") a b Q) : $(d "fnmul") $cA* a b Q := $hNmul
      theorem $(mk "fsqrt") {f : Format} $cRFF* (a : Bits f) (Q : Bits f → Prop) (h : $(r "sqrt") a Q) : $(d "fsqrt") $cA* a Q := $hSqrt
      theorem $(mk "fmadd") {f : Format} $cRFF* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x y z Q) : $(d "fmadd") $cA* x y z Q := $hFmadd
      theorem $(mk "fmsub") {f : Format} $cRFF* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x.neg y z Q) : $(d "fmsub") $cA* x y z Q := $(mk "fmadd") $aRFF* x.neg y z Q h
      theorem $(mk "fnmadd") {f : Format} $cRFF* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x.neg y z.neg Q) : $(d "fnmadd") $cA* x y z Q := $(mk "fmadd") $aRFF* x.neg y z.neg Q h
      theorem $(mk "fnmsub") {f : Format} $cRFF* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x y z.neg Q) : $(d "fnmsub") $cA* x y z Q := $(mk "fmadd") $aRFF* x y z.neg Q h
      theorem $(mk "fcvt") {src dst : Format} $cRF* (a : Bits src) (Q : Bits dst → Prop) (h : $(r "convert") a Q) : $(d "fcvt") $cA* a Q := $hFcvt
      theorem $(mk "bfcvt") $cRF* (a : F32) (Q : BF16 → Prop) (h : $(r "convert") a Q) : $(d "bfcvt") $cA* a Q := $hBfcvt
      theorem $(mk "fneg") {f : Format} (a : Bits f) (Q : Bits f → Prop) (h : Q ($(r "neg") a)) : $(d "fneg") a Q := h
      theorem $(mk "fabs") {f : Format} (a : Bits f) (Q : Bits f → Prop) (h : Q ($(r "abs") a)) : $(d "fabs") a Q := h
      theorem $(mk "ofRat") {f : Format} $cRFF* (q : Rat) (Q : Bits f → Prop) (h : $(r "ofRat") q Q) : $(d "ofRat") $cA* q Q := $(mk "realize") $aRFF* _ Q h
      theorem $(mk "ofInt") {f : Format} $cRFF* (n : Int) (Q : Bits f → Prop) (h : $(r "ofInt") n Q) : $(d "ofInt") $cA* n Q := $(mk "ofRat") $aRFF* n Q h
      theorem $(mk "scvtf") {f : Format} {w : Nat} $cRFF* (x : BitVec w) (Q : Bits f → Prop) (h : $(r "ofInt") x.toInt Q) : $(d "ofInt") $cA* x.toInt Q := $(mk "ofInt") $aRFF* x.toInt Q h
      theorem $(mk "ucvtf") {f : Format} {w : Nat} $cRFF* (x : BitVec w) (Q : Bits f → Prop) (h : $(r "ofInt") (x.toNat : Int) Q) : $(d "ofInt") $cA* (x.toNat : Int) Q := $(mk "ofInt") $aRFF* (x.toNat : Int) Q h
      theorem $(mk "toInt") {f : Format} $cFF* (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toInt") signed w a Q) : $(d "toFixed") $cA* .rne signed w a Q := $hToInt
      theorem $(mk "toIntTrunc") {f : Format} $cFF* (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toIntTrunc") signed w a Q) : $(d "toFixed") $cA* .rtz signed w a Q := $hToIntT
      theorem $(mk "fcvtzs") {f : Format} $cFF* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toIntTrunc") true w a Q) : $(d "fcvtzs") $cA* w a Q := $(mk "toIntTrunc") $aFF* true w a Q h
      theorem $(mk "fcvtzu") {f : Format} $cFF* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toIntTrunc") false w a Q) : $(d "fcvtzu") $cA* w a Q := $(mk "toIntTrunc") $aFF* false w a Q h
      theorem $(mk "fcvtns") {f : Format} $cFF* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toInt") true w a Q) : $(d "fcvtns") $cA* w a Q := $(mk "toInt") $aFF* true w a Q h
      theorem $(mk "fcvtnu") {f : Format} $cFF* (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toInt") false w a Q) : $(d "fcvtnu") $cA* w a Q := $(mk "toInt") $aFF* false w a Q h
      theorem $(mk "compare") {f : Format} $cFF* (a b : Bits f) (Q : Option Ordering → Prop) (h : Q ($(r "compare") a b)) : $(d "compare") $cA* a b Q := $hCmp
      theorem $(mk "cmpPred") {f : Format} $cFF* (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) (h : Q ($(r "cmpPred") p a b)) : $(d "cmpPred") $cA* p a b Q := $(mk "compare") $aFF* a b _ h
      theorem $(mk "minMax") {f : Format} $cFF* (max : Bool) (a b : Bits f) (Q : Bits f → Prop) (h : $(r "minMax") max a b Q) : $(d "minMax") $cA* max a b Q := $hMM
      theorem $(mk "fmin") {f : Format} $cFF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "min") a b Q) : $(d "fmin") $cA* a b Q := $(mk "minMax") $aFF* false a b Q h
      theorem $(mk "fmax") {f : Format} $cFF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "max") a b Q) : $(d "fmax") $cA* a b Q := $(mk "minMax") $aFF* true a b Q h
      theorem $(mk "minMaxNum") {f : Format} $cFF* (max : Bool) (a b : Bits f) (Q : Bits f → Prop) (h : $(r "minMax") max a b Q) : $(d "minMaxNum") $cA* max a b Q := $hMMN
      theorem $(mk "fminnm") {f : Format} $cFF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "min") a b Q) : $(d "fminnm") $cA* a b Q := $(mk "minMaxNum") $aFF* false a b Q h
      theorem $(mk "fmaxnm") {f : Format} $cFF* (a b : Bits f) (Q : Bits f → Prop) (h : $(r "max") a b Q) : $(d "fmaxnm") $cA* a b Q := $(mk "minMaxNum") $aFF* true a b Q h)
  return ⟨Lean.mkNullNode cmds⟩

mk_aarch64_refinements

theorem rnePorta_toInt?_eq_some_imp_aarch64Eval {f : Format} (cfg : AArch64ParamFloat.Cfg)
    (hfz : cfg.fz = false) (hfz16 : cfg.fz16 = false) (signed : Bool) (w : Nat) (a : Bits f)
    {r : BitVec w} (hr : RNEPortaFloat.toInt? signed w a = some r) :
    SpecEval.AArch64Eval.toFixed cfg .rne signed w a = r :=
  (SpecEval.AArch64Eval.toFixed_wp_iff cfg .rne signed w a (· = r)).mp
    (rnePorta_imp_aarch64Param_toInt cfg hfz hfz16 signed w a (· = r) (by simp [RNEPortaFloat.toInt, hr]))

theorem rnePorta_toIntTrunc?_eq_some_imp_aarch64Eval {f : Format} (cfg : AArch64ParamFloat.Cfg)
    (hfz : cfg.fz = false) (hfz16 : cfg.fz16 = false) (signed : Bool) (w : Nat) (a : Bits f)
    {r : BitVec w} (hr : RNEPortaFloat.toIntTrunc? signed w a = some r) :
    SpecEval.AArch64Eval.toFixed cfg .rtz signed w a = r :=
  (SpecEval.AArch64Eval.toFixed_wp_iff cfg .rtz signed w a (· = r)).mp
    (rnePorta_imp_aarch64Param_toIntTrunc cfg hfz hfz16 signed w a (· = r) (by simp [RNEPortaFloat.toIntTrunc, hr]))

end AArch64Refinements

/-! ### 3.3 RV64GC Refinements (`RNEPortaFloat → RV64GCParamFloat` & `RV64GCDefaultFloat`) -/

section RV64GCRefinements

local macro "mk_rv64gc_refinements" : command => do
  let mut cmds := #[]
  let bCfg ← `(bracketedBinder| (cfg : RV64GCParamFloat.Cfg)); let bRm ← `(bracketedBinder| (hrm : cfg.rm = .rne))
  let tCfg ← `(cfg); let tRm ← `(hrm)
  for isDef in #[false, true] do
    let pfx := if isDef then "rnePorta_imp_rv64gcDefault" else "rnePorta_imp_rv64gcParam"
    let dNs := if isDef then `RV64GCDefaultFloat else `RV64GCParamFloat
    let mk (k : String) := Lean.mkIdent <| .mkSimple s!"{pfx}_{k}"
    let d (k : String) := Lean.mkIdent (dNs ++ .mkSimple k)
    let r (k : String) := Lean.mkIdent (`RNEPortaFloat ++ .mkSimple k)
    let cR := if isDef then #[] else #[bCfg, bRm]; let aR := if isDef then #[] else #[tCfg, tRm]; let cA := if isDef then #[] else #[tCfg]
    let hReal ← if isDef then `((rv64gcDefault_iff_param_default_realize _ _ _).mpr ($(Lean.mkIdent `rnePorta_imp_rv64gcParam_realize) .default rfl _ _ h))
      else `(by unfold RV64GCParamFloat.realize; rw [hrm]; exact realize_imp_mode (defaultNaN_isQNaN _ false) _ _ h)
    let hToInt ← if isDef then `($(Lean.mkIdent `rnePorta_imp_rv64gcParam_toInt) .default rfl _ _ _ _ h)
      else `(by unfold RV64GCParamFloat.toInt; rw [hrm]; exact toIntBy?_imp_core (fun q t ht => (intRoundRNE_iff_intRoundMode_rne q t).mpr ht) _ _ _ _ _ h)
    cmds := cmds.push <| ← `(theorem $(mk "realize") {f : Format} $cR* (id : Ideal) (Q : Bits f → Prop) (h : $(r "realize") f id Q) : $(d "realize") f $cA* id Q := $hReal)
    for (op, rop) in #[("fadd", "add"), ("fsub", "sub"), ("fmul", "mul"), ("fdiv", "div")] do
      cmds := cmds.push <| ← `(theorem $(mk op) {f : Format} $cR* (a b : Bits f) (Q : Bits f → Prop) (h : $(r rop) a b Q) : $(d op) $cA* a b Q := $(mk "realize") $aR* _ Q h)
    cmds := cmds.push <| ← `(
      theorem $(mk "fsqrt") {f : Format} $cR* (a : Bits f) (Q : Bits f → Prop) (h : $(r "sqrt") a Q) : $(d "fsqrt") $cA* a Q := $(mk "realize") $aR* _ Q h
      theorem $(mk "fmadd") {f : Format} $cR* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x y z Q) : $(d "fmadd") $cA* x y z Q := $(mk "realize") $aR* _ Q h
      theorem $(mk "fmsub") {f : Format} $cR* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x y z.neg Q) : $(d "fmsub") $cA* x y z Q := $(mk "fmadd") $aR* x y z.neg Q h
      theorem $(mk "fnmsub") {f : Format} $cR* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x.neg y z Q) : $(d "fnmsub") $cA* x y z Q := $(mk "fmadd") $aR* x.neg y z Q h
      theorem $(mk "fnmadd") {f : Format} $cR* (x y z : Bits f) (Q : Bits f → Prop) (h : $(r "fma") x.neg y z.neg Q) : $(d "fnmadd") $cA* x y z Q := $(mk "fmadd") $aR* x.neg y z.neg Q h
      theorem $(mk "fcvt") {src dst : Format} $cR* (a : Bits src) (Q : Bits dst → Prop) (h : $(r "convert") a Q) : $(d "fcvt") $cA* a Q := $(mk "realize") $aR* _ Q h
      theorem $(mk "fsgnj") {f : Format} (x y : Bits f) (Q : Bits f → Prop) (h : Q ($(r "copysign") x y)) : $(d "fsgnj") x y Q := h
      theorem $(mk "fsgnjn") {f : Format} (x y : Bits f) (Q : Bits f → Prop) (h : Q ($(r "copysign") x y.neg)) : $(d "fsgnjn") x y Q := h
      theorem $(mk "fneg") {f : Format} (a : Bits f) (Q : Bits f → Prop) (h : Q ($(r "neg") a)) : $(d "fneg") a Q := h
      theorem $(mk "fabs") {f : Format} (a : Bits f) (Q : Bits f → Prop) (h : Q ($(r "abs") a)) : $(d "fabs") a Q := h
      theorem $(mk "ofRat") {f : Format} $cR* (q : Rat) (Q : Bits f → Prop) (h : $(r "ofRat") q Q) : $(d "ofRat") $cA* q Q := $(mk "realize") $aR* _ Q h
      theorem $(mk "ofInt") {f : Format} $cR* (n : Int) (Q : Bits f → Prop) (h : $(r "ofInt") n Q) : $(d "ofInt") $cA* n Q := $(mk "ofRat") $aR* n Q h
      theorem $(mk "toInt") {f : Format} $cR* (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toInt") signed w a Q) : $(d "toInt") $cA* signed w a Q := $hToInt
      theorem $(mk "toIntTrunc") {f : Format} (signed : Bool) (w : Nat) (a : Bits f) (Q : BitVec w → Prop) (h : $(r "toIntTrunc") signed w a Q) : $(d "toIntTrunc") signed w a Q := toIntBy?_imp_core (rm := .rtz) (fun _ _ ht => ht) signed w _ a Q h
      theorem $(mk "compare") {f : Format} (a b : Bits f) (Q : Option Ordering → Prop) (h : Q ($(r "compare") a b)) : $(d "compare") a b Q := h
      theorem $(mk "cmpPred") {f : Format} (p : CmpPred) (a b : Bits f) (Q : Bool → Prop) (h : Q ($(r "cmpPred") p a b)) : $(d "cmpPred") p a b Q := h
      theorem $(mk "feq") {f : Format} (a b : Bits f) (Q : Bool → Prop) (h : Q ($(r "cmpPred") .eq a b)) : $(d "feq") a b Q := h
      theorem $(mk "flt") {f : Format} (a b : Bits f) (Q : Bool → Prop) (h : Q ($(r "cmpPred") .lt a b)) : $(d "flt") a b Q := h
      theorem $(mk "fle") {f : Format} (a b : Bits f) (Q : Bool → Prop) (h : Q ($(r "cmpPred") .le a b)) : $(d "fle") a b Q := h
      theorem $(mk "minMax") {f : Format} (max : Bool) (a b : Bits f) (Q : Bits f → Prop) (h : $(r "minMax") max a b Q) : $(d "minMax") max a b Q := float_imp_rv64gc_minMax max a b Q (rnePorta_minMax_imp_nondetFloat_minMaxNum max a b Q h)
      theorem $(mk "fmin") {f : Format} (a b : Bits f) (Q : Bits f → Prop) (h : $(r "min") a b Q) : $(d "fmin") a b Q := $(mk "minMax") false a b Q h
      theorem $(mk "fmax") {f : Format} (a b : Bits f) (Q : Bits f → Prop) (h : $(r "max") a b Q) : $(d "fmax") a b Q := $(mk "minMax") true a b Q h)
  return ⟨Lean.mkNullNode cmds⟩

mk_rv64gc_refinements

theorem rnePorta_toInt?_eq_some_imp_rv64gcEval {f : Format} (cfg : RV64GCParamFloat.Cfg)
    (hrm : cfg.rm = .rne) (signed : Bool) (w : Nat) (a : Bits f) {r : BitVec w}
    (hr : RNEPortaFloat.toInt? signed w a = some r) :
    SpecEval.RV64GCEval.toInt cfg signed w a = r :=
  (SpecEval.RV64GCEval.toInt_wp_iff cfg signed w a (· = r)).mp
    (rnePorta_imp_rv64gcParam_toInt cfg hrm signed w a (· = r) (by simp [RNEPortaFloat.toInt, hr]))

theorem rnePorta_toIntTrunc?_eq_some_imp_rv64gcEval {f : Format} (signed : Bool) (w : Nat)
    (a : Bits f) {r : BitVec w} (hr : RNEPortaFloat.toIntTrunc? signed w a = some r) :
    SpecEval.RV64GCEval.toIntTrunc signed w a = r :=
  (SpecEval.RV64GCEval.toIntTrunc_wp_iff signed w a (· = r)).mp
    (rnePorta_imp_rv64gcParam_toIntTrunc signed w a (· = r) (by simp [RNEPortaFloat.toIntTrunc, hr]))

end RV64GCRefinements


/-! ## Section 5: Determinism, Tightness, & Executable Smoke Tests -/

section DeterminismAndTightness

private theorem sqrtRounds_not_lt {f : Format} {x : Rat} {k₁ k₂ : Nat}
    (hk₁ : k₁ ≤ maxFinMag f) (hk₂ : k₂ ≤ maxFinMag f) (hlt : k₁ < k₂)
    (h₁ : RNEPortaFloat.SqrtRounds f x (magBits f false k₁))
    (h₂ : RNEPortaFloat.SqrtRounds f x (magBits f false k₂)) : False := by
  unfold RNEPortaFloat.SqrtRounds at h₁ h₂
  rw [magBits_val false hk₁] at h₁; rw [magBits_val false hk₂] at h₂
  simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  have hrep : ∀ k ≤ maxFinMag f, Representable f (magVal f k) :=
    fun k hk => ⟨magBits f false k, by simpa using magBits_toRat? false hk⟩
  have hvlt := magVal_strictMono (f := f) hlt
  have h1 := h₁.2 _ (hrep k₂ hk₂) (magVal_nonneg f k₂)
  have h2 := h₂.2 _ (hrep k₁ hk₁) (magVal_nonneg f k₁)
  have heq : (magVal f k₁ + magVal f k₂) * (magVal f k₁ + magVal f k₂) = 4 * x := by
    have := h1.2.1 hvlt; have := h2.1 hvlt; grind
  have := h1.2.2 (by grind) heq; have := h2.2.2 (by grind) (by grind)
  by_cases hadj : k₁ + 1 = k₂
  · subst hadj; have := magBits_parity_succ (f := f) false hk₂; omega
  · have := (h₁.2 _ (hrep (k₁ + 1) (by omega)) (magVal_nonneg f (k₁ + 1))).2.1 (magVal_strictMono (by omega))
    have := SpecEval.rat_sq_strictMono
      (by have := magVal_nonneg f k₁; have := magVal_nonneg f (k₁ + 1); grind)
      (show magVal f k₁ + magVal f (k₁ + 1) < magVal f k₁ + magVal f k₂ by have := magVal_strictMono (f := f) (by omega : k₁ + 1 < k₂); grind)
    grind

/-- Unconditional uniqueness of `RNEPortaFloat.SqrtRounds` for every `x : Rat`. -/
theorem rnePorta_sqrtRounds_unique {f : Format} {x : Rat} {r₁ r₂ : Bits f}
    (h₁ : RNEPortaFloat.SqrtRounds f x r₁) (h₂ : RNEPortaFloat.SqrtRounds f x r₂) : r₁ = r₂ := by
  have hfin : ∀ r, RNEPortaFloat.SqrtRounds f x r → ∃ rv, r.val = .fin false rv := fun r hr => by
    unfold RNEPortaFloat.SqrtRounds at hr
    cases hv : r.val with
    | fin s rv => cases s with | true => simp [hv] at hr | false => exact ⟨rv, rfl⟩
    | _ => simp [hv] at hr
  obtain ⟨_, hv₁⟩ := hfin r₁ h₁; obtain ⟨_, hv₂⟩ := hfin r₂ h₂
  obtain ⟨k₁, hk₁, rfl, _⟩ := magBits_of_fin hv₁; obtain ⟨k₂, hk₂, rfl, _⟩ := magBits_of_fin hv₂
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (sqrtRounds_not_lt hk₁ hk₂ hlt h₁ h₂).elim
  · rfl
  · exact (sqrtRounds_not_lt hk₂ hk₁ hgt h₂ h₁).elim

/-- **Determinism on non-NaN ideals:** `RNEPortaFloat.realize f id` allows at most one output. -/
theorem rnePorta_realize_unique {f : Format} {id : Ideal} (hid : id ≠ .nan) {r₁ r₂ : Bits f}
    (h₁ : (RNEPortaFloat.realize f id).Allows r₁) (h₂ : (RNEPortaFloat.realize f id).Allows r₂) : r₁ = r₂ := by
  cases id with
  | nan => exact absurd rfl hid
  | inf s => exact (h₁ (· = Bits.inf f s) rfl).trans (h₂ (· = Bits.inf f s) rfl).symm
  | fin q zs => exact ((rounds_iff_eval f q zs r₁).mp (h₁ _ fun _ h => h)).trans ((rounds_iff_eval f q zs r₂).mp (h₂ _ fun _ h => h)).symm
  | sqrt x => exact rnePorta_sqrtRounds_unique (h₁ _ fun _ h => h) (h₂ _ fun _ h => h)

/-- **Totality on valid ideals:** `RNEPortaFloat.realize f id` is total on `.nan`, `.inf`, `.fin`, and `.sqrt`. -/
theorem rnePorta_realize_total {f : Format} (id : Ideal)
    (hsqrt : ∀ x, id = .sqrt x → 0 < x ∧ x ≤ maxFinite f * maxFinite f) :
    (RNEPortaFloat.realize f id).Total := by
  cases id with
  | nan => exact ⟨fun _ _ => trivial, ArchFloatCore.Bits.defaultNaN f false, fun _ hQ => hQ _ (defaultNaN_isQNaN f false)⟩
  | inf s => exact ⟨trivial, Bits.inf f s, fun _ hQ => hQ⟩
  | fin q zs => exact ⟨fun _ _ => trivial, roundsModeEval f .rne q zs, fun _ hQ => hQ _ ((rounds_iff_eval f q zs _).mpr rfl)⟩
  | sqrt x =>
    obtain ⟨hx0, hxMax⟩ := hsqrt x rfl
    exact ⟨fun _ _ => trivial, sqrtRoundsModeEval f .rne x, fun _ hQ => hQ _ ((sqrtRounds_iff_eval hx0 hxMax _).mpr rfl)⟩

/-- Concrete `F32` midpoint witness: `2^-24` (`0x33800000`) and `1.0f + 2^-23` (`0x3f800001`). -/
abbrev f32TwoPowNeg24 : F32 := ⟨0x33800000#32⟩
abbrev f32OnePlusUlp : F32 := ⟨0x3f800001#32⟩

/-- **Strict separation (`RNEPortaFloat` ⊊ `NondetFloat`):** on `1.0f + 2^-24` (`F32`),
`RNEPortaFloat.add` uniquely pins `1.0f`, whereas `NondetFloat.add` allows both `1.0f` and `1.0f + 2^-23`. -/
theorem rnePorta_strictly_stronger_than_nondetFloat :
    RNEPortaFloat.add f32One f32TwoPowNeg24 (· = f32One) ∧
    ¬ NondetFloat.add f32One f32TwoPowNeg24 (· = f32One) ∧
    (NondetFloat.add f32One f32TwoPowNeg24).Allows f32One ∧
    (NondetFloat.add f32One f32TwoPowNeg24).Allows f32OnePlusUlp ∧
    f32One ≠ f32OnePlusUlp := by
  have hadd : f32One.val.add f32TwoPowNeg24.val = .fin (1 + (2 : Rat) ^ (-24 : Int)) (some false) := by decide +kernel
  have hev : roundsModeEval Format.binary32 .rne (1 + (2 : Rat) ^ (-24 : Int)) (some false) = f32One := by decide +kernel
  have hA1 : (NondetFloat.add f32One f32TwoPowNeg24).Allows f32One :=
    ((SpecEval.nondetFloatAddEnum f32One f32TwoPowNeg24).permits_iff f32One).mp (by decide +kernel)
  have hA2 : (NondetFloat.add f32One f32TwoPowNeg24).Allows f32OnePlusUlp :=
    ((SpecEval.nondetFloatAddEnum f32One f32TwoPowNeg24).permits_iff f32OnePlusUlp).mp (by decide +kernel)
  have hne : f32One ≠ f32OnePlusUlp := by decide
  refine ⟨?_, fun hQ => hne (hA2 (· = f32One) hQ).symm, hA1, hA2, hne⟩
  unfold RNEPortaFloat.add RNEPortaFloat.realize; rw [hadd]
  exact fun r hr => ((rounds_iff_eval _ _ _ r).mp hr).trans hev

/-- Every quiet NaN `q : Bits f` is realized by `X64DefaultFloat.add q (+0.0)`. -/
theorem x64Default_reaches_every_qnan {f : Format} (q : Bits f) (hq : q.isQNaN = true) :
    X64DefaultFloat.add q (Bits.zero f false) (· = q) := by
  rw [Bits.isQNaN, Bool.and_eq_true] at hq
  have hquiet : ArchFloatCore.Bits.quiet q = q := by
    have hf := quiet_fields q; refine bits_ext_fields hf.1 hf.2.1 (hf.2.2 ▸ ?_)
    ext i hi; have := f.hm
    by_cases he : i = f.mantissaBitsWithoutImplicit - 1
    · subst he; rw [BitVec.msb_eq_getLsbD_last] at hq; simp [hq.2]
    · simp; omega
  simp [X64DefaultFloat.add, X64DefaultFloat.withNaN, X64DefaultFloat.propagateNaN, hq.1, hquiet]

/-- **Minimality of `RNEPortaFloat`'s nondeterminism across x86-64, AArch64, and RV64GC:**
concrete `F32` witnesses forcing `qnan`, every `minMax` NaN/`±0` corner, and `toIntTrunc` on NaN. -/
theorem rnePorta_minMax_minimal_nondet :
    (X64DefaultFloat.div f32PosZero f32PosZero (· = ⟨0xffc00000#32⟩) ∧
     AArch64DefaultFloat.fdiv f32PosZero f32PosZero (· = ⟨0x7fc00000#32⟩) ∧
     RV64GCDefaultFloat.fdiv f32PosZero f32PosZero (· = ⟨0x7fc00000#32⟩) ∧
     X64DefaultFloat.add f32QNaN1 f32SNaN2 (· = ⟨0x7fc00001#32⟩) ∧
     AArch64DefaultFloat.fadd f32QNaN1 f32SNaN2 (· = ⟨0x7fc00002#32⟩) ∧
     RV64GCDefaultFloat.fadd f32QNaN1 f32SNaN2 (· = ⟨0x7fc00000#32⟩)) ∧
    (X64DefaultFloat.min f32QNaN1 f32SNaN2 (· = f32SNaN2) ∧
     AArch64DefaultFloat.fmin f32QNaN1 f32SNaN2 (· = ⟨0x7fc00002#32⟩) ∧
     RV64GCDefaultFloat.fmin f32QNaN1 f32SNaN2 (· = ⟨0x7fc00000#32⟩)) ∧
    (X64DefaultFloat.min f32QNaN1 f32One (· = f32One) ∧
     AArch64DefaultFloat.fmin f32QNaN1 f32One (· = f32QNaN1) ∧
     RV64GCDefaultFloat.fmin f32QNaN1 f32One (· = f32One)) ∧
    (X64DefaultFloat.min f32One f32QNaN1 (· = f32QNaN1) ∧
     AArch64DefaultFloat.fmin f32One f32QNaN1 (· = f32QNaN1) ∧
     RV64GCDefaultFloat.fmin f32One f32QNaN1 (· = f32One) ∧
     X64DefaultFloat.min f32One f32SNaN2 (· = f32SNaN2) ∧
     AArch64DefaultFloat.fmin f32One f32SNaN2 (· = ⟨0x7fc00002#32⟩) ∧
     RV64GCDefaultFloat.fmin f32One f32SNaN2 (· = f32One)) ∧
    (X64DefaultFloat.min f32NegZero f32PosZero (· = f32PosZero) ∧
     AArch64DefaultFloat.fmin f32NegZero f32PosZero (· = f32NegZero) ∧
     RV64GCDefaultFloat.fmin f32NegZero f32PosZero (· = f32NegZero)) ∧
    (X64DefaultFloat.toIntTrunc 32 f32QNaN1 (· = 0x80000000#32) ∧
     AArch64DefaultFloat.fcvtzs 32 f32QNaN1 (· = 0x00000000#32) ∧
     RV64GCDefaultFloat.toIntTrunc true 32 f32QNaN1 (· = 0x7fffffff#32)) := by
  obtain ⟨h1x, h1a, h1r, _, _, _⟩ := sep1_defaultNaN_div_zero_zero
  obtain ⟨h2x, h2a, h2r, _, _, _⟩ := sep2_nan_propagation_3way
  obtain ⟨h4x, h4a, h4r, _, _, _⟩ := sep4_min_3way_two_nans
  obtain ⟨⟨h4bx1, h4ba1, h4br1⟩, ⟨h4bx2, h4ba2, h4br2⟩, ⟨h4bx0, h4ba0, h4br0⟩, _, _⟩ := sep4b_min_one_qnan_and_zeros
  obtain ⟨h5x, h5a, h5r, _, _, _⟩ := sep5_toIntTrunc_nan_3way_i32
  refine ⟨⟨h1x, h1a, h1r, h2x, h2a, h2r⟩, ⟨h4x, h4a, h4r⟩, ⟨h4bx2, h4ba2, h4br2⟩,
    ⟨h4bx1, h4ba1, h4br1, ?_, ?_, ?_⟩, ⟨h4bx0, h4ba0, h4br0⟩, ⟨h5x, h5a, h5r⟩⟩
  · simp [X64DefaultFloat.min, X64DefaultFloat.minMax, cmp_nan_r (show f32SNaN2.isNaN = true from rfl)]
  · unfold AArch64DefaultFloat.fmin AArch64DefaultFloat.minMax AArch64DefaultFloat.withNaN
    rw [show AArch64DefaultFloat.selectNaN [f32One, f32SNaN2] = some ⟨0x7fc00002#32⟩ from rfl]
  · simp [RV64GCDefaultFloat.fmin, RV64GCDefaultFloat.minMax, show f32One.isNaN = false from rfl, show f32SNaN2.isNaN = true from rfl]

/-- Kernel-checked smoke tests for `RNEPortaFloat`'s pure computable functions (`F32`/`F64`). -/
theorem rnePorta_computable_smoke :
    RNEPortaFloat.intRoundRNE (1 / 2) = 0 ∧
    RNEPortaFloat.intRoundRNE (3 / 2) = 2 ∧
    RNEPortaFloat.intRoundRNE (-5 / 2) = -2 ∧
    RNEPortaFloat.toInt? true 32 (⟨0x40200000#32⟩ : F32) = some 2#32 ∧
    RNEPortaFloat.toInt? true 32 (⟨0x3fc00000#32⟩ : F32) = some 2#32 ∧
    RNEPortaFloat.toIntTrunc? true 32 (⟨0xbfc00000#32⟩ : F32) = some (BitVec.ofInt 32 (-1)) ∧
    RNEPortaFloat.toInt? true 32 f32QNaN1 = none ∧
    RNEPortaFloat.toIntOpt (-10) 10 (⟨0xc004000000000000#64⟩ : F64) = some (-2) ∧
    RNEPortaFloat.compare f32NegZero f32PosZero = some .eq ∧
    RNEPortaFloat.cmpPred .unordered f32QNaN1 f32One = true := by decide +kernel

end DeterminismAndTightness

end RNEPortaFloatLattice

end
