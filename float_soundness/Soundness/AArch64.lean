/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache License 2.0; see LICENSE.
-/
module

public import Soundness.Policy
public import AArch64Float.API.Basic
public import AArch64Float.CmpPred
public import AArch64Float.C.Basic
import AArch64Float.Theory.Policy
import IEEEFloat.Theory.RoundInterval

public section

/-!
# AArch64 Soundness (All 4,096 FPCR States × All `TrapImpl` / `Outcome.Permitted`)

Proves every `AArch64Float` operation sound against both `NondetMaybeFlushFloat` (all 4,096
modelled FPCR states × all `TrapImpl`) and `NondetFloat` (`FZ = FZ16 = AHP = 0` × all `TrapImpl`).
-/

namespace Soundness.AArch64

open IEEEFloat IEEEFloat.Spec IEEEFloat.RatPow IEEEFloat.Grid
open Soundness.Bridge Soundness.Round
open AArch64Float
open NondetFloatCore (WP Val SignOk minMaxCore minMaxNumCore)
open NondetFloatCore renaming Bits → CoreBits

/-! ## `aarch64Policy` & `fcvtPolicy` Admissibility (All 4,096 FPCR States) -/

private theorem defaultNaN_isQNaN {f : Format} (hf : f.WF) : (defaultNaN f).isQNaN = true := by
  have hq : Value.quietBit f < 2 ^ f.fracBits :=
    Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hf.2; lia)
  unfold defaultNaN Bits.isQNaN
  rw [decode_encode (v := Value.nan false (Value.quietBit f)) ⟨Nat.two_pow_pos _, hq⟩]
  simp [Value.isQNaN, Value.cls, Value.quietBit, Nat.div_self (Nat.two_pow_pos _)]

private theorem processNaN_isQNaN {f : Format} (hf : f.WF) (dn : Bool)
    {a : Bits f} (ha : a.isNaN = true) : (processNaN dn a).isQNaN = true := by
  cases dn; exact Bits.isQNaN_quiet hf ha; exact defaultNaN_isQNaN hf

private theorem selectNaN_qnan {f : Format} (hf : f.WF) (dn : Bool)
    (ops : List (Bits f)) (hnan : ops.any Bits.isNaN = true) :
    ∃ r fl, selectNaN dn ops = some (r, fl) ∧ r.isQNaN = true := by
  unfold selectNaN
  cases hs : ops.find? Bits.isSNaN with
  | some n =>
    have hns := List.find?_some hs
    have hn : n.isNaN = true := by
      cases h : n.isNaN; rw [isSNaN_false_of_isNaN_false h] at hns; cases hns; rfl
    exact ⟨_, _, rfl, processNaN_isQNaN hf dn hn⟩
  | none =>
    cases hn : ops.find? Bits.isNaN with
    | none => obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp hnan; simp_all [List.find?_eq_none]
    | some n => exact ⟨_, _, rfl, processNaN_isQNaN hf dn (List.find?_some hn)⟩

theorem a64_nanConvert_qnan (dn : Bool) (src dst : Format) [hdst : dst.IsWF]
    (a : Bits src) (_ : a.isNaN = true) : (convertNaN dn src dst a).1.isQNaN = true := by
  unfold convertNaN
  cases dn
  · simp only [Bool.cond_false]
    let m' := if src.fracBits ≤ dst.fracBits then a.frac * 2 ^ (dst.fracBits - src.fracBits)
      else a.frac / 2 ^ (src.fracBits - dst.fracBits)
    have hm'_lt : m' < 2 ^ dst.fracBits := by
      dsimp only [m']; split
      · rename_i hle
        simpa [← Nat.pow_add, Nat.add_sub_of_le hle] using
          Nat.mul_lt_mul_of_pos_right a.frac_lt (Nat.two_pow_pos (dst.fracBits - src.fracBits))
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le (by lia)]
        exact a.frac_lt
    have hqb_lt : Value.quietBit dst < 2 ^ dst.fracBits :=
      Nat.pow_lt_pow_right (by decide) (by unfold Format.fracBits; have := hdst.wf.2; lia)
    have hv : (Value.nan a.sign (m' ||| Value.quietBit dst) : Value dst).Valid :=
      ⟨Nat.lt_of_lt_of_le (Nat.two_pow_pos _) Nat.right_le_or, Nat.or_lt_two_pow hm'_lt hqb_lt⟩
    unfold Bits.isQNaN; rw [decode_encode hv]
    simp [Value.isQNaN, Value.cls, Bits.testBit_quietBit_self dst m']
  · exact defaultNaN_isQNaN hdst.wf

/-- Every one of the 4,096 modelled FPCR states yields a `PolicyAdmissible` policy. -/
theorem aarch64Policy_admissible {f : Format} [hf : f.IsWF] (env : Env) :
    PolicyAdmissible (aarch64Policy env) f where
  lawful := aarch64Policy_nan_lawful env
  nan1_isQNaN a ha := selectNaN_qnan hf.wf env.dn [a] (by simp [ha])
  nan2_isQNaN a b hab := selectNaN_qnan hf.wf env.dn [a, b] (by simp [hab])
  nan3_isQNaN x y z hxyz := selectNaN_qnan hf.wf env.dn [z, x, y] (by simp [List.any_cons]; grind)
  defaultNaN_isQNaN := defaultNaN_isQNaN hf.wf

theorem fcvtPolicy_admissible {f : Format} [hf : f.IsWF] (env : Env) :
    PolicyAdmissible (fcvtPolicy env) f := { aarch64Policy_admissible env with }

theorem aarch64Policy_flushInput_none {env : Env} (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (f : Format) : (aarch64Policy env).flushInput f = none := by
  change flushInput env f = none; unfold flushInput; split <;> simp [hfz, hfz16]

theorem aarch64Policy_flushOutput_none {env : Env} (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (f : Format) : (aarch64Policy env).flushOutput f = none := by
  change flushOutput env f = none; unfold flushOutput; split <;> simp [hfz, hfz16]

theorem fcvtPolicy_flushInput_none {env : Env} (hfz : env.fz = false) (f : Format) :
    (fcvtPolicy env).flushInput f = none :=
  aarch64Policy_flushInput_none (env := { env with fz16 := false }) hfz rfl f

theorem fcvtPolicy_flushOutput_none {env : Env} (hfz : env.fz = false) (f : Format) :
    (fcvtPolicy env).flushOutput f = none :=
  aarch64Policy_flushOutput_none (env := { env with fz16 := false }) hfz rfl f

/-! ## Universal `Outcome.Permitted` & `TrapImpl` Transfer -/

/-- Any non-trapping permitted AArch64 outcome satisfies every `WP` satisfied by its untrapped spec.
-/
theorem ok_of_permitted {α β : Type} {env : Env} {flushed : Bool}
    {r : α × Flags} {x : α} {fl : Flags} {W : WP β} {g : α → β}
    (hperm : (Outcome.ok x fl).Permitted env flushed r) (hallow : W.Allows (g r.1)) : W.Allows (g
        x) := by
  have ⟨_, hx, _⟩ := hperm; rwa [hx]

/-- Specialization to every `TrapImpl` via `finish_permitted`. -/
theorem ok_of_finish {α β : Type} {impl : TrapImpl} {env : Env} {flushed : Bool}
    {r : α × Flags} {x : α} {fl : Flags} {W : WP β} {g : α → β}
    (hok : finish impl env flushed r = .ok x fl) (hallow : W.Allows (g r.1)) : W.Allows (g x) :=
  ok_of_permitted (hok ▸ finish_permitted impl env flushed r) hallow

/-! ## `AArch64Float.Spec` & `EnvOps` Soundness (All 4,096 FPCR States & Gradual) -/

section SpecSound
variable {f : Format} [hf : f.IsWF]

local macro "mk_a64_binop" sName:ident gName:ident esName:ident egName:ident
    sop:ident gop:ident aop:ident eop:ident specThm:ident gradThm:ident : command => `(
  theorem $sName (env : Env) (a b : Bits f) : ($sop (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($aop f
      env a b).1) :=
    $specThm (aarch64Policy_admissible env) env.mode a b
  theorem $gName (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b : Bits f) :
      ($gop (ofIEEE a) (ofIEEE b)).Allows (ofIEEE ($aop f env a b).1) :=
    $gradThm (aarch64Policy_admissible env) (aarch64Policy_flushInput_none hfz hfz16 f)
      (aarch64Policy_flushOutput_none hfz hfz16 f) env.mode a b
  theorem $esName (impl : TrapImpl) (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
      (hok : $eop impl f env a b = .ok r fl) : ($sop (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
    ok_of_finish hok ($sName env a b)
  theorem $egName (impl : TrapImpl) (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
      (a b : Bits f) {r : Bits f} {fl : Flags} (hok : $eop impl f env a b = .ok r fl) :
      ($gop (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
    ok_of_finish hok ($gName env hfz hfz16 a b))

mk_a64_binop fadd_sound fadd_gradual_sound envOps_fadd_sound envOps_fadd_gradual_sound
  NondetMaybeFlushFloat.add NondetFloat.add Spec.fadd EnvOps.fadd spec_add_sound gradual_add_sound
mk_a64_binop fsub_sound fsub_gradual_sound envOps_fsub_sound envOps_fsub_gradual_sound
  NondetMaybeFlushFloat.sub NondetFloat.sub Spec.fsub EnvOps.fsub spec_sub_sound gradual_sub_sound
mk_a64_binop fmul_sound fmul_gradual_sound envOps_fmul_sound envOps_fmul_gradual_sound
  NondetMaybeFlushFloat.mul NondetFloat.mul Spec.fmul EnvOps.fmul spec_mul_sound gradual_mul_sound
mk_a64_binop fdiv_sound fdiv_gradual_sound envOps_fdiv_sound envOps_fdiv_gradual_sound
  NondetMaybeFlushFloat.div NondetFloat.div Spec.fdiv EnvOps.fdiv spec_div_sound gradual_div_sound

theorem fsqrt_sound (env : Env) (a : Bits f) :
    (NondetMaybeFlushFloat.sqrt (ofIEEE a)).Allows (ofIEEE (Spec.fsqrt f env a).1) :=
  spec_sqrt_sound (aarch64Policy_admissible env) env.mode a

theorem fsqrt_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a : Bits
    f) :
    (NondetFloat.sqrt (ofIEEE a)).Allows (ofIEEE (Spec.fsqrt f env a).1) :=
  gradual_sqrt_sound (aarch64Policy_admissible env) (aarch64Policy_flushInput_none hfz hfz16 f)
    (aarch64Policy_flushOutput_none hfz hfz16 f) env.mode a

theorem envOps_fsqrt_sound (impl : TrapImpl) (env : Env) (a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fsqrt impl f env a = .ok r fl) :
    (NondetMaybeFlushFloat.sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  ok_of_finish hok (fsqrt_sound env a)

theorem envOps_fsqrt_gradual_sound (impl : TrapImpl) (env : Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fsqrt impl f env a = .ok r fl) :
    (NondetFloat.sqrt (ofIEEE a)).Allows (ofIEEE r) :=
  ok_of_finish hok (fsqrt_gradual_sound env hfz hfz16 a)

theorem fmadd_sound (env : Env) (n m a : Bits f) :
    (NondetMaybeFlushFloat.fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE (Spec.fmadd f env n
        m a).1) :=
  spec_fma_sound (aarch64Policy_admissible env) env.mode n m a

theorem fmadd_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (n m a :
    Bits f) :
    (NondetFloat.fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE (Spec.fmadd f env n m a).1) :=
  gradual_fma_sound (aarch64Policy_admissible env) (aarch64Policy_flushInput_none hfz hfz16 f)
    (aarch64Policy_flushOutput_none hfz hfz16 f) env.mode n m a

theorem envOps_fmadd_sound (impl : TrapImpl) (env : Env) (n m a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fmadd impl f env n m a = .ok r fl) :
    (NondetMaybeFlushFloat.fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE r) :=
  ok_of_finish hok (fmadd_sound env n m a)

theorem envOps_fmadd_gradual_sound (impl : TrapImpl) (env : Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (n m a : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fmadd impl f env n m a = .ok r fl) :
    (NondetFloat.fma (ofIEEE n) (ofIEEE m) (ofIEEE a)).Allows (ofIEEE r) :=
  ok_of_finish hok (fmadd_gradual_sound env hfz hfz16 n m a)

theorem fmsub_sound (env : Env) (n m a : Bits f) :
    (NondetMaybeFlushFloat.fma (ofIEEE n).neg (ofIEEE m) (ofIEEE a)).Allows (ofIEEE (Spec.fmsub f
        env n m a).1) :=
  neg_toCore n ▸ fmadd_sound env (Spec.fneg f n) m a

theorem fnmadd_sound (env : Env) (n m a : Bits f) :
    (NondetMaybeFlushFloat.fma (ofIEEE n).neg (ofIEEE m) (ofIEEE a).neg).Allows (ofIEEE
        (Spec.fnmadd f env n m a).1) :=
  neg_toCore n ▸ neg_toCore a ▸ fmadd_sound env (Spec.fneg f n) m (Spec.fneg f a)

theorem fnmsub_sound (env : Env) (n m a : Bits f) :
    (NondetMaybeFlushFloat.fma (ofIEEE n) (ofIEEE m) (ofIEEE a).neg).Allows (ofIEEE (Spec.fnmsub f
        env n m a).1) :=
  neg_toCore a ▸ fmadd_sound env n m (Spec.fneg f a)

private def negVal : Val → Val
  | .nan => .nan | .inf s => .inf (!s) | .fin s q => .fin (!s) (-q)

private theorem val_neg (x : CoreBits f.toCore) : x.neg.val = negVal x.val := by
  rcases x with ⟨xb⟩; let a : Bits f := xb
  change (ofIEEE a).neg.val = negVal (ofIEEE a).val; rw [neg_toCore]
  cases hd : decode a with
  | nan _ _ =>
    rw [val_nan (by simp [Bits.isNaN, RoundInterval.decode_neg, hd, Value.isNaN, Value.negate]),
      val_nan (by simp [Bits.isNaN, hd, Value.isNaN])]; rfl
  | inf _ => rw [val_inf hd, val_inf (by rw [RoundInterval.decode_neg, hd]; rfl)]; rfl
  | finite s _ _ =>
    rw [val_toCore_finite a hd, val_toCore_finite _ (by rw [RoundInterval.decode_neg, hd]; rfl)]
    simp only [negVal, Val.fin.injEq, true_and, Value.rat, Value.toRat?_finite, Option.getD_some,
        Value.sig, Value.qexp]
    cases s <;> simp [Value.signRat] <;> grind

private theorem flush_neg_eq (d : Bool) (c : Bits f) : (ofIEEE c).neg.flush d = ((ofIEEE c).flush
    d).neg := by
  unfold CoreBits.flush
  rw [neg_toCore, isSubnormal_toCore, isSubnormal_toCore, Spec.isSubnormal_neg,
    sign_toCore, sign_toCore, Spec.sign_neg]
  cases d <;> cases c.isSubnormal <;> simp only [Bool.false_and, Bool.and_false, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, zero_toCore, neg_toCore]
  congr 1; apply decode_injective
  rw [RoundInterval.decode_neg, Spec.zero, Spec.zero,
    decode_encode (zero_valid _), decode_encode (zero_valid _)]; rfl

private theorem mul_negVal (x y : Val) : (negVal x).mul y = negVal (x.mul y) := by
  cases x with
  | nan => cases y <;> rfl
  | inf sx => cases y with
    | nan => rfl
    | inf sy => cases sx <;> cases sy <;> rfl
    | fin sy qy => by_cases h : qy = 0 <;> (cases sx <;> cases sy <;> simp [negVal, Val.mul, h])
  | fin sx qx => cases y with
    | nan => rfl
    | inf sy =>
      have h0 : (-qx = 0) ↔ qx = 0 := by grind
      by_cases h : qx = 0 <;> (cases sx <;> cases sy <;> simp [negVal, Val.mul, h, h0])
    | fin sy qy =>
      simp only [negVal, Val.mul, Val.fin.injEq]
      exact ⟨by cases sx <;> cases sy <;> decide, by grind⟩

private theorem rounds_neg {q : Rat} {zs : Option Bool} {r : CoreBits f.toCore}
    (hr : NondetMaybeFlushFloat.Rounds f.toCore q zs r) :
    NondetMaybeFlushFloat.Rounds f.toCore (-q) (zs.map (!·)) r.neg := by
  have hsignOk : ∀ {s : Bool}, SignOk q zs s → SignOk (-q) (zs.map (!·)) (!s) :=
    fun h => ⟨fun _ => by rw [h.2.1 (by grind)]; rfl, fun _ => by rw [h.1 (by grind)]; rfl,
      fun _ _ ht => by
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht; rw [h.2.2 (by grind) u hu]⟩
  unfold NondetMaybeFlushFloat.Rounds at hr ⊢; rw [val_neg]
  cases hv : r.val with
  | nan => rw [hv] at hr; exact hr.elim
  | inf _ => rw [hv] at hr; have := hr.2; exact ⟨hsignOk hr.1, by grind⟩
  | fin _ _ =>
    rw [hv] at hr; refine ⟨hsignOk hr.1, ?_⟩
    rcases hr.2 with hbr | ⟨h0, habs⟩
    · left; intro y hy
      have ⟨h1, h2⟩ := hbr (-y) ((representable_toCore (-y)).mpr (representable_neg.mpr
          ((representable_toCore y).mp hy)))
      exact ⟨fun _ => by have := h2 (by grind); grind, fun _ => by have := h1 (by grind); grind⟩
    · right; exact ⟨by grind, by rwa [Rat.abs_neg]⟩

private theorem realize_negVal {v : Val} {Q : CoreBits f.toCore → Prop}
    (h : NondetMaybeFlushFloat.realize f.toCore (negVal v).exact Q) :
    NondetMaybeFlushFloat.realize f.toCore v.exact (fun r => Q r.neg) := by
  cases v with
  | nan =>
    intro r hr; apply h r.neg; rcases r with ⟨rb⟩; let rbb : Bits f := rb
    change (ofIEEE rbb).isQNaN = true at hr; change (ofIEEE rbb).neg.isQNaN = true
    rw [neg_toCore, isQNaN_toCore]; rw [isQNaN_toCore] at hr
    unfold Bits.isQNaN at hr ⊢; rw [RoundInterval.decode_neg]
    cases hd : decode rbb <;> rw [hd] at hr <;> simp_all [Value.isQNaN, Value.cls, Value.negate]
  | inf s =>
    have hinf : (CoreBits.inf f.toCore s).neg = CoreBits.inf f.toCore (!s) := by
      rw [inf_toCore, inf_toCore, neg_toCore]; congr 1; apply decode_injective
      rw [RoundInterval.decode_neg, Spec.inf, Spec.inf,
        decode_encode (v := Value.inf _) trivial, decode_encode (v := Value.inf _) trivial]; rfl
    simpa [negVal, NondetMaybeFlushFloat.realize, hinf] using h
  | fin _ _ => exact fun r hr => h r.neg (rounds_neg hr)

/-- AArch64 `fnmul` (`-(a * b)`, rounded then negated) satisfies `NondetMaybeFlushFloat.nmul`. -/
theorem fnmul_sound (env : Env) (a b : Bits f) :
    (NondetMaybeFlushFloat.nmul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.fnmul f env a b).1) :=
        fun Q hQ => by
  unfold Spec.fnmul Spec.fmul Spec.fneg; rw [← neg_toCore]
  exact spec_mul_sound (aarch64Policy_admissible env) env.mode a b (fun r => Q r.neg) fun d => by
    have hQd := hQ d; dsimp only at hQd ⊢; rw [flush_neg_eq, val_neg, mul_negVal] at hQd
    exact realize_negVal hQd

theorem fnmul_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false) (a b :
    Bits f) :
    (NondetFloat.nmul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.fnmul f env a b).1) :=
  gradual_nmul_sound (aarch64Policy_admissible env) (aarch64Policy_flushInput_none hfz hfz16 f)
    (aarch64Policy_flushOutput_none hfz hfz16 f) env.mode a b

theorem envOps_fnmul_sound (impl : TrapImpl) (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fnmul impl f env a b = .ok r fl) :
    (NondetMaybeFlushFloat.nmul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  ok_of_finish hok (fnmul_sound env a b)

theorem envOps_fnmul_gradual_sound (impl : TrapImpl) (env : Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (a b : Bits f) {r : Bits f} {fl : Flags}
    (hok : EnvOps.fnmul impl f env a b = .ok r fl) :
    (NondetFloat.nmul (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
  ok_of_finish hok (fnmul_gradual_sound env hfz hfz16 a b)

theorem fneg_sound (a : Bits f) : (NondetMaybeFlushFloat.neg (ofIEEE a)).Allows (ofIEEE (Spec.fneg
    f a)) :=
  spec_neg_sound a

theorem fabs_sound (a : Bits f) : (NondetMaybeFlushFloat.abs (ofIEEE a)).Allows (ofIEEE (Spec.fabs
    f a)) :=
  spec_abs_sound a

private theorem sign_false_of_zero_lt {a b : Bits f} (ha : a.isZero = true) (hcmp : Spec.cmp f a b
    = .lt) :
    b.sign = false := by
  have hc := val_cmp_eq_cmp a b; rw [hcmp, Spec.eq_zero_of_isZero hf.wf ha, val_zero] at hc
  rw [← sign_toCore]
  cases hv : (ofIEEE b).val with
  | nan => simp [hv, Val.cmp, Spec.Cmp.toOrdering] at hc
  | inf sb => rw [bits_val_inf_sign_eq hv]; cases sb <;>
      simp [hv, Val.cmp, Spec.Cmp.toOrdering] at hc ⊢
  | fin _ qb =>
    have hpos : 0 < qb := by simp [hv, Val.cmp, Spec.Cmp.toOrdering] at hc; grind
    exact bits_sign_of_toRat?_pos (bits_toRat?_eq_some_iff.mpr (bits_val_sign_eq hv ▸ hv)) hpos

private theorem sign_true_of_lt_zero {a b : Bits f} (hb : b.isZero = true) (hcmp : Spec.cmp f a b =
    .lt) :
    a.sign = true := by
  have hc := val_cmp_eq_cmp a b; rw [hcmp, Spec.eq_zero_of_isZero hf.wf hb, val_zero] at hc
  rw [← sign_toCore]
  cases hv : (ofIEEE a).val with
  | nan => simp [hv, Val.cmp, Spec.Cmp.toOrdering] at hc
  | inf sa => rw [bits_val_inf_sign_eq hv]; cases sa <;>
      simp [hv, Val.cmp, Spec.Cmp.toOrdering] at hc ⊢
  | fin _ qa =>
    have hneg : qa < 0 := by simp [hv, Val.cmp, Spec.Cmp.toOrdering] at hc; grind
    exact bits_sign_of_toRat?_neg (bits_toRat?_eq_some_iff.mpr (bits_val_sign_eq hv ▸ hv)) hneg

private abbrev selWP (max : Bool) (a b : CoreBits f.toCore) : WP (CoreBits f.toCore) := fun Q =>
  match a.val.cmp b.val with
  | some .lt => Q (if max then b else a)
  | some .gt => Q (if max then a else b)
  | _ => Q a ∧ Q b

private theorem minMaxCore_allows (env : Env) (max : Bool) {a b : Bits f}
    (ha : a.isNaN = false) (hb : b.isNaN = false)
    (hflush : ∀ fl, (aarch64Policy env).flushOutput f = some fl → a.isSubnormal = false ∧
        b.isSubnormal = false) :
    (selWP max (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMaxCore f env max a b).1) := by
  unfold Spec.minMaxCore; dsimp only
  generalize hr_def : (if (bif max then Spec.cmp f a b == .gt else Spec.cmp f a b == .lt) = true
      then a else b) = r
  have hr_mem : r = a ∨ r = b := by rw [← hr_def]; split; exact Or.inl rfl; exact Or.inr rfl
  have hr_allows : (selWP max (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) := fun Q hQ => by
    unfold selWP at hQ; simp only [val_cmp_eq_cmp] at hQ; rw [← hr_def]
    cases hcmp : Spec.cmp f a b with
    | unordered => rcases (Spec.cmp_unordered_iff a b).mp hcmp with h | h <;> simp_all
    | lt | gt => rw [hcmp] at hQ; cases max <;> exact hQ
    | eq => rw [hcmp] at hQ; cases max <;> exact hQ.2
  cases hinf : (decode r).isInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hrz : (decode r).isZero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr_fin : r.isFinite = true := Bits.isFinite_of_not (hr_mem.elim (· ▸ ha) (· ▸ hb)) hinf
      have hdr := Spec.decode_eq_of_isFinite hr_fin
      have hr_q_ne : (decode r).rat ≠ 0 := fun h0 => by
        have htr : (decode r).toRat? = some (decode r).rat := by rw [hdr]; rfl
        have h := (isZero_iff_toRat?_eq_zero r).mpr (htr.trans (congrArg some h0))
        unfold Bits.isZero at h; rw [hrz] at h; cases h
      have hround_eq : (roundBitsWith .beforeRounding f env.mode (decode r).rat).1 = r := by
        rw [roundBitsWith_eq, roundBits_rat hf.wf env.mode r hr_fin hr_q_ne]
      suffices ((aarch64Policy env).finite f env.mode (decode r).rat (decode r).sign).1 = r by
        rw [this]; exact hr_allows
      unfold Policy.finite Policy.roundBits Policy.round Policy.isTiny
      simp only [hr_q_ne, ↓reduceIte]
      have htin : (aarch64Policy env).tininess = .beforeRounding := rfl; rw [htin]
      cases hfo : (aarch64Policy env).flushOutput f with
      | none =>
        cases (aarch64Policy env).exactTinyUnderflow &&
          (decide ((decode r).rat ≠ 0) && isTinyWith .beforeRounding f env.mode (decode r).rat) <;>
              exact hround_eq
      | some flO =>
        have hr_ns : r.isSubnormal = false :=
            hr_mem.elim (· ▸ (hflush flO hfo).1) (· ▸ (hflush flO hfo).2)
        have hnot_tiny : isTinyWith .beforeRounding f env.mode (decode r).rat = false := by
          cases ht : isTinyWith .beforeRounding f env.mode (decode r).rat
          · rfl
          · exfalso
            have habs := isTinyWith_abs_lt_emin .beforeRounding env.mode hr_q_ne ht
            have habs' : -((2 : Rat) ^ f.emin) < (decode r).rat ∧
                (decode r).rat < (2 : Rat) ^ f.emin := by
              unfold Rat.abs at habs; split at habs <;> grind
            have hsub : r.isSubnormal = true := by
              rcases rat_lt_or_le 0 (decode r).rat with hpos | hneg
              · exact isSubnormal_of_pos_lt_emin hr_fin hpos habs'.2
              · have hdn : decode (Spec.neg f r) = .finite (!r.sign) r.bexp r.frac := by
                  rw [RoundInterval.decode_neg, hdr]; rfl
                have hv := val_neg (ofIEEE r)
                rw [neg_toCore, val_toCore_finite _ hdn, val_toCore_finite r hdr] at hv
                have hrat_neg : (decode (Spec.neg f r)).rat = -(decode r).rat := by
                  rw [hdn, hdr]; injection hv
                have hsn := isSubnormal_of_pos_lt_emin (by unfold Bits.isFinite; rw [hdn]; rfl)
                  (by rw [hrat_neg]; grind) (by rw [hrat_neg]; grind)
                rwa [Spec.isSubnormal_neg] at hsn
            rw [hr_ns] at hsub; cases hsub
        simp only [hr_q_ne, ne_eq, not_false_eq_true, hnot_tiny, Bool.false_eq_true, and_false,
            ↓reduceIte]
        exact hround_eq
    · simp only [↓reduceIte]
      have hr_eq_z : r = Spec.zero f r.sign := Spec.eq_zero_of_isZero hf.wf hrz
      cases hcmp : Spec.cmp f a b with
      | unordered => rcases (Spec.cmp_unordered_iff a b).mp hcmp with h | h <;> simp_all
      | eq =>
        have hvc := val_cmp_eq_cmp a b; rw [hcmp] at hvc
        have hzero_other : ∀ {x y : Bits f}, x.isZero = true →
            (ofIEEE x).val.cmp (ofIEEE y).val = some .eq → y.isZero = true := fun {x y} hx hxy => by
          rw [Spec.eq_zero_of_isZero hf.wf hx, val_zero] at hxy
          cases hvy : (ofIEEE y).val with
          | nan => simp [hvy, Val.cmp] at hxy
          | inf s => cases s <;> simp [hvy, Val.cmp] at hxy
          | fin _ qy =>
            have hq0 : qy = 0 := by simp [hvy, Val.cmp] at hxy; grind
            have hy0 : y.toRat? = some 0 := by
              rw [← toRat?_toCore]; unfold CoreBits.toRat?; rw [hvy, hq0]
            exact (isZero_iff_toRat?_eq_zero y).mpr hy0
        have hsym : (ofIEEE b).val.cmp (ofIEEE a).val = some .eq := by
          rw [val_cmp_eq_cmp, Spec.cmp_swap, hcmp]; rfl
        have haz : a.isZero = true := hr_mem.elim (· ▸ hrz) (fun h => hzero_other (h ▸ hrz) hsym)
        have hbz : b.isZero = true := hr_mem.elim (fun h => hzero_other (h ▸ hrz) hvc) (· ▸ hrz)
        have hmem_z : Spec.zero f (bif max then a.sign && b.sign else a.sign || b.sign) = a ∨
            Spec.zero f (bif max then a.sign && b.sign else a.sign || b.sign) = b := by
          cases max <;> cases hsa : a.sign <;> cases hsb : b.sign
          all_goals first
            | exact Or.inl (by simpa [hsa, hsb] using (Spec.eq_zero_of_isZero hf.wf haz).symm)
            | exact Or.inr (by simpa [hsa, hsb] using (Spec.eq_zero_of_isZero hf.wf hbz).symm)
        intro Q hQ; unfold selWP at hQ; simp only [val_cmp_eq_cmp, hcmp, Spec.Cmp.toOrdering] at hQ
        rcases hmem_z with h | h; rw [h]; exact hQ.1; rw [h]; exact hQ.2
      | lt =>
        have hs_eq : (bif max then a.sign && b.sign else a.sign || b.sign) = r.sign := by
          cases max
          · have hr_eq : r = a := by rw [← hr_def]; simp [hcmp]
            rw [hr_eq, sign_false_of_zero_lt (hr_eq ▸ hrz) hcmp]; simp
          · have hr_eq : r = b := by rw [← hr_def]; simp [hcmp]
            rw [hr_eq, sign_true_of_lt_zero (hr_eq ▸ hrz) hcmp]; simp
        rw [hs_eq, ← hr_eq_z]; exact hr_allows
      | gt =>
        have hba : Spec.cmp f b a = .lt := by rw [Spec.cmp_swap, hcmp]; rfl
        have hs_eq : (bif max then a.sign && b.sign else a.sign || b.sign) = r.sign := by
          cases max
          · have hr_eq : r = b := by rw [← hr_def]; simp [hcmp]
            rw [hr_eq, sign_false_of_zero_lt (hr_eq ▸ hrz) hba]; simp
          · have hr_eq : r = a := by rw [← hr_def]; simp [hcmp]
            rw [hr_eq, sign_true_of_lt_zero (hr_eq ▸ hrz) hba]; simp
        rw [hs_eq, ← hr_eq_z]; exact hr_allows
  · simp only [↓reduceIte]; exact hr_allows

private theorem minMax_body_allows (env : Env) (max : Bool) {x y : Bits f}
    (hflush : ∀ flO, (aarch64Policy env).flushOutput f = some flO → x.isSubnormal = false ∧
        y.isSubnormal = false) :
    (minMaxCore (fun u v Q => Q (u.val.cmp v.val)) max id (ofIEEE x) (ofIEEE y)).Allows
      (ofIEEE (match (aarch64Policy env).nan.nan2 x y with
        | some r => r | none => Spec.minMaxCore f env max x y).1) := fun Q hQ => by
  unfold minMaxCore at hQ; simp only [id_eq, isNaN_toCore] at hQ
  by_cases hnan : (x.isNaN || y.isNaN) = true
  · obtain ⟨r, _, hsome, hq⟩ := (aarch64Policy_admissible (f := f) env).nan2_isQNaN x y hnan
    rw [hsome]; rw [hnan] at hQ; exact hQ _ ((isQNaN_toCore r).trans hq)
  · have hx : x.isNaN = false := by cases h : x.isNaN <;> simp_all
    have hy : y.isNaN = false := by cases h : y.isNaN <;> simp_all
    rw [(aarch64Policy_admissible (f := f) env).lawful.nan2_none x y hx hy]
    simp only [hx, hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hQ
    exact minMaxCore_allows env max hx hy hflush Q hQ

theorem minMax_sound (env : Env) (max : Bool) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMax max id (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (Spec.minMax f env max a b).1) := fun Q hQ => by
  unfold Spec.minMax Policy.unpack2; dsimp only
  cases hfl : (aarch64Policy env).flushInput f with
  | none =>
    have h0 := hQ false; rw [bits_flush_false, bits_flush_false] at h0
    refine minMax_body_allows env max (fun flO hfo => ?_) Q h0
    exfalso; change flushInput env f = none at hfl; change flushOutput env f = some flO at hfo
    unfold flushInput at hfl; unfold flushOutput at hfo; split at hfl <;> simp_all
  | some fl =>
    have h1 := hQ true; rw [flush_true_eq_flushIn fl a, flush_true_eq_flushIn fl b] at h1
    have hns : ∀ c : Bits f, (flushIn fl c).1.isSubnormal = false := fun c => by
      unfold flushIn; cases hs : c.isSubnormal
      · simp [hs]
      · simp only [↓reduceIte, Bits.isSubnormal, decode_encode (zero_valid c.sign)]; rfl
    exact minMax_body_allows env max (fun _ _ => ⟨hns a, hns b⟩) Q h1

theorem minMax_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (max : Bool) (a b : Bits f) :
    (NondetFloat.minMax max id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.minMax f env max a
        b).1) := fun Q hQ => by
  unfold Spec.minMax Policy.unpack2; dsimp only; rw [aarch64Policy_flushInput_none hfz hfz16 f];
      dsimp only
  refine minMax_body_allows env max (fun flO hfo => ?_) Q hQ
  rw [aarch64Policy_flushOutput_none hfz hfz16 f] at hfo; cases hfo

theorem fmin_sound (env : Env) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMax false id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.fmin f env a
        b).1) :=
  minMax_sound env false a b

theorem fmax_sound (env : Env) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMax true id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.fmax f env a
        b).1) :=
  minMax_sound env true a b

private theorem isNaN_of_isQNaN {a : Bits f} (h : a.isQNaN = true) : a.isNaN = true := by
  rw [← isQNaN_toCore] at h; rw [← isNaN_toCore]; exact (Bool.and_eq_true_iff.mp h).1

private theorem isSubnormal_false_of_isNaN {a : Bits f} (h : a.isNaN = true) : (ofIEEE
    a).isSubnormal = false := by
  rw [isSubnormal_toCore]; unfold Bits.isNaN at h; unfold Bits.isSubnormal
  cases hd : decode a <;> rw [hd] at h <;> simp_all [Value.isNaN, Value.isSubnormal, Value.cls]
  split <;> decide

private theorem eq_inf_of_val_inf {x : CoreBits f.toCore} {s : Bool} (h : x.val = .inf s) :
    x = ofIEEE (Spec.inf f s) := by
  rcases x with ⟨xb⟩; let xbb : Bits f := xb
  change (ofIEEE xbb).val = .inf s at h; change ofIEEE xbb = ofIEEE (Spec.inf f s)
  congr 1; apply decode_injective; rw [Spec.inf, decode_encode (v := Value.inf s) trivial]
  cases hd : decode xbb with
  | nan _ _ => rw [val_nan (by simp [Bits.isNaN, hd, Value.isNaN])] at h; cases h
  | inf _ => rw [val_inf hd] at h; cases h; rfl
  | finite _ _ _ => rw [val_toCore_finite xbb hd] at h; cases h

private theorem sel_inf_allows (max : Bool) {x : CoreBits f.toCore} (hn : x.isNaN = false)
    {Q : CoreBits f.toCore → Prop} (hQ : Q x) :
    selWP max (ofIEEE (Spec.inf f max)) x Q ∧ selWP max x (ofIEEE (Spec.inf f max)) Q := by
  have hinf : (ofIEEE (Spec.inf f max)).val = .inf max := val_inf (decode_encode (v :=
      Value.inf max) trivial)
  unfold selWP; simp only [hinf]
  cases hv : x.val with
  | nan => rw [← bits_isNaN_iff_val_eq_nan] at hv; simp [hv] at hn
  | inf s =>
    cases max <;> cases s <;>
      first | exact ⟨hQ, hQ⟩ | (rw [← eq_inf_of_val_inf hv]; exact ⟨⟨hQ, hQ⟩, ⟨hQ, hQ⟩⟩)
  | fin _ _ => cases max <;> exact ⟨hQ, hQ⟩

private theorem flush_not_isQNaN {a : Bits f} (h : a.isQNaN ≠ true) (d : Bool) :
    ((ofIEEE a).flush d).isQNaN = false := by
  unfold CoreBits.flush; split
  · rw [zero_toCore, isQNaN_toCore]; unfold Bits.isQNaN Spec.zero;
      rw [decode_encode (zero_valid _)]; rfl
  · rw [isQNaN_toCore]; cases h' : a.isQNaN <;> simp_all

private theorem minMaxNum_wp_reduce (max d : Bool) (a b : Bits f) {Q : CoreBits f.toCore → Prop}
    (hQ : minMaxNumCore (fun u v Q => Q (u.val.cmp v.val)) max id ((ofIEEE a).flush d) ((ofIEEE
        b).flush d) Q) :
    let a' := if a.isQNaN && !b.isQNaN then Spec.inf f max else a
    let b' := if !a.isQNaN && b.isQNaN then Spec.inf f max else b
    minMaxCore (fun u v Q => Q (u.val.cmp v.val)) max id ((ofIEEE a').flush d) ((ofIEEE b').flush
        d) Q := by
  have hinf_dec : decode (Spec.inf f max) = .inf max := decode_encode (v := Value.inf max) trivial
  have hinf_ns : (ofIEEE (Spec.inf f max)).isSubnormal = false := by
    rw [isSubnormal_toCore]; unfold Bits.isSubnormal; rw [hinf_dec]; rfl
  have hinf_nn : (ofIEEE (Spec.inf f max)).isNaN = false := by
    rw [isNaN_toCore]; unfold Bits.isNaN; rw [hinf_dec]; rfl
  have hsn : ∀ {x : CoreBits f.toCore}, x.isNaN = true → x.isQNaN = false → x.isSNaN = true := by
    intro x hn hq; unfold CoreBits.isQNaN at hq; unfold CoreBits.isSNaN; simp_all
  unfold minMaxNumCore at hQ; unfold minMaxCore; simp only [id_eq] at hQ ⊢
  by_cases haq : a.isQNaN = true <;> by_cases hbq : b.isQNaN = true
  · simp only [haq, hbq, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    rw [bits_flush_of_not_subnormal (isSubnormal_false_of_isNaN (isNaN_of_isQNaN haq)),
      bits_flush_of_not_subnormal (isSubnormal_false_of_isNaN (isNaN_of_isQNaN hbq)),
      isNaN_toCore, isNaN_toCore, isNaN_of_isQNaN haq, isNaN_of_isQNaN hbq] at hQ ⊢
    exact hQ
  · simp only [haq, hbq, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    rw [bits_flush_of_not_subnormal hinf_ns, hinf_nn, Bool.false_or]
    rw [bits_flush_of_not_subnormal (isSubnormal_false_of_isNaN (isNaN_of_isQNaN haq)),
      isNaN_toCore, isNaN_of_isQNaN haq] at hQ
    cases hbn : ((ofIEEE b).flush d).isNaN
    · simp only [hbn, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hQ ⊢;
        exact (sel_inf_allows max hbn hQ.1).1
    · simp only [hbn, Bool.and_self, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [haq, hbq, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    rw [bits_flush_of_not_subnormal hinf_ns, hinf_nn, Bool.or_false]
    rw [bits_flush_of_not_subnormal (isSubnormal_false_of_isNaN (isNaN_of_isQNaN hbq)),
      isNaN_toCore, isNaN_of_isQNaN hbq] at hQ
    cases han : ((ofIEEE a).flush d).isNaN
    · simp only [han, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hQ ⊢;
        exact (sel_inf_allows max han hQ.1).2
    · simp only [han, Bool.and_self, ↓reduceIte] at hQ ⊢; exact hQ
  · simp only [haq, hbq, Bool.not_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    cases han : ((ofIEEE a).flush d).isNaN <;> cases hbn : ((ofIEEE b).flush d).isNaN
    · simpa [han, hbn] using hQ
    · simp only [han, hbn, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact hQ.2 (hsn hbn (flush_not_isQNaN hbq d))
    · simp only [han, hbn, Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
      exact hQ.2 (hsn han (flush_not_isQNaN haq d))
    · simpa [han, hbn] using hQ

theorem minMaxNum_sound (env : Env) (max : Bool) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (Spec.minMaxNum f env max a b).1) := fun Q hQ => by
  unfold Spec.minMaxNum
  exact minMax_sound env max _ _ Q fun d => minMaxNum_wp_reduce max d a b (hQ d)

theorem minMaxNum_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (max : Bool) (a b : Bits f) :
    (NondetFloat.minMaxNum max id (ofIEEE a) (ofIEEE b)).Allows
      (ofIEEE (Spec.minMaxNum f env max a b).1) := fun Q hQ => by
  unfold Spec.minMaxNum; unfold NondetFloat.minMaxNum NondetFloat.compare at hQ
  refine minMax_gradual_sound env hfz hfz16 max _ _ Q ?_
  unfold NondetFloat.minMax NondetFloat.compare
  simpa using minMaxNum_wp_reduce max false a b (by simpa using hQ)

theorem fminnm_sound (env : Env) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMaxNum false id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.fminnm f
        env a b).1) :=
  minMaxNum_sound env false a b

theorem fmaxnm_sound (env : Env) (a b : Bits f) :
    (NondetMaybeFlushFloat.minMaxNum true id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE (Spec.fmaxnm f
        env a b).1) :=
  minMaxNum_sound env true a b

local macro "mk_a64_env_minmax" sName:ident gName:ident sOp:ident gOp:ident eOp:ident sThm:ident
    gThm:ident flag:term : command => `(
  theorem $sName (impl : TrapImpl) (env : Env) (a b : Bits f) {r : Bits f} {fl : Flags}
      (hok : $eOp impl f env a b = .ok r fl) : ($sOp $flag id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE
          r) :=
    ok_of_finish hok ($sThm env a b)
  theorem $gName (impl : TrapImpl) (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
      (a b : Bits f) {r : Bits f} {fl : Flags} (hok : $eOp impl f env a b = .ok r fl) :
      ($gOp $flag id (ofIEEE a) (ofIEEE b)).Allows (ofIEEE r) :=
    ok_of_finish hok ($gThm env hfz hfz16 $flag a b))

mk_a64_env_minmax envOps_fmin_sound envOps_fmin_gradual_sound NondetMaybeFlushFloat.minMax
    NondetFloat.minMax
  EnvOps.fmin fmin_sound minMax_gradual_sound false
mk_a64_env_minmax envOps_fmax_sound envOps_fmax_gradual_sound NondetMaybeFlushFloat.minMax
    NondetFloat.minMax
  EnvOps.fmax fmax_sound minMax_gradual_sound true
mk_a64_env_minmax envOps_fminnm_sound envOps_fminnm_gradual_sound NondetMaybeFlushFloat.minMaxNum
    NondetFloat.minMaxNum
  EnvOps.fminnm fminnm_sound minMaxNum_gradual_sound false
mk_a64_env_minmax envOps_fmaxnm_sound envOps_fmaxnm_gradual_sound NondetMaybeFlushFloat.minMaxNum
    NondetFloat.minMaxNum
  EnvOps.fmaxnm fmaxnm_sound minMaxNum_gradual_sound true

omit f hf in
theorem fcvt_sound {src dst : Format} [src.IsWF] [dst.IsWF] (env : Env) (hahp : env.ahp = false)
    (a : Bits src) :
    (NondetMaybeFlushFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.fcvt env src dst a).1) :=
  spec_convert_sound (P := fcvtPolicy env) (a64_nanConvert_qnan env.dn src dst) env.mode a
    (by simp [fcvtPolicy, aarch64Policy, hahp])

omit f hf in
theorem fcvt_gradual_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (env : Env) (hfz : env.fz = false) (hahp : env.ahp = false) (a : Bits src) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.fcvt env src dst a).1) :=
  gradual_convert_sound (P := fcvtPolicy env) (fcvtPolicy_flushInput_none hfz src)
    (fcvtPolicy_flushOutput_none hfz dst) (a64_nanConvert_qnan env.dn src dst) env.mode a
    (by simp [fcvtPolicy, aarch64Policy, hahp])

omit f hf in
theorem envOps_fcvt_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (impl : TrapImpl) (env : Env) (hahp : env.ahp = false) (a : Bits src)
    {r : Bits dst} {fl : Flags} (hok : EnvOps.fcvt impl env src dst a = .ok r fl) :
    (NondetMaybeFlushFloat.convert (src := src.toCore) (dst :=
        dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  ok_of_finish hok (fcvt_sound env hahp a)

omit f hf in
theorem envOps_fcvt_gradual_sound {src dst : Format} [src.IsWF] [dst.IsWF]
    (impl : TrapImpl) (env : Env) (hfz : env.fz = false) (hahp : env.ahp = false) (a : Bits src)
    {r : Bits dst} {fl : Flags} (hok : EnvOps.fcvt impl env src dst a = .ok r fl) :
    (NondetFloat.convert (src := src.toCore) (dst := dst.toCore) (ofIEEE a)).Allows (ofIEEE r) :=
  ok_of_finish hok (fcvt_gradual_sound env hfz hahp a)

omit f hf in
theorem bfcvt_sound (env : Env) (a : Bits Format.binary32) :
    (NondetMaybeFlushFloat.convert (src := Format.binary32.toCore) (dst :=
        Format.bfloat16.toCore) (ofIEEE a)).Allows
      (ofIEEE (Spec.bfcvt env a).1) :=
  spec_convert_sound (P := aarch64Policy env) (a64_nanConvert_qnan env.dn .binary32 .bfloat16)
      env.mode a
    (by cases env.ahp <;> simp [aarch64Policy, ahpHook,
      show Format.bfloat16 ≠ Format.binary16 by decide,
          show Format.binary32 ≠ Format.binary16 by decide])

theorem scvtf_sound (env : Env) {w : Nat} (x : BitVec w) :
    (NondetMaybeFlushFloat.ofInt (f := f.toCore) x.toInt).Allows (ofIEEE (Spec.scvtf f env x).1) :=
  spec_ofInt_sound (P := aarch64Policy env) env.mode x.toInt

theorem ucvtf_sound (env : Env) {w : Nat} (x : BitVec w) :
    (NondetMaybeFlushFloat.ofInt (f := f.toCore) (x.toNat : Int)).Allows (ofIEEE (Spec.ucvtf f env
        x).1) :=
  spec_ofInt_sound (P := aarch64Policy env) env.mode (x.toNat : Int)

theorem scvtf_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false) {w : Nat}
    (x : BitVec w) :
    (NondetFloat.ofInt (f := f.toCore) x.toInt).Allows (ofIEEE (Spec.scvtf f env x).1) :=
  gradual_ofInt_sound (P := aarch64Policy env) (aarch64Policy_flushOutput_none hfz hfz16 f)
      env.mode x.toInt

theorem ucvtf_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false) {w : Nat}
    (x : BitVec w) :
    (NondetFloat.ofInt (f := f.toCore) (x.toNat : Int)).Allows (ofIEEE (Spec.ucvtf f env x).1) :=
  gradual_ofInt_sound (P := aarch64Policy env) (aarch64Policy_flushOutput_none hfz hfz16 f)
      env.mode (x.toNat : Int)

/-- All 20 `fcvt{z,n,a,m,p}{s,u}{32,64}` conversions across all 4,096 FPCR states. -/
theorem toFixed_sound (env : Env) (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toInt signed w (ofIEEE a)).Allows (Spec.toFixed f env rm signed w a).1 :=
  spec_toInt_sound (P := aarch64Policy env) rm signed w a

theorem toFixed_gradual_sound (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
    (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f) :
    (NondetFloat.toInt signed w (ofIEEE a)).Allows (Spec.toFixed f env rm signed w a).1 :=
  gradual_toInt_sound (P := aarch64Policy env) (aarch64Policy_flushInput_none hfz hfz16 f) rm
      signed w a

theorem envOps_toFixed_sound (impl : TrapImpl) (env : Env) (rm : RoundingMode)
    (signed : Bool) (w : Nat) (a : Bits f) {r : BitVec w} {fl : Flags}
    (hok : EnvOps.toFixed impl f env rm signed w a = .ok r fl) :
    (NondetMaybeFlushFloat.toInt signed w (ofIEEE a)).Allows r :=
  ok_of_finish (g := id) hok (toFixed_sound env rm signed w a)

theorem envOps_toFixed_gradual_sound (impl : TrapImpl) (env : Env) (hfz : env.fz = false)
    (hfz16 : env.fz16 = false) (rm : RoundingMode) (signed : Bool) (w : Nat) (a : Bits f)
    {r : BitVec w} {fl : Flags} (hok : EnvOps.toFixed impl f env rm signed w a = .ok r fl) :
    (NondetFloat.toInt signed w (ofIEEE a)).Allows r :=
  ok_of_finish (g := id) hok (toFixed_gradual_sound env hfz hfz16 rm signed w a)

theorem fcvtzs_sound (env : Env) (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toIntTrunc true w (ofIEEE a)).Allows (Spec.fcvtzs f env w a).1 :=
  spec_toInt_trunc_sound (P := aarch64Policy env) true w a

theorem fcvtzu_sound (env : Env) (w : Nat) (a : Bits f) :
    (NondetMaybeFlushFloat.toIntTrunc false w (ofIEEE a)).Allows (Spec.fcvtzu f env w a).1 :=
  spec_toInt_trunc_sound (P := aarch64Policy env) false w a

theorem fcmp_sound (env : Env) (a b : Bits f) :
    WP.Allows (fun Q => NondetMaybeFlushFloat.compare (ofIEEE a) (ofIEEE b) fun o => Q (match o with
        | some .lt => 0b1000#4 | some .eq => 0b0110#4 | some .gt => 0b0010#4 | none => 0b0011#4))
      (Spec.fcmp f env a b).1 := fun Q hQ => by
  have h := spec_compare_sound (P := aarch64Policy env) false a b
    (fun o => Q (match o with
      | some .lt => 0b1000#4 | some .eq => 0b0110#4
      | some .gt => 0b0010#4 | none => 0b0011#4)) hQ
  unfold Spec.fcmp Spec.fpCompare Spec.nzcv; dsimp only
  cases hc : (Spec.compare (aarch64Policy env) f false a b).1 <;>
      simpa [hc, Spec.Cmp.toOrdering] using h

end SpecSound

/-! ## `AArch64Float.F64` & `AArch64Float.F32` Surface API Soundness -/

section SurfaceAPI

abbrev ofF32 (a : IEEEFloat.F32) : NondetFloatCore.F32 := ofIEEE (f := Format.binary32) a.toBits
abbrev ofF64 (a : IEEEFloat.F64) : NondetFloatCore.F64 := ofIEEE (f := Format.binary64) a.toBits

local macro "mk_a64_cmpPred_pair" sName:ident gName:ident ty:ident fmt:ident ofF:ident
    cmpOp:ident cmpEq:ident : command => `(
  theorem $sName (env : Env) (signaling : Bool) (p : CmpPred) (a b : $ty) (impl : TrapImpl)
      {r : Bool} {fl : Flags} (hok : $cmpOp env signaling p a b impl = .ok r fl) :
      (NondetMaybeFlushFloat.cmpPred (cmpPredToCore p) ($ofF a) ($ofF b)).Allows r := by
    rw [$cmpEq:term] at hok
    exact ok_of_finish (g := id) hok (spec_cmpPred_sound (P := aarch64Policy env) (f :=
        $fmt) p a.toBits b.toBits)
  theorem $gName (env : Env) (hfz : env.fz = false) (hfz16 : env.fz16 = false)
      (signaling : Bool) (p : CmpPred) (a b : $ty) (impl : TrapImpl)
      {r : Bool} {fl : Flags} (hok : $cmpOp env signaling p a b impl = .ok r fl) :
      (NondetFloat.cmpPred (cmpPredToCore p) ($ofF a) ($ofF b)).Allows r := by
    rw [$cmpEq:term] at hok
    exact ok_of_finish (g := id) hok (gradual_cmpPred_sound (P := aarch64Policy env) (f := $fmt)
      (aarch64Policy_flushInput_none hfz hfz16 _) p a.toBits b.toBits))

mk_a64_cmpPred_pair f64_cmpPredEnv_sound f64_cmpPredEnv_gradual_sound IEEEFloat.F64 Format.binary64
    ofF64
  AArch64Float.F64.cmpPredEnv AArch64Float.F64.cmpPredEnv_eq_spec
mk_a64_cmpPred_pair f32_cmpPredEnv_sound f32_cmpPredEnv_gradual_sound IEEEFloat.F32 Format.binary32
    ofF32
  AArch64Float.F32.cmpPredEnv AArch64Float.F32.cmpPredEnv_eq_spec

end SurfaceAPI

end Soundness.AArch64
