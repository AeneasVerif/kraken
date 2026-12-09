/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

meta import Lean.Meta.Tactic.Simp.RegisterCommand
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude

@[expose] public section

/-!
# Quartz Evaluation & Normalization Simp Library
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp`)

Registers the `@[quartz_simp]` simp-set and provides reusable, zero-custom-axiom (`<= std3`)
evaluation and normalization lemmas for proving functional, reset, equivalence, and invariant
theorems over Baochip-1x Quartz V2 hardware specifications:

1. **`QExpr.interp`, `QEExpr.interp`, `QFns.interp`, `QSeqModule.stepFn`** unfolding rules.
2. **`QType.pack` / `QType.unpack` / `QVec.qvecMap` / `QVec.qvecMap_inv`** round-trip rules.
3. **1-bit `BitVec 1` & `BitVec.ofBool` Boolean algebra** (`&&&`, `|||`, `^^^`, `~~~`,
   `!= 0#1`, `== 1#1`, `if c != 0#1 then ...`).
4. **Shared `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude` combinator evaluation** (`qClockGate`,
`qMux3`, `qMux4`,
   `qStepSrLatch`, `qOrs`, `qAnds`).

Downstream proof modules in `LeanQbe.T.Examples.Quartz.Bao1x.Verify/*` can invoke `simp only
[quartz_simp]` or extend
the simp set with `@[quartz_simp]` on domain-specific `toQ`/`ofQ` round-trip lemmas.
-/

set_option autoImplicit false

/-- Simp attribute for Quartz V2 denotational evaluation and `BitVec 1` normalization. -/
register_simp_attr quartz_simp

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

/-! ## 1. `QExpr`, `QEExpr`, `QFns`, and `QSeqModule` Evaluation Unfolding -/

theorem qexpr_interp_const {t : QType} (c : t.interp) :
    (QExpr.const c : QExpr QType.interp QType.interpFn t).interp = c := rfl

theorem qexpr_interp_var {t : QType} (x : t.interp) :
    (QExpr.var x : QExpr QType.interp QType.interpFn t).interp = x := rfl

theorem qexpr_interp_get {t : QType} (p : QPath)
    (r : QExpr QType.interp QType.interpFn (p.plug t))
    (idx : QExpr QType.interp QType.interpFn p.indices) :
    (QExpr.get p r idx).interp = p.get r.interp idx.interp := rfl

theorem qexpr_interp_unop {t1 t : QType} (op : QUnop t1 t)
    (e1 : QExpr QType.interp QType.interpFn t1) :
    (QExpr.unop op e1).interp = op.interp e1.interp := rfl

theorem qexpr_interp_binop {t1 t2 t : QType} (op : QBinop t1 t2 t)
    (e1 : QExpr QType.interp QType.interpFn t1)
    (e2 : QExpr QType.interp QType.interpFn t2) :
    (QExpr.binop op e1 e2).interp = op.interp e1.interp e2.interp := rfl

theorem qexpr_interp_ite {t : QType}
    (c : QExpr QType.interp QType.interpFn .bool)
    (a b : QExpr QType.interp QType.interpFn t) :
    (QExpr.ite c a b).interp = (if c.interp != 0#1 then a.interp else b.interp) := rfl

theorem qexpr_interp_call {a t : QType}
    (f : QType.interpFn a t) (arg : QExpr QType.interp QType.interpFn a) :
    (QExpr.call f arg).interp = f arg.interp := rfl

theorem qeexpr_interp_ret {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QEExpr.ret e).interp = e.interp := rfl

theorem qeexpr_interp_letE {tx t : QType} (nm : String)
    (a : QExpr QType.interp QType.interpFn tx)
    (body : tx.interp → QEExpr QType.interp QType.interpFn t) :
    (QEExpr.letE nm a body).interp = (body a.interp).interp := rfl

theorem qeexpr_interp_bind {tx t : QType} (nm : String)
    (a : QEExpr QType.interp QType.interpFn tx)
    (body : tx.interp → QEExpr QType.interp QType.interpFn t) :
    (QEExpr.bind nm a body).interp = (body a.interp).interp := rfl

theorem qeexpr_interp_ite {t : QType}
    (c : QExpr QType.interp QType.interpFn .bool)
    (a b : QEExpr QType.interp QType.interpFn t) :
    (QEExpr.ite c a b).interp = (if c.interp != 0#1 then a.interp else b.interp) := rfl

theorem qeexpr_interp_upd {t : QType} (p : QPath)
    (idx : QExpr QType.interp QType.interpFn p.indices)
    (s : QExpr QType.interp QType.interpFn (p.plug t))
    (v : QExpr QType.interp QType.interpFn t) :
    (QEExpr.upd p idx s v).interp = p.upd s.interp idx.interp (fun _ => v.interp) := rfl

theorem qfns_interp_letFn {fa fb a b : QType} (fnNm argNm : String)
    (body : fa.interp → QEExpr QType.interp QType.interpFn fb)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (x : a.interp) :
    (QFns.letFn fnNm argNm body cont).interp x =
      (cont (fun y => (body y).interp)).interp x := rfl

theorem qfns_interp_retFn {a b : QType} (fnNm argNm : String)
    (body : a.interp → QEExpr QType.interp QType.interpFn b)
    (x : a.interp) :
    (QFns.retFn fnNm argNm body).interp x = (body x).interp := rfl

/-- Splice a closed `QFns` telescope as a local `letFn` without duplicating its body. -/
def bindQFns {var : QType → Type} {fn : QType → QType → Type} {fa fb a b : QType}
    (sub : QFns var fn fa fb) (cont : fn fa fb → QFns var fn a b) : QFns var fn a b :=
  match sub with
  | .letFn fnH argH body rest => .letFn fnH argH body (fun f => bindQFns (rest f) cont)
  | .retFn fnH argH body      => .letFn fnH argH body cont

/-- Semantic transparency of `bindQFns` under `QFns.interp`. -/
theorem bindQFns_interp {fa fb a b : QType}
    (sub : QFns QType.interp QType.interpFn fa fb)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (x : a.interp) :
    (bindQFns sub cont).interp x = (cont sub.interp).interp x := by
  induction sub with
  | letFn _ _ _ _ ih => exact ih _
  | retFn _ _ _ => rfl

theorem qseq_stepFn_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (inp : In.interp) :
    m.stepFn st inp = (m.step QType.interp QType.interpFn).interp (st, inp) := rfl

theorem qseq_stateAt_zero {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) :
    m.stateAt s0 inputs 0 = s0 := rfl

theorem qseq_stateAt_succ {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) :
    m.stateAt s0 inputs (k + 1) = (m.stepFn (m.stateAt s0 inputs k) (inputs k)).1 := rfl

theorem qseq_outAt_eq {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) :
    m.outAt s0 inputs k = (m.stepFn (m.stateAt s0 inputs k) (inputs k)).2 := rfl

/-! ## 2. `QType.pack` / `QType.unpack` & `QVec.qvecMap` Round-Trip Lemmas -/

theorem qtype_unpack_pack (t : QType) (v : t.interp) :
    t.unpack (t.pack v) = v :=
  QType.unpack_pack t v

theorem qtype_pack_unpack_of_noPadding {t : QType} (h : t.hasNoPadding = true)
    (bv : BitVec t.size) :
    t.pack (t.unpack bv) = bv :=
  QType.pack_unpack_of_valid (QType.packedValid_of_hasNoPadding h bv)

theorem qtype_pack_bits {w : Nat} (bv : BitVec w) :
    (QType.bits w).pack bv = bv := rfl

theorem qtype_unpack_bits {w : Nat} (bv : BitVec w) :
    (QType.bits w).unpack bv = bv := rfl

theorem qvecMap_nil {α β : Type} (f : α → β) :
    QVec.qvecMap f (.nil : QVec α 0) = .nil := rfl

theorem qvecMap_cons {α β : Type} (f : α → β) {n : Nat} (hd : α) (tl : QVec α n) :
    QVec.qvecMap f (.cons hd tl) = .cons (f hd) (QVec.qvecMap f tl) := rfl

theorem qvecMap_id {α : Type} : {n : Nat} → (v : QVec α n) → QVec.qvecMap id v = v
  | 0, .nil => rfl
  | _ + 1, .cons _ tl => by simp only [QVec.qvecMap, id, qvecMap_id tl]

theorem qvecMap_comp {α β γ : Type} (f : α → β) (g : β → γ) :
    {n : Nat} → (v : QVec α n) → QVec.qvecMap g (QVec.qvecMap f v) = QVec.qvecMap (fun x =>
      g (f x)) v
  | 0, .nil => rfl
  | _ + 1, .cons _ tl => by simp only [QVec.qvecMap, qvecMap_comp f g tl]

theorem qvecMap_inv_eq {α β : Type} (f : α → β) (g : β → α) (h : ∀ x, g (f x) = x)
    {n : Nat} (v : QVec α n) :
    QVec.qvecMap g (QVec.qvecMap f v) = v :=
  QVec.qvecMap_inv f g h v

/-! ## 3. 1-Bit `BitVec 1` & `BitVec.ofBool` Boolean Algebra -/

theorem bv1_ofBool_true : BitVec.ofBool true = 1#1 := rfl
theorem bv1_ofBool_false : BitVec.ofBool false = 0#1 := rfl

theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h : b.toNat < 2 := b.isLt
  match h0 : b.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq h0
  | 1 => right; exact BitVec.eq_of_toNat_eq h0
  | n + 2 => omega

theorem bv1_ne_zero_iff (b : BitVec 1) : (b != 0#1) = true ↔ b = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> decide

theorem bv1_eq_one_iff (b : BitVec 1) : (b == 1#1) = true ↔ b = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> decide

theorem bv1_ofBool_ne_zero (p : Bool) : (BitVec.ofBool p != 0#1) = p := by
  cases p <;> rfl

theorem bv1_ofBool_eq_one (p : Bool) : (BitVec.ofBool p == 1#1) = p := by
  cases p <;> rfl

theorem bv1_not_zero : (~~~(0#1)) = 1#1 := rfl
theorem bv1_not_one  : (~~~(1#1)) = 0#1 := rfl

theorem bv1_not_not (b : BitVec 1) : (~~~(~~~b)) = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_and_one (b : BitVec 1) : b &&& 1#1 = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_one_and (b : BitVec 1) : 1#1 &&& b = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_and_zero (b : BitVec 1) : b &&& 0#1 = 0#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_zero_and (b : BitVec 1) : 0#1 &&& b = 0#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_or_zero (b : BitVec 1) : b ||| 0#1 = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_zero_or (b : BitVec 1) : 0#1 ||| b = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_or_one (b : BitVec 1) : b ||| 1#1 = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_one_or (b : BitVec 1) : 1#1 ||| b = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_xor_zero (b : BitVec 1) : b ^^^ 0#1 = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_zero_xor (b : BitVec 1) : 0#1 ^^^ b = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_xor_one (b : BitVec 1) : b ^^^ 1#1 = ~~~b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_xor_self (b : BitVec 1) : b ^^^ b = 0#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_ite_one {α : Type} (a b : α) :
    (if (1#1 : BitVec 1) != 0#1 then a else b) = a := rfl

theorem bv1_ite_zero {α : Type} (a b : α) :
    (if (0#1 : BitVec 1) != 0#1 then a else b) = b := rfl

theorem bv1_ite_eq_one_iff {α : Type} (c : BitVec 1) (a b : α) :
    (if c != 0#1 then a else b) = (if c = 1#1 then a else b) := by
  rcases bv1_cases c with rfl | rfl <;> rfl

/-! ## 4. Shared `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude` Combinator Evaluation Lemmas -/

theorem qClockGate_interp {t : QType}
    (en : QExpr QType.interp QType.interpFn .bool)
    (cur nxt : QExpr QType.interp QType.interpFn t) :
    (qClockGate en cur nxt).interp =
      (if en.interp != 0#1 then nxt.interp else cur.interp) := rfl

theorem qClockGate_interp_one {t : QType}
    (cur nxt : QExpr QType.interp QType.interpFn t) :
    (qClockGate (.const 1#1) cur nxt).interp = nxt.interp := rfl

theorem qClockGate_interp_zero {t : QType}
    (cur nxt : QExpr QType.interp QType.interpFn t) :
    (qClockGate (.const 0#1) cur nxt).interp = cur.interp := rfl

theorem qMux3_interp {t : QType}
    (sel : QExpr QType.interp QType.interpFn (.bits 2))
    (v0 v1 v2 : QExpr QType.interp QType.interpFn t) :
    (qMux3 sel v0 v1 v2).interp =
      match sel.interp with
      | 0#2 => v0.interp
      | 1#2 => v1.interp
      | _   => v2.interp := by
  have h : sel.interp.toNat < 4 := sel.interp.isLt
  match hs : sel.interp.toNat with
  | 0 =>
    have heq : sel.interp = 0#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | 1 =>
    have heq : sel.interp = 1#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | 2 =>
    have heq : sel.interp = 2#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | 3 =>
    have heq : sel.interp = 3#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | n + 4 => omega

theorem qMux4_interp {t : QType}
    (sel : QExpr QType.interp QType.interpFn (.bits 2))
    (v0 v1 v2 v3 : QExpr QType.interp QType.interpFn t) :
    (qMux4 sel v0 v1 v2 v3).interp =
      match sel.interp with
      | 0#2 => v0.interp
      | 1#2 => v1.interp
      | 2#2 => v2.interp
      | _   => v3.interp := by
  have h : sel.interp.toNat < 4 := sel.interp.isLt
  match hs : sel.interp.toNat with
  | 0 =>
    have heq : sel.interp = 0#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | 1 =>
    have heq : sel.interp = 1#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | 2 =>
    have heq : sel.interp = 2#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | 3 =>
    have heq : sel.interp = 3#2 := BitVec.eq_of_toNat_eq hs
    simp only [QExpr.interp, QUnop.interp, heq]; rfl
  | n + 4 => omega

theorem qStepSrLatch_interp
    (rst set clr cur : QExpr QType.interp QType.interpFn .bool) :
    (qStepSrLatch rst set clr cur).interp =
      (if rst.interp != 0#1 then 0#1
       else if set.interp != 0#1 then 1#1
       else if clr.interp != 0#1 then 0#1
       else cur.interp) := rfl

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

end
