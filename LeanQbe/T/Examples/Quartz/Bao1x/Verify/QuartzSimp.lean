/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude

public section

/-!
# Quartz Evaluation & Normalization Simp Library
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp`)

Registers the `@[quartz_simp]` simp-set and provides reusable, zero-custom-axiom (`<= std3`)
evaluation and normalization lemmas for proving functional, reset, equivalence, and invariant
theorems over Baochip-1x Quartz hardware specifications:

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

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.QuartzSimp

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

/-! ## 1. `QExpr`, `QEExpr`, `QFns`, and `QSeqModule` Evaluation Unfolding -/

@[quartz_simp] theorem qexpr_interp_const {t : QType} (c : t.interp) :
    (QExpr.const c : QExpr QType.interp QType.interpFn t).interp = c := rfl

@[quartz_simp] theorem qexpr_interp_var {t : QType} (x : t.interp) :
    (QExpr.var x : QExpr QType.interp QType.interpFn t).interp = x := rfl

@[quartz_simp] theorem qexpr_interp_get {t : QType} (p : QPath)
    (r : QExpr QType.interp QType.interpFn (p.plug t))
    (idx : QExpr QType.interp QType.interpFn p.indices) :
    (QExpr.get p r idx).interp = p.get r.interp idx.interp := rfl

@[quartz_simp] theorem qexpr_interp_unop {t1 t : QType} (op : QUnop t1 t)
    (e1 : QExpr QType.interp QType.interpFn t1) :
    (QExpr.unop op e1).interp = op.interp e1.interp := rfl

@[quartz_simp] theorem qexpr_interp_binop {t1 t2 t : QType} (op : QBinop t1 t2 t)
    (e1 : QExpr QType.interp QType.interpFn t1)
    (e2 : QExpr QType.interp QType.interpFn t2) :
    (QExpr.binop op e1 e2).interp = op.interp e1.interp e2.interp := rfl

@[quartz_simp] theorem qexpr_interp_ite {t : QType}
    (c : QExpr QType.interp QType.interpFn .bool)
    (a b : QExpr QType.interp QType.interpFn t) :
    (QExpr.ite c a b).interp = (if c.interp != 0#1 then a.interp else b.interp) := rfl

@[quartz_simp] theorem qexpr_interp_call {a t : QType}
    (f : QType.interpFn a t) (arg : QExpr QType.interp QType.interpFn a) :
    (QExpr.call f arg).interp = f arg.interp := rfl

@[quartz_simp] theorem qeexpr_interp_ret {t : QType} (e : QExpr QType.interp QType.interpFn t) :
    (QEExpr.ret e).interp = e.interp := rfl

@[quartz_simp] theorem qeexpr_interp_letE {tx t : QType} (nm : String)
    (a : QExpr QType.interp QType.interpFn tx)
    (body : tx.interp → QEExpr QType.interp QType.interpFn t) :
    (QEExpr.letE nm a body).interp = (body a.interp).interp := rfl

@[quartz_simp] theorem qeexpr_interp_bind {tx t : QType} (nm : String)
    (a : QEExpr QType.interp QType.interpFn tx)
    (body : tx.interp → QEExpr QType.interp QType.interpFn t) :
    (QEExpr.bind nm a body).interp = (body a.interp).interp := rfl

@[quartz_simp] theorem qeexpr_interp_ite {t : QType}
    (c : QExpr QType.interp QType.interpFn .bool)
    (a b : QEExpr QType.interp QType.interpFn t) :
    (QEExpr.ite c a b).interp = (if c.interp != 0#1 then a.interp else b.interp) := rfl

@[quartz_simp] theorem qeexpr_interp_upd {t : QType} (p : QPath)
    (idx : QExpr QType.interp QType.interpFn p.indices)
    (s : QExpr QType.interp QType.interpFn (p.plug t))
    (v : QExpr QType.interp QType.interpFn t) :
    (QEExpr.upd p idx s v).interp = p.upd s.interp idx.interp (fun _ => v.interp) := rfl

@[quartz_simp] theorem qfns_interp_letFn {fa fb a b : QType} (fnNm argNm : String)
    (body : fa.interp → QEExpr QType.interp QType.interpFn fb)
    (cont : QType.interpFn fa fb → QFns QType.interp QType.interpFn a b)
    (x : a.interp) :
    (QFns.letFn fnNm argNm body cont).interp x =
      (cont (fun y => (body y).interp)).interp x := rfl

@[quartz_simp] theorem qfns_interp_retFn {a b : QType} (fnNm argNm : String)
    (body : a.interp → QEExpr QType.interp QType.interpFn b)
    (x : a.interp) :
    (QFns.retFn fnNm argNm body).interp x = (body x).interp := rfl

export LeanQbe.T.Examples.Quartz (bindQFns bindQFns_interp)

attribute [quartz_simp] bindQFns_interp

@[quartz_simp] theorem qseq_stepFn_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (inp : In.interp) :
    m.stepFn st inp = (m.step QType.interp QType.interpFn).interp (st, inp) := rfl

@[quartz_simp] theorem qseq_stateAt_zero {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) :
    m.stateAt s0 inputs 0 = s0 := rfl

@[quartz_simp] theorem qseq_stateAt_succ {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) :
    m.stateAt s0 inputs (k + 1) = (m.stepFn (m.stateAt s0 inputs k) (inputs k)).1 := rfl

@[quartz_simp] theorem qseq_outAt_eq {In State Out : QType} (m : QSeqModule In State Out)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) :
    m.outAt s0 inputs k = (m.stepFn (m.stateAt s0 inputs k) (inputs k)).2 := rfl

/-! ### 1b. O(N) DAG-Preserving `QEExpr` / `QExpr` Binding & Call Proof Helpers -/

theorem qeexpr_letE_elim {tx t : QType} {nm : String}
    {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t}
    {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) :
    P (QEExpr.letE nm a body).interp :=
  h a.interp rfl

theorem qeexpr_bind_elim {tx t : QType} {nm : String}
    {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t}
    {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) :
    P (QEExpr.bind nm a body).interp :=
  h a.interp rfl

theorem qeexpr_bind_upd_elim {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)}
    {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2}
    {P : t2.interp → Prop}
    (h : ∀ x : t.interp, x = v.interp →
         ∀ u : (p.plug t).interp, u = p.upd s.interp idx.interp (fun _ => x) →
         P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp :=
  h v.interp rfl (p.upd s.interp idx.interp (fun _ => v.interp)) rfl

theorem qLet {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) : P (QEExpr.letE nm a body).interp :=
  h a.interp rfl

theorem qBind {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {body : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x : tx.interp, x = a.interp → P (body x).interp) : P (QEExpr.bind nm a body).interp :=
  h a.interp rfl

theorem qUpd {t t2 : QType} {nm : String} {p : QPath}
    {idx : QExpr QType.interp QType.interpFn p.indices}
    {s : QExpr QType.interp QType.interpFn (p.plug t)} {v : QExpr QType.interp QType.interpFn t}
    {body : (p.plug t).interp → QEExpr QType.interp QType.interpFn t2} {P : t2.interp → Prop}
    (h : ∀ x : t.interp, x = v.interp → ∀ u : (p.plug t).interp,
         u = p.upd s.interp idx.interp (fun _ => x) → P (body u).interp) :
    P (QEExpr.bind nm (QEExpr.upd p idx s v) body).interp :=
  h v.interp rfl (p.upd s.interp idx.interp (fun _ => v.interp)) rfl

theorem qSL {tx t : QType} {nm : String} {a : QExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.letE nm a b).interp :=
  h a.interp

theorem qSB {tx t : QType} {nm : String} {a : QEExpr QType.interp QType.interpFn tx}
    {b : tx.interp → QEExpr QType.interp QType.interpFn t} {P : t.interp → Prop}
    (h : ∀ x, P (b x).interp) : P (QEExpr.bind nm a b).interp :=
  h a.interp

theorem qseq_bind_pairL_apply {In State Out : QType} (m : QSeqModule In State Out)
    {st : State.interp} {arg : QEExpr QType.interp QType.interpFn In}
    {P : State.interp → Prop} (h : P (m.stepFn st arg.interp).1) :
    P (QExpr.get (QPath.hole.pairL Out)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
          (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp := h

theorem qfns_bind_pairL_apply {In A B : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In (.pair A B))
    {arg : QEExpr QType.interp QType.interpFn In}
    {P : A.interp → Prop} (h : P (evalQFns f arg.interp).1) :
    P (QExpr.get (QPath.hole.pairL B)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (f QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp := h

theorem qcomb_bind_pairL_apply {In A B : QType} (m : QCombModule In (.pair A B))
    {arg : QEExpr QType.interp QType.interpFn In}
    {P : A.interp → Prop} (h : P (m.eval arg.interp).1) :
    P (QExpr.get (QPath.hole.pairL B)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.body QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp := h

theorem qseq_bind_pairL_eq {In State Out : QType} (m : QSeqModule In State Out)
    (st : State.interp) (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL Out)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (m.step QType.interp QType.interpFn).interp
          (QExpr.binop QBinop.mkPair (QExpr.var st) (QExpr.var anf_elem))))).interp)
      QExpr.tt).interp = (m.stepFn st arg.interp).1 := rfl

theorem qcomb_bind_eq {In Out : QType} (m : QCombModule In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (m.body QType.interp QType.interpFn).interp
        (QExpr.var anf_elem)))).interp = m.eval arg.interp := rfl

theorem qfns_bind_eq {In Out : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In Out)
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QEExpr.bind "anf_elem" arg (fun anf_elem =>
      QEExpr.ret (QExpr.call (f QType.interp QType.interpFn).interp
        (QExpr.var anf_elem)))).interp = evalQFns f arg.interp := rfl

theorem qfns_bind_pairL_eq {In A B : QType}
    (f : ∀ (var : QType → Type) (fn : QType → QType → Type), QFns var fn In (.pair A B))
    (arg : QEExpr QType.interp QType.interpFn In) :
    (QExpr.get (QPath.hole.pairL B)
      (QExpr.var (QEExpr.bind "anf_elem" arg (fun anf_elem =>
        QEExpr.ret (QExpr.call (f QType.interp QType.interpFn).interp
          (QExpr.var anf_elem)))).interp)
      QExpr.tt).interp = (evalQFns f arg.interp).1 := rfl

theorem qcomb_call_eq {In Out : QType} (m : QCombModule In Out) (x : In.interp) :
    (QExpr.call (m.body QType.interp QType.interpFn).interp (QExpr.var x)).interp =
      m.eval x := rfl

/-! ## 2. `QType.pack` / `QType.unpack` & `QVec` Round-Trip & Indexing Lemmas -/

@[quartz_simp] theorem qtype_unpack_pack (t : QType) (v : t.interp) :
    t.unpack (t.pack v) = v :=
  QType.unpack_pack t v

theorem qtype_pack_unpack_of_noPadding {t : QType} (h : t.hasNoPadding = true)
    (bv : BitVec t.size) :
    t.pack (t.unpack bv) = bv :=
  QType.pack_unpack_of_valid (QType.packedValid_of_hasNoPadding h bv)

@[quartz_simp] theorem qtype_pack_bits {w : Nat} (bv : BitVec w) :
    (QType.bits w).pack bv = bv := rfl

@[quartz_simp] theorem qtype_unpack_bits {w : Nat} (bv : BitVec w) :
    (QType.bits w).unpack bv = bv := rfl

@[quartz_simp] theorem qvecMap_nil {α β : Type} (f : α → β) :
    QVec.qvecMap f (.nil : QVec α 0) = .nil := rfl

@[quartz_simp] theorem qvecMap_cons {α β : Type} (f : α → β) {n : Nat} (hd : α) (tl : QVec α n) :
    QVec.qvecMap f (.cons hd tl) = .cons (f hd) (QVec.qvecMap f tl) := rfl

@[quartz_simp] theorem qvecMap_id {α : Type} : {n : Nat} → (v : QVec α n) → QVec.qvecMap id v = v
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

theorem qvec_getD_modify_same {α : Type} (d : α)
    {n : Nat} (v : QVec α n) (i : Nat) (f : α → α) (hi : i < n) :
    (v.modify i f).getD d i = f (v.getD d i) :=
  QVec.getD_modify_eq d v f hi

theorem qvec_getD_modify_ne {α : Type} (d : α)
    {n : Nat} (v : QVec α n) (i j : Nat) (f : α → α) (hne : i ≠ j) :
    (v.modify i f).getD d j = v.getD d j :=
  QVec.getD_modify_ne d v f hne

theorem qvec_modify_getD_self {α : Type} (d : α) :
    {n : Nat} → (v : QVec α n) → (k : Nat) →
    QVec.modify v k (fun _ => QVec.getD d v k) = v
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ _, 0 => rfl
  | _ + 1, .cons _ tl, k + 1 => by simp only [QVec.modify, QVec.getD, qvec_modify_getD_self d tl k]

theorem qvecMap_modify_eq {α β : Type} (d : α) (f : α → β) (v' : α) :
    {n : Nat} → (v : QVec α n) → (k : Nat) →
    (f v' = f (QVec.getD d v k)) →
    QVec.qvecMap f (QVec.modify v k (fun _ => v')) = QVec.qvecMap f v
  | 0, .nil, _, _ => rfl
  | _ + 1, .cons _ _, 0, h => by
    simp only [QVec.modify, QVec.qvecMap, QVec.getD] at h ⊢
    rw [h]
  | _ + 1, .cons _ tl, k + 1, h => by
    simp only [QVec.modify, QVec.qvecMap, QVec.getD] at h ⊢
    rw [qvecMap_modify_eq d f v' tl k h]

/-! ## 3. Small-BitVec (`BitVec 1/2/3`) & `BitVec.ofBool` Boolean Algebra -/

@[expose, inline] def is1 (b : BitVec 1) : Bool := b != 0#1
@[expose, inline] def b1 (p : Bool) : BitVec 1 := BitVec.ofBool p

theorem bv_eq_ofNat {w : Nat} (x : BitVec w) : x = BitVec.ofNat w x.toNat :=
  BitVec.eq_of_toNat_eq (by simp)

@[quartz_simp] theorem bv1_ofBool_true : BitVec.ofBool true = 1#1 := rfl
@[quartz_simp] theorem bv1_ofBool_false : BitVec.ofBool false = 0#1 := rfl
@[quartz_simp] theorem bv1_zero_ne_zero : (0#1 != 0#1) = false := rfl
@[quartz_simp] theorem bv1_one_ne_zero : (1#1 != 0#1) = true := rfl
@[quartz_simp] theorem bv1_notb_zero : BitVec.ofBool (0#1 == 0#1) = 1#1 := rfl
@[quartz_simp] theorem bv1_notb_one : BitVec.ofBool (1#1 == 0#1) = 0#1 := rfl

theorem bv1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h : b.toNat < 2 := b.isLt
  match h0 : b.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq h0
  | 1 => right; exact BitVec.eq_of_toNat_eq h0
  | n + 2 => omega

theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  match hx : x.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hx
  | 1 => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2 => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3 => right; right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 4 => omega

theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  have h : x.toNat < 8 := x.isLt
  match hx : x.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hx
  | 1 => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2 => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3 => right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 4 => right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 5 => right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 6 => right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 7 => right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 8 => omega

@[quartz_simp] theorem bv1_ne_zero_iff (b : BitVec 1) : (b != 0#1) = true ↔ b = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> decide

@[quartz_simp] theorem bv1_eq_one_iff (b : BitVec 1) : (b == 1#1) = true ↔ b = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> decide

@[quartz_simp] theorem bv1_ofBool_ne_zero (p : Bool) : (BitVec.ofBool p != 0#1) = p := by
  cases p <;> rfl

@[quartz_simp] theorem bv1_ofBool_eq_one (p : Bool) : (BitVec.ofBool p == 1#1) = p := by
  cases p <;> rfl

@[quartz_simp] theorem bv1_ofBool_eq_zero (p : Bool) : (BitVec.ofBool p == 0#1) = !p := by
  cases p <;> rfl

@[quartz_simp] theorem bv1_ofBool_eq_one_iff (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by
  cases b <;> decide

@[quartz_simp] theorem bv1_ne_zero_eq_beq1 (b : BitVec 1) : (b != 0#1) = (b == 1#1) := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_isZero_ofBool (b : Bool) :
    BitVec.ofBool (BitVec.ofBool b == 0#1) = BitVec.ofBool (!b) := by
  cases b <;> rfl

@[quartz_simp] theorem bv1_ofBool_or (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b) = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> rfl

@[quartz_simp] theorem bv1_ofBool_and (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b) = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> rfl

@[quartz_simp] theorem bv1_if_ofBool_eq (b : Bool) :
    (if b = true then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool b := by
  cases b <;> rfl

theorem bv1_extract_eq_ofBool {w : Nat} (x : BitVec w) (k : Nat) :
    x.extractLsb' k 1 = BitVec.ofBool (x.getLsbD k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp

theorem bv1_or_eq_one (a b : BitVec 1) : (a ||| b) = 1#1 ↔ a = 1#1 ∨ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

theorem bv1_and_eq_one (a b : BitVec 1) : (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

theorem bv1_or_right_one (a b : BitVec 1) (h : b = 1#1) : (a ||| b) = 1#1 := by
  subst h; rcases bv1_cases a with rfl | rfl <;> rfl

theorem bv1_or_left_one (a b : BitVec 1) (h : a = 1#1) : (a ||| b) = 1#1 := by
  subst h; rcases bv1_cases b with rfl | rfl <;> rfl

theorem bv1_and_eq_one_iff (a b : BitVec 1) : (a &&& b) = 1#1 ↔ a = 1#1 ∧ b = 1#1 :=
  bv1_and_eq_one a b

theorem bv1_or_eq_one_iff (a b : BitVec 1) : (a ||| b) = 1#1 ↔ a = 1#1 ∨ b = 1#1 :=
  bv1_or_eq_one a b

theorem bv1_or_eq_zero_iff (a b : BitVec 1) : (a ||| b) = 0#1 ↔ a = 0#1 ∧ b = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> rcases bv1_cases b with rfl | rfl <;> decide

theorem bv1_or_eq_zero {a b : BitVec 1} (h : (a ||| b) = 0#1) : a = 0#1 ∧ b = 0#1 :=
  (bv1_or_eq_zero_iff a b).mp h

theorem bv1_not_eq_one_iff (a : BitVec 1) : BitVec.ofBool (a == 0#1) = 1#1 ↔ a = 0#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

theorem bv1_not_eq_zero_iff (a : BitVec 1) : BitVec.ofBool (a == 0#1) = 0#1 ↔ a = 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

theorem bv1_not_self (a : BitVec 1) : BitVec.ofBool (a == 0#1) = ~~~a := by
  rcases bv1_cases a with rfl | rfl <;> decide

theorem bv1_double_not (a : BitVec 1) :
    BitVec.ofBool (BitVec.ofBool (a == 0#1) == 0#1) = a := by
  rcases bv1_cases a with rfl | rfl <;> decide

theorem bv1_eq_zero_iff_ne_one (a : BitVec 1) : a = 0#1 ↔ a ≠ 1#1 := by
  rcases bv1_cases a with rfl | rfl <;> decide

theorem qne_eq_one_iff {w : Nat} (a b : BitVec w) :
    BitVec.ofBool (BitVec.ofBool (a == b) == 0#1) = 1#1 ↔ a ≠ b := by
  by_cases h : a = b
  · subst h; simp
  · simp [beq_false_of_ne h, h]

@[quartz_simp] theorem bv1_not_zero : (~~~(0#1)) = 1#1 := rfl
@[quartz_simp] theorem bv1_not_one  : (~~~(1#1)) = 0#1 := rfl

@[quartz_simp] theorem bv1_not_not (b : BitVec 1) : (~~~(~~~b)) = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_and_one (b : BitVec 1) : b &&& 1#1 = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_one_and (b : BitVec 1) : 1#1 &&& b = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_and_zero (b : BitVec 1) : b &&& 0#1 = 0#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_zero_and (b : BitVec 1) : 0#1 &&& b = 0#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_or_zero (b : BitVec 1) : b ||| 0#1 = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_zero_or (b : BitVec 1) : 0#1 ||| b = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_or_one (b : BitVec 1) : b ||| 1#1 = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_one_or (b : BitVec 1) : 1#1 ||| b = 1#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_xor_zero (b : BitVec 1) : b ^^^ 0#1 = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_zero_xor (b : BitVec 1) : 0#1 ^^^ b = b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_xor_one (b : BitVec 1) : b ^^^ 1#1 = ~~~b := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_xor_self (b : BitVec 1) : b ^^^ b = 0#1 := by
  rcases bv1_cases b with rfl | rfl <;> rfl

@[quartz_simp] theorem bv1_ite_one {α : Type} (a b : α) :
    (if (1#1 : BitVec 1) != 0#1 then a else b) = a := rfl

@[quartz_simp] theorem bv1_ite_zero {α : Type} (a b : α) :
    (if (0#1 : BitVec 1) != 0#1 then a else b) = b := rfl

theorem bv1_ite_eq_one_iff {α : Type} (c : BitVec 1) (a b : α) :
    (if c != 0#1 then a else b) = (if c = 1#1 then a else b) := by
  rcases bv1_cases c with rfl | rfl <;> rfl

/-! ## 4. Shared `LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude` Combinator Evaluation Lemmas -/

@[quartz_simp] theorem qClockGate_interp {t : QType}
    (en : QExpr QType.interp QType.interpFn .bool)
    (cur nxt : QExpr QType.interp QType.interpFn t) :
    (qClockGate en cur nxt).interp =
      (if en.interp != 0#1 then nxt.interp else cur.interp) := rfl

@[quartz_simp] theorem qClockGate_interp_one {t : QType}
    (cur nxt : QExpr QType.interp QType.interpFn t) :
    (qClockGate (.const 1#1) cur nxt).interp = nxt.interp := rfl

@[quartz_simp] theorem qClockGate_interp_zero {t : QType}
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
    dsimp only [qMux3, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
  | 1 =>
    have heq : sel.interp = 1#2 := BitVec.eq_of_toNat_eq hs
    dsimp only [qMux3, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
  | 2 =>
    have heq : sel.interp = 2#2 := BitVec.eq_of_toNat_eq hs
    dsimp only [qMux3, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
  | 3 =>
    have heq : sel.interp = 3#2 := BitVec.eq_of_toNat_eq hs
    dsimp only [qMux3, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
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
    dsimp only [qMux4, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
  | 1 =>
    have heq : sel.interp = 1#2 := BitVec.eq_of_toNat_eq hs
    dsimp only [qMux4, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
  | 2 =>
    have heq : sel.interp = 2#2 := BitVec.eq_of_toNat_eq hs
    dsimp only [qMux4, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
  | 3 =>
    have heq : sel.interp = 3#2 := BitVec.eq_of_toNat_eq hs
    dsimp only [qMux4, QExpr.interp, QUnop.interp]; simp only [heq]; rfl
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
