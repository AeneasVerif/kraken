/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Flatten
import LeanQbe.T.Examples.Quartz.Grind

/-!
# Soundness & Well-Formedness Proofs for Quartz Hardware Flattening
  (`Quartz.Backend.FlattenLemmas`)

Proves `<= std3` bit-exact equivalence and `WordModule.checkWf = true` preservation for
`flattenQFns` and `flattenQSeq`:
- Unified slot typing & evaluation invariant (`SlotOk`, `RawSlotOk`), monotonic environment
  extension (`EnvExt`), first-order CPS builder transition & output predicates (`BuilderOk`,
  `FlatStep`, `FlatOut`, `RawFlatOut`), and `(fnId, argSlot)` call-memoization invariant
  (`MemoSpec`, `MemoOk`, `FnOk`).
- `canonicalizeSlot_ok`: asymmetric `QType.either` padding canonicalization soundness.
- `flattenUnop_ok`, `flattenBinop_ok`, `flattenGet_ok`, `flattenUpd_ok`: operator and structural
  `QPath` projection/update soundness (including out-of-bounds array accesses and narrow indices).
- `flattenExpr_ok`, `flattenEExpr_ok`, `flattenFnsAt_ok`, `flattenBadsAt_ok`: relational PHOAS
  parametricity induction over `QExprRel` / `QEExprRel` / `QFnsRel`.
- `QResetTree.toLatchResets_size`, `QResetTree.initOk_of_matchesState`,
  `QResetTree.matchesState_of_initOk`.
- `flattenQFns_checkWf`, `flattenQFns_sound_raw`, `flattenQFns_sound`,
  `flattenQSeq_checkWf`, `flattenQSeq_badSlots_size`, `flattenQSeq_sound_raw`, `flattenQSeq_sound`,
  `flattenQSeq_stateAt`, `flattenQSeq_outAt`, `flattenQSeq_evalBad_raw`, `flattenQSeq_badAt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Grind
open scoped LeanQbe.T.Examples.Quartz.Grind

@[expose] public section

/-! ## 1. Flattening Verification Invariants -/

/-- Slot `slot` has exact bitwidth `t.size` in `widths` and evaluates to `t.pack val` in `env`. -/
def SlotOk (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (t : QType) (slot : Nat) (val : t.interp) : Prop :=
  checkSlotWidth widths slot t.size = true ∧
  lookupBv env t.size slot = t.pack val

/-- Raw bitvector slot typing & evaluation invariant (`SlotOk` specialized to raw `BitVec w`). -/
def RawSlotOk (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (w slot : Nat) (bv : BitVec w) : Prop :=
  checkSlotWidth widths slot w = true ∧
  lookupBv env w slot = bv

/-- Monotonic append-only extension of `(widths, env)` arrays. -/
structure EnvExt (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (widths' : Array Nat) (env' : Array (Σ w : Nat, BitVec w)) : Prop where
  leW : widths.size ≤ widths'.size
  szE : env.size = widths.size
  szE' : env'.size = widths'.size
  atW : ∀ k (hk : k < widths.size), widths'[k]'(Nat.lt_of_lt_of_le hk leW) = widths[k]'hk
  atE : ∀ k (hk : k < env.size), env'[k]'(by omega) = env[k]'hk

/-- Append-only execution invariant connecting `FlatBuilder` `b` to `(widths0, env0)` and
current `(widths, env)`. -/
structure BuilderOk (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)) : Prop where
  wf : checkWordOpsWf widths0 b.stmtsRev.reverse = some widths
  ev : evalWordOps env0 b.stmtsRev.reverse = env
  szW : b.nextSlot = widths.size
  szE : env.size = widths.size
  memoFnBd : ∀ entry ∈ b.callMemo, entry.1.1 < b.nextFnId

/-- Semantic descriptor of an allocated `QFns.letFn` function for call memoization. -/
structure MemoSpec where
  fnId : Nat
  fa : QType
  fb : QType
  fSem : fa.interp → fb.interp

/-- Global memo-table invariant over all allocated `QFns.letFn` descriptors `Γm`. -/
structure MemoOk (Γm : List MemoSpec) (b : FlatBuilder)
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)) : Prop where
  nodup : (Γm.map MemoSpec.fnId).Nodup
  fnBd : ∀ ms ∈ Γm, ms.fnId < b.nextFnId
  entriesOk : ∀ entry ∈ b.callMemo, ∀ ms ∈ Γm, ms.fnId = entry.1.1 →
    ∃ x0 : ms.fa.interp,
      SlotOk widths env ms.fa entry.1.2 x0 ∧
      SlotOk widths env ms.fb entry.2 (ms.fSem x0)

/-- Bundled builder transition preserving `BuilderOk`, `EnvExt`, `nextFnId`, and `MemoOk`. -/
structure FlatStep (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (b b' : FlatBuilder)
    (widths widths' : Array Nat)
    (env env' : Array (Σ w : Nat, BitVec w)) : Prop where
  bOk : BuilderOk widths0 env0 b' widths' env'
  ext : EnvExt widths env widths' env'
  fnEq : b'.nextFnId = b.nextFnId
  mOk : MemoOk Γm b' widths' env'

/-- Typed postcondition for a flattening operation producing `(b', slot')` for `val : t.interp`. -/
def FlatOut (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (b : FlatBuilder)
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (t : QType) (val : t.interp) (res : FlatBuilder × Nat) : Prop :=
  ∃ widths' env',
    FlatStep widths0 env0 Γm b res.1 widths widths' env env' ∧
    SlotOk widths' env' t res.2 val

/-- Raw `BitVec w` postcondition for a flattening operation producing `(b', slot')`. -/
def RawFlatOut (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (b : FlatBuilder)
    (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (w : Nat) (bv : BitVec w) (res : FlatBuilder × Nat) : Prop :=
  ∃ widths' env',
    FlatStep widths0 env0 Γm b res.1 widths widths' env env' ∧
    RawSlotOk widths' env' w res.2 bv

/-- Relational soundness specification for a flattened function closure `flatFn : QFlatFn fa fb`
with respect to `fSem : fa.interp → fb.interp`, valid under any memo table `Γm` extending `Γm0`. -/
def FnOk (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm0 : List MemoSpec) {fa fb : QType}
    (fSem : fa.interp → fb.interp) (flatFn : QFlatFn fa fb) : Prop :=
  ∀ (Γm : List MemoSpec), (∀ ms ∈ Γm0, ms ∈ Γm) →
    ∀ (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (argSlot : Nat) (x : fa.interp),
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      SlotOk widths env fa argSlot x →
      FlatOut widths0 env0 Γm b widths env fb (fSem x) (flatFn b argSlot)

/-- PHOAS variable context invariant pairing semantic values with `QSlot` indices. -/
def VarCtxOk (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (Γv : QVarCtx QType.interp QSlot) : Prop :=
  ∀ p ∈ Γv, SlotOk widths env p.1 p.2.2 p.2.1

/-- PHOAS function context invariant pairing semantic functions with `QFlatFn` closures. -/
def FnCtxOk (widths0 : Array Nat) (env0 : Array (Σ w : Nat, BitVec w))
    (Γm : List MemoSpec) (Γf : QFnCtx QType.interpFn QFlatFn) : Prop :=
  ∀ p ∈ Γf, FnOk widths0 env0 Γm p.2.1 p.2.2

/-- Single-bit reset compatibility predicate between a `QResetBit` and a Boolean bit value. -/
def resetBitMatches (rb : QResetBit) (b : Bool) : Prop :=
  match rb with
  | .zero => b = false
  | .one => b = true
  | .undef => True

end

public section

/-! ## 2. Foundational `EnvExt`, `FlatStep`, `SlotOk`, `emit` & First-Order CPS `bind` -/

attribute [local simp]
  qsize_bool qsize_unit qsize_bits qsize_pair qsize_either qsize_struct qsize_array
  qsizeStruct_nil qsizeStruct_cons qplug_hole qplug_pairL qplug_pairR qplug_struct qplug_array
  qind_hole qind_pairL qind_pairR qind_struct qind_array
  outW_const outW_not outW_and outW_or outW_xor outW_add outW_sub outW_mul outW_shl outW_lshr
  outW_ashr outW_eq outW_ult outW_slt outW_extract outW_concat outW_zext outW_sext outW_rep
  outW_ite qpack_bool qpack_unit qpack_bits qpack_pair qpack_either_inl qpack_either_inr
  qpack_struct qpack_array qpackStruct_cons BitVec.setWidth_eq

local macro "flat_wf" : tactic =>
  `(tactic| (dsimp +zetaDelta only [checkWordOpWf]; (try simp); (try grind)))

local macro "flat_eval" : tactic =>
  `(tactic| (
    dsimp +zetaDelta only [SlotOk, RawSlotOk, evalWordOp, WordOp.outWidth, QType.packArrayWith,
      QType.unpackStruct, QType.unpackArrayWith] at *
    (try simp only [qsize_bool, qsize_unit, qsize_bits, qsize_pair, qsize_either, qsize_struct,
      qsize_array, qsizeStruct_nil, qsizeStruct_cons, qplug_hole, qplug_pairL, qplug_pairR,
      qplug_struct, qplug_array, qind_hole, qind_pairL, qind_pairR, qind_struct, qind_array,
      qpack_bool, qpack_unit, qpack_bits, qpack_pair, qpack_either_inl, qpack_either_inr,
      qpack_struct, qpack_array, qpackStruct_cons, List.nil_append, List.cons_append,
      BitVec.setWidth_eq] at *)))

theorem checkWordOpsWf_append :
    ∀ (xs ys : List WordOp) (widths : Array Nat),
      checkWordOpsWf widths (xs ++ ys) =
        (checkWordOpsWf widths xs).bind (fun w1 => checkWordOpsWf w1 ys)
  | [], _, _ => rfl
  | op :: xs, ys, widths => by
      dsimp only [List.cons_append, checkWordOpsWf]
      split
      · exact checkWordOpsWf_append xs ys (widths.push op.outWidth)
      · rfl

theorem evalWordOps_append :
    ∀ (xs ys : List WordOp) (env : Array (Σ w : Nat, BitVec w)),
      evalWordOps env (xs ++ ys) = evalWordOps (evalWordOps env xs) ys
  | [], _, _ => rfl
  | op :: xs, ys, env =>
      evalWordOps_append xs ys (env.push ⟨op.outWidth, evalWordOp env op⟩)

theorem EnvExt.refl {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    (hsz : env.size = widths.size) : EnvExt widths env widths env :=
  ⟨Nat.le_refl _, hsz, hsz, fun _ _ => rfl, fun _ _ => rfl⟩

theorem EnvExt.trans {w1 w2 w3 : Array Nat} {e1 e2 e3 : Array (Σ w : Nat, BitVec w)}
    (h12 : EnvExt w1 e1 w2 e2) (h23 : EnvExt w2 e2 w3 e3) : EnvExt w1 e1 w3 e3 :=
  ⟨Nat.le_trans h12.leW h23.leW, h12.szE, h23.szE',
    fun k hk => (h23.atW k (Nat.lt_of_lt_of_le hk h12.leW)).trans (h12.atW k hk),
    fun k hk => (h23.atE k (by have := h12.leW; have := h12.szE; have := h12.szE'; omega)).trans
      (h12.atE k hk)⟩

theorem EnvExt.push {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    (hsz : env.size = widths.size) (w : Nat) (v : BitVec w) :
    EnvExt widths env (widths.push w) (env.push ⟨w, v⟩) :=
  ⟨by simp, hsz, by simp [hsz], fun _ => Array.getElem_push_lt, fun _ => Array.getElem_push_lt⟩

theorem FlatStep.refl {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} {b : FlatBuilder}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env) :
    FlatStep widths0 env0 Γm b b widths widths env env :=
  ⟨hb, EnvExt.refl hb.szE, rfl, hm⟩

theorem FlatStep.trans {widths0 w1 w2 w3 : Array Nat}
    {env0 e1 e2 e3 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b1 b2 b3 : FlatBuilder}
    (s12 : FlatStep widths0 env0 Γm b1 b2 w1 w2 e1 e2)
    (s23 : FlatStep widths0 env0 Γm b2 b3 w2 w3 e2 e3) :
    FlatStep widths0 env0 Γm b1 b3 w1 w3 e1 e3 :=
  ⟨s23.bOk, s12.ext.trans s23.ext, s23.fnEq.trans s12.fnEq, s23.mOk⟩

theorem checkSlotWidth_iff {widths : Array Nat} {idx w : Nat} :
    checkSlotWidth widths idx w = true ↔
      ∃ (hk : idx < widths.size), widths[idx]'hk = w := by
  unfold checkSlotWidth
  by_cases hk : idx < widths.size
  · rw [Array.getElem?_eq_getElem hk, beq_iff_eq]
    exact ⟨fun h => ⟨hk, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hk)]
    exact ⟨fun h => Bool.noConfusion h, fun ⟨hk', _⟩ => absurd hk' hk⟩

theorem checkSlotWidth_mono {widths widths' : Array Nat}
    {env env' : Array (Σ w : Nat, BitVec w)} (hext : EnvExt widths env widths' env')
    {idx w : Nat} (h : checkSlotWidth widths idx w = true) :
    checkSlotWidth widths' idx w = true := by
  obtain ⟨hk, hval⟩ := checkSlotWidth_iff.mp h
  exact checkSlotWidth_iff.mpr ⟨Nat.lt_of_lt_of_le hk hext.leW, (hext.atW idx hk).trans hval⟩

theorem lookupBv_mono {widths widths' : Array Nat}
    {env env' : Array (Σ w : Nat, BitVec w)} (hext : EnvExt widths env widths' env')
    {idx w : Nat} (h : checkSlotWidth widths idx w = true) :
    lookupBv env' w idx = lookupBv env w idx := by
  obtain ⟨hkW, _⟩ := checkSlotWidth_iff.mp h
  have hkE : idx < env.size := hext.szE ▸ hkW
  have hkE' : idx < env'.size := by have := hext.leW; have := hext.szE'; omega
  dsimp only [lookupBv]
  rw [Array.getElem?_eq_getElem hkE', Array.getElem?_eq_getElem hkE, hext.atE idx hkE]

theorem RawSlotOk.mono {widths widths' : Array Nat} {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {w slot : Nat} {bv : BitVec w}
    (h : RawSlotOk widths env w slot bv) : RawSlotOk widths' env' w slot bv :=
  ⟨checkSlotWidth_mono hext h.1, (lookupBv_mono hext h.1).trans h.2⟩

theorem SlotOk.mono {widths widths' : Array Nat} {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {t : QType} {slot : Nat} {val : t.interp}
    (h : SlotOk widths env t slot val) : SlotOk widths' env' t slot val :=
  RawSlotOk.mono hext h

theorem VarCtxOk.mono {widths widths' : Array Nat} {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {Γv : QVarCtx QType.interp QSlot}
    (h : VarCtxOk widths env Γv) : VarCtxOk widths' env' Γv :=
  fun p hp => (h p hp).mono hext

theorem FnCtxOk.mono_memo {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)}
    {Γm Γm' : List MemoSpec} (hsub : ∀ ms ∈ Γm, ms ∈ Γm')
    {Γf : QFnCtx QType.interpFn QFlatFn} (h : FnCtxOk widths0 env0 Γm Γf) :
    FnCtxOk widths0 env0 Γm' Γf :=
  fun p hp Γm'' hsub' => h p hp Γm'' fun ms hms => hsub' ms (hsub ms hms)

theorem MemoOk.mono {Γm : List MemoSpec} {b : FlatBuilder}
    {widths widths' : Array Nat} {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') (hm : MemoOk Γm b widths env) :
    MemoOk Γm b widths' env' :=
  ⟨hm.nodup, hm.fnBd, fun entry he ms hms hfid =>
    let ⟨x0, ha, hb⟩ := hm.entriesOk entry he ms hms hfid
    ⟨x0, ha.mono hext, hb.mono hext⟩⟩

attribute [local grind .] EnvExt.refl
attribute [local grind =] List.nil_append List.cons_append
attribute [local grind →]
  EnvExt.trans SlotOk.mono RawSlotOk.mono VarCtxOk.mono checkSlotWidth_mono lookupBv_mono

@[local grind =] private theorem qpackArrayWith_cons {t : QType} {n : Nat}
    (f : t.interp → BitVec t.size) (x : t.interp) (xs : QVec t.interp n) :
    QType.packArrayWith f (n + 1) (.cons x xs) = QType.packArrayWith f n xs ++ f x := rfl

@[local grind →] private theorem builderOk_szE {w0 w : Array Nat}
    {e0 e : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} (hb : BuilderOk w0 e0 b w e) :
    e.size = w.size := hb.szE
@[local grind →] private theorem flatStep_bOk {w0 w w1 : Array Nat}
    {e0 e e1 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} {b b1 : FlatBuilder}
    (s : FlatStep w0 e0 Γm b b1 w w1 e e1) : BuilderOk w0 e0 b1 w1 e1 := s.bOk
@[local grind →] private theorem flatStep_ext {w0 w w1 : Array Nat}
    {e0 e e1 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} {b b1 : FlatBuilder}
    (s : FlatStep w0 e0 Γm b b1 w w1 e e1) : EnvExt w e w1 e1 := s.ext
@[local grind →] private theorem slotOk_wf {w : Array Nat} {e : Array (Σ w : Nat, BitVec w)}
    {t : QType} {s : Nat} {v : t.interp} (h : SlotOk w e t s v) :
    checkSlotWidth w s t.size = true := h.1
@[local grind →] private theorem slotOk_ev {w : Array Nat} {e : Array (Σ w : Nat, BitVec w)}
    {t : QType} {s : Nat} {v : t.interp} (h : SlotOk w e t s v) :
    lookupBv e t.size s = t.pack v := h.2
@[local grind →] private theorem rawSlotOk_wf {w : Array Nat} {e : Array (Σ w : Nat, BitVec w)}
    {sz s : Nat} {bv : BitVec sz} (h : RawSlotOk w e sz s bv) :
    checkSlotWidth w s sz = true := h.1
@[local grind →] private theorem rawSlotOk_ev {w : Array Nat} {e : Array (Σ w : Nat, BitVec w)}
    {sz s : Nat} {bv : BitVec sz} (h : RawSlotOk w e sz s bv) : lookupBv e sz s = bv := h.2

theorem emit_raw {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    {w : Nat} (bv : BitVec w) (op : WordOp) (hop : checkWordOpWf widths op = true)
    (hw : w = op.outWidth := by rfl)
    (hval : (evalWordOp env op).setWidth w = bv) :
    RawFlatOut widths0 env0 Γm b widths env w bv (b.emit op) := by
  let widths' := widths.push op.outWidth
  let env' := env.push ⟨op.outWidth, evalWordOp env op⟩
  have hext := EnvExt.push hb.szE op.outWidth (evalWordOp env op)
  have hwf' : checkWordOpsWf widths0 (op :: b.stmtsRev).reverse = some widths' := by
    rw [List.reverse_cons, checkWordOpsWf_append, hb.wf]
    dsimp only [Option.bind, checkWordOpsWf, widths']
    rw [hop]; rfl
  have hev' : evalWordOps env0 (op :: b.stmtsRev).reverse = env' := by
    rw [List.reverse_cons, evalWordOps_append, hb.ev]; rfl
  refine ⟨widths', env', ⟨⟨hwf', hev', by simp [FlatBuilder.emit, hb.szW, widths'],
    by simp [hb.szE, widths', env'], hb.memoFnBd⟩, hext, rfl,
    ⟨hm.nodup, hm.fnBd, (hm.mono hext).entriesOk⟩⟩,
    ⟨by dsimp only [FlatBuilder.emit, widths']; rw [hb.szW]
        exact checkSlotWidth_iff.mpr ⟨by simp, by simp [hw]⟩, ?_⟩⟩
  dsimp only [FlatBuilder.emit, env']; unfold lookupBv
  rw [show b.nextSlot = env.size by rw [hb.szW, hb.szE], Array.getElem?_eq_getElem (by simp),
    Array.getElem_push_eq]
  subst hw; simpa using hval

theorem emit_out {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    (t : QType) (val : t.interp) (op : WordOp) (hop : checkWordOpWf widths op = true)
    (hw : t.size = op.outWidth := by rfl)
    (hval : (evalWordOp env op).setWidth t.size = t.pack val) :
    FlatOut widths0 env0 Γm b widths env t val (b.emit op) :=
  emit_raw hb hm (t.pack val) op hop hw hval

private theorem emit_raw_auto {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    {w : Nat} (bv : BitVec w) (op : WordOp)
    (hop : checkWordOpWf widths op = true := by flat_wf)
    (hw : w = op.outWidth := by (try simp); (try omega))
    (hval : (evalWordOp env op).setWidth w = bv := by flat_eval; (try simp); (try grind)) :
    RawFlatOut widths0 env0 Γm b widths env w bv (b.emit op) :=
  emit_raw hb hm bv op hop hw hval

private theorem emit_out_auto {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    (t : QType) (val : t.interp) (op : WordOp)
    (hop : checkWordOpWf widths op = true := by flat_wf)
    (hw : t.size = op.outWidth := by (try simp); (try omega))
    (hval : (evalWordOp env op).setWidth t.size = t.pack val := by
      flat_eval; (try simp); (try grind)) :
    FlatOut widths0 env0 Γm b widths env t val (b.emit op) :=
  emit_out hb hm t val op hop hw hval

private theorem raw_bind {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b : FlatBuilder} {w wOut : Nat} {bv : BitVec w} {bvOut : BitVec wOut}
    {step1 res : FlatBuilder × Nat}
    (h1 : RawFlatOut widths0 env0 Γm b widths env w bv step1)
    (hk : ∀ b1 s1, (b1, s1) = step1 → ∀ w1 e1, FlatStep widths0 env0 Γm b b1 widths w1 env e1 →
            RawSlotOk w1 e1 w s1 bv → RawFlatOut widths0 env0 Γm b1 w1 e1 wOut bvOut res) :
    RawFlatOut widths0 env0 Γm b widths env wOut bvOut res := by
  rcases step1 with ⟨b1, s1⟩; obtain ⟨w1, e1, st1, hs1⟩ := h1
  obtain ⟨w2, e2, st2, hs2⟩ := hk b1 s1 rfl w1 e1 st1 hs1
  exact ⟨w2, e2, st1.trans st2, hs2⟩

private theorem flat_bind {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b : FlatBuilder} {t1 : QType} {v1 : t1.interp} {wOut : Nat} {bvOut : BitVec wOut}
    {step1 res : FlatBuilder × Nat}
    (h1 : FlatOut widths0 env0 Γm b widths env t1 v1 step1)
    (hk : ∀ b1 s1, (b1, s1) = step1 → ∀ w1 e1, FlatStep widths0 env0 Γm b b1 widths w1 env e1 →
            SlotOk w1 e1 t1 s1 v1 → RawFlatOut widths0 env0 Γm b1 w1 e1 wOut bvOut res) :
    RawFlatOut widths0 env0 Γm b widths env wOut bvOut res :=
  raw_bind h1 hk

local macro "raw_step " h:term " as " b1:term:max s1:term:max w1:term:max e1:term:max
    st1:term:max hs1:term:max : tactic =>
  `(tactic| (
    refine raw_bind $h ?_
    intro $b1 $s1 _hp $w1 $e1 $st1 $hs1
    rw [← _hp]; clear _hp; try dsimp only))

local macro "flat_step " h:term " as " b1:term:max s1:term:max w1:term:max e1:term:max
    st1:term:max hs1:term:max : tactic =>
  `(tactic| (
    refine flat_bind $h ?_
    intro $b1 $s1 _hp $w1 $e1 $st1 $hs1
    rw [← _hp]; clear _hp; try dsimp only))

/-! ## 3. BitVec Packing & Slicing Helper Lemmas -/

private theorem bv_extract_in_lo {w1 w2 s len : Nat} (hi : BitVec w1) (lo : BitVec w2)
    (hle : s + len ≤ w2) :
    (hi ++ lo).extractLsb' s len = lo.extractLsb' s len := by
  quartz_bv_grind

private theorem bv1_beq_one_iff_ne_zero (v : BitVec 1) : (v == 1#1) = (v != 0#1) := by
  rcases QType.bool_cases v with rfl | rfl <;> rfl

private theorem bv_extract1_beq_one {w : Nat} (bv : BitVec w) (pos : Nat) :
    (bv.extractLsb' pos 1 == 1#1) = bv.getLsbD pos := by
  cases hb : bv.getLsbD pos
  · rw [show bv.extractLsb' pos 1 = 0#1 by quartz_bv_grind]; rfl
  · rw [show bv.extractLsb' pos 1 = 1#1 by quartz_bv_grind]; rfl

private theorem either_case_pack_eq {l r tc : QType}
    (onL1 : l.interp → QEExpr QType.interp QType.interpFn tc)
    (onR1 : r.interp → QEExpr QType.interp QType.interpFn tc) :
    (sv : l.interp ⊕ r.interp) →
    let bv : BitVec (1 + max l.size r.size) := (l.either r).pack sv
    (if bv.getLsbD (max l.size r.size) = true then
       tc.pack (onR1 (r.unpack (bv.extractLsb' 0 r.size))).interp
     else tc.pack (onL1 (l.unpack (bv.extractLsb' 0 l.size))).interp) =
    tc.pack (match sv with | Sum.inl v => (onL1 v).interp | Sum.inr v => (onR1 v).interp)
  | Sum.inl _ => by
      simp only [qpack_either_inl, bv_getLsbD_append_zero1,
        bv_extract_append_setWidth (Nat.le_max_left l.size r.size), QType.unpack_pack]; rfl
  | Sum.inr _ => by
      simp only [qpack_either_inr, bv_getLsbD_append_one1,
        bv_extract_append_setWidth (Nat.le_max_right l.size r.size), QType.unpack_pack]; rfl

private theorem packStruct_extract_field :
    ∀ (l : QStruct) (fn : String) (inner : QType) (r : QStruct)
      (v : QType.interpStruct (l ++ (fn, inner) :: r)),
      (QType.packStruct (l ++ (fn, inner) :: r) v).extractLsb'
        (QType.sizeStruct r) inner.size = inner.pack (QType.structGetAt l v)
  | [], _, _, _, (_, _) => bv_extract_append_hi _ _
  | (_, t0) :: l', fn, inner, r, (v0, vrest) => by
      have hle : QType.sizeStruct r + inner.size ≤
          QType.sizeStruct (l' ++ (fn, inner) :: r) := by
        clear v0 vrest; induction l' with
        | nil => simp; omega
        | cons hd _ _ => rcases hd with ⟨_, _⟩; simp; omega
      exact (bv_extract_in_lo (t0.pack v0) _ hle).trans
        (packStruct_extract_field l' fn inner r vrest)

/-! ## 4. Soundness of `canonicalizeSlot` -/

private theorem canonicalizeArrayWith_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (t : QType) (canElem : FlatBuilder → Nat → FlatBuilder × Nat)
    (hElem : ∀ (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (slot : Nat) (bv : BitVec t.size),
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      RawSlotOk widths env t.size slot bv →
      FlatOut widths0 env0 Γm b widths env t (t.unpack bv) (canElem b slot)) :
    ∀ (n : Nat) (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (slot : Nat) (bv : BitVec (t.size * n)),
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      RawSlotOk widths env (t.size * n) slot bv →
      RawFlatOut widths0 env0 Γm b widths env (t.size * n)
        (QType.packArrayWith t.pack n (QType.unpackArrayWith t.unpack n bv))
        (canonicalizeArrayWith t.size canElem n b slot)
  | 0, b, _, _, _, _, hb, hm, _ =>
      emit_raw_auto hb hm _ (.const 0 0#0)
        (hval := by apply BitVec.eq_of_getLsbD_eq; intro _ hi; simp at hi)
  | n + 1, b, _, _, slot, bv, hb, hm, _ => by
      dsimp only [canonicalizeArrayWith]
      raw_step emit_raw_auto hb hm (bv.extractLsb' 0 t.size)
        (.extract (t.size * (n + 1)) 0 t.size slot) as b1 hdRaw w1 e1 s1 hhdRaw
      flat_step hElem b1 w1 e1 hdRaw _ s1.bOk s1.mOk hhdRaw as b2 hdCan _ _ s2 _
      raw_step emit_raw_auto s2.bOk s2.mOk (bv.extractLsb' t.size (t.size * n))
        (.extract (t.size * (n + 1)) t.size (t.size * n) slot) as b3 tlRaw w3 e3 s3 htlRaw
      raw_step canonicalizeArrayWith_ok t canElem hElem n b3 w3 e3 tlRaw _ s3.bOk s3.mOk htlRaw
        as b4 tlCan _ _ s4 _
      exact emit_raw_auto s4.bOk s4.mOk _ (.concat (t.size * n) t.size tlCan hdCan)
        (hw := Nat.mul_succ t.size n)

private theorem noPadding_flatOut {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} {b : FlatBuilder}
    {t : QType} {slot : Nat} {bv : BitVec t.size}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    (hnp : t.hasNoPadding = true) (hslot : RawSlotOk widths env t.size slot bv) :
    FlatOut widths0 env0 Γm b widths env t (t.unpack bv) (b, slot) :=
  ⟨widths, env, FlatStep.refl hb hm,
    ⟨hslot.1, hslot.2.trans (QType.packedValid_of_hasNoPadding hnp bv).symm⟩⟩

mutual
  theorem canonicalizeSlot_ok {widths0 : Array Nat}
      {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} :
      (t : QType) → (b : FlatBuilder) → (widths : Array Nat) →
      (env : Array (Σ w : Nat, BitVec w)) → (slot : Nat) → (bv : BitVec t.size) →
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      RawSlotOk widths env t.size slot bv →
      FlatOut widths0 env0 Γm b widths env t (t.unpack bv) (canonicalizeSlot t b slot)
    | .bits _, _, widths, env, _, _, hb, hm, hslot => ⟨widths, env, FlatStep.refl hb hm, hslot⟩
    | .pair t1 t2, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp => exact noPadding_flatOut hb hm hnp hslot
        · have _ : RawSlotOk widths env (t1.size + t2.size) slot bv := hslot
          raw_step emit_raw_auto hb hm (bv.extractLsb' t2.size t1.size)
            (.extract (t1.size + t2.size) t2.size t1.size slot) as b1 s1 w1 e1 st1 hr1
          flat_step canonicalizeSlot_ok t1 b1 w1 e1 s1 _ st1.bOk st1.mOk hr1 as b2 cs1 _ _ st2 _
          raw_step emit_raw_auto st2.bOk st2.mOk (bv.extractLsb' 0 t2.size)
            (.extract (t1.size + t2.size) 0 t2.size slot) as b3 s2 w3 e3 st3 hr2
          flat_step canonicalizeSlot_ok t2 b3 w3 e3 s2 _ st3.bOk st3.mOk hr2 as b4 cs2 _ _ st4 _
          exact emit_out_auto st4.bOk st4.mOk (.pair t1 t2) ((QType.pair t1 t2).unpack bv)
            (.concat t1.size t2.size cs1 cs2) (hval := by flat_eval; dsimp [QType.unpack]; grind)
    | .either l r, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp => exact noPadding_flatOut hb hm hnp hslot
        · let s := max l.size r.size
          have _ : RawSlotOk widths env (1 + s) slot bv := hslot
          raw_step emit_raw_auto hb hm (bv.extractLsb' s 1)
            (.extract (1 + s) s 1 slot) as b1 tagSlot _ _ st1 _
          raw_step emit_raw_auto st1.bOk st1.mOk (bv.extractLsb' 0 l.size)
            (.extract (1 + s) 0 l.size slot) as b2 lRaw w2 e2 st2 hlRaw
          flat_step canonicalizeSlot_ok l b2 w2 e2 lRaw _ st2.bOk st2.mOk hlRaw
            as b3 lCan _ _ st3 _
          raw_step emit_raw_auto st3.bOk st3.mOk
            ((l.pack (l.unpack (bv.extractLsb' 0 l.size))).setWidth s)
            (.zext l.size s lCan) as b4 lPad _ _ st4 _
          raw_step emit_raw_auto st4.bOk st4.mOk 0#1 (.const 1 0#1) as b5 zTag _ _ st5 _
          raw_step emit_raw_auto st5.bOk st5.mOk
            (0#1 ++ (l.pack (l.unpack (bv.extractLsb' 0 l.size))).setWidth s)
            (.concat 1 s zTag lPad) as b6 lFull _ _ st6 _
          raw_step emit_raw_auto st6.bOk st6.mOk (bv.extractLsb' 0 r.size)
            (.extract (1 + s) 0 r.size slot) as b7 rRaw w7 e7 st7 hrRaw
          flat_step canonicalizeSlot_ok r b7 w7 e7 rRaw _ st7.bOk st7.mOk hrRaw
            as b8 rCan _ _ st8 _
          raw_step emit_raw_auto st8.bOk st8.mOk
            ((r.pack (r.unpack (bv.extractLsb' 0 r.size))).setWidth s)
            (.zext r.size s rCan) as b9 rPad _ _ st9 _
          raw_step emit_raw_auto st9.bOk st9.mOk 1#1 (.const 1 1#1) as b10 oTag _ _ st10 _
          raw_step emit_raw_auto st10.bOk st10.mOk
            (1#1 ++ (r.pack (r.unpack (bv.extractLsb' 0 r.size))).setWidth s)
            (.concat 1 s oTag rPad) as b11 rFull _ e11 st11 _
          refine emit_raw (w := 1 + s) st11.bOk st11.mOk
            ((QType.either l r).pack ((QType.either l r).unpack bv))
            (.ite (1 + s) tagSlot rFull lFull) (by flat_wf) rfl ?_
          have htag11 : lookupBv e11 1 tagSlot = bv.extractLsb' s 1 := by grind
          have hr11 : lookupBv e11 (1 + s) rFull =
              1#1 ++ (r.pack (r.unpack (bv.extractLsb' 0 r.size))).setWidth s := by grind
          have hl11 : lookupBv e11 (1 + s) lFull =
              0#1 ++ (l.pack (l.unpack (bv.extractLsb' 0 l.size))).setWidth s := by grind
          dsimp +zetaDelta only [evalWordOp, WordOp.outWidth]
          rw [BitVec.setWidth_eq, htag11, hr11, hl11, bv_extract1_beq_one (bv : BitVec (1 + s)) s]
          change (if (bv : BitVec (1 + s)).getLsbD s then _ else _) =
            (QType.either l r).pack (if (bv : BitVec (1 + s)).getLsbD s then
              Sum.inr (r.unpack (bv.extractLsb' 0 r.size))
            else Sum.inl (l.unpack (bv.extractLsb' 0 l.size)))
          cases (bv : BitVec (1 + s)).getLsbD s <;> rfl
    | .struct _ fs, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp => exact noPadding_flatOut hb hm hnp hslot
        · exact canonicalizeStruct_ok fs b widths env slot bv hb hm hslot
    | .array t n, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp => exact noPadding_flatOut hb hm hnp hslot
        · exact canonicalizeArrayWith_ok t (canonicalizeSlot t)
            (fun bIn wIn eIn sIn bvIn => canonicalizeSlot_ok t bIn wIn eIn sIn bvIn)
            n b widths env slot bv hb hm hslot

  theorem canonicalizeStruct_ok {widths0 : Array Nat}
      {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} :
      (fs : QStruct) → (b : FlatBuilder) → (widths : Array Nat) →
      (env : Array (Σ w : Nat, BitVec w)) → (slot : Nat) →
      (bv : BitVec (QType.sizeStruct fs)) →
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      RawSlotOk widths env (QType.sizeStruct fs) slot bv →
      RawFlatOut widths0 env0 Γm b widths env (QType.sizeStruct fs)
        (QType.packStruct fs (QType.unpackStruct fs bv)) (canonicalizeStruct fs b slot)
    | [], b, _, _, _, _, hb, hm, _ => emit_raw_auto hb hm 0#0 (.const 0 0#0)
    | (_, t) :: rest, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeStruct]
        let restSz := QType.sizeStruct rest
        have _ : RawSlotOk widths env (t.size + restSz) slot bv := hslot
        raw_step emit_raw_auto hb hm (bv.extractLsb' restSz t.size)
          (.extract (t.size + restSz) restSz t.size slot) as b1 hdRaw w1 e1 st1 hhdRaw
        flat_step canonicalizeSlot_ok t b1 w1 e1 hdRaw _ st1.bOk st1.mOk hhdRaw
          as b2 hdCan _ _ st2 _
        raw_step emit_raw_auto st2.bOk st2.mOk (bv.extractLsb' 0 restSz)
          (.extract (t.size + restSz) 0 restSz slot) as b3 tlRaw w3 e3 st3 htlRaw
        raw_step canonicalizeStruct_ok rest b3 w3 e3 tlRaw _ st3.bOk st3.mOk htlRaw
          as b4 tlCan _ _ st4 _
        exact emit_raw_auto st4.bOk st4.mOk _ (.concat t.size restSz hdCan tlCan)
end

/-! ## 5. Soundness of Unary & Binary Operators (`flattenUnop_ok`, `flattenBinop_ok`) -/

private theorem bv_not_ofBool (c : Bool) : ~~~(BitVec.ofBool c) = BitVec.ofBool (!c) := by
  cases c <;> decide

private theorem bv_ule_eq_not_ult {n : Nat} (x y : BitVec n) : x.ule y = !(y.ult x) := by
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : x.toNat ≤ y.toNat
  · simp [h, show ¬ y.toNat < x.toNat by omega]
  · simp [h, show y.toNat < x.toNat by omega]

private theorem bv_sle_eq_not_slt {n : Nat} (x y : BitVec n) : x.sle y = !(y.slt x) := by
  simp only [BitVec.sle, BitVec.slt]
  by_cases h : x.toInt ≤ y.toInt
  · simp [h, show ¬ y.toInt < x.toInt by omega]
  · simp [h, show y.toInt < x.toInt by omega]

attribute [local simp] BitVec.sshiftRight'

@[local simp] private theorem bv_if_lt_eq_ofBool_ult {n : Nat} (x y : BitVec n) :
    (if x < y then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool (x.ult y) := by
  rw [show x.ult y = decide (x < y) by rw [BitVec.ult]; simp [BitVec.lt_def]]
  by_cases hlt : x < y <;> simp [hlt, BitVec.ofBool]

@[local simp] private theorem bv_if_eq_ofBool {b : Bool} :
    (if b then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool b := by
  cases b <;> rfl

private theorem emit_tag_pad {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    {w s slot : Nat} {bv : BitVec w} (tag : BitVec 1) (hs : RawSlotOk widths env w slot bv) :
    RawFlatOut widths0 env0 Γm b widths env (1 + s) (tag ++ bv.setWidth s)
      (let (b1, pad) := b.emit (.zext w s slot)
       let (b2, ts) := b1.emit (.const 1 tag)
       b2.emit (.concat 1 s ts pad)) := by
  have _ := hs
  raw_step emit_raw_auto hb hm (bv.setWidth s) (.zext w s slot) as b1 pad _ _ st1 _
  raw_step emit_raw_auto st1.bOk st1.mOk tag (.const 1 tag) as b2 ts _ _ st2 _
  exact emit_raw_auto st2.bOk st2.mOk _ (.concat 1 s ts pad)

theorem flattenUnop_ok {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (b : FlatBuilder) (s1 : Nat)
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env) :
    ∀ {t1 t : QType} (op : QUnop t1 t) (v1 : t1.interp),
      SlotOk widths env t1 s1 v1 →
      FlatOut widths0 env0 Γm b widths env t (op.interp v1) (flattenUnop op b s1)
  | _, _, .isZero (n := n), v1, _ => by
      dsimp only [flattenUnop, QUnop.interp]
      raw_step emit_raw_auto hb hm 0#n (.const n 0#n) as b1 zSlot _ e1 st1 _
      exact emit_out_auto st1.bOk st1.mOk .bool (BitVec.ofBool (v1 == 0#n)) (.eq n s1 zSlot)
  | _, _, .not (n := n), v1, _ => emit_out_auto hb hm (.bits n) (~~~v1) (.not n s1)
  | _, _, .opp (n := n), v1, _ => by
      dsimp only [flattenUnop, QUnop.interp]
      raw_step emit_raw_auto hb hm 0#n (.const n 0#n) as b1 zSlot _ e1 st1 _
      exact emit_out_auto st1.bOk st1.mOk (.bits n) (-v1) (.sub n zSlot s1)
        (hval := by
          flat_eval
          rw [show lookupBv e1 n zSlot = 0#n by grind, show lookupBv e1 n s1 = v1 by grind]
          exact BitVec.zero_sub v1)
  | _, _, .resize false (n := n) (m := m), v1, _ =>
      emit_out_auto hb hm (.bits m) (v1.setWidth m) (.zext n m s1)
  | _, _, .resize true (n := n) (m := m), v1, _ =>
      emit_out_auto hb hm (.bits m) (v1.signExtend m) (.sext n m s1)
  | _, _, .left, _, hs1 => emit_tag_pad hb hm 0#1 hs1
  | _, _, .right, _, hs1 => emit_tag_pad hb hm 1#1 hs1
  | _, _, .slice (n := n) start len, v1, _ =>
      emit_out_auto hb hm (.bits len) (v1.extractLsb' start len) (.extract n start len s1)

private theorem emit_not_cmp {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (c target : Bool) (cmpOp : WordOp) (heq : target = !c)
    (hcmp : RawFlatOut widths0 env0 Γm b widths env 1 (BitVec.ofBool c) (b.emit cmpOp)) :
    FlatOut widths0 env0 Γm b widths env .bool (BitVec.ofBool target)
      (let (b1, s) := b.emit cmpOp; b1.emit (.not 1 s)) := by
  raw_step hcmp as b1 s _ _ st1 hs
  exact emit_out st1.bOk st1.mOk .bool (BitVec.ofBool target) (.not 1 s) (by flat_wf) rfl
    (by flat_eval; rw [hs.2]; exact (bv_not_ofBool c).trans (congrArg BitVec.ofBool heq.symm))

theorem flattenBinop_ok {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (b : FlatBuilder) (s1 s2 : Nat)
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env) :
    ∀ {t1 t2 t : QType} (op : QBinop t1 t2 t) (v1 : t1.interp) (v2 : t2.interp),
      SlotOk widths env t1 s1 v1 → SlotOk widths env t2 s2 v2 →
      FlatOut widths0 env0 Γm b widths env t (op.interp v1 v2) (flattenBinop op b s1 s2)
  | _, _, _, .add (n := n), v1, v2, _, _ => emit_out_auto hb hm (.bits n) (v1 + v2) (.add n s1 s2)
  | _, _, _, .sub (n := n), v1, v2, _, _ => emit_out_auto hb hm (.bits n) (v1 - v2) (.sub n s1 s2)
  | _, _, _, .and (n := n), v1, v2, _, _ => emit_out_auto hb hm (.bits n) (v1 &&& v2) (.and n s1 s2)
  | _, _, _, .or (n := n), v1, v2, _, _ => emit_out_auto hb hm (.bits n) (v1 ||| v2) (.or n s1 s2)
  | _, _, _, .xor (n := n), v1, v2, _, _ => emit_out_auto hb hm (.bits n) (v1 ^^^ v2) (.xor n s1 s2)
  | _, _, _, .slu (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm (.bits n) (v1 <<< v2.toNat) (.shl n n s1 s2)
  | _, _, _, .sru (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm (.bits n) (v1 >>> v2.toNat) (.lshr n n s1 s2)
  | _, _, _, .srs (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm (.bits n) (v1.sshiftRight v2.toNat) (.ashr n n s1 s2)
  | _, _, _, .mul (n := n) (m := m) (z := z), v1, v2, _, _ => by
      dsimp only [flattenBinop, QBinop.interp]
      raw_step emit_raw_auto hb hm (v1.setWidth z) (.zext n z s1) as b1 aExt _ _ st1 _
      raw_step emit_raw_auto st1.bOk st1.mOk (v2.setWidth z) (.zext m z s2) as b2 bExt _ e2 st2 hbE
      refine emit_out_auto st2.bOk st2.mOk (.bits z) (BitVec.ofNat z (v1.toNat * v2.toNat))
        (.mul z aExt bExt) (hval := ?_)
      flat_eval; rw [show lookupBv e2 z aExt = v1.setWidth z by grind, hbE.2]
      exact BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_mod])
  | _, _, _, .eqBits (n := n), v1, v2, hs1, hs2 =>
      emit_out_auto hb hm .bool (BitVec.ofBool (v1 == v2)) (.eq n s1 s2)
        (hval := by flat_eval; rw [hs1.2, hs2.2]; exact bv_if_eq_ofBool)
  | _, _, _, .compare false .lt (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm .bool (BitVec.ofBool (v1.ult v2)) (.ult n s1 s2)
  | _, _, _, .compare false .gt (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm .bool (BitVec.ofBool (v2.ult v1)) (.ult n s2 s1)
  | _, _, _, .compare false .le (n := n), v1, v2, _, _ =>
      emit_not_cmp (v2.ult v1) (v1.ule v2) (.ult n s2 s1) (bv_ule_eq_not_ult v1 v2)
        (emit_raw_auto hb hm _ (.ult n s2 s1))
  | _, _, _, .compare false .ge (n := n), v1, v2, _, _ =>
      emit_not_cmp (v1.ult v2) (v2.ule v1) (.ult n s1 s2) (bv_ule_eq_not_ult v2 v1)
        (emit_raw_auto hb hm _ (.ult n s1 s2))
  | _, _, _, .compare true .lt (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm .bool (BitVec.ofBool (v1.slt v2)) (.slt n s1 s2)
  | _, _, _, .compare true .gt (n := n), v1, v2, _, _ =>
      emit_out_auto hb hm .bool (BitVec.ofBool (v2.slt v1)) (.slt n s2 s1)
  | _, _, _, .compare true .le (n := n), v1, v2, _, _ =>
      emit_not_cmp (v2.slt v1) (v1.sle v2) (.slt n s2 s1) (bv_sle_eq_not_slt v1 v2)
        (emit_raw_auto hb hm _ (.slt n s2 s1))
  | _, _, _, .compare true .ge (n := n), v1, v2, _, _ =>
      emit_not_cmp (v1.slt v2) (v2.sle v1) (.slt n s1 s2) (bv_sle_eq_not_slt v2 v1)
        (emit_raw_auto hb hm _ (.slt n s1 s2))
  | _, _, _, .mkPair (a := a) (b := tb), v1, v2, _, _ =>
      emit_out_auto hb hm (.pair a tb) (v1, v2) (.concat a.size tb.size s1 s2)
  | _, _, _, .app (n := n) (m := m), v1, v2, hs1, hs2 =>
      emit_out_auto hb hm (.bits (n + m)) ((v2 ++ v1).cast (Nat.add_comm m n)) (.concat m n s2 s1)
        (hval := by flat_eval; rw [hs2.2, hs1.2]; quartz_bv_grind)

/-! ## 6. Soundness of `QPath.get` and `QPath.upd` (`flattenGet_ok`, `flattenUpd_ok`) -/

private theorem bv_beq_ofNat_lt {iw off : Nat} (hlt : off < 2 ^ iw) (i : BitVec iw) :
    (i == BitVec.ofNat iw off) = decide (i.toNat = off) := by
  by_cases heq : i.toNat = off
  · have hbv : i = BitVec.ofNat iw off :=
      BitVec.eq_of_toNat_eq (by rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
    rw [hbv]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · have hne : (i == BitVec.ofNat iw off) = false := beq_false_of_ne fun hbv =>
      heq (by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using congrArg BitVec.toNat hbv)
    simp [heq, hne]

private theorem flattenArrayGet_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (elemTy : QType) (iw : Nat) (iSlot : Nat) (iVal : BitVec iw) :
    ∀ (n off : Nat) (b : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (arrSlot : Nat) (arr : QVec elemTy.interp n),
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      SlotOk widths env (.bits iw) iSlot iVal →
      SlotOk widths env (.array elemTy n) arrSlot arr →
      FlatOut widths0 env0 Γm b widths env elemTy
        (if off ≤ iVal.toNat then arr.getD elemTy.default (iVal.toNat - off)
         else elemTy.default)
        (flattenArrayGet elemTy.size iw (elemTy.pack elemTy.default) iSlot n off b arrSlot)
  | 0, off, b, _, _, _, .nil, hb, hm, _, _ => by
      dsimp only [flattenArrayGet]
      rw [show (if off ≤ iVal.toNat then QVec.nil.getD elemTy.default (iVal.toNat - off)
          else elemTy.default) = elemTy.default by split <;> rfl]
      exact emit_out_auto hb hm elemTy elemTy.default
        (.const elemTy.size (elemTy.pack elemTy.default))
  | n + 1, off, b, _, _, arrSlot, .cons hd tl, hb, hm, _, _ => by
      dsimp only [flattenArrayGet]
      flat_step emit_out_auto hb hm elemTy hd
        (.extract (elemTy.size * (n + 1)) 0 elemTy.size arrSlot) as b1 hdSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk (.array elemTy n) tl
        (.extract (elemTy.size * (n + 1)) elemTy.size (elemTy.size * n) arrSlot)
        as b2 tlSlot w2 e2 s2 htlOk
      flat_step flattenArrayGet_ok elemTy iw iSlot iVal n (off + 1) b2 w2 e2 tlSlot tl
        s2.bOk s2.mOk (by grind) htlOk as b3 restSlot w3 e3 s3 hrestOk
      by_cases hpow : off < 2 ^ iw
      · simp only [hpow, ↓reduceIte]
        raw_step emit_raw_auto s3.bOk s3.mOk (BitVec.ofNat iw off)
          (.const iw (BitVec.ofNat iw off)) as b4 kSlot _ _ s4 _
        raw_step emit_raw_auto s4.bOk s4.mOk (if iVal == BitVec.ofNat iw off then 1#1 else 0#1)
          (.eq iw iSlot kSlot) as b5 eqSlot _ e5 s5 _
        refine emit_out_auto s5.bOk s5.mOk elemTy
          (if off ≤ iVal.toNat then (QVec.cons hd tl).getD elemTy.default (iVal.toNat - off)
           else elemTy.default)
          (.ite elemTy.size eqSlot hdSlot restSlot) (hval := ?_)
        have hrest5 := hrestOk.mono (s4.ext.trans s5.ext)
        flat_eval
        rw [show lookupBv e5 1 eqSlot = if iVal == BitVec.ofNat iw off then 1#1 else 0#1 by grind,
          show lookupBv e5 elemTy.size hdSlot = elemTy.pack hd by grind,
          hrest5.2, bv_beq_ofNat_lt hpow]
        by_cases heqOff : iVal.toNat = off
        · simp [heqOff]
        · simp only [heqOff, decide_false, Bool.false_eq_true, ↓reduceIte,
            show ((0#1 : BitVec 1) == 1#1) = false from rfl]
          by_cases hle : off ≤ iVal.toNat
          · simp [hle, show off + 1 ≤ iVal.toNat by omega,
              show iVal.toNat - off = (iVal.toNat - (off + 1)) + 1 by omega]
          · simp [hle, show ¬ (off + 1 ≤ iVal.toNat) by omega]
      · simp only [hpow, ↓reduceIte]
        have := iVal.isLt
        simp only [show ¬ off ≤ iVal.toNat by omega, show ¬ off + 1 ≤ iVal.toNat by omega,
          ↓reduceIte] at hrestOk ⊢
        exact ⟨w3, e3, FlatStep.refl s3.bOk s3.mOk, hrestOk⟩

theorem flattenGet_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} :
    ∀ (p : QPath) (t : QType) (b : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (rSlot idxSlot : Nat)
      (rVal : (p.plug t).interp) (idxVal : p.indices.interp),
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      SlotOk widths env (p.plug t) rSlot rVal →
      SlotOk widths env p.indices idxSlot idxVal →
      FlatOut widths0 env0 Γm b widths env t (p.get rVal idxVal) (flattenGet p t b rSlot idxSlot)
  | .hole, _, _, widths, env, _, _, _, _, hb, hm, hrOk, _ =>
      ⟨widths, env, FlatStep.refl hb hm, hrOk⟩
  | .pairL p' rhs, t, b, _, _, rSlot, idxSlot, (ra, _), idxVal, hb, hm, _, _ => by
      dsimp only [flattenGet, QPath.get]
      flat_step emit_out_auto hb hm (p'.plug t) ra
        (.extract ((p'.plug t).size + rhs.size) rhs.size (p'.plug t).size rSlot)
        as b1 aSlot w1 e1 s1 haOk
      exact flattenGet_ok p' t b1 w1 e1 aSlot idxSlot ra idxVal s1.bOk s1.mOk haOk (by grind)
  | .pairR lhs p', t, b, _, _, rSlot, idxSlot, (_, rb), idxVal, hb, hm, _, _ => by
      dsimp only [flattenGet, QPath.get]
      flat_step emit_out_auto hb hm (p'.plug t) rb
        (.extract (lhs.size + (p'.plug t).size) 0 (p'.plug t).size rSlot)
        as b1 bSlot w1 e1 s1 hbOk
      exact flattenGet_ok p' t b1 w1 e1 bSlot idxSlot rb idxVal s1.bOk s1.mOk hbOk (by grind)
  | .struct _ l fn p' r, t, b, _, _, rSlot, idxSlot, rVal, idxVal, hb, hm, hrOk, _ => by
      dsimp only [flattenGet, QPath.get]
      flat_step emit_out_auto hb hm (p'.plug t) (QType.structGetAt l rVal)
        (.extract (QType.sizeStruct (l ++ (fn, p'.plug t) :: r)) (QType.sizeStruct r)
          (p'.plug t).size rSlot)
        (hval := by flat_eval; rw [hrOk.2]; exact packStruct_extract_field l fn (p'.plug t) r rVal)
        as b1 fldSlot w1 e1 s1 hfldOk
      exact flattenGet_ok p' t b1 w1 e1 fldSlot idxSlot
        (QType.structGetAt l rVal) idxVal s1.bOk s1.mOk hfldOk (by grind)
  | .array len p' iw, t, b, _, _, rSlot, idxSlot, arr, (iVal, subIdx), hb, hm, _, _ => by
      dsimp only [flattenGet, QPath.get]
      let elemTy := p'.plug t
      let subSz := p'.indices.size
      flat_step emit_out_auto hb hm (.bits iw) iVal (.extract (iw + subSz) subSz iw idxSlot)
        as b1 iSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk p'.indices subIdx
        (.extract (iw + subSz) 0 subSz idxSlot) as b2 subSlot w2 e2 s2 _
      have hArrGet := flattenArrayGet_ok elemTy iw iSlot iVal len 0 b2 w2 e2 rSlot arr
        s2.bOk s2.mOk (by grind) (by grind)
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hArrGet
      flat_step hArrGet as b3 elemSlot w3 e3 s3 helemOk
      exact flattenGet_ok p' t b3 w3 e3 elemSlot subSlot
        (arr.getD elemTy.default iVal.toNat) subIdx s3.bOk s3.mOk helemOk (by grind)

private theorem flattenStructUpd_ok {widths0 wBase : Array Nat}
    {env0 eBase : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (sn fn : String) (innerTy : QType) (r : QStruct)
    (updSem : innerTy.interp → innerTy.interp)
    (updInner : FlatBuilder → Nat → FlatBuilder × Nat)
    (hInner : ∀ (bIn : FlatBuilder) (wIn : Array Nat) (eIn : Array (Σ w : Nat, BitVec w))
      (fldSlot : Nat) (fldVal : innerTy.interp),
      EnvExt wBase eBase wIn eIn →
      BuilderOk widths0 env0 bIn wIn eIn → MemoOk Γm bIn wIn eIn →
      SlotOk wIn eIn innerTy fldSlot fldVal →
      FlatOut widths0 env0 Γm bIn wIn eIn innerTy (updSem fldVal) (updInner bIn fldSlot)) :
    ∀ (l : QStruct) (b : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (sSlot : Nat)
      (sVal : QType.interpStruct (l ++ (fn, innerTy) :: r)),
      EnvExt wBase eBase widths env →
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      SlotOk widths env (.struct sn (l ++ (fn, innerTy) :: r)) sSlot sVal →
      FlatOut widths0 env0 Γm b widths env (.struct sn (l ++ (fn, innerTy) :: r))
        (QType.structUpdAt l sVal updSem) (flattenStructUpd fn innerTy r updInner l b sSlot)
  | [], b, _, _, sSlot, (vf, vr), _, hb, hm, _ => by
      dsimp only [flattenStructUpd, QType.structUpdAt]
      let rSz := QType.sizeStruct r
      flat_step emit_out_auto hb hm innerTy vf
        (.extract (innerTy.size + rSz) rSz innerTy.size sSlot) as b1 fldSlot _ _ s1 _
      raw_step emit_raw_auto s1.bOk s1.mOk (QType.packStruct r vr)
        (.extract (innerTy.size + rSz) 0 rSz sSlot) as b2 restSlot w2 e2 s2 _
      flat_step hInner b2 w2 e2 fldSlot vf (by grind) s2.bOk s2.mOk (by grind)
        as b3 newFld _ _ s3 _
      exact emit_out_auto s3.bOk s3.mOk (.struct sn ((fn, innerTy) :: r)) (updSem vf, vr)
        (.concat innerTy.size rSz newFld restSlot)
  | (n0, t0) :: l', b, _, _, sSlot, (v0, vrest), _, hb, hm, _ => by
      dsimp only [flattenStructUpd, QType.structUpdAt]
      let tailSz := QType.sizeStruct (l' ++ (fn, innerTy) :: r)
      flat_step emit_out_auto hb hm t0 v0 (.extract (t0.size + tailSz) tailSz t0.size sSlot)
        as b1 hdSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk (.struct sn (l' ++ (fn, innerTy) :: r)) vrest
        (.extract (t0.size + tailSz) 0 tailSz sSlot) as b2 tlSlot w2 e2 s2 htlOk
      flat_step flattenStructUpd_ok sn fn innerTy r updSem updInner hInner l' b2 w2 e2 tlSlot vrest
        (by grind) s2.bOk s2.mOk htlOk as b3 newTl _ _ s3 _
      exact emit_out_auto s3.bOk s3.mOk (.struct sn ((n0, t0) :: l' ++ (fn, innerTy) :: r))
        (v0, QType.structUpdAt l' vrest updSem) (.concat t0.size tailSz hdSlot newTl)

private theorem flattenArrayUpdHead_ok {widths0 wBase w2 : Array Nat}
    {env0 eBase e2 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (elemTy : QType) (iw off : Nat) (iSlot hdSlot : Nat) (iVal : BitVec iw) (hd : elemTy.interp)
    (updSem : elemTy.interp → elemTy.interp)
    (updElem : FlatBuilder → Nat → FlatBuilder × Nat)
    (hElem : ∀ (bIn : FlatBuilder) (wIn : Array Nat) (eIn : Array (Σ w : Nat, BitVec w))
      (eSlot : Nat) (eVal : elemTy.interp),
      EnvExt wBase eBase wIn eIn →
      BuilderOk widths0 env0 bIn wIn eIn → MemoOk Γm bIn wIn eIn →
      SlotOk wIn eIn elemTy eSlot eVal →
      FlatOut widths0 env0 Γm bIn wIn eIn elemTy (updSem eVal) (updElem bIn eSlot))
    (b2 : FlatBuilder) (hextBase2 : EnvExt wBase eBase w2 e2)
    (hb2 : BuilderOk widths0 env0 b2 w2 e2) (hm2 : MemoOk Γm b2 w2 e2)
    (_hiOk2 : SlotOk w2 e2 (.bits iw) iSlot iVal) (hhdOk2 : SlotOk w2 e2 elemTy hdSlot hd) :
    FlatOut widths0 env0 Γm b2 w2 e2 elemTy (if iVal.toNat = off then updSem hd else hd)
      (if off < 2 ^ iw then
         let (ba, candHd) := updElem b2 hdSlot
         let (bb, kSlot) := ba.emit (.const iw (BitVec.ofNat iw off))
         let (bc, eqSlot) := bb.emit (.eq iw iSlot kSlot)
         bc.emit (.ite elemTy.size eqSlot candHd hdSlot)
       else (b2, hdSlot)) := by
  by_cases hpow : off < 2 ^ iw
  · simp only [hpow, ↓reduceIte]
    flat_step hElem b2 w2 e2 hdSlot hd hextBase2 hb2 hm2 hhdOk2 as ba candHd _ _ sa _
    raw_step emit_raw_auto sa.bOk sa.mOk (BitVec.ofNat iw off) (.const iw (BitVec.ofNat iw off))
      as bb kSlot _ _ sb _
    raw_step emit_raw_auto sb.bOk sb.mOk (if iVal == BitVec.ofNat iw off then 1#1 else 0#1)
      (.eq iw iSlot kSlot) as bc eqSlot _ ec sc _
    refine emit_out_auto sc.bOk sc.mOk elemTy (if iVal.toNat = off then updSem hd else hd)
      (.ite elemTy.size eqSlot candHd hdSlot) (hval := ?_)
    flat_eval
    rw [show lookupBv ec 1 eqSlot = if iVal == BitVec.ofNat iw off then 1#1 else 0#1 by grind,
      show lookupBv ec elemTy.size candHd = elemTy.pack (updSem hd) by grind,
      show lookupBv ec elemTy.size hdSlot = elemTy.pack hd by grind, bv_beq_ofNat_lt hpow]
    by_cases heqOff : iVal.toNat = off <;> simp [heqOff]
  · have := iVal.isLt
    simp only [hpow, show iVal.toNat ≠ off by omega, ↓reduceIte]
    exact ⟨w2, e2, FlatStep.refl hb2 hm2, hhdOk2⟩

private theorem flattenArrayUpdWith_ok {widths0 wBase : Array Nat}
    {env0 eBase : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (elemTy : QType) (iw : Nat) (iSlot : Nat) (iVal : BitVec iw)
    (updSem : elemTy.interp → elemTy.interp)
    (updElem : FlatBuilder → Nat → FlatBuilder × Nat)
    (hElem : ∀ (bIn : FlatBuilder) (wIn : Array Nat) (eIn : Array (Σ w : Nat, BitVec w))
      (eSlot : Nat) (eVal : elemTy.interp),
      EnvExt wBase eBase wIn eIn →
      BuilderOk widths0 env0 bIn wIn eIn → MemoOk Γm bIn wIn eIn →
      SlotOk wIn eIn elemTy eSlot eVal →
      FlatOut widths0 env0 Γm bIn wIn eIn elemTy (updSem eVal) (updElem bIn eSlot)) :
    ∀ (n off : Nat) (b : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (arrSlot : Nat) (arr : QVec elemTy.interp n),
      EnvExt wBase eBase widths env →
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      SlotOk widths env (.bits iw) iSlot iVal →
      SlotOk widths env (.array elemTy n) arrSlot arr →
      FlatOut widths0 env0 Γm b widths env (.array elemTy n)
        (if off ≤ iVal.toNat then arr.modify (iVal.toNat - off) updSem else arr)
        (flattenArrayUpdWith elemTy.size iw iSlot updElem n off b arrSlot)
  | 0, off, b, _, _, _, .nil, _, hb, hm, _, _ => by
      dsimp only [flattenArrayUpdWith]
      rw [show (if off ≤ iVal.toNat then QVec.nil.modify (iVal.toNat - off) updSem
          else QVec.nil) = QVec.nil by split <;> rfl]
      exact emit_out_auto hb hm (.array elemTy 0) .nil (.const 0 0#0)
        (hval := by apply BitVec.eq_of_getLsbD_eq; intro _ hi; simp at hi)
  | n + 1, off, b, _, _, arrSlot, .cons hd tl, _, hb, hm, _, _ => by
      dsimp only [flattenArrayUpdWith]
      flat_step emit_out_auto hb hm elemTy hd
        (.extract (elemTy.size * (n + 1)) 0 elemTy.size arrSlot) as b1 hdSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk (.array elemTy n) tl
        (.extract (elemTy.size * (n + 1)) elemTy.size (elemTy.size * n) arrSlot)
        as b2 tlSlot w2 e2 s2 _
      flat_step flattenArrayUpdHead_ok elemTy iw off iSlot hdSlot iVal hd updSem updElem hElem
        b2 (by grind) s2.bOk s2.mOk (by grind) (by grind) as b3 newHd w3 e3 s3 hnewHd
      flat_step flattenArrayUpdWith_ok elemTy iw iSlot iVal updSem updElem hElem n (off + 1)
        b3 w3 e3 tlSlot tl (by grind) s3.bOk s3.mOk (by grind) (by grind)
        as b4 newTl _ e4 s4 hnewTl
      have htargetEq :
          QVec.cons (if iVal.toNat = off then updSem hd else hd)
            (if off + 1 ≤ iVal.toNat then tl.modify (iVal.toNat - (off + 1)) updSem else tl) =
          (if off ≤ iVal.toNat then (QVec.cons hd tl).modify (iVal.toNat - off) updSem
           else QVec.cons hd tl) := by
        by_cases heq : iVal.toNat = off
        · simp only [heq, Nat.le_refl, Nat.sub_self, ↓reduceIte,
            show ¬ off + 1 ≤ off by omega]; rfl
        · by_cases hle : off ≤ iVal.toNat
          · simp only [heq, hle, show off + 1 ≤ iVal.toNat by omega, ↓reduceIte,
              show iVal.toNat - off = (iVal.toNat - (off + 1)) + 1 by omega]; rfl
          · simp [heq, hle, show ¬ off + 1 ≤ iVal.toNat by omega]
      exact emit_out_auto s4.bOk s4.mOk (.array elemTy (n + 1)) _
        (.concat (elemTy.size * n) elemTy.size newTl newHd) (hw := Nat.mul_succ elemTy.size n)
        (hval := by
          rw [← htargetEq]; have hhd4 := hnewHd.mono s4.ext
          flat_eval; rw [hnewTl.2, hhd4.2]; exact BitVec.setWidth_eq _)

theorem flattenUpd_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} :
    ∀ (p : QPath) (t : QType) (b : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (sSlot idxSlot vSlot : Nat)
      (sVal : (p.plug t).interp) (idxVal : p.indices.interp) (vVal : t.interp),
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      SlotOk widths env (p.plug t) sSlot sVal →
      SlotOk widths env p.indices idxSlot idxVal →
      SlotOk widths env t vSlot vVal →
      FlatOut widths0 env0 Γm b widths env (p.plug t) (p.upd sVal idxVal (fun _ => vVal))
        (flattenUpd p t b sSlot idxSlot vSlot)
  | .hole, _, _, widths, env, _, _, _, _, _, _, hb, hm, _, _, hvOk =>
      ⟨widths, env, FlatStep.refl hb hm, hvOk⟩
  | .pairL p' rhs, t, b, _, _, sSlot, idxSlot, vSlot, (sa, sb), idxVal, vVal,
      hb, hm, _, _, _ => by
      dsimp only [flattenUpd, QPath.upd]
      let lSz := (p'.plug t).size
      flat_step emit_out_auto hb hm (p'.plug t) sa (.extract (lSz + rhs.size) rhs.size lSz sSlot)
        as b1 aSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk rhs sb (.extract (lSz + rhs.size) 0 rhs.size sSlot)
        as b2 bSlot w2 e2 s2 _
      flat_step flattenUpd_ok p' t b2 w2 e2 aSlot idxSlot vSlot sa idxVal vVal
        s2.bOk s2.mOk (by grind) (by grind) (by grind) as b3 aNew _ _ s3 _
      exact emit_out_auto s3.bOk s3.mOk (.pair (p'.plug t) rhs)
        (p'.upd sa idxVal (fun _ => vVal), sb) (.concat lSz rhs.size aNew bSlot)
  | .pairR lhs p', t, b, _, _, sSlot, idxSlot, vSlot, (sa, sb), idxVal, vVal,
      hb, hm, _, _, _ => by
      dsimp only [flattenUpd, QPath.upd]
      let rSz := (p'.plug t).size
      flat_step emit_out_auto hb hm lhs sa (.extract (lhs.size + rSz) rSz lhs.size sSlot)
        as b1 aSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk (p'.plug t) sb
        (.extract (lhs.size + rSz) 0 rSz sSlot) as b2 bSlot w2 e2 s2 hbOk
      flat_step flattenUpd_ok p' t b2 w2 e2 bSlot idxSlot vSlot sb idxVal vVal
        s2.bOk s2.mOk hbOk (by grind) (by grind) as b3 bNew _ _ s3 _
      exact emit_out_auto s3.bOk s3.mOk (.pair lhs (p'.plug t))
        (sa, p'.upd sb idxVal (fun _ => vVal)) (.concat lhs.size rSz aSlot bNew)
  | .struct sn l fn p' r, t, b, widths, env, sSlot, idxSlot, vSlot, sVal, idxVal, vVal,
      hb, hm, hsOk, _, _ =>
      flattenStructUpd_ok sn fn (p'.plug t) r
        (fun u => p'.upd u idxVal (fun _ => vVal))
        (fun bIn fldSlot => flattenUpd p' t bIn fldSlot idxSlot vSlot)
        (fun bIn wIn eIn fldSlot fldVal _ hbIn hmIn hfldOk =>
          flattenUpd_ok p' t bIn wIn eIn fldSlot idxSlot vSlot fldVal idxVal vVal
            hbIn hmIn hfldOk (by grind) (by grind))
        l b widths env sSlot sVal (EnvExt.refl hb.szE) hb hm hsOk
  | .array len p' iw, t, b, _, _, sSlot, idxSlot, vSlot, arr, (iVal, subIdx), vVal,
      hb, hm, _, _, _ => by
      dsimp only [flattenUpd, QPath.upd]
      let elemTy := p'.plug t
      let subSz := p'.indices.size
      flat_step emit_out_auto hb hm (.bits iw) iVal (.extract (iw + subSz) subSz iw idxSlot)
        as b1 iSlot _ _ s1 _
      flat_step emit_out_auto s1.bOk s1.mOk p'.indices subIdx
        (.extract (iw + subSz) 0 subSz idxSlot) as b2 subSlot w2 e2 s2 _
      have hArrUpd := flattenArrayUpdWith_ok elemTy iw iSlot iVal
        (fun u => p'.upd u subIdx (fun _ => vVal))
        (fun bIn elemSlot => flattenUpd p' t bIn elemSlot subSlot vSlot)
        (fun bIn wIn eIn eSlot eVal _ hbIn hmIn heOk =>
          flattenUpd_ok p' t bIn wIn eIn eSlot subSlot vSlot eVal subIdx vVal
            hbIn hmIn heOk (by grind) (by grind))
        len 0 b2 w2 e2 sSlot arr (EnvExt.refl s2.bOk.szE) s2.bOk s2.mOk (by grind) (by grind)
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hArrUpd
      exact hArrUpd

/-! ## 7. Relational PHOAS Parametricity Induction (`QExprRel`, `QEExprRel`, `QFnsRel`) -/

private theorem varCtxOk_cons {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    {t : QType} {val : t.interp} {slot : Nat} {Γv : QVarCtx QType.interp QSlot}
    (hs : SlotOk widths env t slot val) (hΓv : VarCtxOk widths env Γv) :
    VarCtxOk widths env (⟨t, (val, slot)⟩ :: Γv) := fun p hp => by
  cases hp with
  | head => exact hs
  | tail _ hp' => exact hΓv p hp'

theorem flattenExpr_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {Γv : QVarCtx QType.interp QSlot} {Γf : QFnCtx QType.interpFn QFlatFn}
    {t : QType} {e1 : QExpr QType.interp QType.interpFn t} {e2 : QExpr QSlot QFlatFn t}
    (hrel : QExprRel Γv Γf e1 e2) (hΓf : FnCtxOk widths0 env0 Γm Γf)
    (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    (hΓv : VarCtxOk widths env Γv) :
    FlatOut widths0 env0 Γm b widths env t e1.interp (flattenExpr e2 b) := by
  induction hrel generalizing b widths env with
  | @const tc c => exact emit_out_auto hb hm tc c (.const tc.size (tc.pack c))
  | var hmem => exact ⟨widths, env, FlatStep.refl hb hm, hΓv _ hmem⟩
  | @get tg p r1 _ i1 _ _ _ ihr ihi =>
      dsimp only [flattenExpr, QExpr.interp]
      flat_step ihr b widths env hb hm hΓv as b1 rSlot w1 e1' s1 _
      flat_step ihi b1 w1 e1' s1.bOk s1.mOk (by grind) as b2 iSlot w2 e2' s2 hiOk
      exact flattenGet_ok p tg b2 w2 e2' rSlot iSlot r1.interp i1.interp
        s2.bOk s2.mOk (by grind) hiOk
  | @unop _ _ op e1a _ _ ihe =>
      dsimp only [flattenExpr, QExpr.interp]
      flat_step ihe b widths env hb hm hΓv as b1 eSlot _ _ s1 heOk
      exact flattenUnop_ok b1 eSlot s1.bOk s1.mOk op e1a.interp heOk
  | @binop _ _ _ op a1 _ b1Expr _ _ _ iha ihb =>
      dsimp only [flattenExpr, QExpr.interp]
      flat_step iha b widths env hb hm hΓv as b1 aSlot w1 e1' s1 _
      flat_step ihb b1 w1 e1' s1.bOk s1.mOk (by grind) as b2 bSlot _ _ s2 hbOk
      exact flattenBinop_ok b2 aSlot bSlot s2.bOk s2.mOk op a1.interp b1Expr.interp (by grind) hbOk
  | @ite ti c1 _ a1 _ b1Expr _ _ _ _ ihc iha ihb =>
      dsimp only [flattenExpr, QExpr.interp]
      flat_step ihc b widths env hb hm hΓv as b1 cSlot w1 e1' s1 hcOk
      flat_step iha b1 w1 e1' s1.bOk s1.mOk (by grind) as b2 aSlot w2 e2' s2 haOk
      flat_step ihb b2 w2 e2' s2.bOk s2.mOk (by grind) as b3 bSlot _ e3' s3 hbOk
      exact emit_out_auto s3.bOk s3.mOk ti (if c1.interp != 0#1 then a1.interp else b1Expr.interp)
        (.ite ti.size cSlot aSlot bSlot)
        (hval := by
          have hc3 := hcOk.mono (s2.ext.trans s3.ext); have ha3 := haOk.mono s3.ext
          flat_eval; rw [hc3.2, ha3.2, hbOk.2, bv1_beq_one_iff_ne_zero]; split <;> rfl)
  | @call _ _ _ _ arg1 _ hf _ ihe =>
      dsimp only [flattenExpr, QExpr.interp]
      flat_step ihe b widths env hb hm hΓv as b1 argSlot w1 e1' s1 hargOk
      exact hΓf _ hf Γm (fun _ h => h) b1 w1 e1' argSlot arg1.interp s1.bOk s1.mOk hargOk

theorem flattenEExpr_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {Γv : QVarCtx QType.interp QSlot} {Γf : QFnCtx QType.interpFn QFlatFn}
    {t : QType} {e1 : QEExpr QType.interp QType.interpFn t} {e2 : QEExpr QSlot QFlatFn t}
    (hrel : QEExprRel Γv Γf e1 e2) (hΓf : FnCtxOk widths0 env0 Γm Γf)
    (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    (hΓv : VarCtxOk widths env Γv) :
    FlatOut widths0 env0 Γm b widths env t e1.interp (flattenEExpr e2 b) := by
  induction hrel generalizing b widths env with
  | ret he => exact flattenExpr_ok he hΓf b widths env hb hm hΓv
  | @letE _ _ _ _ _ a1 _ _ _ ha _ ihb =>
      dsimp only [flattenEExpr, QEExpr.interp]
      flat_step flattenExpr_ok ha hΓf b widths env hb hm hΓv as b1 aSlot w1 e1' s1 haOk
      exact ihb a1.interp aSlot hΓf b1 w1 e1' s1.bOk s1.mOk (varCtxOk_cons haOk (by grind))
  | @bind _ _ _ _ _ a1 _ _ _ _ _ iha ihb =>
      dsimp only [flattenEExpr, QEExpr.interp]
      flat_step iha hΓf b widths env hb hm hΓv as b1 aSlot w1 e1' s1 haOk
      exact ihb a1.interp aSlot hΓf b1 w1 e1' s1.bOk s1.mOk (varCtxOk_cons haOk (by grind))
  | @ite _ _ ti c1 _ a1 _ b1Expr _ hc _ _ iha ihb =>
      dsimp only [flattenEExpr, QEExpr.interp]
      flat_step flattenExpr_ok hc hΓf b widths env hb hm hΓv as b1 cSlot w1 e1' s1 hcOk
      flat_step iha hΓf b1 w1 e1' s1.bOk s1.mOk (by grind) as b2 aSlot w2 e2' s2 haOk
      flat_step ihb hΓf b2 w2 e2' s2.bOk s2.mOk (by grind) as b3 bSlot _ _ s3 hbOk
      exact emit_out_auto s3.bOk s3.mOk ti (if c1.interp != 0#1 then a1.interp else b1Expr.interp)
        (.ite ti.size cSlot aSlot bSlot)
        (hval := by
          have hc3 := hcOk.mono (s2.ext.trans s3.ext); have ha3 := haOk.mono s3.ext
          flat_eval; rw [hc3.2, ha3.2, hbOk.2, bv1_beq_one_iff_ne_zero]; split <;> rfl)
  | @case _ _ l r tc s1Expr _ onL1 _ onR1 _ hs _ _ ihL ihR =>
      dsimp only [flattenEExpr, QEExpr.interp]
      let s := max l.size r.size
      let scrutBv : BitVec (1 + s) := (QType.either l r).pack s1Expr.interp
      flat_step flattenExpr_ok hs hΓf b widths env hb hm hΓv as b1 sSlot w1 e1' s1 hsOk
      have _ : RawSlotOk w1 e1' (1 + s) sSlot scrutBv := hsOk
      raw_step emit_raw_auto s1.bOk s1.mOk (scrutBv.extractLsb' s 1)
        (.extract (1 + s) s 1 sSlot) as b2 tagSlot _ _ s2 _
      raw_step emit_raw_auto s2.bOk s2.mOk (scrutBv.extractLsb' 0 l.size)
        (.extract (1 + s) 0 l.size sSlot) as b3 lRaw w3 e3' s3 hlRaw
      flat_step canonicalizeSlot_ok l b3 w3 e3' lRaw _ s3.bOk s3.mOk hlRaw
        as b4 lCan _ _ s4 _
      raw_step emit_raw_auto s4.bOk s4.mOk (scrutBv.extractLsb' 0 r.size)
        (.extract (1 + s) 0 r.size sSlot) as b5 rRaw w5 e5' s5 hrRaw
      flat_step canonicalizeSlot_ok r b5 w5 e5' rRaw _ s5.bOk s5.mOk hrRaw
        as b6 rCan w6 e6' s6 _
      flat_step ihL (l.unpack (scrutBv.extractLsb' 0 l.size)) lCan hΓf b6 w6 e6' s6.bOk s6.mOk
        (varCtxOk_cons (by grind) (by grind)) as b7 lRes w7 e7' s7 hlResOk
      flat_step ihR (r.unpack (scrutBv.extractLsb' 0 r.size)) rCan hΓf b7 w7 e7' s7.bOk s7.mOk
        (varCtxOk_cons (by grind) (by grind)) as b8 rRes _ e8' s8 hrResOk
      refine emit_out_auto s8.bOk s8.mOk tc (QEExpr.case s1Expr onL1 onR1).interp
        (.ite tc.size tagSlot rRes lRes) (hval := ?_)
      have hl8 := hlResOk.mono s8.ext
      flat_eval
      rw [show lookupBv e8' 1 tagSlot = scrutBv.extractLsb' s 1 by grind,
        hrResOk.2, hl8.2, bv_extract1_beq_one scrutBv s]
      exact (either_case_pack_eq onL1 onR1 s1Expr.interp).trans
        (congrArg tc.pack (by rw [QEExpr.interp.eq_5]; rfl))
  | @upd _ _ tu p i1 _ s1Expr _ v1 _ hi hs hv =>
      dsimp only [flattenEExpr, QEExpr.interp]
      flat_step flattenExpr_ok hi hΓf b widths env hb hm hΓv as b1 iSlot w1 e1' s1 _
      flat_step flattenExpr_ok hs hΓf b1 w1 e1' s1.bOk s1.mOk (by grind) as b2 sSlot w2 e2' s2 _
      flat_step flattenExpr_ok hv hΓf b2 w2 e2' s2.bOk s2.mOk (by grind) as b3 vSlot w3 e3' s3 hvOk
      exact flattenUpd_ok p tu b3 w3 e3' sSlot iSlot vSlot s1Expr.interp i1.interp v1.interp
        s3.bOk s3.mOk (by grind) (by grind) hvOk

private theorem lookupMemo_mem {b : FlatBuilder} {fnId argSlot resSlot : Nat}
    (h : b.lookupMemo fnId argSlot = some resSlot) :
    ((fnId, argSlot), resSlot) ∈ b.callMemo := by
  unfold FlatBuilder.lookupMemo at h
  rcases hf : b.callMemo.find? (fun entry => entry.1.1 == fnId && entry.1.2 == argSlot) with
    _ | ⟨⟨_, _⟩, _⟩
  · simp [hf] at h
  cases Option.some.inj (by simpa [hf] using h)
  have hpred := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  rcases hpred with ⟨rfl, rfl⟩
  exact List.mem_of_find?_eq_some hf

private theorem nodup_map_fnId_eq :
    ∀ {Γm : List MemoSpec} {ms1 ms2 : MemoSpec},
      (Γm.map MemoSpec.fnId).Nodup → ms1 ∈ Γm → ms2 ∈ Γm → ms1.fnId = ms2.fnId → ms1 = ms2
  | [], _, _, _, h1, _, _ => nomatch h1
  | _ :: _, _, _, hnd, h1, h2, heq => by
      rcases List.nodup_cons.mp hnd with ⟨hnm, htl⟩
      cases h1 <;> cases h2
      · rfl
      · next h2' => exact absurd (heq ▸ List.mem_map.mpr ⟨_, h2', rfl⟩) hnm
      · next h1' => exact absurd (heq.symm ▸ List.mem_map.mpr ⟨_, h1', rfl⟩) hnm
      · next h1' h2' => exact nodup_map_fnId_eq htl h1' h2' heq

theorem flattenFnsAt_ok {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)}
    {Γf : QFnCtx QType.interpFn QFlatFn} {a b : QType}
    {fs1 : QFns QType.interp QType.interpFn a b} {fs2 : QFns QSlot QFlatFn a b}
    (hrel : QFnsRel Γf fs1 fs2) :
    ∀ (Γm : List MemoSpec) (b0 : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (rootArgSlot : Nat) (x : a.interp),
      BuilderOk widths0 env0 b0 widths env → MemoOk Γm b0 widths env →
      FnCtxOk widths0 env0 Γm Γf → SlotOk widths env a rootArgSlot x →
      let (b', outSlot) := flattenFnsAt fs2 b0 rootArgSlot
      ∃ (Γm' : List MemoSpec) (widths' : Array Nat) (env' : Array (Σ w : Nat, BitVec w)),
        (∀ ms ∈ Γm, ms ∈ Γm') ∧ BuilderOk widths0 env0 b' widths' env' ∧
        EnvExt widths env widths' env' ∧ MemoOk Γm' b' widths' env' ∧
        SlotOk widths' env' b outSlot (fs1.interp x) := by
  induction hrel with
  | @letFn Γf fa fb _ _ _ _ body1 body2 _ _ hbody _ ihcont =>
      intro Γm b0 widths env rootArgSlot x hb0 hm0 hΓf hargOk
      dsimp only [flattenFnsAt, QFns.interp]
      let fnId := b0.nextFnId
      let b1 : FlatBuilder := { b0 with nextFnId := b0.nextFnId + 1 }
      let fSem : fa.interp → fb.interp := fun v => (body1 v).interp
      let msNew : MemoSpec := { fnId := fnId, fa := fa, fb := fb, fSem := fSem }
      let Γm1 : List MemoSpec := msNew :: Γm
      have hb1 : BuilderOk widths0 env0 b1 widths env :=
        { wf := hb0.wf, ev := hb0.ev, szW := hb0.szW, szE := hb0.szE,
          memoFnBd := fun e he => Nat.lt_succ_of_lt (hb0.memoFnBd e he) }
      have hm1 : MemoOk Γm1 b1 widths env := by
        refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hm0.nodup⟩, fun ms hms => ?_,
          fun entry he ms hms hfeq => ?_⟩
        · rcases List.mem_map.mp hmem with ⟨ms, hms, hfeq⟩
          have := hm0.fnBd ms hms; dsimp only [msNew, fnId] at hfeq; omega
        · dsimp only [Γm1] at hms; cases hms with
          | head => dsimp only [msNew, fnId, b1]; omega
          | tail _ hms' => exact Nat.lt_succ_of_lt (hm0.fnBd ms hms')
        · dsimp only [Γm1] at hms; cases hms with
          | head => have := hb0.memoFnBd entry he; dsimp only [msNew, fnId] at hfeq; omega
          | tail _ hms' => exact hm0.entriesOk entry he ms hms' hfeq
      let flatFn : QFlatFn fa fb := fun bCall argSlot =>
        match bCall.lookupMemo fnId argSlot with
        | some resSlot => (bCall, resSlot)
        | none =>
            let (bAfter, resSlot) := flattenEExpr (body2 argSlot) bCall
            (bAfter.insertMemo fnId argSlot resSlot, resSlot)
      have hFlatFnOk : FnOk widths0 env0 Γm1 fSem flatFn := by
        intro ΓmCall hsubCall bCall wCall eCall argSlot vx hbCall hmCall hvxOk
        dsimp only [flatFn]
        cases hlook : bCall.lookupMemo fnId argSlot with
        | some resSlot =>
            obtain ⟨x0, hx0Arg, hx0Res⟩ :=
              hmCall.entriesOk _ (lookupMemo_mem hlook) msNew (hsubCall msNew (.head _)) rfl
            cases QType.pack_inj (hvxOk.2.symm.trans hx0Arg.2)
            exact ⟨wCall, eCall, FlatStep.refl hbCall hmCall, hx0Res⟩
        | none =>
            have hΓfCall : FnCtxOk widths0 env0 ΓmCall Γf :=
              hΓf.mono_memo (fun ms hms => hsubCall ms (.tail _ hms))
            obtain ⟨wAfter, eAfter, sAfter, hresOk⟩ := flattenEExpr_ok (hbody vx argSlot)
              hΓfCall bCall wCall eCall hbCall hmCall (varCtxOk_cons hvxOk fun _ h => nomatch h)
            let bIns := (flattenEExpr (body2 argSlot) bCall).1.insertMemo fnId argSlot
              (flattenEExpr (body2 argSlot) bCall).2
            have hmsMem : msNew ∈ ΓmCall := hsubCall msNew (.head _)
            have hbIns : BuilderOk widths0 env0 bIns wAfter eAfter :=
              ⟨sAfter.bOk.wf, sAfter.bOk.ev, sAfter.bOk.szW, sAfter.bOk.szE, fun _ he => by
                cases he with
                | head => exact sAfter.fnEq ▸ hmCall.fnBd msNew hmsMem
                | tail _ he' => exact sAfter.bOk.memoFnBd _ he'⟩
            have hmIns : MemoOk ΓmCall bIns wAfter eAfter :=
              ⟨sAfter.mOk.nodup, sAfter.mOk.fnBd, fun entry he ms hms hfeq => by
                cases he with
                | head =>
                    cases nodup_map_fnId_eq sAfter.mOk.nodup hms hmsMem hfeq
                    exact ⟨vx, hvxOk.mono sAfter.ext, hresOk⟩
                | tail _ he' => exact sAfter.mOk.entriesOk entry he' ms hms hfeq⟩
            exact ⟨wAfter, eAfter, ⟨hbIns, sAfter.ext, sAfter.fnEq, hmIns⟩, hresOk⟩
      have hΓf1 : FnCtxOk widths0 env0 Γm1 (⟨(fa, fb), (fSem, flatFn)⟩ :: Γf) := fun p hp => by
        cases hp with
        | head => exact hFlatFnOk
        | tail _ hp' => exact (hΓf.mono_memo (fun _ h => .tail _ h)) p hp'
      obtain ⟨Γm', w', e', hsub', hb', hext', hm', hres⟩ :=
        ihcont fSem flatFn Γm1 b1 widths env rootArgSlot x hb1 hm1 hΓf1 hargOk
      exact ⟨Γm', w', e', fun ms hms => hsub' ms (.tail _ hms), hb', hext', hm', hres⟩
  | @retFn _ _ _ _ _ _ _ hbody =>
      intro Γm b0 widths env rootArgSlot x hb0 hm0 hΓf hargOk
      dsimp only [flattenFnsAt, QFns.interp]
      obtain ⟨w', e', s', hres⟩ := flattenEExpr_ok (hbody x rootArgSlot) hΓf b0 widths env hb0 hm0
        (varCtxOk_cons hargOk fun _ h => nomatch h)
      exact ⟨Γm, w', e', fun _ h => h, s'.bOk, s'.ext, s'.mOk, hres⟩

private theorem flattenBadsAt_prefix {In State : QType} (pSlot : Nat) :
    ∀ (bs : List (∀ var fn, QFns var fn (.pair State In) .bool))
      (bIn : FlatBuilder) (acc : List Nat),
      ∃ suf : List Nat, (flattenBadsAt pSlot bs bIn acc).2 = acc.reverse ++ suf
  | [], _, acc => ⟨[], (List.append_nil _).symm⟩
  | bf :: bs, bIn, acc => by
      dsimp only [flattenBadsAt]
      obtain ⟨suf, heq⟩ := flattenBadsAt_prefix pSlot bs
        (flattenFnsAt (bf QSlot QFlatFn) bIn pSlot).1
        ((flattenFnsAt (bf QSlot QFlatFn) bIn pSlot).2 :: acc)
      exact ⟨(flattenFnsAt (bf QSlot QFlatFn) bIn pSlot).2 :: suf,
        by simpa [List.reverse_cons, List.append_assoc] using heq⟩

private theorem flattenBadsAt_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)} {In State : QType}
    (pairInSlot : Nat) (st : State.interp) (inp : In.interp) :
    ∀ (bads : List (∀ var fn, QFns var fn (.pair State In) .bool)),
      (∀ badFn ∈ bads, QFns.Wf badFn) →
      ∀ (Γm : List MemoSpec) (b : FlatBuilder) (widths : Array Nat)
        (env : Array (Σ w : Nat, BitVec w)) (accRev : List Nat),
        BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
        SlotOk widths env (.pair State In) pairInSlot (st, inp) →
        (∀ s ∈ accRev, checkSlotWidth widths s 1 = true) →
        let (b', outSlots) := flattenBadsAt pairInSlot bads b accRev
        ∃ (Γm' : List MemoSpec) (widths' : Array Nat) (env' : Array (Σ w : Nat, BitVec w)),
          BuilderOk widths0 env0 b' widths' env' ∧ EnvExt widths env widths' env' ∧
          MemoOk Γm' b' widths' env' ∧ outSlots.length = accRev.length + bads.length ∧
          checkBadSlots widths' outSlots = true ∧
          ∀ k (hk : k < bads.length),
            SlotOk widths' env' .bool (outSlots.getD (accRev.length + k) 0)
              (((bads[k]'hk) QType.interp QType.interpFn).interp (st, inp))
  | [], _, Γm, b, widths, env, accRev, hb, hm, _, hacc => by
      have hchk : ∀ xs : List Nat, (∀ s ∈ xs, checkSlotWidth widths s 1 = true) →
          checkBadSlots widths xs = true := by
        intro xs hxs; induction xs with
        | nil => rfl
        | cons s rest ih =>
            dsimp only [checkBadSlots]
            rw [Bool.and_eq_true]
            exact ⟨hxs s (.head _), ih fun s' hs' => hxs s' (.tail _ hs')⟩
      exact ⟨Γm, widths, env, hb, EnvExt.refl hb.szE, hm, by simp,
        hchk accRev.reverse fun s hs => hacc s (List.mem_reverse.mp hs), fun _ hk => nomatch hk⟩
  | badFn :: rest, hbadsWf, Γm, b, widths, env, accRev, hb, hm, hpairOk, hacc => by
      dsimp only [flattenBadsAt]
      obtain ⟨Γm1, w1, e1, _, hb1, hext1, hm1, hbadOk⟩ :=
        flattenFnsAt_ok ((hbadsWf badFn (.head _)) QType.interp QSlot QType.interpFn QFlatFn)
          Γm b widths env pairInSlot (st, inp) hb hm (fun _ h => nomatch h) hpairOk
      obtain ⟨Γm2, w2, e2, hb2, hext2, hm2, hlen, hchk, hrestOk⟩ :=
        flattenBadsAt_ok pairInSlot st inp rest (fun bf hbf => hbadsWf bf (.tail _ hbf))
          Γm1 _ w1 e1 (_ :: accRev) hb1 hm1 (hpairOk.mono hext1) fun s hs => by
            cases hs with
            | head => exact hbadOk.1
            | tail _ hs' => exact checkSlotWidth_mono hext1 (hacc s hs')
      refine ⟨Γm2, w2, e2, hb2, hext1.trans hext2, hm2,
        by simp only [List.length_cons] at hlen ⊢; omega, hchk, fun k hk => ?_⟩
      cases k with
      | zero =>
          obtain ⟨suf, hOutEq⟩ := flattenBadsAt_prefix pairInSlot rest
            (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).1
            ((flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 :: accRev)
          have hIdx : (flattenBadsAt pairInSlot rest
              (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).1
              ((flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 :: accRev)).2.getD
                (accRev.length + 0) 0 =
              (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 := by
            simp only [hOutEq, List.reverse_cons, List.append_assoc, Nat.add_zero,
              List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp)]; simp
          rw [hIdx]; exact hbadOk.mono hext2
      | succ k' =>
          simpa [List.length_cons, show accRev.length + (k' + 1) = (accRev.length + 1) + k' by
            omega] using hrestOk k' (Nat.lt_of_succ_lt_succ hk)

/-! ## 8. Per-Bit Reset Lowering Soundness (`QResetTree.toLatchResets`) -/

theorem QResetTree.toLatchResets_size {t : QType} (r : QResetTree t) :
    (QResetTree.toLatchResets r).size = t.size := by
  simp [QResetTree.toLatchResets, QResetTree.toResetBits_length]

private theorem bitsToResetBits_getD {w : Nat} (bv : BitVec w) {i : Nat} (hi : i < w) :
    (bitsToResetBits bv).getD i .undef = if bv.getLsbD i then .one else .zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp [bitsToResetBits]

private theorem resetBits_append_iff {w wLo wHi : Nat} (hw : w = wLo + wHi)
    (rLo rHi : List QResetBit) (hLo : rLo.length = wLo) (bv : BitVec w) :
    (∀ i < w, resetBitMatches ((rLo ++ rHi).getD i .undef) (bv.getLsbD i)) ↔
    (∀ i < wLo, resetBitMatches (rLo.getD i .undef) ((bv.extractLsb' 0 wLo).getLsbD i)) ∧
    (∀ i < wHi, resetBitMatches (rHi.getD i .undef) ((bv.extractLsb' wLo wHi).getLsbD i)) := by
  constructor
  · intro h; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hLo ▸ hi),
        BitVec.getLsbD_extractLsb', hi] using h i (by omega)
    · have ht := h (wLo + i) (by omega)
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show rLo.length ≤ wLo + i by omega), hLo,
        BitVec.getLsbD_extractLsb', hi] using ht
  · rintro ⟨h1, h2⟩ i hi
    by_cases hlt : i < wLo
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hLo ▸ hlt),
        BitVec.getLsbD_extractLsb', hlt] using h1 i hlt
    · have hi2 : i - wLo < wHi := by omega
      have ht := h2 (i - wLo) hi2
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show rLo.length ≤ i by omega), hLo,
        BitVec.getLsbD_extractLsb', hi2, show wLo + (i - wLo) = i by omega] using ht

private def ResetSpecProp (w : Nat) {α : Type} (pack : α → BitVec w) (unpack : BitVec w → α)
    (rb : List QResetBit) (matchesSt : α → Prop) : Prop :=
  (∀ bv : BitVec w,
    (∀ i < w, resetBitMatches (rb.getD i .undef) (bv.getLsbD i)) → matchesSt (unpack bv)) ∧
  (∀ st : α, matchesSt st →
    ∀ i < w, resetBitMatches (rb.getD i .undef) ((pack st).getLsbD i))

private theorem resetSpec_prod {wHi wLo : Nat} {αHi αLo : Type}
    {pHi : αHi → BitVec wHi} {uHi : BitVec wHi → αHi} {rHi : List QResetBit} {mHi : αHi → Prop}
    {pLo : αLo → BitVec wLo} {uLo : BitVec wLo → αLo} {rLo : List QResetBit} {mLo : αLo → Prop}
    (hHi : ResetSpecProp wHi pHi uHi rHi mHi) (hLo : ResetSpecProp wLo pLo uLo rLo mLo)
    (hLenLo : rLo.length = wLo) :
    ResetSpecProp (wHi + wLo) (fun (x, y) => pHi x ++ pLo y)
      (fun bv => (uHi (bv.extractLsb' wLo wHi), uLo (bv.extractLsb' 0 wLo)))
      (rLo ++ rHi) (fun (x, y) => mHi x ∧ mLo y) := by
  refine ⟨fun bv h => ?_, fun (x, y) ⟨hx, hy⟩ => ?_⟩
  · obtain ⟨hL, hH⟩ := (resetBits_append_iff (Nat.add_comm _ _) _ _ hLenLo bv).mp h
    exact ⟨hHi.1 _ hH, hLo.1 _ hL⟩
  · refine (resetBits_append_iff (Nat.add_comm _ _) _ _ hLenLo _).mpr ⟨?_, ?_⟩
    · simpa [bv_extract_append_lo] using hLo.2 y hy
    · simpa [bv_extract_append_hi] using hHi.2 x hx

mutual
  private theorem resetTree_spec :
      {t : QType} → (r : QResetTree t) →
      ResetSpecProp t.size t.pack t.unpack r.toResetBits r.matchesState
    | t, .det val => ⟨fun bv h => by
        have hbv : bv = t.pack val := BitVec.eq_of_getLsbD_eq fun i hi => by
          have hi' := h i hi; rw [QResetTree.toResetBits, bitsToResetBits_getD _ hi] at hi'
          cases hb : (t.pack val).getLsbD i <;> rw [hb] at hi' <;> exact hi'
        dsimp only [QResetTree.matchesState]; rw [hbv, QType.unpack_pack],
      fun st h i hi => by
        subst h; rw [QResetTree.toResetBits, bitsToResetBits_getD _ hi]
        cases (t.pack st).getLsbD i <;> rfl⟩
    | t, .undef _ => ⟨fun _ _ => trivial, fun _ _ i hi => by
        rw [QResetTree.toResetBits, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [hi] : i < (List.replicate t.size _).length),
          List.getElem_replicate]
        trivial⟩
    | .pair _ _, .pair ra rb =>
        resetSpec_prod (resetTree_spec ra) (resetTree_spec rb) rb.toResetBits_length
    | _, .struct _ rfs => resetFields_spec rfs
    | _, .array elems => resetArray_spec elems

  private theorem resetFields_spec :
      {fs : QStruct} → (rfs : QResetFields fs) →
      ResetSpecProp (QType.sizeStruct fs) (QType.packStruct fs) (QType.unpackStruct fs)
        (QResetFields.toResetBits rfs) (QResetFields.matchesState rfs)
    | [], .nil => ⟨fun _ _ => trivial, fun _ _ _ hi => nomatch hi⟩
    | (_, _) :: _, .cons hd tl =>
        resetSpec_prod (resetTree_spec hd) (resetFields_spec tl)
          (QResetFields.toResetBits_length tl)

  private theorem resetArray_spec {t : QType} :
      {n : Nat} → (elems : QResetArray t n) →
      ResetSpecProp (t.size * n) (QType.packArrayWith t.pack n) (QType.unpackArrayWith t.unpack n)
        (QResetArray.toResetBits elems) (QResetArray.matchesState elems)
    | 0, .nil => ⟨fun _ _ => trivial, fun .nil _ _ hi => by simp at hi⟩
    | n + 1, .cons hd tl => by
        obtain ⟨uHd, pHd⟩ := resetTree_spec hd
        obtain ⟨uTl, pTl⟩ := resetArray_spec tl
        have hw : t.size * (n + 1) = t.size + t.size * n := by rw [Nat.mul_succ, Nat.add_comm]
        refine ⟨fun bv h => ?_, fun (.cons sh st) ⟨hhd, htl⟩ => ?_⟩
        · obtain ⟨hHd, hTl⟩ := (resetBits_append_iff hw _ _ hd.toResetBits_length bv).mp h
          exact ⟨uHd _ hHd, uTl _ hTl⟩
        · refine (resetBits_append_iff hw _ _ hd.toResetBits_length _).mpr ⟨?_, ?_⟩
          · simpa [QType.packArrayWith, bv_extract_append_lo] using pHd sh hhd
          · simpa [QType.packArrayWith, bv_extract_append_hi] using pTl st htl
end

private theorem latchResetsMatch_iff_bits {t : QType} (r : QResetTree t) (bv : BitVec t.size) :
    latchResetsMatch (QResetTree.toLatchResets r) (packBits (ws := [t.size]) (bv, ())) ↔
    ∀ i < t.size, resetBitMatches (r.toResetBits.getD i .undef) (bv.getLsbD i) := by
  have hbitIff {k : Nat} (hk : k < t.size) (hkSum : k < [t.size].sum) :
      (match (QResetTree.toLatchResets r).getD k .undef with
       | .zero => packBits (ws := [t.size]) (bv, ()) ⟨k, hkSum⟩ = false
       | .one => packBits (ws := [t.size]) (bv, ()) ⟨k, hkSum⟩ = true
       | .undef => True) ↔ resetBitMatches (r.toResetBits.getD k .undef) (bv.getLsbD k) := by
    have hlen : k < r.toResetBits.length := by rw [r.toResetBits_length]; exact hk
    have hA : (QResetTree.toLatchResets r).getD k .undef =
        QResetBit.toLatchReset (r.toResetBits[k]'hlen) := by
      simp [QResetTree.toLatchResets, Array.getD_eq_getD_getElem?, hlen]
    have hL : r.toResetBits.getD k .undef = r.toResetBits[k]'hlen := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    rw [hA, hL]; simp only [packBits, hk, ↓reduceDIte]
    cases r.toResetBits[k]'hlen <;> rfl
  exact ⟨fun h i hi => (hbitIff hi (by simp [hi])).mp (h ⟨i, by simp [hi]⟩),
    fun h i => (hbitIff (by have := i.isLt; simp at this; omega) i.isLt).mpr
      (h i.val (by have := i.isLt; simp at this; omega))⟩

theorem QResetTree.initOk_of_matchesState {t : QType} (r : QResetTree t) (st : t.interp)
    (hm : r.matchesState st) :
    latchResetsMatch (QResetTree.toLatchResets r) (packBits (ws := [t.size]) (t.pack st, ())) :=
  (latchResetsMatch_iff_bits r (t.pack st)).mpr ((resetTree_spec r).2 st hm)

theorem QResetTree.matchesState_of_initOk {t : QType} (r : QResetTree t) (bv : BitVec t.size)
    (hinit : latchResetsMatch (QResetTree.toLatchResets r) (packBits (ws := [t.size]) (bv, ()))) :
    r.matchesState (t.unpack bv) :=
  (resetTree_spec r).1 bv ((latchResetsMatch_iff_bits r bv).mp hinit)

/-! ## 9. Top-Level `flattenQFns` & `flattenQSeq` Soundness and `checkWf` Theorems -/

private theorem init_memoOk (n : Nat) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)) :
    MemoOk [] (FlatBuilder.init n) widths env :=
  ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem flattenQFns_core {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) (raw : BitVec a.size) :
    let wm := flattenQFns fs
    ∃ widths',
      checkWordOpsWf #[a.size] wm.stmts.toList = some widths' ∧
      SlotOk widths' (wm.evalEnv (raw, ()) ()) b (wm.outSlots.getD 0 0)
        ((fs QType.interp QType.interpFn).interp (a.unpack raw)) := by
  dsimp only [flattenQFns, WordModule.ofComb, WordModule.evalEnv, pushHVec, FlatBuilder.toStmts]
  let widths0 : Array Nat := #[a.size]
  let env0 : Array (Σ w : Nat, BitVec w) := #[⟨a.size, raw⟩]
  have hb0 : BuilderOk widths0 env0 (FlatBuilder.init 1) widths0 env0 :=
    { wf := rfl, ev := rfl, szW := rfl, szE := rfl, memoFnBd := fun _ h => nomatch h }
  have hraw0 : RawSlotOk widths0 env0 a.size 0 raw :=
    ⟨by dsimp only [widths0, checkSlotWidth]; simp, by dsimp only [env0, lookupBv]; simp⟩
  obtain ⟨w1, e1, s1, hinOk⟩ :=
    canonicalizeSlot_ok a (FlatBuilder.init 1) widths0 env0 0 raw hb0
      (init_memoOk 1 widths0 env0) hraw0
  obtain ⟨_, w2, e2, _, hb2, _, _, houtOk⟩ :=
    flattenFnsAt_ok (hwf QType.interp QSlot QType.interpFn QFlatFn) [] _ w1 e1 _
      (a.unpack raw) s1.bOk s1.mOk (fun _ h => nomatch h) hinOk
  exact ⟨w2, hb2.wf, hb2.ev ▸ houtOk⟩

/-- Every well-formed Quartz `QFns` flattens to a structurally valid `WordCombModule`. -/
theorem flattenQFns_checkWf {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) :
    (flattenQFns fs).checkWf = true := by
  obtain ⟨widths', hopsWf, houtOk⟩ := flattenQFns_core fs hwf 0#a.size
  unfold WordModule.checkWf
  rw [show ([a.size] ++ ([] : List Nat)).toArray = #[a.size] from rfl, hopsWf]
  dsimp only [flattenQFns, WordModule.ofComb, checkSlotsList, checkBadSlots] at houtOk ⊢
  simpa using houtOk.1

/-- Raw bitvector combinational soundness of `flattenQFns` (including non-canonical `Either`
inputs via `canonicalizeSlot`). -/
theorem flattenQFns_sound_raw {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) (raw : BitVec a.size) :
    (flattenQFns fs).evalComb (raw, ()) =
      (b.pack ((fs QType.interp QType.interpFn).interp (a.unpack raw)), ()) := by
  obtain ⟨_, _, houtOk⟩ := flattenQFns_core fs hwf raw
  exact Prod.ext houtOk.2 rfl

/-- Exact bit-packed combinational equivalence between `QFns.interp` and `flattenQFns`. -/
theorem flattenQFns_sound {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) (x : a.interp) :
    (flattenQFns fs).evalComb (a.pack x, ()) =
      (b.pack ((fs QType.interp QType.interpFn).interp x), ()) := by
  rw [flattenQFns_sound_raw fs hwf (a.pack x), QType.unpack_pack]

private theorem flattenQSeq_core {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (raw_st : BitVec State.size) (raw_inp : BitVec In.size) :
    let wm := flattenQSeq m
    let st := State.unpack raw_st; let inp := In.unpack raw_inp
    let (st', out) := m.stepFn st inp
    ∃ widths',
      checkWordOpsWf #[In.size, State.size] wm.stmts.toList = some widths' ∧
      wm.badSlots.size = m.bads.length ∧ checkBadSlots widths' wm.badSlots.toList = true ∧
      SlotOk widths' (wm.evalEnv (raw_inp, ()) (raw_st, ())) State (wm.nextRegSlots.getD 0 0) st' ∧
      SlotOk widths' (wm.evalEnv (raw_inp, ()) (raw_st, ())) Out (wm.outSlots.getD 0 0) out ∧
      ∀ k (hk : k < m.bads.length),
        SlotOk widths' (wm.evalEnv (raw_inp, ()) (raw_st, ())) .bool (wm.badSlots.getD k 0)
          (((m.bads[k]'hk) QType.interp QType.interpFn).interp (st, inp)) := by
  dsimp +zeta only [flattenQSeq, WordModule.evalEnv, pushHVec, FlatBuilder.toStmts]
  let widths0 : Array Nat := #[In.size, State.size]
  let env0 : Array (Σ w : Nat, BitVec w) := #[⟨In.size, raw_inp⟩, ⟨State.size, raw_st⟩]
  have hb0 : BuilderOk widths0 env0 (FlatBuilder.init 2) widths0 env0 :=
    ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩
  have hraw0 : RawSlotOk widths0 env0 In.size 0 raw_inp :=
    ⟨by dsimp only [widths0, checkSlotWidth]; simp, by dsimp only [env0, lookupBv]; simp⟩
  have hraw1 : RawSlotOk widths0 env0 State.size 1 raw_st :=
    ⟨by dsimp only [widths0, checkSlotWidth]; simp, by dsimp only [env0, lookupBv]; simp⟩
  rcases hp1 : canonicalizeSlot In (FlatBuilder.init 2) 0 with ⟨b1, inSlot⟩
  obtain ⟨w1, e1, s1, _⟩ : FlatOut _ _ _ _ _ _ _ _ (b1, inSlot) :=
    hp1 ▸ canonicalizeSlot_ok In (FlatBuilder.init 2) widths0 env0 0 raw_inp
      hb0 (init_memoOk 2 widths0 env0) hraw0
  rcases hp2 : canonicalizeSlot State b1 1 with ⟨b2, stSlot⟩
  obtain ⟨w2, e2, s2, _⟩ : FlatOut _ _ _ _ _ _ _ _ (b2, stSlot) :=
    hp2 ▸ canonicalizeSlot_ok State b1 w1 e1 1 raw_st s1.bOk s1.mOk (by grind)
  rcases hp3 : b2.emit (.concat State.size In.size stSlot inSlot) with ⟨b3, pairInSlot⟩
  obtain ⟨w3, e3, s3, hpairInOk⟩ : FlatOut _ _ _ _ _ _ _ _ (b3, pairInSlot) :=
    hp3 ▸ emit_out_auto s2.bOk s2.mOk (.pair State In)
      (State.unpack raw_st, In.unpack raw_inp) (.concat State.size In.size stSlot inSlot)
  have h4 := flattenFnsAt_ok (hwf.1 QType.interp QSlot QType.interpFn QFlatFn) [] b3 w3 e3
    pairInSlot (State.unpack raw_st, In.unpack raw_inp) s3.bOk s3.mOk (fun _ h => nomatch h)
    hpairInOk
  rcases hp4 : flattenFnsAt (m.step QSlot QFlatFn) b3 pairInSlot with ⟨b4, pairOutSlot⟩
  rw [hp4] at h4; obtain ⟨Γm4, w4, e4, _, hb4, _, hm4, hpairOutOk⟩ := h4
  change SlotOk w4 e4 (.pair State Out) pairOutSlot
    ((m.stepFn (State.unpack raw_st) (In.unpack raw_inp)).1,
     (m.stepFn (State.unpack raw_st) (In.unpack raw_inp)).2) at hpairOutOk
  rcases hp5 : b4.emit (.extract (State.size + Out.size) Out.size State.size pairOutSlot) with
    ⟨b5, nextStSlot⟩
  obtain ⟨w5, e5, s5, hnextStOk⟩ : FlatOut _ _ _ _ _ _ _ _ (b5, nextStSlot) :=
    hp5 ▸ emit_out_auto hb4 hm4 State (m.stepFn (State.unpack raw_st) (In.unpack raw_inp)).1
      (.extract (State.size + Out.size) Out.size State.size pairOutSlot)
  rcases hp6 : b5.emit (.extract (State.size + Out.size) 0 Out.size pairOutSlot) with ⟨b6, outSlot⟩
  obtain ⟨w6, e6, s6, houtOk⟩ : FlatOut _ _ _ _ _ _ _ _ (b6, outSlot) :=
    hp6 ▸ emit_out_auto s5.bOk s5.mOk Out (m.stepFn (State.unpack raw_st) (In.unpack raw_inp)).2
      (.extract (State.size + Out.size) 0 Out.size pairOutSlot)
  have h7 := flattenBadsAt_ok pairInSlot (State.unpack raw_st) (In.unpack raw_inp) m.bads hwf.2
    Γm4 b6 w6 e6 [] s6.bOk s6.mOk (by grind) (fun _ h => nomatch h)
  rcases hp7 : flattenBadsAt pairInSlot m.bads b6 [] with ⟨b7, badList⟩
  rw [hp7] at h7; obtain ⟨_, w7, e7, hb7, hext7, _, hbadLen, hbadChk, hbadsOk⟩ := h7
  dsimp +zeta only; dsimp only [widths0, env0] at hb7
  refine ⟨w7, by simpa using hb7.wf, by simpa using hbadLen, by simpa using hbadChk,
    by simpa [hb7.ev] using hnextStOk.mono (s6.ext.trans hext7),
    by simpa [hb7.ev] using houtOk.mono hext7, fun k hk => ?_⟩
  have h1 := hbadsOk k hk
  simp only [List.length_nil, Nat.zero_add] at h1 hbadLen
  have hgetD : badList.toArray.getD k 0 = badList.getD k 0 := by
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, show k < badList.length by omega]
  rw [hgetD]; simpa [hb7.ev] using h1

/-- Every well-formed `QSeqModule` flattens to a structurally valid `WordModule`. -/
theorem flattenQSeq_checkWf {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) :
    (flattenQSeq m).checkWf = true := by
  obtain ⟨widths', hopsWf, _, hbadChk, hnextOk, houtOk, _⟩ :=
    flattenQSeq_core m hwf 0#State.size 0#In.size
  unfold WordModule.checkWf
  rw [show ([In.size] ++ [State.size]).toArray = #[In.size, State.size] from rfl, hopsWf]
  have hlr : (flattenQSeq m).latchReset.size = [State.size].sum := by
    dsimp only [flattenQSeq]
    simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using
      QResetTree.toLatchResets_size m.initState
  rw [hlr, beq_self_eq_true, Bool.true_and]
  dsimp only [flattenQSeq, checkSlotsList] at hnextOk houtOk ⊢
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨rfl, rfl⟩, by simpa using hnextOk.1⟩, by simpa using houtOk.1⟩, hbadChk⟩

/-- Number of 1-bit `badSlots` in `flattenQSeq m` equals `m.bads.length`. -/
theorem flattenQSeq_badSlots_size {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) :
    (flattenQSeq m).badSlots.size = m.bads.length :=
  (flattenQSeq_core m hwf 0#State.size 0#In.size).choose_spec.2.1

/-- Raw bitvector single-step soundness of `flattenQSeq` (holding for all raw bitvectors,
including non-canonical `Either` states/inputs). -/
theorem flattenQSeq_sound_raw {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (raw_st : BitVec State.size) (raw_inp : BitVec In.size) :
    let (st', out) := m.stepFn (State.unpack raw_st) (In.unpack raw_inp)
    (flattenQSeq m).step (raw_inp, ()) (raw_st, ()) =
      ((State.pack st', ()), (Out.pack out, ())) := by
  obtain ⟨_, _, _, _, hnextOk, houtOk, _⟩ := flattenQSeq_core m hwf raw_st raw_inp
  exact Prod.ext (Prod.ext hnextOk.2 rfl) (Prod.ext houtOk.2 rfl)

/-- Exact bit-packed single-cycle step equivalence between `QSeqModule.stepFn` and `flattenQSeq`. -/
theorem flattenQSeq_sound {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (st : State.interp) (inp : In.interp) :
    let (st', out) := m.stepFn st inp
    (flattenQSeq m).step (In.pack inp, ()) (State.pack st, ()) =
      ((State.pack st', ()), (Out.pack out, ())) := by
  simpa [QType.unpack_pack] using flattenQSeq_sound_raw m hwf (State.pack st) (In.pack inp)

/-- Multi-cycle `stateAt` correspondence between `QSeqModule` and `flattenQSeq`. -/
theorem flattenQSeq_stateAt {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (inputs : Nat → In.interp) :
    ∀ k : Nat,
      (flattenQSeq m).stateAt (State.pack s0, ()) (fun t => (In.pack (inputs t), ())) k =
        (State.pack (m.stateAt s0 inputs k), ())
  | 0 => rfl
  | k + 1 => by
      rw [WordModule.stateAt_succ, flattenQSeq_stateAt m hwf s0 inputs k]
      dsimp only [QSeqModule.stateAt]
      rw [flattenQSeq_sound m hwf (m.stateAt s0 inputs k) (inputs k)]; rfl

/-- Multi-cycle `outAt` / `runTrace` output correspondence for `flattenQSeq`. -/
theorem flattenQSeq_outAt {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) :
    ((flattenQSeq m).runTrace (State.pack s0, ()) (fun t => (In.pack (inputs t), ())) k).2 =
      (Out.pack (m.outAt s0 inputs k), ()) := by
  rw [WordModule.runTrace_snd, flattenQSeq_stateAt m hwf s0 inputs k]
  unfold QSeqModule.outAt
  rw [flattenQSeq_sound m hwf (m.stateAt s0 inputs k) (inputs k)]; rfl

/-- Exact 1-bit safety property evaluation correspondence between `flattenQSeq` and `m.bads[k]`. -/
theorem flattenQSeq_evalBad_raw {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (raw_st : BitVec State.size) (raw_inp : BitVec In.size)
    {prop : Nat} (hprop : prop < m.bads.length) :
    (flattenQSeq m).evalBad (raw_inp, ()) (raw_st, ()) prop =
      (((m.bads[prop]'hprop) QType.interp QType.interpFn).interp
        (State.unpack raw_st, In.unpack raw_inp) != 0#1) := by
  obtain ⟨_, _, _, _, _, _, hbadsOk⟩ := flattenQSeq_core m hwf raw_st raw_inp
  have hslot : lookupBv ((flattenQSeq m).evalEnv (raw_inp, ()) (raw_st, ())) 1
      ((flattenQSeq m).badSlots.getD prop 0) = _ := (hbadsOk prop hprop).2
  unfold WordModule.evalBad; rw [hslot]
  exact bv1_beq_one_iff_ne_zero _

/-- Multi-cycle `badAt` correspondence between `flattenQSeq` and `m.bads[prop]`. -/
theorem flattenQSeq_badAt {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (inputs : Nat → In.interp)
    {prop : Nat} (hprop : prop < m.bads.length) (k : Nat) :
    (flattenQSeq m).badAt prop (State.pack s0, ()) (fun t => (In.pack (inputs t), ())) k =
      (((m.bads[prop]'hprop) QType.interp QType.interpFn).interp
        (m.stateAt s0 inputs k, inputs k) != 0#1) := by
  unfold WordModule.badAt
  rw [flattenQSeq_stateAt m hwf s0 inputs k, flattenQSeq_evalBad_raw m hwf _ _ hprop]
  simp [QType.unpack_pack]

/-- Reset state correspondence: any initial Quartz state satisfying `m.initState.matchesState`
satisfies `(flattenQSeq m).initOk`. -/
theorem flattenQSeq_initOk_of_matchesState {In State Out : QType}
    (m : QSeqModule In State Out) (s0 : State.interp)
    (hm : m.initState.matchesState s0) :
    (flattenQSeq m).initOk (State.pack s0, ()) :=
  QResetTree.initOk_of_matchesState m.initState s0 hm

/-- Converse reset correspondence: any raw `WordModule` initial register vector satisfying
`(flattenQSeq m).initOk` unpacks to a Quartz state satisfying `m.initState.matchesState`. -/
theorem flattenQSeq_matchesState_of_initOk {In State Out : QType}
    (m : QSeqModule In State Out) (raw_s0 : BitVec State.size)
    (hinit : (flattenQSeq m).initOk (raw_s0, ())) :
    m.initState.matchesState (State.unpack raw_s0) :=
  QResetTree.matchesState_of_initOk m.initState raw_s0 hinit

end

end LeanQbe.T.Examples.Quartz.Backend
