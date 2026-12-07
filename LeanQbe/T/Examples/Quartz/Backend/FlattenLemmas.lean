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
  ∀ (Γm : List MemoSpec),
    (∀ ms ∈ Γm0, ms ∈ Γm) →
    ∀ (b : FlatBuilder) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w))
      (argSlot : Nat) (x : fa.interp),
      BuilderOk widths0 env0 b widths env →
      MemoOk Γm b widths env →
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

@[simp] private theorem qsize_bool : QType.bool.size = 1 := rfl
@[simp] private theorem qsize_unit : QType.unit.size = 0 := rfl
@[simp] private theorem qsize_bits (n : Nat) : (QType.bits n).size = n := rfl
@[simp] private theorem qsize_pair (a b : QType) : (QType.pair a b).size = a.size + b.size := rfl
@[simp] private theorem qsize_either (a b : QType) :
    (QType.either a b).size = 1 + max a.size b.size := rfl
@[simp] private theorem qsize_struct (nm : String) (fs : QStruct) :
    (QType.struct nm fs).size = QType.sizeStruct fs := rfl
@[simp] private theorem qsize_array (t : QType) (n : Nat) :
    (QType.array t n).size = t.size * n := rfl
@[simp] private theorem qsizeStruct_nil : QType.sizeStruct [] = 0 := rfl
@[simp] private theorem qsizeStruct_cons (nm : String) (t : QType) (rest : QStruct) :
    QType.sizeStruct ((nm, t) :: rest) = t.size + QType.sizeStruct rest := rfl

@[simp] private theorem qplug_hole (t : QType) : QPath.hole.plug t = t := rfl
@[simp] private theorem qplug_pairL (p : QPath) (r t : QType) :
    (QPath.pairL p r).plug t = .pair (p.plug t) r := rfl
@[simp] private theorem qplug_pairR (l : QType) (p : QPath) (t : QType) :
    (QPath.pairR l p).plug t = .pair l (p.plug t) := rfl
@[simp] private theorem qplug_struct (sn : String) (l : QStruct) (fn : String)
    (p : QPath) (r : QStruct) (t : QType) :
    (QPath.struct sn l fn p r).plug t = .struct sn (l ++ (fn, p.plug t) :: r) := rfl
@[simp] private theorem qplug_array (n : Nat) (p : QPath) (iw : Nat) (t : QType) :
    (QPath.array n p iw).plug t = .array (p.plug t) n := rfl

@[simp] private theorem qind_hole : QPath.hole.indices = .unit := rfl
@[simp] private theorem qind_pairL (p : QPath) (r : QType) :
    (QPath.pairL p r).indices = p.indices := rfl
@[simp] private theorem qind_pairR (l : QType) (p : QPath) :
    (QPath.pairR l p).indices = p.indices := rfl
@[simp] private theorem qind_struct (sn : String) (l : QStruct) (fn : String)
    (p : QPath) (r : QStruct) : (QPath.struct sn l fn p r).indices = p.indices := rfl
@[simp] private theorem qind_array (n : Nat) (p : QPath) (iw : Nat) :
    (QPath.array n p iw).indices = .pair (.bits iw) p.indices := rfl

@[simp] private theorem outW_const (w : Nat) (v : BitVec w) : (WordOp.const w v).outWidth = w := rfl
@[simp] private theorem outW_not (w a : Nat) : (WordOp.not w a).outWidth = w := rfl
@[simp] private theorem outW_and (w a b : Nat) : (WordOp.and w a b).outWidth = w := rfl
@[simp] private theorem outW_or (w a b : Nat) : (WordOp.or w a b).outWidth = w := rfl
@[simp] private theorem outW_xor (w a b : Nat) : (WordOp.xor w a b).outWidth = w := rfl
@[simp] private theorem outW_add (w a b : Nat) : (WordOp.add w a b).outWidth = w := rfl
@[simp] private theorem outW_sub (w a b : Nat) : (WordOp.sub w a b).outWidth = w := rfl
@[simp] private theorem outW_mul (w a b : Nat) : (WordOp.mul w a b).outWidth = w := rfl
@[simp] private theorem outW_shl (w nw a s : Nat) : (WordOp.shl w nw a s).outWidth = w := rfl
@[simp] private theorem outW_lshr (w nw a s : Nat) : (WordOp.lshr w nw a s).outWidth = w := rfl
@[simp] private theorem outW_ashr (w nw a s : Nat) : (WordOp.ashr w nw a s).outWidth = w := rfl
@[simp] private theorem outW_eq (w a b : Nat) : (WordOp.eq w a b).outWidth = 1 := rfl
@[simp] private theorem outW_ult (w a b : Nat) : (WordOp.ult w a b).outWidth = 1 := rfl
@[simp] private theorem outW_slt (w a b : Nat) : (WordOp.slt w a b).outWidth = 1 := rfl
@[simp] private theorem outW_extract (aw lo len a : Nat) :
    (WordOp.extract aw lo len a).outWidth = len := rfl
@[simp] private theorem outW_concat (w1 w2 hi lo : Nat) :
    (WordOp.concat w1 w2 hi lo).outWidth = w1 + w2 := rfl
@[simp] private theorem outW_zext (aw w' a : Nat) : (WordOp.zext aw w' a).outWidth = w' := rfl
@[simp] private theorem outW_sext (aw w' a : Nat) : (WordOp.sext aw w' a).outWidth = w' := rfl
@[simp] private theorem outW_rep (ew n a : Nat) : (WordOp.rep ew n a).outWidth = ew * n := rfl
@[simp] private theorem outW_ite (w c t f : Nat) : (WordOp.ite w c t f).outWidth = w := rfl

@[simp] private theorem qpack_bool (v : BitVec 1) : QType.bool.pack v = v := rfl
@[simp] private theorem qpack_unit (v : BitVec 0) : QType.unit.pack v = v := rfl
@[simp] private theorem qpack_bits (n : Nat) (v : BitVec n) : (QType.bits n).pack v = v := rfl
@[simp] private theorem qpack_pair (a b : QType) (x : a.interp) (y : b.interp) :
    (QType.pair a b).pack (x, y) = a.pack x ++ b.pack y := rfl
@[simp] private theorem qpack_either_inl (a b : QType) (v : a.interp) :
    (QType.either a b).pack (Sum.inl v) = 0#1 ++ (a.pack v).setWidth (max a.size b.size) := rfl
@[simp] private theorem qpack_either_inr (a b : QType) (v : b.interp) :
    (QType.either a b).pack (Sum.inr v) = 1#1 ++ (b.pack v).setWidth (max a.size b.size) := rfl
@[simp] private theorem qpack_struct (nm : String) (fs : QStruct) (v : QType.interpStruct fs) :
    (QType.struct nm fs).pack v = QType.packStruct fs v := rfl
@[simp] private theorem qpack_array (t : QType) (n : Nat) (v : QVec t.interp n) :
    (QType.array t n).pack v = QType.packArrayWith t.pack n v := rfl
@[simp] private theorem qpackStruct_cons (nm : String) (t : QType) (rest : QStruct)
    (v : t.interp) (vs : QType.interpStruct rest) :
    QType.packStruct ((nm, t) :: rest) (v, vs) = t.pack v ++ QType.packStruct rest vs := rfl

local macro "flat_wf0" : tactic =>
  `(tactic| rfl)

local macro "flat_wf" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    (dsimp +zetaDelta only [SlotOk, RawSlotOk, checkWordOpWf] at *;
     try simp only [qsize_bool, qsize_unit, qsize_bits, qsize_pair, qsize_either, qsize_struct,
       qsize_array, qsizeStruct_nil, qsizeStruct_cons, qplug_hole, qplug_pairL, qplug_pairR,
       qplug_struct, qplug_array, qind_hole, qind_pairL, qind_pairR, qind_struct, qind_array,
       List.nil_append, List.cons_append] at *;
     simp only [Bool.and_eq_true, and_self, $hs,*]))

local macro "flat_eval" : tactic =>
  `(tactic|
    (dsimp +zetaDelta only [SlotOk, RawSlotOk, evalWordOp, WordOp.outWidth,
       QType.packArrayWith] at *;
     try simp only [qsize_bool, qsize_unit, qsize_bits, qsize_pair, qsize_either, qsize_struct,
       qsize_array, qsizeStruct_nil, qsizeStruct_cons, qplug_hole, qplug_pairL, qplug_pairR,
       qplug_struct, qplug_array, qind_hole, qind_pairL, qind_pairR, qind_struct, qind_array,
       List.nil_append, List.cons_append, qpack_bool, qpack_unit, qpack_bits, qpack_pair,
       qpack_either_inl, qpack_either_inr, qpack_struct, qpack_array, qpackStruct_cons,
       BitVec.setWidth_eq] at *))

theorem checkWordOpsWf_append :
    ∀ (xs ys : List WordOp) (widths : Array Nat),
      checkWordOpsWf widths (xs ++ ys) =
        (checkWordOpsWf widths xs).bind (fun w1 => checkWordOpsWf w1 ys)
  | [], _, _ => rfl
  | op :: xs, ys, widths => by
      simp only [List.cons_append, checkWordOpsWf]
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
    (hsz : env.size = widths.size) : EnvExt widths env widths env where
  leW := Nat.le_refl _
  szE := hsz
  szE' := hsz
  atW _ _ := rfl
  atE _ _ := rfl

theorem EnvExt.trans {w1 w2 w3 : Array Nat}
    {e1 e2 e3 : Array (Σ w : Nat, BitVec w)}
    (h12 : EnvExt w1 e1 w2 e2) (h23 : EnvExt w2 e2 w3 e3) :
    EnvExt w1 e1 w3 e3 where
  leW := Nat.le_trans h12.leW h23.leW
  szE := h12.szE
  szE' := h23.szE'
  atW k hk := by rw [h23.atW k (Nat.lt_of_lt_of_le hk h12.leW), h12.atW k hk]
  atE k hk := by
    have hk2 : k < e2.size := by have := h12.leW; have := h12.szE; have := h12.szE'; omega
    rw [h23.atE k hk2, h12.atE k hk]

theorem EnvExt.push {widths : Array Nat} {env : Array (Σ w : Nat, BitVec w)}
    (hsz : env.size = widths.size) (w : Nat) (v : BitVec w) :
    EnvExt widths env (widths.push w) (env.push ⟨w, v⟩) where
  leW := by simp
  szE := hsz
  szE' := by simp [hsz]
  atW _ hk := Array.getElem_push_lt hk
  atE _ hk := Array.getElem_push_lt hk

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
    {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {idx w : Nat}
    (h : checkSlotWidth widths idx w = true) :
    checkSlotWidth widths' idx w = true := by
  obtain ⟨hk, hval⟩ := checkSlotWidth_iff.mp h
  refine checkSlotWidth_iff.mpr ⟨Nat.lt_of_lt_of_le hk hext.leW, ?_⟩
  rw [hext.atW idx hk, hval]

theorem lookupBv_mono {widths widths' : Array Nat}
    {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {idx w : Nat}
    (h : checkSlotWidth widths idx w = true) :
    lookupBv env' w idx = lookupBv env w idx := by
  obtain ⟨hkW, _⟩ := checkSlotWidth_iff.mp h
  have hkE : idx < env.size := by rw [hext.szE]; exact hkW
  have hkE' : idx < env'.size := by have := hext.leW; have := hext.szE'; omega
  unfold lookupBv
  rw [Array.getElem?_eq_getElem hkE', Array.getElem?_eq_getElem hkE, hext.atE idx hkE]

theorem RawSlotOk.mono {widths widths' : Array Nat}
    {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {w slot : Nat} {bv : BitVec w}
    (h : RawSlotOk widths env w slot bv) :
    RawSlotOk widths' env' w slot bv :=
  ⟨checkSlotWidth_mono hext h.1, (lookupBv_mono hext h.1).trans h.2⟩

theorem SlotOk.mono {widths widths' : Array Nat}
    {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') {t : QType} {slot : Nat} {val : t.interp}
    (h : SlotOk widths env t slot val) :
    SlotOk widths' env' t slot val :=
  ⟨checkSlotWidth_mono hext h.1, (lookupBv_mono hext h.1).trans h.2⟩

theorem VarCtxOk.mono {widths widths' : Array Nat}
    {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env')
    {Γv : QVarCtx QType.interp QSlot} (h : VarCtxOk widths env Γv) :
    VarCtxOk widths' env' Γv :=
  fun p hp => (h p hp).mono hext

theorem FnCtxOk.mono_memo {widths0 : Array Nat} {env0 : Array (Σ w : Nat, BitVec w)}
    {Γm Γm' : List MemoSpec} (hsub : ∀ ms ∈ Γm, ms ∈ Γm')
    {Γf : QFnCtx QType.interpFn QFlatFn} (h : FnCtxOk widths0 env0 Γm Γf) :
    FnCtxOk widths0 env0 Γm' Γf :=
  fun p hp Γm'' hsub' => h p hp Γm'' (fun ms hms => hsub' ms (hsub ms hms))

theorem MemoOk.mono {Γm : List MemoSpec} {b : FlatBuilder}
    {widths widths' : Array Nat} {env env' : Array (Σ w : Nat, BitVec w)}
    (hext : EnvExt widths env widths' env') (hm : MemoOk Γm b widths env) :
    MemoOk Γm b widths' env' where
  nodup := hm.nodup
  fnBd := hm.fnBd
  entriesOk entry he ms hms hfid := by
    obtain ⟨x0, ha, hb⟩ := hm.entriesOk entry he ms hms hfid
    exact ⟨x0, ha.mono hext, hb.mono hext⟩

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
  have hrev : (op :: b.stmtsRev).reverse = b.stmtsRev.reverse ++ [op] := List.reverse_cons
  have hwf' : checkWordOpsWf widths0 (op :: b.stmtsRev).reverse = some widths' := by
    rw [hrev, checkWordOpsWf_append, hb.wf]; simp [checkWordOpsWf, hop, widths']
  have hev' : evalWordOps env0 (op :: b.stmtsRev).reverse = env' := by
    rw [hrev, evalWordOps_append, hb.ev]; rfl
  have hb' : BuilderOk widths0 env0 (b.emit op).1 widths' env' :=
    { wf := hwf', ev := hev', szW := by simp [FlatBuilder.emit, hb.szW, widths'],
      szE := by simp [hb.szE, widths', env'], memoFnBd := hb.memoFnBd }
  have hm' : MemoOk Γm (b.emit op).1 widths' env' :=
    { nodup := hm.nodup, fnBd := hm.fnBd, entriesOk := (hm.mono hext).entriesOk }
  have hcw : checkSlotWidth widths' (b.emit op).2 w = true := by
    dsimp only [FlatBuilder.emit, widths']
    rw [hb.szW]
    exact checkSlotWidth_iff.mpr ⟨by simp, by simp [hw]⟩
  have hlv : lookupBv env' w (b.emit op).2 = bv := by
    dsimp only [FlatBuilder.emit, env']
    unfold lookupBv
    have hidx : b.nextSlot = env.size := by rw [hb.szW, hb.szE]
    rw [hidx]
    have hlt : env.size < (env.push ⟨op.outWidth, evalWordOp env op⟩).size := by simp
    rw [Array.getElem?_eq_getElem hlt, Array.getElem_push_eq]
    subst hw
    simpa using hval
  exact ⟨widths', env', ⟨hb', hext, rfl, hm'⟩, ⟨hcw, hlv⟩⟩

theorem emit_out {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {b : FlatBuilder} {Γm : List MemoSpec}
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env)
    (t : QType) (val : t.interp) (op : WordOp) (hop : checkWordOpWf widths op = true)
    (hw : t.size = op.outWidth := by rfl)
    (hval : (evalWordOp env op).setWidth t.size = t.pack val) :
    FlatOut widths0 env0 Γm b widths env t val (b.emit op) :=
  emit_raw hb hm (t.pack val) op hop hw hval

theorem RawFlatOut.bind {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b : FlatBuilder} {w : Nat} {bv : BitVec w} {step1 res : FlatBuilder × Nat}
    {tOut : QType} {vOut : tOut.interp}
    (h1 : RawFlatOut widths0 env0 Γm b widths env w bv step1)
    (hk : ∀ (w1 : Array Nat) (e1 : Array (Σ w : Nat, BitVec w)),
            FlatStep widths0 env0 Γm b step1.1 widths w1 env e1 →
            RawSlotOk w1 e1 w step1.2 bv →
            FlatOut widths0 env0 Γm step1.1 w1 e1 tOut vOut res) :
    FlatOut widths0 env0 Γm b widths env tOut vOut res := by
  obtain ⟨w1, e1, st1, hs1⟩ := h1
  obtain ⟨w2, e2, st2, hs2⟩ := hk w1 e1 st1 hs1
  exact ⟨w2, e2, st1.trans st2, hs2⟩

theorem RawFlatOut.bindRaw {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b : FlatBuilder} {w : Nat} {bv : BitVec w} {step1 res : FlatBuilder × Nat}
    {wOut : Nat} {bvOut : BitVec wOut}
    (h1 : RawFlatOut widths0 env0 Γm b widths env w bv step1)
    (hk : ∀ (w1 : Array Nat) (e1 : Array (Σ w : Nat, BitVec w)),
            FlatStep widths0 env0 Γm b step1.1 widths w1 env e1 →
            RawSlotOk w1 e1 w step1.2 bv →
            RawFlatOut widths0 env0 Γm step1.1 w1 e1 wOut bvOut res) :
    RawFlatOut widths0 env0 Γm b widths env wOut bvOut res := by
  obtain ⟨w1, e1, st1, hs1⟩ := h1
  obtain ⟨w2, e2, st2, hs2⟩ := hk w1 e1 st1 hs1
  exact ⟨w2, e2, st1.trans st2, hs2⟩

theorem FlatOut.bind {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b : FlatBuilder} {t1 : QType} {v1 : t1.interp} {step1 res : FlatBuilder × Nat}
    {tOut : QType} {vOut : tOut.interp}
    (h1 : FlatOut widths0 env0 Γm b widths env t1 v1 step1)
    (hk : ∀ (w1 : Array Nat) (e1 : Array (Σ w : Nat, BitVec w)),
            FlatStep widths0 env0 Γm b step1.1 widths w1 env e1 →
            SlotOk w1 e1 t1 step1.2 v1 →
            FlatOut widths0 env0 Γm step1.1 w1 e1 tOut vOut res) :
    FlatOut widths0 env0 Γm b widths env tOut vOut res := by
  obtain ⟨w1, e1, st1, hs1⟩ := h1
  obtain ⟨w2, e2, st2, hs2⟩ := hk w1 e1 st1 hs1
  exact ⟨w2, e2, st1.trans st2, hs2⟩

theorem FlatOut.bindRaw {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    {b : FlatBuilder} {t1 : QType} {v1 : t1.interp} {step1 res : FlatBuilder × Nat}
    {wOut : Nat} {bvOut : BitVec wOut}
    (h1 : FlatOut widths0 env0 Γm b widths env t1 v1 step1)
    (hk : ∀ (w1 : Array Nat) (e1 : Array (Σ w : Nat, BitVec w)),
            FlatStep widths0 env0 Γm b step1.1 widths w1 env e1 →
            SlotOk w1 e1 t1 step1.2 v1 →
            RawFlatOut widths0 env0 Γm step1.1 w1 e1 wOut bvOut res) :
    RawFlatOut widths0 env0 Γm b widths env wOut bvOut res := by
  obtain ⟨w1, e1, st1, hs1⟩ := h1
  obtain ⟨w2, e2, st2, hs2⟩ := hk w1 e1 st1 hs1
  exact ⟨w2, e2, st1.trans st2, hs2⟩

/-! ## 3. BitVec Packing & Slicing Helper Lemmas -/

private theorem bv_extract_lo {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).extractLsb' 0 w2 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt; simp [BitVec.getLsbD_append, hiLt]

private theorem bv_extract_hi {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2) :
    (hi ++ lo).extractLsb' w2 w1 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  have hnot : ¬ (w2 + i < w2) := by omega
  simp [BitVec.getLsbD_append, hiLt, hnot]

private theorem bv_extract_in_lo {w1 w2 s len : Nat} (hi : BitVec w1) (lo : BitVec w2)
    (hle : s + len ≤ w2) :
    (hi ++ lo).extractLsb' s len = lo.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt
  have hlt : s + i < w2 := by omega
  simp [BitVec.getLsbD_append, hiLt, hlt]

private theorem bv1_beq_one_iff_ne_zero (v : BitVec 1) :
    (v == 1#1) = (v != 0#1) := by
  rcases QType.bool_cases v with rfl | rfl <;> rfl

private theorem bv_extract1_beq_one {w : Nat} (bv : BitVec w) (pos : Nat) :
    (bv.extractLsb' pos 1 == 1#1) = bv.getLsbD pos := by
  cases hb : bv.getLsbD pos
  · have h0 : bv.extractLsb' pos 1 = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
      subst this; simp [hb]
    rw [h0]; rfl
  · have h1 : bv.extractLsb' pos 1 = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; have : i = 0 := by omega
      subst this; simp [hb]
    rw [h1]; rfl

private theorem bv_extract_either_inl {a b : QType} (v : a.interp) :
    ((0#1 : BitVec 1) ++ (a.pack v).setWidth (max a.size b.size)).extractLsb' 0 a.size =
      a.pack v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hle : i < max a.size b.size := Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)
  simp [BitVec.getLsbD_append, hi, hle]

private theorem bv_extract_either_inr {a b : QType} (v : b.interp) :
    ((1#1 : BitVec 1) ++ (b.pack v).setWidth (max a.size b.size)).extractLsb' 0 b.size =
      b.pack v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hle : i < max a.size b.size := Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)
  simp [BitVec.getLsbD_append, hi, hle]

private theorem bv_tag_either_inl {a b : QType} (v : a.interp) :
    ((0#1 : BitVec 1) ++ (a.pack v).setWidth (max a.size b.size)).getLsbD
      (max a.size b.size) = false := by
  simp only [BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]; rfl

private theorem bv_tag_either_inr {a b : QType} (v : b.interp) :
    ((1#1 : BitVec 1) ++ (b.pack v).setWidth (max a.size b.size)).getLsbD
      (max a.size b.size) = true := by
  simp only [BitVec.getLsbD_append, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]; rfl

private theorem either_case_pack_eq {l r tc : QType}
    (onL1 : l.interp → QEExpr QType.interp QType.interpFn tc)
    (onR1 : r.interp → QEExpr QType.interp QType.interpFn tc) :
    (sv : l.interp ⊕ r.interp) →
    let bv : BitVec (1 + max l.size r.size) := (l.either r).pack sv
    (if bv.getLsbD (max l.size r.size) = true then
       tc.pack (onR1 (r.unpack (bv.extractLsb' 0 r.size))).interp
     else
       tc.pack (onL1 (l.unpack (bv.extractLsb' 0 l.size))).interp) =
    tc.pack (match sv with | Sum.inl v => (onL1 v).interp | Sum.inr v => (onR1 v).interp)
  | Sum.inl vl => by
      change (if ((0#1 : BitVec 1) ++ (l.pack vl).setWidth (max l.size r.size)).getLsbD
          (max l.size r.size) = true then _
        else tc.pack (onL1 (l.unpack
          (((0#1 : BitVec 1) ++ (l.pack vl).setWidth (max l.size r.size)).extractLsb'
            0 l.size))).interp) = tc.pack (onL1 vl).interp
      rw [bv_tag_either_inl (b := r) vl, bv_extract_either_inl (b := r) vl, QType.unpack_pack]
      rfl
  | Sum.inr vr => by
      change (if ((1#1 : BitVec 1) ++ (r.pack vr).setWidth (max l.size r.size)).getLsbD
          (max l.size r.size) = true then tc.pack (onR1 (r.unpack
          (((1#1 : BitVec 1) ++ (r.pack vr).setWidth (max l.size r.size)).extractLsb'
            0 r.size))).interp
        else _) = tc.pack (onR1 vr).interp
      rw [bv_tag_either_inr (a := l) vr, bv_extract_either_inr (a := l) vr, QType.unpack_pack]
      rfl

private theorem packStruct_extract_field :
    ∀ (l : QStruct) (fn : String) (inner : QType) (r : QStruct)
      (v : QType.interpStruct (l ++ (fn, inner) :: r)),
      (QType.packStruct (l ++ (fn, inner) :: r) v).extractLsb'
        (QType.sizeStruct r) inner.size =
      inner.pack (QType.structGetAt l v)
  | [], _, _, _, (_, _) => by
      simp only [List.nil_append, QType.packStruct, QType.structGetAt]
      exact bv_extract_hi _ _
  | (_, t0) :: l', fn, inner, r, (v0, vrest) => by
      change (t0.pack v0 ++ QType.packStruct (l' ++ (fn, inner) :: r) vrest).extractLsb'
        (QType.sizeStruct r) inner.size = inner.pack (QType.structGetAt l' vrest)
      have hle : QType.sizeStruct r + inner.size ≤
          QType.sizeStruct (l' ++ (fn, inner) :: r) := by
        clear v0 vrest
        induction l' with
        | nil => simp; omega
        | cons hd _ ih => rcases hd with ⟨_, _⟩; simp; omega
      rw [bv_extract_in_lo (t0.pack v0) (QType.packStruct (l' ++ (fn, inner) :: r) vrest) hle]
      exact packStruct_extract_field l' fn inner r vrest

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
      emit_raw hb hm _ (.const 0 0#0) (by flat_wf0) (Nat.mul_zero t.size)
        (by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [Nat.mul_zero] at hi; omega)
  | n + 1, b, widths, env, slot, bv, hb, hm, hslot => by
      dsimp only [canonicalizeArrayWith]
      let p1 := b.emit (.extract (t.size * (n + 1)) 0 t.size slot)
      let p2 := canElem p1.1 p1.2
      let p3 := p2.1.emit (.extract (t.size * (n + 1)) t.size (t.size * n) slot)
      let p4 := canonicalizeArrayWith t.size canElem n p3.1 p3.2
      refine (emit_raw hb hm (bv.extractLsb' 0 t.size)
        (.extract (t.size * (n + 1)) 0 t.size slot) (by flat_wf [hslot.1]) rfl
        (by flat_eval; rw [hslot.2])).bindRaw fun w1 e1 s1 hhdRaw => ?_
      refine (hElem p1.1 w1 e1 p1.2 _ s1.bOk s1.mOk hhdRaw).bindRaw fun w2 e2 s2 hhdCan => ?_
      have hslot2 := hslot.mono (s1.ext.trans s2.ext)
      refine (emit_raw s2.bOk s2.mOk (bv.extractLsb' t.size (t.size * n))
        (.extract (t.size * (n + 1)) t.size (t.size * n) slot) (by flat_wf [hslot2.1])
        rfl (by flat_eval; rw [hslot2.2])).bindRaw fun w3 e3 s3 htlRaw => ?_
      refine (canonicalizeArrayWith_ok t canElem hElem n p3.1 w3 e3 p3.2 _
        s3.bOk s3.mOk htlRaw).bindRaw fun w4 e4 s4 htlCan => ?_
      have hhdCan4 := hhdCan.mono (s3.ext.trans s4.ext)
      exact emit_raw s4.bOk s4.mOk _ (.concat (t.size * n) t.size p4.2 p2.2)
        (by flat_wf [htlCan.1, hhdCan4.1]) (Nat.mul_succ t.size n)
        (by flat_eval; rw [htlCan.2, hhdCan4.2]; exact BitVec.setWidth_eq _)

mutual
  theorem canonicalizeSlot_ok {widths0 : Array Nat}
      {env0 : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec} :
      (t : QType) → (b : FlatBuilder) → (widths : Array Nat) →
      (env : Array (Σ w : Nat, BitVec w)) → (slot : Nat) → (bv : BitVec t.size) →
      BuilderOk widths0 env0 b widths env → MemoOk Γm b widths env →
      RawSlotOk widths env t.size slot bv →
      FlatOut widths0 env0 Γm b widths env t (t.unpack bv) (canonicalizeSlot t b slot)
    | .bits _, _, widths, env, _, _, hb, hm, hslot =>
        ⟨widths, env, FlatStep.refl hb hm, hslot⟩
    | .pair t1 t2, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp =>
          have hpairNp : (QType.pair t1 t2).hasNoPadding = true := hnp
          exact ⟨widths, env, FlatStep.refl hb hm,
            ⟨hslot.1, hslot.2.trans (QType.packedValid_of_hasNoPadding hpairNp bv).symm⟩⟩
        · have hslot' : RawSlotOk widths env (t1.size + t2.size) slot bv := hslot
          let p1 := b.emit (.extract (t1.size + t2.size) t2.size t1.size slot)
          let p2 := canonicalizeSlot t1 p1.1 p1.2
          let p3 := p2.1.emit (.extract (t1.size + t2.size) 0 t2.size slot)
          let p4 := canonicalizeSlot t2 p3.1 p3.2
          refine (emit_raw hb hm (bv.extractLsb' t2.size t1.size)
            (.extract (t1.size + t2.size) t2.size t1.size slot)
            (by flat_wf [hslot'.1]) rfl
            (by flat_eval; rw [hslot'.2])).bind fun w1 e1 st1 hr1 => ?_
          refine (canonicalizeSlot_ok t1 p1.1 w1 e1 p1.2 _ st1.bOk st1.mOk hr1).bind
            fun w2 e2 st2 hc1 => ?_
          have hslot2 := hslot'.mono (st1.ext.trans st2.ext)
          refine (emit_raw st2.bOk st2.mOk (bv.extractLsb' 0 t2.size)
            (.extract (t1.size + t2.size) 0 t2.size slot)
            (by flat_wf [hslot2.1]) rfl
            (by flat_eval; rw [hslot2.2])).bind fun w3 e3 st3 hr2 => ?_
          refine (canonicalizeSlot_ok t2 p3.1 w3 e3 p3.2 _ st3.bOk st3.mOk hr2).bind
            fun w4 e4 st4 hc2 => ?_
          have hc1' := hc1.mono (st3.ext.trans st4.ext)
          exact emit_out st4.bOk st4.mOk (.pair t1 t2) ((QType.pair t1 t2).unpack bv)
            (.concat t1.size t2.size p2.2 p4.2) (by flat_wf [hc1'.1, hc2.1]) rfl
            (by flat_eval; rw [hc1'.2, hc2.2]; rfl)
    | .either l r, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp =>
          have heithNp : (QType.either l r).hasNoPadding = true := hnp
          exact ⟨widths, env, FlatStep.refl hb hm,
            ⟨hslot.1, hslot.2.trans (QType.packedValid_of_hasNoPadding heithNp bv).symm⟩⟩
        · let s := max l.size r.size
          have hslot' : RawSlotOk widths env (1 + s) slot bv := hslot
          let p1 := b.emit (.extract (1 + s) s 1 slot)
          let p2 := p1.1.emit (.extract (1 + s) 0 l.size slot)
          let p3 := canonicalizeSlot l p2.1 p2.2
          let p4 := p3.1.emit (.zext l.size s p3.2)
          let p5 := p4.1.emit (.const 1 0#1)
          let p6 := p5.1.emit (.concat 1 s p5.2 p4.2)
          let p7 := p6.1.emit (.extract (1 + s) 0 r.size slot)
          let p8 := canonicalizeSlot r p7.1 p7.2
          let p9 := p8.1.emit (.zext r.size s p8.2)
          let p10 := p9.1.emit (.const 1 1#1)
          let p11 := p10.1.emit (.concat 1 s p10.2 p9.2)
          refine (emit_raw hb hm (bv.extractLsb' s 1)
            (.extract (1 + s) s 1 slot) (by flat_wf [hslot'.1]) rfl
            (by flat_eval; rw [hslot'.2])).bind fun w1 e1 st1 htag => ?_
          have hslot1 := hslot'.mono st1.ext
          refine (emit_raw st1.bOk st1.mOk (bv.extractLsb' 0 l.size)
            (.extract (1 + s) 0 l.size slot) (by flat_wf [hslot1.1]) rfl
            (by flat_eval; rw [hslot1.2])).bind fun w2 e2 st2 hlRaw => ?_
          refine (canonicalizeSlot_ok l p2.1 w2 e2 p2.2 _ st2.bOk st2.mOk hlRaw).bind
            fun w3 e3 st3 hlCan => ?_
          refine (emit_raw st3.bOk st3.mOk
            ((l.pack (l.unpack (bv.extractLsb' 0 l.size))).setWidth s)
            (.zext l.size s p3.2) (by flat_wf [hlCan.1]) rfl
            (by flat_eval; rw [hlCan.2])).bind fun w4 e4 st4 hlPad => ?_
          refine (emit_raw st4.bOk st4.mOk 0#1 (.const 1 0#1) (by flat_wf0) rfl
            rfl).bind fun w5 e5 st5 hzTag => ?_
          have hlPad5 := hlPad.mono st5.ext
          refine (emit_raw st5.bOk st5.mOk
            (0#1 ++ (l.pack (l.unpack (bv.extractLsb' 0 l.size))).setWidth s)
            (.concat 1 s p5.2 p4.2) (by flat_wf [hzTag.1, hlPad5.1]) rfl
            (by flat_eval; rw [hzTag.2, hlPad5.2])).bind fun w6 e6 st6 hlFull => ?_
          have ext_1_6 := (((st2.ext.trans st3.ext).trans st4.ext).trans st5.ext).trans st6.ext
          have hslot6 := hslot1.mono ext_1_6
          refine (emit_raw st6.bOk st6.mOk (bv.extractLsb' 0 r.size)
            (.extract (1 + s) 0 r.size slot) (by flat_wf [hslot6.1]) rfl
            (by flat_eval; rw [hslot6.2])).bind fun w7 e7 st7 hrRaw => ?_
          refine (canonicalizeSlot_ok r p7.1 w7 e7 p7.2 _ st7.bOk st7.mOk hrRaw).bind
            fun w8 e8 st8 hrCan => ?_
          refine (emit_raw st8.bOk st8.mOk
            ((r.pack (r.unpack (bv.extractLsb' 0 r.size))).setWidth s)
            (.zext r.size s p8.2) (by flat_wf [hrCan.1]) rfl
            (by flat_eval; rw [hrCan.2])).bind fun w9 e9 st9 hrPad => ?_
          refine (emit_raw st9.bOk st9.mOk 1#1 (.const 1 1#1) (by flat_wf0) rfl
            rfl).bind fun w10 e10 st10 hoTag => ?_
          have hrPad10 := hrPad.mono st10.ext
          refine (emit_raw st10.bOk st10.mOk
            (1#1 ++ (r.pack (r.unpack (bv.extractLsb' 0 r.size))).setWidth s)
            (.concat 1 s p10.2 p9.2) (by flat_wf [hoTag.1, hrPad10.1]) rfl
            (by flat_eval; rw [hoTag.2, hrPad10.2])).bind fun w11 e11 st11 hrFull => ?_
          have ext_6_11 := (((st7.ext.trans st8.ext).trans st9.ext).trans st10.ext).trans st11.ext
          have htag11 := htag.mono (ext_1_6.trans ext_6_11)
          have hlFull11 := hlFull.mono ext_6_11
          exact emit_out st11.bOk st11.mOk (.either l r) ((QType.either l r).unpack bv)
            (.ite (1 + s) p1.2 p11.2 p6.2)
            (by flat_wf [htag11.1, hrFull.1, hlFull11.1]) rfl
            (by
              flat_eval
              rw [htag11.2, hrFull.2, hlFull11.2,
                @bv_extract1_beq_one (1 + max l.size r.size) bv (max l.size r.size)]
              change (if (bv : BitVec (1 + s)).getLsbD s then _ else _) =
                (QType.either l r).pack
                  (if (bv : BitVec (1 + s)).getLsbD s then
                     Sum.inr (r.unpack (bv.extractLsb' 0 r.size))
                   else
                     Sum.inl (l.unpack (bv.extractLsb' 0 l.size)))
              cases (bv : BitVec (1 + s)).getLsbD s <;> rfl)
    | .struct name fs, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp =>
          have hstNp : (QType.struct name fs).hasNoPadding = true := hnp
          exact ⟨widths, env, FlatStep.refl hb hm,
            ⟨hslot.1, hslot.2.trans (QType.packedValid_of_hasNoPadding hstNp bv).symm⟩⟩
        · exact canonicalizeStruct_ok fs b widths env slot bv hb hm hslot
    | .array t n, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeSlot]
        split
        · next hnp =>
          have harrNp : (QType.array t n).hasNoPadding = true := hnp
          exact ⟨widths, env, FlatStep.refl hb hm,
            ⟨hslot.1, hslot.2.trans (QType.packedValid_of_hasNoPadding harrNp bv).symm⟩⟩
        · exact canonicalizeArrayWith_ok t (canonicalizeSlot t)
            (fun bIn wIn eIn sIn bvIn hbIn hmIn hsIn =>
              canonicalizeSlot_ok t bIn wIn eIn sIn bvIn hbIn hmIn hsIn)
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
    | [], b, _, _, _, _, hb, hm, _ =>
        emit_raw hb hm 0#0 (.const 0 0#0) (by flat_wf0) rfl rfl
    | (_, t) :: rest, b, widths, env, slot, bv, hb, hm, hslot => by
        dsimp only [canonicalizeStruct]
        let restSz := QType.sizeStruct rest
        have hslot' : RawSlotOk widths env (t.size + restSz) slot bv := hslot
        let p1 := b.emit (.extract (t.size + restSz) restSz t.size slot)
        let p2 := canonicalizeSlot t p1.1 p1.2
        let p3 := p2.1.emit (.extract (t.size + restSz) 0 restSz slot)
        let p4 := canonicalizeStruct rest p3.1 p3.2
        refine (emit_raw hb hm (bv.extractLsb' restSz t.size)
          (.extract (t.size + restSz) restSz t.size slot) (by flat_wf [hslot'.1]) rfl
          (by flat_eval; rw [hslot'.2])).bindRaw fun w1 e1 st1 hhdRaw => ?_
        refine (canonicalizeSlot_ok t p1.1 w1 e1 p1.2 _ st1.bOk st1.mOk hhdRaw).bindRaw
          fun w2 e2 st2 hhdCan => ?_
        have hslot2 := hslot'.mono (st1.ext.trans st2.ext)
        refine (emit_raw st2.bOk st2.mOk (bv.extractLsb' 0 restSz)
          (.extract (t.size + restSz) 0 restSz slot) (by flat_wf [hslot2.1]) rfl
          (by flat_eval; rw [hslot2.2])).bindRaw fun w3 e3 st3 htlRaw => ?_
        refine (canonicalizeStruct_ok rest p3.1 w3 e3 p3.2 _ st3.bOk st3.mOk htlRaw).bindRaw
          fun w4 e4 st4 htlCan => ?_
        have hhdCan4 := hhdCan.mono (st3.ext.trans st4.ext)
        exact emit_raw st4.bOk st4.mOk _ (.concat t.size restSz p2.2 p4.2)
          (by flat_wf [hhdCan4.1, htlCan.1]) rfl
          (by flat_eval; rw [hhdCan4.2, htlCan.2]; rfl)
end

/-! ## 5. Soundness of Unary & Binary Operators (`flattenUnop_ok`, `flattenBinop_ok`) -/

private theorem bv_not_ofBool (c : Bool) : ~~~(BitVec.ofBool c) = BitVec.ofBool (!c) := by
  cases c <;> decide

private theorem bv_ule_eq_not_ult {n : Nat} (x y : BitVec n) : x.ule y = !(y.ult x) := by
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : x.toNat ≤ y.toNat
  · have hnot : ¬ (y.toNat < x.toNat) := by omega
    simp [h, hnot]
  · have hlt : y.toNat < x.toNat := by omega
    simp [h, hlt]

private theorem bv_sle_eq_not_slt {n : Nat} (x y : BitVec n) : x.sle y = !(y.slt x) := by
  simp only [BitVec.sle, BitVec.slt]
  by_cases h : x.toInt ≤ y.toInt
  · have hnot : ¬ (y.toInt < x.toInt) := by omega
    simp [h, hnot]
  · have hlt : y.toInt < x.toInt := by omega
    simp [h, hlt]

private theorem bv_if_lt_eq_ofBool_ult {n : Nat} (x y : BitVec n) :
    (if x < y then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool (x.ult y) := by
  have h : x.ult y = decide (x < y) := by rw [BitVec.ult]; simp [BitVec.lt_def]
  rw [h]; by_cases hlt : x < y <;> simp [hlt, BitVec.ofBool]

private theorem bv_if_eq_ofBool {b : Bool} :
    (if b then (1#1 : BitVec 1) else 0#1) = BitVec.ofBool b := by
  cases b <;> rfl

theorem flattenUnop_ok {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (b : FlatBuilder) (s1 : Nat)
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env) :
    ∀ {t1 t : QType} (op : QUnop t1 t) (v1 : t1.interp),
      SlotOk widths env t1 s1 v1 →
      FlatOut widths0 env0 Γm b widths env t (op.interp v1) (flattenUnop op b s1)
  | _, _, .isZero (n := n), v1, hs1 => by
      dsimp only [flattenUnop, QUnop.interp]
      let p1 := b.emit (.const n 0#n)
      refine (emit_raw hb hm 0#n (.const n 0#n) (by flat_wf0) rfl (by simp [evalWordOp])).bind
        fun w1 e1 st1 hz => ?_
      have hs1' := hs1.mono st1.ext
      exact emit_out st1.bOk st1.mOk .bool (BitVec.ofBool (v1 == 0#n)) (.eq n s1 p1.2)
        (by flat_wf [hs1'.1, hz.1]) rfl
        (by flat_eval; rw [hs1'.2, hz.2]; exact bv_if_eq_ofBool)
  | _, _, .not (n := n), v1, hs1 =>
      emit_out hb hm (.bits n) (~~~v1) (.not n s1)
        (by flat_wf [hs1.1]) rfl
        (by flat_eval; rw [hs1.2]; rfl)
  | _, _, .opp (n := n), v1, hs1 => by
      dsimp only [flattenUnop, QUnop.interp]
      let p1 := b.emit (.const n 0#n)
      refine (emit_raw hb hm 0#n (.const n 0#n) (by flat_wf0) rfl (by simp [evalWordOp])).bind
        fun w1 e1 st1 hz => ?_
      have hs1' := hs1.mono st1.ext
      exact emit_out st1.bOk st1.mOk (.bits n) (-v1) (.sub n p1.2 s1)
        (by flat_wf [hz.1, hs1'.1]) rfl
        (by flat_eval; rw [hz.2, hs1'.2]; exact BitVec.zero_sub v1)
  | _, _, .resize false (n := n) (m := m), v1, hs1 =>
      emit_out hb hm (.bits m) (v1.setWidth m) (.zext n m s1)
        (by flat_wf [hs1.1]) rfl
        (by flat_eval; rw [hs1.2])
  | _, _, .resize true (n := n) (m := m), v1, hs1 =>
      emit_out hb hm (.bits m) (v1.signExtend m) (.sext n m s1)
        (by flat_wf [hs1.1]) rfl
        (by flat_eval; rw [hs1.2])
  | _, _, .left (l := l) (r := r), v1, hs1 => by
      dsimp only [flattenUnop, QUnop.interp]
      let s := max l.size r.size
      let p1 := b.emit (.zext l.size s s1)
      let p2 := p1.1.emit (.const 1 0#1)
      refine (emit_raw hb hm ((l.pack v1).setWidth s) (.zext l.size s s1)
        (by flat_wf [hs1.1]) rfl (by flat_eval; rw [hs1.2])).bind
        fun w1 e1 st1 hpad => ?_
      refine (emit_raw st1.bOk st1.mOk 0#1 (.const 1 0#1) (by flat_wf0) rfl rfl).bind
        fun w2 e2 st2 htag => ?_
      have hpad2 := hpad.mono st2.ext
      exact emit_out st2.bOk st2.mOk (.either l r) (Sum.inl v1) (.concat 1 s p2.2 p1.2)
        (by flat_wf [htag.1, hpad2.1]) rfl
        (by flat_eval; rw [htag.2, hpad2.2])
  | _, _, .right (l := l) (r := r), v1, hs1 => by
      dsimp only [flattenUnop, QUnop.interp]
      let s := max l.size r.size
      let p1 := b.emit (.zext r.size s s1)
      let p2 := p1.1.emit (.const 1 1#1)
      refine (emit_raw hb hm ((r.pack v1).setWidth s) (.zext r.size s s1)
        (by flat_wf [hs1.1]) rfl (by flat_eval; rw [hs1.2])).bind
        fun w1 e1 st1 hpad => ?_
      refine (emit_raw st1.bOk st1.mOk 1#1 (.const 1 1#1) (by flat_wf0) rfl rfl).bind
        fun w2 e2 st2 htag => ?_
      have hpad2 := hpad.mono st2.ext
      exact emit_out st2.bOk st2.mOk (.either l r) (Sum.inr v1) (.concat 1 s p2.2 p1.2)
        (by flat_wf [htag.1, hpad2.1]) rfl
        (by flat_eval; rw [htag.2, hpad2.2])
  | _, _, .slice (n := n) start len, v1, hs1 =>
      emit_out hb hm (.bits len) (v1.extractLsb' start len) (.extract n start len s1)
        (by flat_wf [hs1.1]) rfl
        (by flat_eval; rw [hs1.2])

theorem flattenBinop_ok {widths0 widths : Array Nat}
    {env0 env : Array (Σ w : Nat, BitVec w)} {Γm : List MemoSpec}
    (b : FlatBuilder) (s1 s2 : Nat)
    (hb : BuilderOk widths0 env0 b widths env) (hm : MemoOk Γm b widths env) :
    ∀ {t1 t2 t : QType} (op : QBinop t1 t2 t) (v1 : t1.interp) (v2 : t2.interp),
      SlotOk widths env t1 s1 v1 → SlotOk widths env t2 s2 v2 →
      FlatOut widths0 env0 Γm b widths env t (op.interp v1 v2) (flattenBinop op b s1 s2)
  | _, _, _, .add (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 + v2) (.add n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2])
  | _, _, _, .sub (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 - v2) (.sub n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2])
  | _, _, _, .and (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 &&& v2) (.and n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2])
  | _, _, _, .or (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 ||| v2) (.or n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2])
  | _, _, _, .xor (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 ^^^ v2) (.xor n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2])
  | _, _, _, .slu (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 <<< v2.toNat) (.shl n n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; simp)
  | _, _, _, .sru (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1 >>> v2.toNat) (.lshr n n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; simp)
  | _, _, _, .srs (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits n) (v1.sshiftRight v2.toNat) (.ashr n n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; simp [BitVec.sshiftRight'])
  | _, _, _, .mul (n := n) (m := m) (z := z), v1, v2, hs1, hs2 => by
      dsimp only [flattenBinop, QBinop.interp]
      let p1 := b.emit (.zext n z s1)
      let p2 := p1.1.emit (.zext m z s2)
      refine (emit_raw hb hm (v1.setWidth z) (.zext n z s1)
        (by flat_wf [hs1.1]) rfl
        (by flat_eval; rw [hs1.2])).bind fun w1 e1 st1 ha => ?_
      have hs2' := hs2.mono st1.ext
      refine (emit_raw st1.bOk st1.mOk (v2.setWidth z) (.zext m z s2)
        (by flat_wf [hs2'.1]) rfl
        (by flat_eval; rw [hs2'.2])).bind fun w2 e2 st2 hbExt => ?_
      have ha2 := ha.mono st2.ext
      exact emit_out st2.bOk st2.mOk (.bits z) (BitVec.ofNat z (v1.toNat * v2.toNat))
        (.mul z p1.2 p2.2) (by flat_wf [ha2.1, hbExt.1]) rfl
        (by flat_eval; rw [ha2.2, hbExt.2]
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_mod])
  | _, _, _, .eqBits (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm .bool (BitVec.ofBool (v1 == v2)) (.eq n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; exact bv_if_eq_ofBool)
  | _, _, _, .compare false .lt (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm .bool (BitVec.ofBool (v1.ult v2)) (.ult n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; exact bv_if_lt_eq_ofBool_ult v1 v2)
  | _, _, _, .compare false .gt (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm .bool (BitVec.ofBool (v2.ult v1)) (.ult n s2 s1)
        (by flat_wf [hs2.1, hs1.1]) rfl
        (by flat_eval; rw [hs2.2, hs1.2]; exact bv_if_lt_eq_ofBool_ult v2 v1)
  | _, _, _, .compare false .le (n := n), v1, v2, hs1, hs2 => by
      dsimp only [flattenBinop, QBinop.interp]
      let p1 := b.emit (.ult n s2 s1)
      refine (emit_raw hb hm (BitVec.ofBool (v2.ult v1)) (.ult n s2 s1)
        (by flat_wf [hs2.1, hs1.1]) rfl
        (by flat_eval; rw [hs2.2, hs1.2]; exact bv_if_lt_eq_ofBool_ult v2 v1)).bind
        fun w1 e1 st1 hgt => ?_
      exact emit_out st1.bOk st1.mOk .bool (BitVec.ofBool (v1.ule v2)) (.not 1 p1.2)
        (by flat_wf [hgt.1]) rfl
        (by flat_eval; rw [hgt.2]
            exact (bv_not_ofBool _).trans (congrArg BitVec.ofBool (bv_ule_eq_not_ult v1 v2).symm))
  | _, _, _, .compare false .ge (n := n), v1, v2, hs1, hs2 => by
      dsimp only [flattenBinop, QBinop.interp]
      let p1 := b.emit (.ult n s1 s2)
      refine (emit_raw hb hm (BitVec.ofBool (v1.ult v2)) (.ult n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; exact bv_if_lt_eq_ofBool_ult v1 v2)).bind
        fun w1 e1 st1 hlt => ?_
      exact emit_out st1.bOk st1.mOk .bool (BitVec.ofBool (v2.ule v1)) (.not 1 p1.2)
        (by flat_wf [hlt.1]) rfl
        (by flat_eval; rw [hlt.2]
            exact (bv_not_ofBool _).trans (congrArg BitVec.ofBool (bv_ule_eq_not_ult v2 v1).symm))
  | _, _, _, .compare true .lt (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm .bool (BitVec.ofBool (v1.slt v2)) (.slt n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; exact bv_if_eq_ofBool)
  | _, _, _, .compare true .gt (n := n), v1, v2, hs1, hs2 =>
      emit_out hb hm .bool (BitVec.ofBool (v2.slt v1)) (.slt n s2 s1)
        (by flat_wf [hs2.1, hs1.1]) rfl
        (by flat_eval; rw [hs2.2, hs1.2]; exact bv_if_eq_ofBool)
  | _, _, _, .compare true .le (n := n), v1, v2, hs1, hs2 => by
      dsimp only [flattenBinop, QBinop.interp]
      let p1 := b.emit (.slt n s2 s1)
      refine (emit_raw hb hm (BitVec.ofBool (v2.slt v1)) (.slt n s2 s1)
        (by flat_wf [hs2.1, hs1.1]) rfl
        (by flat_eval; rw [hs2.2, hs1.2]; exact bv_if_eq_ofBool)).bind
        fun w1 e1 st1 hgt => ?_
      exact emit_out st1.bOk st1.mOk .bool (BitVec.ofBool (v1.sle v2)) (.not 1 p1.2)
        (by flat_wf [hgt.1]) rfl
        (by flat_eval; rw [hgt.2]
            exact (bv_not_ofBool _).trans (congrArg BitVec.ofBool (bv_sle_eq_not_slt v1 v2).symm))
  | _, _, _, .compare true .ge (n := n), v1, v2, hs1, hs2 => by
      dsimp only [flattenBinop, QBinop.interp]
      let p1 := b.emit (.slt n s1 s2)
      refine (emit_raw hb hm (BitVec.ofBool (v1.slt v2)) (.slt n s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2]; exact bv_if_eq_ofBool)).bind
        fun w1 e1 st1 hlt => ?_
      exact emit_out st1.bOk st1.mOk .bool (BitVec.ofBool (v2.sle v1)) (.not 1 p1.2)
        (by flat_wf [hlt.1]) rfl
        (by flat_eval; rw [hlt.2]
            exact (bv_not_ofBool _).trans (congrArg BitVec.ofBool (bv_sle_eq_not_slt v2 v1).symm))
  | _, _, _, .mkPair (a := a) (b := tb), v1, v2, hs1, hs2 =>
      emit_out hb hm (.pair a tb) (v1, v2) (.concat a.size tb.size s1 s2)
        (by flat_wf [hs1.1, hs2.1]) rfl
        (by flat_eval; rw [hs1.2, hs2.2])
  | _, _, _, .app (n := n) (m := m), v1, v2, hs1, hs2 =>
      emit_out hb hm (.bits (n + m)) ((v2 ++ v1).cast (Nat.add_comm m n))
        (.concat m n s2 s1) (by flat_wf [hs2.1, hs1.1]) (Nat.add_comm n m)
        (by flat_eval; rw [hs2.2, hs1.2]
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_cast]; simp [hi])

/-! ## 6. Soundness of `QPath.get` and `QPath.upd` (`flattenGet_ok`, `flattenUpd_ok`) -/

private theorem bv_beq_ofNat_lt {iw off : Nat} (hlt : off < 2 ^ iw) (i : BitVec iw) :
    (i == BitVec.ofNat iw off) = decide (i.toNat = off) := by
  by_cases heq : i.toNat = off
  · have hbv : i = BitVec.ofNat iw off := by
      apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    rw [hbv]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · have hne : (i == BitVec.ofNat iw off) = false := by
      apply beq_false_of_ne; intro hbv; apply heq
      have := congrArg BitVec.toNat hbv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using this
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
      have hget : (if off ≤ iVal.toNat then QVec.nil.getD elemTy.default (iVal.toNat - off)
          else elemTy.default) = elemTy.default := by split <;> rfl
      rw [hget]
      exact emit_out hb hm elemTy elemTy.default
        (.const elemTy.size (elemTy.pack elemTy.default)) (by flat_wf0) rfl
        (by simp [evalWordOp])
  | n + 1, off, b, widths, env, arrSlot, .cons hd tl, hb, hm, hiOk, harrOk => by
      dsimp only [flattenArrayGet]
      let p1 := b.emit (.extract (elemTy.size * (n + 1)) 0 elemTy.size arrSlot)
      let p2 := p1.1.emit (.extract (elemTy.size * (n + 1)) elemTy.size (elemTy.size * n) arrSlot)
      let p3 :=
        flattenArrayGet elemTy.size iw (elemTy.pack elemTy.default) iSlot n (off + 1) p2.1 p2.2
      refine (emit_out hb hm elemTy hd (.extract (elemTy.size * (n + 1)) 0 elemTy.size arrSlot)
        (by flat_wf [harrOk.1]) rfl
        (by flat_eval; rw [harrOk.2]; exact bv_extract_lo _ _)).bind fun w1 e1 s1 hhdOk => ?_
      have harrOk1 := harrOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk (.array elemTy n) tl
        (.extract (elemTy.size * (n + 1)) elemTy.size (elemTy.size * n) arrSlot)
        (by flat_wf [harrOk1.1]) rfl
        (by flat_eval; rw [harrOk1.2]; exact bv_extract_hi _ _)).bind fun w2 e2 s2 htlOk => ?_
      have hiOk2 := hiOk.mono (s1.ext.trans s2.ext)
      refine (flattenArrayGet_ok elemTy iw iSlot iVal n (off + 1) p2.1 w2 e2 p2.2 tl
        s2.bOk s2.mOk hiOk2 htlOk).bind fun w3 e3 s3 hrestOk => ?_
      by_cases hpow : off < 2 ^ iw
      · simp only [hpow, ↓reduceIte]
        let p4 := p3.1.emit (.const iw (BitVec.ofNat iw off))
        let p5 := p4.1.emit (.eq iw iSlot p4.2)
        refine (emit_raw s3.bOk s3.mOk (BitVec.ofNat iw off)
          (.const iw (BitVec.ofNat iw off)) (by flat_wf0) rfl (by simp [evalWordOp])).bind
          fun w4 e4 s4 hk => ?_
        have hiOk4 := hiOk2.mono (s3.ext.trans s4.ext)
        refine (emit_raw s4.bOk s4.mOk (if iVal == BitVec.ofNat iw off then 1#1 else 0#1)
          (.eq iw iSlot p4.2) (by flat_wf [hiOk4.1, hk.1]) rfl
          (by flat_eval; rw [hiOk4.2, hk.2])).bind fun w5 e5 s5 heq => ?_
        have hhdOk5 := hhdOk.mono ((s2.ext.trans s3.ext).trans (s4.ext.trans s5.ext))
        have hrestOk5 := hrestOk.mono (s4.ext.trans s5.ext)
        exact emit_out s5.bOk s5.mOk elemTy
          (if off ≤ iVal.toNat then (QVec.cons hd tl).getD elemTy.default (iVal.toNat - off)
           else elemTy.default)
          (.ite elemTy.size p5.2 p1.2 p3.2)
          (by flat_wf [heq.1, hhdOk5.1, hrestOk5.1]) rfl
          (by
            flat_eval
            rw [heq.2, hhdOk5.2, hrestOk5.2, bv_beq_ofNat_lt hpow]
            by_cases heqOff : iVal.toNat = off
            · simp [heqOff]
            · simp only [heqOff, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hne1 : ((0#1 : BitVec 1) == 1#1) = false := rfl
              rw [hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hle : off ≤ iVal.toNat
              · have hle1 : off + 1 ≤ iVal.toNat := by omega
                have hsub : iVal.toNat - off = (iVal.toNat - (off + 1)) + 1 := by omega
                simp [hle, hle1, hsub]
              · have hnot1 : ¬ (off + 1 ≤ iVal.toNat) := by omega
                simp [hle, hnot1])
      · simp only [hpow, ↓reduceIte]
        have hiLt : iVal.toNat < off := Nat.lt_of_lt_of_le iVal.isLt (Nat.le_of_not_lt hpow)
        have hnot0 : ¬ (off ≤ iVal.toNat) := by omega
        have hnot1 : ¬ (off + 1 ≤ iVal.toNat) := by omega
        simp only [hnot0, hnot1, ↓reduceIte] at hrestOk ⊢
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
  | .pairL p' rhs, t, b, widths, env, rSlot, idxSlot, (ra, _), idxVal, hb, hm, hrOk, hidxOk => by
      dsimp only [flattenGet, QPath.get]
      let p1 := b.emit (.extract ((p'.plug t).size + rhs.size) rhs.size (p'.plug t).size rSlot)
      refine (emit_out hb hm (p'.plug t) ra
        (.extract ((p'.plug t).size + rhs.size) rhs.size (p'.plug t).size rSlot)
        (by flat_wf [hrOk.1]) rfl
        (by flat_eval; rw [hrOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 haOk => ?_
      exact flattenGet_ok p' t p1.1 w1 e1 p1.2 idxSlot ra idxVal
        s1.bOk s1.mOk haOk (hidxOk.mono s1.ext)
  | .pairR lhs p', t, b, widths, env, rSlot, idxSlot, (_, rb), idxVal, hb, hm, hrOk, hidxOk => by
      dsimp only [flattenGet, QPath.get]
      let p1 := b.emit (.extract (lhs.size + (p'.plug t).size) 0 (p'.plug t).size rSlot)
      refine (emit_out hb hm (p'.plug t) rb
        (.extract (lhs.size + (p'.plug t).size) 0 (p'.plug t).size rSlot)
        (by flat_wf [hrOk.1]) rfl
        (by flat_eval; rw [hrOk.2]; exact bv_extract_lo _ _)).bind fun w1 e1 s1 hbOk => ?_
      exact flattenGet_ok p' t p1.1 w1 e1 p1.2 idxSlot rb idxVal
        s1.bOk s1.mOk hbOk (hidxOk.mono s1.ext)
  | .struct _ l fn p' r, t, b, widths, env, rSlot, idxSlot, rVal, idxVal, hb, hm, hrOk, hidxOk => by
      dsimp only [flattenGet, QPath.get]
      let inner := p'.plug t
      let totSz := QType.sizeStruct (l ++ (fn, inner) :: r)
      let p1 := b.emit (.extract totSz (QType.sizeStruct r) inner.size rSlot)
      refine (emit_out hb hm inner (QType.structGetAt l rVal)
        (.extract totSz (QType.sizeStruct r) inner.size rSlot)
        (by flat_wf [hrOk.1]) rfl
        (by flat_eval; rw [hrOk.2]; exact packStruct_extract_field l fn inner r rVal)).bind
        fun w1 e1 s1 hfldOk => ?_
      exact flattenGet_ok p' t p1.1 w1 e1 p1.2 idxSlot
        (QType.structGetAt l rVal) idxVal s1.bOk s1.mOk hfldOk (hidxOk.mono s1.ext)
  | .array len p' iw, t, b, widths, env, rSlot, idxSlot, arr, (iVal, subIdx),
      hb, hm, hrOk, hidxOk => by
      dsimp only [flattenGet, QPath.get]
      let elemTy := p'.plug t
      let subSz := p'.indices.size
      let p1 := b.emit (.extract (iw + subSz) subSz iw idxSlot)
      let p2 := p1.1.emit (.extract (iw + subSz) 0 subSz idxSlot)
      let p3 :=
        flattenArrayGet elemTy.size iw (elemTy.pack elemTy.default) p1.2 len 0 p2.1 rSlot
      refine (emit_out hb hm (.bits iw) iVal (.extract (iw + subSz) subSz iw idxSlot)
        (by flat_wf [hidxOk.1]) rfl
        (by flat_eval; rw [hidxOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 hiOk => ?_
      have hidxOk1 := hidxOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk p'.indices subIdx (.extract (iw + subSz) 0 subSz idxSlot)
        (by flat_wf [hidxOk1.1]) rfl
        (by flat_eval; rw [hidxOk1.2]; exact bv_extract_lo _ _)).bind fun w2 e2 s2 hsubOk => ?_
      have hArrGet := flattenArrayGet_ok elemTy iw p1.2 iVal len 0 p2.1 w2 e2 rSlot arr
        s2.bOk s2.mOk (hiOk.mono s2.ext) (hrOk.mono (s1.ext.trans s2.ext))
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hArrGet
      refine hArrGet.bind fun w3 e3 s3 helemOk => ?_
      exact flattenGet_ok p' t p3.1 w3 e3 p3.2 p2.2
        (arr.getD elemTy.default iVal.toNat) subIdx s3.bOk s3.mOk helemOk (hsubOk.mono s3.ext)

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
  | [], b, widths, env, sSlot, (vf, vr), hextBase, hb, hm, hsOk => by
      dsimp only [flattenStructUpd, QType.structUpdAt]
      let rSz := QType.sizeStruct r
      let p1 := b.emit (.extract (innerTy.size + rSz) rSz innerTy.size sSlot)
      let p2 := p1.1.emit (.extract (innerTy.size + rSz) 0 rSz sSlot)
      let p3 := updInner p2.1 p1.2
      refine (emit_out hb hm innerTy vf (.extract (innerTy.size + rSz) rSz innerTy.size sSlot)
        (by flat_wf [hsOk.1]) rfl
        (by flat_eval; rw [hsOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 hvfOk => ?_
      have hsOk1 := hsOk.mono s1.ext
      refine (emit_raw s1.bOk s1.mOk (QType.packStruct r vr)
        (.extract (innerTy.size + rSz) 0 rSz sSlot)
        (by flat_wf [hsOk1.1]) rfl
        (by flat_eval; rw [hsOk1.2]; exact bv_extract_lo _ _)).bind fun w2 e2 s2 hvrRaw => ?_
      refine (hInner p2.1 w2 e2 p1.2 vf (hextBase.trans (s1.ext.trans s2.ext))
        s2.bOk s2.mOk (hvfOk.mono s2.ext)).bind fun w3 e3 s3 hnewVf => ?_
      have hvrRaw3 := hvrRaw.mono s3.ext
      exact emit_out s3.bOk s3.mOk (.struct sn ((fn, innerTy) :: r)) (updSem vf, vr)
        (.concat innerTy.size rSz p3.2 p2.2)
        (by flat_wf [hnewVf.1, hvrRaw3.1]) rfl
        (by flat_eval; rw [hnewVf.2, hvrRaw3.2])
  | (n0, t0) :: l', b, widths, env, sSlot, (v0, vrest), hextBase, hb, hm, hsOk => by
      dsimp only [flattenStructUpd, QType.structUpdAt]
      let tailSz := QType.sizeStruct (l' ++ (fn, innerTy) :: r)
      let p1 := b.emit (.extract (t0.size + tailSz) tailSz t0.size sSlot)
      let p2 := p1.1.emit (.extract (t0.size + tailSz) 0 tailSz sSlot)
      let p3 := flattenStructUpd fn innerTy r updInner l' p2.1 p2.2
      refine (emit_out hb hm t0 v0 (.extract (t0.size + tailSz) tailSz t0.size sSlot)
        (by flat_wf [hsOk.1]) rfl
        (by flat_eval; rw [hsOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 hv0Ok => ?_
      have hsOk1 := hsOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk (.struct sn (l' ++ (fn, innerTy) :: r)) vrest
        (.extract (t0.size + tailSz) 0 tailSz sSlot)
        (by flat_wf [hsOk1.1]) rfl
        (by flat_eval; rw [hsOk1.2]; exact bv_extract_lo _ _)).bind fun w2 e2 s2 htlOk => ?_
      refine (flattenStructUpd_ok sn fn innerTy r updSem updInner hInner l' p2.1 w2 e2 p2.2 vrest
        (hextBase.trans (s1.ext.trans s2.ext)) s2.bOk s2.mOk htlOk).bind
        fun w3 e3 s3 hnewTl => ?_
      have hv0Ok3 := hv0Ok.mono (s2.ext.trans s3.ext)
      exact emit_out s3.bOk s3.mOk (.struct sn ((n0, t0) :: l' ++ (fn, innerTy) :: r))
        (v0, QType.structUpdAt l' vrest updSem) (.concat t0.size tailSz p1.2 p3.2)
        (by flat_wf [hv0Ok3.1, hnewTl.1]) rfl
        (by flat_eval; rw [hv0Ok3.2, hnewTl.2])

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
    (hiOk2 : SlotOk w2 e2 (.bits iw) iSlot iVal) (hhdOk2 : SlotOk w2 e2 elemTy hdSlot hd) :
    FlatOut widths0 env0 Γm b2 w2 e2 elemTy (if iVal.toNat = off then updSem hd else hd)
      (if off < 2 ^ iw then
         let (ba, candHd) := updElem b2 hdSlot
         let (bb, kSlot) := ba.emit (.const iw (BitVec.ofNat iw off))
         let (bc, eqSlot) := bb.emit (.eq iw iSlot kSlot)
         bc.emit (.ite elemTy.size eqSlot candHd hdSlot)
       else
         (b2, hdSlot)) := by
  by_cases hpow : off < 2 ^ iw
  · simp only [hpow, ↓reduceIte]
    let pa := updElem b2 hdSlot
    let pb := pa.1.emit (.const iw (BitVec.ofNat iw off))
    let pc := pb.1.emit (.eq iw iSlot pb.2)
    refine (hElem b2 w2 e2 hdSlot hd hextBase2 hb2 hm2 hhdOk2).bind fun wa ea sa hcand => ?_
    refine (emit_raw sa.bOk sa.mOk (BitVec.ofNat iw off)
      (.const iw (BitVec.ofNat iw off)) (by flat_wf0) rfl (by simp [evalWordOp])).bind
      fun wb eb sb hk => ?_
    have hiOkb := hiOk2.mono (sa.ext.trans sb.ext)
    refine (emit_raw sb.bOk sb.mOk (if iVal == BitVec.ofNat iw off then 1#1 else 0#1)
      (.eq iw iSlot pb.2) (by flat_wf [hiOkb.1, hk.1]) rfl
      (by flat_eval; rw [hiOkb.2, hk.2])).bind fun wc ec sc heq => ?_
    have hcandc := hcand.mono (sb.ext.trans sc.ext)
    have hhdOkc := hhdOk2.mono ((sa.ext.trans sb.ext).trans sc.ext)
    exact emit_out sc.bOk sc.mOk elemTy (if iVal.toNat = off then updSem hd else hd)
      (.ite elemTy.size pc.2 pa.2 hdSlot)
      (by flat_wf [heq.1, hcandc.1, hhdOkc.1]) rfl
      (by
        flat_eval
        rw [heq.2, hcandc.2, hhdOkc.2, bv_beq_ofNat_lt hpow]
        by_cases heqOff : iVal.toNat = off <;> simp [heqOff])
  · simp only [hpow, ↓reduceIte]
    have hne : iVal.toNat ≠ off := by have := iVal.isLt; omega
    simp only [hne, ↓reduceIte]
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
      have hmod : (if off ≤ iVal.toNat then QVec.nil.modify (iVal.toNat - off) updSem
          else QVec.nil) = QVec.nil := by split <;> rfl
      rw [hmod]
      exact emit_out hb hm (.array elemTy 0) .nil (.const 0 0#0)
        (by flat_wf0) (Nat.mul_zero elemTy.size)
        (by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [qsize_array, Nat.mul_zero] at hi; omega)
  | n + 1, off, b, widths, env, arrSlot, .cons hd tl, hextBase, hb, hm, hiOk, harrOk => by
      dsimp only [flattenArrayUpdWith]
      let p1 := b.emit (.extract (elemTy.size * (n + 1)) 0 elemTy.size arrSlot)
      let p2 := p1.1.emit (.extract (elemTy.size * (n + 1)) elemTy.size (elemTy.size * n) arrSlot)
      let p3 : FlatBuilder × Nat :=
        if off < 2 ^ iw then
          let (ba, candHd) := updElem p2.1 p1.2
          let (bb, kSlot) := ba.emit (.const iw (BitVec.ofNat iw off))
          let (bc, eqSlot) := bb.emit (.eq iw iSlot kSlot)
          bc.emit (.ite elemTy.size eqSlot candHd p1.2)
        else
          (p2.1, p1.2)
      let p4 := flattenArrayUpdWith elemTy.size iw iSlot updElem n (off + 1) p3.1 p2.2
      refine (emit_out hb hm elemTy hd (.extract (elemTy.size * (n + 1)) 0 elemTy.size arrSlot)
        (by flat_wf [harrOk.1]) rfl
        (by flat_eval; rw [harrOk.2]; exact bv_extract_lo _ _)).bind fun w1 e1 s1 hhdOk => ?_
      have harrOk1 := harrOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk (.array elemTy n) tl
        (.extract (elemTy.size * (n + 1)) elemTy.size (elemTy.size * n) arrSlot)
        (by flat_wf [harrOk1.1]) rfl
        (by flat_eval; rw [harrOk1.2]; exact bv_extract_hi _ _)).bind fun w2 e2 s2 htlOk => ?_
      have hiOk2 := hiOk.mono (s1.ext.trans s2.ext)
      refine (flattenArrayUpdHead_ok elemTy iw off iSlot p1.2 iVal hd updSem updElem hElem
        p2.1 (hextBase.trans (s1.ext.trans s2.ext)) s2.bOk s2.mOk hiOk2 (hhdOk.mono s2.ext)).bind
        fun w3 e3 s3 hnewHd => ?_
      refine (flattenArrayUpdWith_ok elemTy iw iSlot iVal updSem updElem hElem n (off + 1)
        p3.1 w3 e3 p2.2 tl ((hextBase.trans (s1.ext.trans s2.ext)).trans s3.ext)
        s3.bOk s3.mOk (hiOk2.mono s3.ext) (htlOk.mono s3.ext)).bind fun w4 e4 s4 hnewTl => ?_
      have hnewHd4 := hnewHd.mono s4.ext
      have htargetEq :
          QVec.cons (if iVal.toNat = off then updSem hd else hd)
            (if off + 1 ≤ iVal.toNat then tl.modify (iVal.toNat - (off + 1)) updSem else tl) =
          (if off ≤ iVal.toNat then (QVec.cons hd tl).modify (iVal.toNat - off) updSem
           else QVec.cons hd tl) := by
        by_cases heq : iVal.toNat = off
        · simp only [heq, show ¬ (off + 1 ≤ off) by omega, Nat.le_refl, Nat.sub_self,
            ↓reduceIte, QVec.modify]
        · by_cases hle : off ≤ iVal.toNat
          · have hle1 : off + 1 ≤ iVal.toNat := by omega
            have hsub : iVal.toNat - off = (iVal.toNat - (off + 1)) + 1 := by omega
            simp only [heq, hle, hle1, hsub, ↓reduceIte, QVec.modify]
          · have hnot1 : ¬ (off + 1 ≤ iVal.toNat) := by omega
            simp only [heq, hle, hnot1, ↓reduceIte]
      exact emit_out s4.bOk s4.mOk (.array elemTy (n + 1))
        (if off ≤ iVal.toNat then (QVec.cons hd tl).modify (iVal.toNat - off) updSem
         else QVec.cons hd tl)
        (.concat (elemTy.size * n) elemTy.size p4.2 p3.2)
        (by flat_wf [hnewTl.1, hnewHd4.1]) (Nat.mul_succ elemTy.size n)
        (by rw [← htargetEq]; flat_eval; rw [hnewTl.2, hnewHd4.2]; exact BitVec.setWidth_eq _)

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
  | .pairL p' rhs, t, b, widths, env, sSlot, idxSlot, vSlot, (sa, sb), idxVal, vVal,
      hb, hm, hsOk, hidxOk, hvOk => by
      dsimp only [flattenUpd, QPath.upd]
      let lSz := (p'.plug t).size
      let p1 := b.emit (.extract (lSz + rhs.size) rhs.size lSz sSlot)
      let p2 := p1.1.emit (.extract (lSz + rhs.size) 0 rhs.size sSlot)
      let p3 := flattenUpd p' t p2.1 p1.2 idxSlot vSlot
      refine (emit_out hb hm (p'.plug t) sa (.extract (lSz + rhs.size) rhs.size lSz sSlot)
        (by flat_wf [hsOk.1]) rfl
        (by flat_eval; rw [hsOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 haOk => ?_
      have hsOk1 := hsOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk rhs sb (.extract (lSz + rhs.size) 0 rhs.size sSlot)
        (by flat_wf [hsOk1.1]) rfl
        (by flat_eval; rw [hsOk1.2]; exact bv_extract_lo _ _)).bind fun w2 e2 s2 hbOk => ?_
      refine (flattenUpd_ok p' t p2.1 w2 e2 p1.2 idxSlot vSlot sa idxVal vVal
        s2.bOk s2.mOk (haOk.mono s2.ext) (hidxOk.mono (s1.ext.trans s2.ext))
        (hvOk.mono (s1.ext.trans s2.ext))).bind fun w3 e3 s3 haNew => ?_
      have hbOk3 := hbOk.mono s3.ext
      exact emit_out s3.bOk s3.mOk (.pair (p'.plug t) rhs) (p'.upd sa idxVal (fun _ => vVal), sb)
        (.concat lSz rhs.size p3.2 p2.2) (by flat_wf [haNew.1, hbOk3.1]) rfl
        (by flat_eval; rw [haNew.2, hbOk3.2])
  | .pairR lhs p', t, b, widths, env, sSlot, idxSlot, vSlot, (sa, sb), idxVal, vVal,
      hb, hm, hsOk, hidxOk, hvOk => by
      dsimp only [flattenUpd, QPath.upd]
      let rSz := (p'.plug t).size
      let p1 := b.emit (.extract (lhs.size + rSz) rSz lhs.size sSlot)
      let p2 := p1.1.emit (.extract (lhs.size + rSz) 0 rSz sSlot)
      let p3 := flattenUpd p' t p2.1 p2.2 idxSlot vSlot
      refine (emit_out hb hm lhs sa (.extract (lhs.size + rSz) rSz lhs.size sSlot)
        (by flat_wf [hsOk.1]) rfl
        (by flat_eval; rw [hsOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 haOk => ?_
      have hsOk1 := hsOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk (p'.plug t) sb (.extract (lhs.size + rSz) 0 rSz sSlot)
        (by flat_wf [hsOk1.1]) rfl
        (by flat_eval; rw [hsOk1.2]; exact bv_extract_lo _ _)).bind fun w2 e2 s2 hbOk => ?_
      refine (flattenUpd_ok p' t p2.1 w2 e2 p2.2 idxSlot vSlot sb idxVal vVal
        s2.bOk s2.mOk hbOk (hidxOk.mono (s1.ext.trans s2.ext))
        (hvOk.mono (s1.ext.trans s2.ext))).bind fun w3 e3 s3 hbNew => ?_
      have haOk3 := haOk.mono (s2.ext.trans s3.ext)
      exact emit_out s3.bOk s3.mOk (.pair lhs (p'.plug t)) (sa, p'.upd sb idxVal (fun _ => vVal))
        (.concat lhs.size rSz p1.2 p3.2) (by flat_wf [haOk3.1, hbNew.1]) rfl
        (by flat_eval; rw [haOk3.2, hbNew.2])
  | .struct sn l fn p' r, t, b, widths, env, sSlot, idxSlot, vSlot, sVal, idxVal, vVal,
      hb, hm, hsOk, hidxOk, hvOk =>
      flattenStructUpd_ok sn fn (p'.plug t) r
        (fun u => p'.upd u idxVal (fun _ => vVal))
        (fun bIn fldSlot => flattenUpd p' t bIn fldSlot idxSlot vSlot)
        (fun bIn wIn eIn fldSlot fldVal hextIn hbIn hmIn hfldOk =>
          flattenUpd_ok p' t bIn wIn eIn fldSlot idxSlot vSlot fldVal idxVal vVal
            hbIn hmIn hfldOk (hidxOk.mono hextIn) (hvOk.mono hextIn))
        l b widths env sSlot sVal (EnvExt.refl hb.szE) hb hm hsOk
  | .array len p' iw, t, b, widths, env, sSlot, idxSlot, vSlot, arr, (iVal, subIdx), vVal,
      hb, hm, hsOk, hidxOk, hvOk => by
      dsimp only [flattenUpd, QPath.upd]
      let elemTy := p'.plug t
      let subSz := p'.indices.size
      let p1 := b.emit (.extract (iw + subSz) subSz iw idxSlot)
      let p2 := p1.1.emit (.extract (iw + subSz) 0 subSz idxSlot)
      refine (emit_out hb hm (.bits iw) iVal (.extract (iw + subSz) subSz iw idxSlot)
        (by flat_wf [hidxOk.1]) rfl
        (by flat_eval; rw [hidxOk.2]; exact bv_extract_hi _ _)).bind fun w1 e1 s1 hiOk => ?_
      have hidxOk1 := hidxOk.mono s1.ext
      refine (emit_out s1.bOk s1.mOk p'.indices subIdx (.extract (iw + subSz) 0 subSz idxSlot)
        (by flat_wf [hidxOk1.1]) rfl
        (by flat_eval; rw [hidxOk1.2]; exact bv_extract_lo _ _)).bind fun w2 e2 s2 hsubOk => ?_
      have hvOk2 := hvOk.mono (s1.ext.trans s2.ext)
      have hArrUpd := flattenArrayUpdWith_ok elemTy iw p1.2 iVal
        (fun u => p'.upd u subIdx (fun _ => vVal))
        (fun bIn elemSlot => flattenUpd p' t bIn elemSlot p2.2 vSlot)
        (fun bIn wIn eIn eSlot eVal hextIn hbIn hmIn heOk =>
          flattenUpd_ok p' t bIn wIn eIn eSlot p2.2 vSlot eVal subIdx vVal
            hbIn hmIn heOk (hsubOk.mono hextIn) (hvOk2.mono hextIn))
        len 0 p2.1 w2 e2 sSlot arr (EnvExt.refl s2.bOk.szE) s2.bOk s2.mOk
        (hiOk.mono s2.ext) (hsOk.mono (s1.ext.trans s2.ext))
      dsimp +zetaDelta only [QPath.plug, QPath.indices] at hArrUpd ⊢
      simpa only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] using hArrUpd

/-! ## 7. Relational PHOAS Parametricity Induction (`QExprRel`, `QEExprRel`, `QFnsRel`) -/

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
  | @const tc c =>
      exact emit_out hb hm tc c (.const tc.size (tc.pack c)) (by flat_wf0) rfl
        (by simp [evalWordOp])
  | var hmem =>
      exact ⟨widths, env, FlatStep.refl hb hm, hΓv _ hmem⟩
  | @get tg p r1 r2 i1 i2 _ _ ihr ihi =>
      dsimp only [flattenExpr, QExpr.interp]
      let p1 := flattenExpr r2 b
      let p2 := flattenExpr i2 p1.1
      refine (ihr b widths env hb hm hΓv).bind fun w1 e1' s1 hrOk => ?_
      refine (ihi p1.1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)).bind fun w2 e2' s2 hiOk => ?_
      exact flattenGet_ok p tg p2.1 w2 e2' p1.2 p2.2 r1.interp i1.interp
        s2.bOk s2.mOk (hrOk.mono s2.ext) hiOk
  | @unop _ _ op e1a e2a _ ihe =>
      dsimp only [flattenExpr, QExpr.interp]
      let p1 := flattenExpr e2a b
      refine (ihe b widths env hb hm hΓv).bind fun w1 e1' s1 heOk => ?_
      exact flattenUnop_ok p1.1 p1.2 s1.bOk s1.mOk op e1a.interp heOk
  | @binop _ _ _ op a1 a2 b1Expr b2Expr _ _ iha ihb =>
      dsimp only [flattenExpr, QExpr.interp]
      let p1 := flattenExpr a2 b
      let p2 := flattenExpr b2Expr p1.1
      refine (iha b widths env hb hm hΓv).bind fun w1 e1' s1 haOk => ?_
      refine (ihb p1.1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)).bind fun w2 e2' s2 hbOk => ?_
      exact flattenBinop_ok p2.1 p1.2 p2.2 s2.bOk s2.mOk op a1.interp b1Expr.interp
        (haOk.mono s2.ext) hbOk
  | @ite ti c1 c2 a1 a2 b1Expr b2Expr _ _ _ ihc iha ihb =>
      dsimp only [flattenExpr, QExpr.interp]
      let p1 := flattenExpr c2 b
      let p2 := flattenExpr a2 p1.1
      let p3 := flattenExpr b2Expr p2.1
      refine (ihc b widths env hb hm hΓv).bind fun w1 e1' s1 hcOk => ?_
      refine (iha p1.1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)).bind fun w2 e2' s2 haOk => ?_
      refine (ihb p2.1 w2 e2' s2.bOk s2.mOk (hΓv.mono (s1.ext.trans s2.ext))).bind
        fun w3 e3' s3 hbOk => ?_
      have hcOk3 := hcOk.mono (s2.ext.trans s3.ext)
      have haOk3 := haOk.mono s3.ext
      exact emit_out s3.bOk s3.mOk ti (if c1.interp != 0#1 then a1.interp else b1Expr.interp)
        (.ite ti.size p1.2 p2.2 p3.2)
        (by flat_wf [hcOk3.1, haOk3.1, hbOk.1]) rfl
        (by flat_eval; rw [hcOk3.2, haOk3.2, hbOk.2, bv1_beq_one_iff_ne_zero]; split <;> rfl)
  | @call _ _ _ _ arg1 arg2 hf _ ihe =>
      dsimp only [flattenExpr, QExpr.interp]
      let p1 := flattenExpr arg2 b
      refine (ihe b widths env hb hm hΓv).bind fun w1 e1' s1 hargOk => ?_
      exact hΓf _ hf Γm (fun _ h => h) p1.1 w1 e1' p1.2 arg1.interp s1.bOk s1.mOk hargOk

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
  | ret he =>
      exact flattenExpr_ok he hΓf b widths env hb hm hΓv
  | @letE Γv' _ _ _ _ a1 a2 _ _ ha _ ihb =>
      dsimp only [flattenEExpr, QEExpr.interp]
      let p1 := flattenExpr a2 b
      refine (flattenExpr_ok ha hΓf b widths env hb hm hΓv).bind fun w1 e1' s1 haOk => ?_
      have hΓv1 : VarCtxOk w1 e1' (⟨_, (a1.interp, p1.2)⟩ :: Γv') := fun p hp => by
        cases hp with | head => exact haOk | tail _ hp' => exact (hΓv p hp').mono s1.ext
      exact ihb a1.interp p1.2 hΓf p1.1 w1 e1' s1.bOk s1.mOk hΓv1
  | @bind Γv' _ _ _ _ a1 a2 _ _ _ _ iha ihb =>
      dsimp only [flattenEExpr, QEExpr.interp]
      let p1 := flattenEExpr a2 b
      refine (iha hΓf b widths env hb hm hΓv).bind fun w1 e1' s1 haOk => ?_
      have hΓv1 : VarCtxOk w1 e1' (⟨_, (a1.interp, p1.2)⟩ :: Γv') := fun p hp => by
        cases hp with | head => exact haOk | tail _ hp' => exact (hΓv p hp').mono s1.ext
      exact ihb a1.interp p1.2 hΓf p1.1 w1 e1' s1.bOk s1.mOk hΓv1
  | @ite _ _ ti c1 c2 a1 a2 b1Expr b2Expr hc _ _ iha ihb =>
      dsimp only [flattenEExpr, QEExpr.interp]
      let p1 := flattenExpr c2 b
      let p2 := flattenEExpr a2 p1.1
      let p3 := flattenEExpr b2Expr p2.1
      refine (flattenExpr_ok hc hΓf b widths env hb hm hΓv).bind fun w1 e1' s1 hcOk => ?_
      refine (iha hΓf p1.1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)).bind fun w2 e2' s2 haOk => ?_
      refine (ihb hΓf p2.1 w2 e2' s2.bOk s2.mOk (hΓv.mono (s1.ext.trans s2.ext))).bind
        fun w3 e3' s3 hbOk => ?_
      have hcOk3 := hcOk.mono (s2.ext.trans s3.ext)
      have haOk3 := haOk.mono s3.ext
      exact emit_out s3.bOk s3.mOk ti (if c1.interp != 0#1 then a1.interp else b1Expr.interp)
        (.ite ti.size p1.2 p2.2 p3.2)
        (by flat_wf [hcOk3.1, haOk3.1, hbOk.1]) rfl
        (by flat_eval; rw [hcOk3.2, haOk3.2, hbOk.2, bv1_beq_one_iff_ne_zero]; split <;> rfl)
  | @case Γv' _ l r tc s1Expr s2Expr onL1 onL2 onR1 onR2 hs _ _ ihL ihR =>
      dsimp only [flattenEExpr, QEExpr.interp]
      let s := max l.size r.size
      let scrutBv : BitVec (1 + s) := (QType.either l r).pack s1Expr.interp
      let p1 := flattenExpr s2Expr b
      let p2 := p1.1.emit (.extract (1 + s) s 1 p1.2)
      let p3 := p2.1.emit (.extract (1 + s) 0 l.size p1.2)
      let p4 := canonicalizeSlot l p3.1 p3.2
      let p5 := p4.1.emit (.extract (1 + s) 0 r.size p1.2)
      let p6 := canonicalizeSlot r p5.1 p5.2
      let p7 := flattenEExpr (onL2 p4.2) p6.1
      let p8 := flattenEExpr (onR2 p6.2) p7.1
      refine (flattenExpr_ok hs hΓf b widths env hb hm hΓv).bind fun w1 e1' s1 hsOk => ?_
      have hsRaw : RawSlotOk w1 e1' (1 + s) p1.2 scrutBv := hsOk
      refine (emit_raw s1.bOk s1.mOk (scrutBv.extractLsb' s 1)
        (.extract (1 + s) s 1 p1.2) (by flat_wf [hsRaw.1]) rfl
        (by flat_eval; rw [hsRaw.2])).bind fun w2 e2' s2 htag => ?_
      have hsRaw2 := hsRaw.mono s2.ext
      refine (emit_raw s2.bOk s2.mOk (scrutBv.extractLsb' 0 l.size)
        (.extract (1 + s) 0 l.size p1.2) (by flat_wf [hsRaw2.1]) rfl
        (by flat_eval; rw [hsRaw2.2])).bind fun w3 e3' s3 hlRaw => ?_
      refine (canonicalizeSlot_ok l p3.1 w3 e3' p3.2 _ s3.bOk s3.mOk hlRaw).bind
        fun w4 e4' s4 hlSlotOk => ?_
      have hsRaw4 := hsRaw.mono ((s2.ext.trans s3.ext).trans s4.ext)
      refine (emit_raw s4.bOk s4.mOk (scrutBv.extractLsb' 0 r.size)
        (.extract (1 + s) 0 r.size p1.2) (by flat_wf [hsRaw4.1]) rfl
        (by flat_eval; rw [hsRaw4.2])).bind fun w5 e5' s5 hrRaw => ?_
      refine (canonicalizeSlot_ok r p5.1 w5 e5' p5.2 _ s5.bOk s5.mOk hrRaw).bind
        fun w6 e6' s6 hrSlotOk => ?_
      let lVal : l.interp := l.unpack (scrutBv.extractLsb' 0 l.size)
      let rVal : r.interp := r.unpack (scrutBv.extractLsb' 0 r.size)
      have ext_1_6 := (((s2.ext.trans s3.ext).trans s4.ext).trans s5.ext).trans s6.ext
      have hΓvL : VarCtxOk w6 e6' (⟨l, (lVal, p4.2)⟩ :: Γv') := fun p hp => by
        cases hp with
        | head => exact hlSlotOk.mono (s5.ext.trans s6.ext)
        | tail _ hp' => exact (hΓv p hp').mono (s1.ext.trans ext_1_6)
      refine (ihL lVal p4.2 hΓf p6.1 w6 e6' s6.bOk s6.mOk hΓvL).bind fun w7 e7' s7 hlResOk => ?_
      have hΓvR : VarCtxOk w7 e7' (⟨r, (rVal, p6.2)⟩ :: Γv') := fun p hp => by
        cases hp with
        | head => exact hrSlotOk.mono s7.ext
        | tail _ hp' => exact (hΓv p hp').mono ((s1.ext.trans ext_1_6).trans s7.ext)
      refine (ihR rVal p6.2 hΓf p7.1 w7 e7' s7.bOk s7.mOk hΓvR).bind fun w8 e8' s8 hrResOk => ?_
      have ext_2_8 :=
        ((((s3.ext.trans s4.ext).trans s5.ext).trans s6.ext).trans s7.ext).trans s8.ext
      have htag8 := htag.mono ext_2_8
      have hlResOk8 := hlResOk.mono s8.ext
      exact emit_out s8.bOk s8.mOk tc (QEExpr.case s1Expr onL1 onR1).interp
        (.ite tc.size p2.2 p8.2 p7.2)
        (by flat_wf [htag8.1, hrResOk.1, hlResOk8.1]) rfl
        (by
          flat_eval
          rw [htag8.2, hrResOk.2, hlResOk8.2, bv_extract1_beq_one scrutBv (max l.size r.size)]
          exact (either_case_pack_eq onL1 onR1 s1Expr.interp).trans
            (congrArg tc.pack (by rw [QEExpr.interp.eq_5]; rfl)))
  | @upd _ _ tu p i1 i2 s1Expr s2Expr v1 v2 hi hs hv =>
      dsimp only [flattenEExpr, QEExpr.interp]
      let p1 := flattenExpr i2 b
      let p2 := flattenExpr s2Expr p1.1
      let p3 := flattenExpr v2 p2.1
      refine (flattenExpr_ok hi hΓf b widths env hb hm hΓv).bind fun w1 e1' s1 hiOk => ?_
      refine (flattenExpr_ok hs hΓf p1.1 w1 e1' s1.bOk s1.mOk (hΓv.mono s1.ext)).bind
        fun w2 e2' s2 hsOk => ?_
      refine (flattenExpr_ok hv hΓf p2.1 w2 e2' s2.bOk s2.mOk
        (hΓv.mono (s1.ext.trans s2.ext))).bind fun w3 e3' s3 hvOk => ?_
      exact flattenUpd_ok p tu p3.1 w3 e3' p2.2 p1.2 p3.2 s1Expr.interp i1.interp v1.interp
        s3.bOk s3.mOk (hsOk.mono s3.ext) (hiOk.mono (s2.ext.trans s3.ext)) hvOk

private theorem lookupMemo_mem {b : FlatBuilder} {fnId argSlot resSlot : Nat}
    (h : b.lookupMemo fnId argSlot = some resSlot) :
    ((fnId, argSlot), resSlot) ∈ b.callMemo := by
  unfold FlatBuilder.lookupMemo at h
  cases hf : b.callMemo.find? (fun entry => entry.1.1 == fnId && entry.1.2 == argSlot) with
  | none => simp [hf] at h
  | some entry =>
      simp only [hf, Option.some.injEq] at h
      subst h
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases entry with ⟨⟨_, _⟩, _⟩
      dsimp only at hpred
      rcases hpred with ⟨rfl, rfl⟩
      exact hmem

private theorem nodup_map_fnId_eq :
    ∀ {Γm : List MemoSpec} {ms1 ms2 : MemoSpec},
      (Γm.map MemoSpec.fnId).Nodup →
      ms1 ∈ Γm → ms2 ∈ Γm → ms1.fnId = ms2.fnId → ms1 = ms2
  | [], _, _, _, h1, _, _ => nomatch h1
  | _ :: _, _, _, hnd, h1, h2, heq => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hndTl⟩
      cases h1 with
      | head =>
          cases h2 with
          | head => rfl
          | tail _ h2' =>
              exact False.elim (hnotmem (heq ▸ List.mem_map.mpr ⟨_, h2', rfl⟩))
      | tail _ h1' =>
          cases h2 with
          | head =>
              exact False.elim (hnotmem (heq.symm ▸ List.mem_map.mpr ⟨_, h1', rfl⟩))
          | tail _ h2' =>
              exact nodup_map_fnId_eq hndTl h1' h2' heq

theorem flattenFnsAt_ok {widths0 : Array Nat}
    {env0 : Array (Σ w : Nat, BitVec w)}
    {Γf : QFnCtx QType.interpFn QFlatFn} {a b : QType}
    {fs1 : QFns QType.interp QType.interpFn a b}
    {fs2 : QFns QSlot QFlatFn a b}
    (hrel : QFnsRel Γf fs1 fs2) :
    ∀ (Γm : List MemoSpec) (b0 : FlatBuilder) (widths : Array Nat)
      (env : Array (Σ w : Nat, BitVec w)) (rootArgSlot : Nat) (x : a.interp),
      BuilderOk widths0 env0 b0 widths env →
      MemoOk Γm b0 widths env →
      FnCtxOk widths0 env0 Γm Γf →
      SlotOk widths env a rootArgSlot x →
      let (b', outSlot) := flattenFnsAt fs2 b0 rootArgSlot
      ∃ (Γm' : List MemoSpec) (widths' : Array Nat) (env' : Array (Σ w : Nat, BitVec w)),
        (∀ ms ∈ Γm, ms ∈ Γm') ∧
        BuilderOk widths0 env0 b' widths' env' ∧
        EnvExt widths env widths' env' ∧
        MemoOk Γm' b' widths' env' ∧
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
        refine ⟨?_, ?_, ?_⟩
        · simp only [Γm1, List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, hm0.nodup⟩
          rcases List.mem_map.mp hmem with ⟨ms, hms, hfeq⟩
          have := hm0.fnBd ms hms; dsimp only [msNew, fnId] at hfeq; omega
        · intro ms hms; dsimp only [Γm1] at hms
          cases hms with
          | head => dsimp only [msNew, fnId, b1]; omega
          | tail _ hms' => exact Nat.lt_succ_of_lt (hm0.fnBd ms hms')
        · intro entry he ms hms hfeq; dsimp only [Γm1] at hms
          cases hms with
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
            have hmem := lookupMemo_mem hlook
            have hmsMem : msNew ∈ ΓmCall := hsubCall msNew (.head _)
            obtain ⟨x0, hx0Arg, hx0Res⟩ := hmCall.entriesOk _ hmem msNew hmsMem rfl
            have hvxEq : vx = x0 := QType.pack_inj (hvxOk.2.symm.trans hx0Arg.2)
            subst hvxEq
            exact ⟨wCall, eCall, FlatStep.refl hbCall hmCall, hx0Res⟩
        | none =>
            have hΓfCall : FnCtxOk widths0 env0 ΓmCall Γf :=
              hΓf.mono_memo (fun ms hms => hsubCall ms (.tail _ hms))
            have hΓvCall : VarCtxOk wCall eCall [⟨fa, (vx, argSlot)⟩] := fun p hp => by
              cases hp with | head => exact hvxOk | tail _ hp' => nomatch hp'
            obtain ⟨wAfter, eAfter, sAfter, hresOk⟩ :=
              flattenEExpr_ok (hbody vx argSlot) hΓfCall bCall wCall eCall hbCall hmCall hΓvCall
            let bIns := (flattenEExpr (body2 argSlot) bCall).1.insertMemo fnId argSlot
              (flattenEExpr (body2 argSlot) bCall).2
            have hmsMem : msNew ∈ ΓmCall := hsubCall msNew (.head _)
            have hfnLt : fnId < (flattenEExpr (body2 argSlot) bCall).1.nextFnId := by
              rw [sAfter.fnEq]; exact hmCall.fnBd msNew hmsMem
            have hbIns : BuilderOk widths0 env0 bIns wAfter eAfter :=
              { wf := sAfter.bOk.wf, ev := sAfter.bOk.ev, szW := sAfter.bOk.szW,
                szE := sAfter.bOk.szE,
                memoFnBd := fun entry he => by
                  cases he with
                  | head => exact hfnLt
                  | tail _ he' => exact sAfter.bOk.memoFnBd _ he' }
            have hmIns : MemoOk ΓmCall bIns wAfter eAfter :=
              { nodup := sAfter.mOk.nodup, fnBd := sAfter.mOk.fnBd,
                entriesOk := fun entry he ms hms hfeq => by
                  cases he with
                  | head =>
                      have hmsEq := nodup_map_fnId_eq sAfter.mOk.nodup hms hmsMem hfeq
                      subst hmsEq; exact ⟨vx, hvxOk.mono sAfter.ext, hresOk⟩
                  | tail _ he' => exact sAfter.mOk.entriesOk entry he' ms hms hfeq }
            exact ⟨wAfter, eAfter, ⟨hbIns, sAfter.ext, sAfter.fnEq, hmIns⟩, hresOk⟩
      have hΓf1 : FnCtxOk widths0 env0 Γm1 (⟨(fa, fb), (fSem, flatFn)⟩ :: Γf) := fun p hp => by
        cases hp with
        | head => exact hFlatFnOk
        | tail _ hp' => exact (hΓf.mono_memo (fun _ h => .tail _ h)) p hp'
      obtain ⟨Γm', w', e', hsub', hb', hext', hm', hres⟩ :=
        ihcont fSem flatFn Γm1 b1 widths env rootArgSlot x hb1 hm1 hΓf1 hargOk
      exact ⟨Γm', w', e', fun ms hms => hsub' ms (.tail _ hms), hb', hext', hm', hres⟩
  | @retFn _ a' _ _ _ _ _ hbody =>
      intro Γm b0 widths env rootArgSlot x hb0 hm0 hΓf hargOk
      dsimp only [flattenFnsAt, QFns.interp]
      have hΓv : VarCtxOk widths env [⟨a', (x, rootArgSlot)⟩] := fun p hp => by
        cases hp with | head => exact hargOk | tail _ hp' => nomatch hp'
      obtain ⟨w', e', s', hres⟩ :=
        flattenEExpr_ok (hbody x rootArgSlot) hΓf b0 widths env hb0 hm0 hΓv
      exact ⟨Γm, w', e', fun _ h => h, s'.bOk, s'.ext, s'.mOk, hres⟩

private theorem flattenBadsAt_prefix {In State : QType} (pSlot : Nat) :
    ∀ (bs : List (∀ var fn, QFns var fn (.pair State In) .bool))
      (bIn : FlatBuilder) (acc : List Nat),
      ∃ suf : List Nat, (flattenBadsAt pSlot bs bIn acc).2 = acc.reverse ++ suf
  | [], _, acc => ⟨[], by simp [flattenBadsAt]⟩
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
      BuilderOk widths0 env0 b widths env →
      MemoOk Γm b widths env →
      SlotOk widths env (.pair State In) pairInSlot (st, inp) →
      (∀ s ∈ accRev, checkSlotWidth widths s 1 = true) →
      let (b', outSlots) := flattenBadsAt pairInSlot bads b accRev
      ∃ (Γm' : List MemoSpec) (widths' : Array Nat) (env' : Array (Σ w : Nat, BitVec w)),
        BuilderOk widths0 env0 b' widths' env' ∧
        EnvExt widths env widths' env' ∧
        MemoOk Γm' b' widths' env' ∧
        outSlots.length = accRev.length + bads.length ∧
        checkBadSlots widths' outSlots = true ∧
        ∀ k (hk : k < bads.length),
          SlotOk widths' env' .bool (outSlots.getD (accRev.length + k) 0)
            (((bads[k]'hk) QType.interp QType.interpFn).interp (st, inp))
  | [], _, Γm, b, widths, env, accRev, hb, hm, _, hacc => by
      dsimp only [flattenBadsAt]
      have hchk : ∀ xs : List Nat, (∀ s ∈ xs, checkSlotWidth widths s 1 = true) →
          checkBadSlots widths xs = true := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons s rest ih =>
            simp only [checkBadSlots, Bool.and_eq_true]
            exact ⟨hxs s (.head _), ih (fun s' hs' => hxs s' (.tail _ hs'))⟩
      exact ⟨Γm, widths, env, hb, EnvExt.refl hb.szE, hm, by simp,
        hchk accRev.reverse (fun s hs => hacc s (List.mem_reverse.mp hs)), fun _ hk => nomatch hk⟩
  | badFn :: rest, hbadsWf, Γm, b, widths, env, accRev, hb, hm, hpairOk, hacc => by
      dsimp only [flattenBadsAt]
      have hrel0 := (hbadsWf badFn (.head _)) QType.interp QSlot QType.interpFn QFlatFn
      obtain ⟨Γm1, w1, e1, _, hb1, hext1, hm1, hbadOk⟩ :=
        flattenFnsAt_ok hrel0 Γm b widths env pairInSlot (st, inp) hb hm (fun _ h => nomatch h)
          hpairOk
      have haccNext :
          ∀ s ∈ (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 :: accRev,
            checkSlotWidth w1 s 1 = true := fun s hs => by
        cases hs with
        | head => exact hbadOk.1
        | tail _ hs' => exact checkSlotWidth_mono hext1 (hacc s hs')
      obtain ⟨Γm2, w2, e2, hb2, hext2, hm2, hlen, hchk, hrestOk⟩ :=
        flattenBadsAt_ok pairInSlot st inp rest (fun bf hbf => hbadsWf bf (.tail _ hbf))
          Γm1 _ w1 e1 (_ :: accRev) hb1 hm1 (hpairOk.mono hext1) haccNext
      have hlenEq :
          (flattenBadsAt pairInSlot rest
            (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).1
            ((flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 :: accRev)).2.length =
          accRev.length + (badFn :: rest).length := by
        simp only [List.length_cons] at hlen ⊢; omega
      refine ⟨Γm2, w2, e2, hb2, hext1.trans hext2, hm2, hlenEq, hchk, fun k hk => ?_⟩
      cases k with
      | zero =>
          obtain ⟨suf, hOutEq⟩ := flattenBadsAt_prefix pairInSlot rest
            (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).1
            ((flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 :: accRev)
          have hIdx :
              (flattenBadsAt pairInSlot rest
                (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).1
                ((flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 :: accRev)).2.getD
                  (accRev.length + 0) 0 =
              (flattenFnsAt (badFn QSlot QFlatFn) b pairInSlot).2 := by
            simp only [hOutEq, List.reverse_cons, List.append_assoc, Nat.add_zero,
              List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by simp)]
            simp
          rw [hIdx]; exact hbadOk.mono hext2
      | succ k' =>
          have h1 := hrestOk k' (Nat.lt_of_succ_lt_succ hk)
          have hpos : (accRev.length + 1) + k' = accRev.length + (k' + 1) := by omega
          simpa [List.length_cons, hpos] using h1

/-! ## 8. Per-Bit Reset Lowering Soundness (`QResetTree.toLatchResets`) -/

theorem QResetTree.toLatchResets_size {t : QType} (r : QResetTree t) :
    (QResetTree.toLatchResets r).size = t.size := by
  simp [QResetTree.toLatchResets, QResetTree.toResetBits_length]

private theorem bitsToResetBits_getD {w : Nat} (bv : BitVec w) {i : Nat} (hi : i < w) :
    (bitsToResetBits bv).getD i .undef = if bv.getLsbD i then .one else .zero := by
  have hlen : i < (bitsToResetBits bv).length := by simp [hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp [bitsToResetBits]

private theorem list_append_getD_left {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (h : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem list_append_getD_right {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (h : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private theorem resetBitMatches_congr {b1 b2 : QResetBit} {x1 x2 : Bool}
    (hb : b1 = b2) (hx : x1 = x2) :
    resetBitMatches b1 x1 ↔ resetBitMatches b2 x2 := by
  subst hb; subst hx; exact Iff.rfl

mutual
  private theorem resetTree_matches_of_bits :
      {t : QType} → (r : QResetTree t) → (bv : BitVec t.size) →
      (∀ (i : Nat), i < t.size → resetBitMatches (r.toResetBits.getD i .undef) (bv.getLsbD i)) →
      r.matchesState (t.unpack bv)
    | t, .det val, bv, h => by
        dsimp only [QResetTree.matchesState]
        have hbvEq : bv = t.pack val := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          have hi' := h i hi
          dsimp only [QResetTree.toResetBits] at hi'
          rw [bitsToResetBits_getD (t.pack val) hi] at hi'
          cases hb : (t.pack val).getLsbD i <;> simpa [hb, resetBitMatches] using hi'
        rw [hbvEq, QType.unpack_pack]
    | _, .undef _, _, _ => trivial
    | @QType.pair ta tb, .pair ra rb, bv, h => by
        dsimp only [QResetTree.matchesState, QType.unpack]
        have hrbLen : rb.toResetBits.length = tb.size := rb.toResetBits_length
        refine ⟨resetTree_matches_of_bits ra _ fun i hi => ?_,
                resetTree_matches_of_bits rb _ fun i hi => ?_⟩
        · have hiTot := h (tb.size + i) (by simp; omega)
          refine (resetBitMatches_congr ?_ ?_).mp hiTot
          · dsimp only [QResetTree.toResetBits]
            rw [list_append_getD_right _ _ _ (by omega)]; congr 1; omega
          · rw [BitVec.getLsbD_extractLsb']; simp [hi]
        · have hiTot := h i (by simp; omega)
          refine (resetBitMatches_congr ?_ ?_).mp hiTot
          · dsimp only [QResetTree.toResetBits]
            exact list_append_getD_left _ _ _ (by omega)
          · rw [BitVec.getLsbD_extractLsb']; simp [hi]
    | _, .struct _ rfs, bv, h => resetFields_matches_of_bits rfs bv h
    | _, .array elems, bv, h => resetArray_matches_of_bits elems bv h

  private theorem resetFields_matches_of_bits :
      {fs : QStruct} → (rfs : QResetFields fs) → (bv : BitVec (QType.sizeStruct fs)) →
      (∀ (i : Nat), i < QType.sizeStruct fs →
        resetBitMatches ((QResetFields.toResetBits rfs).getD i .undef) (bv.getLsbD i)) →
      QResetFields.matchesState rfs (QType.unpackStruct fs bv)
    | [], .nil, _, _ => trivial
    | (_, t) :: rest, .cons hd tl, bv, h => by
        dsimp only [QResetFields.matchesState, QType.unpackStruct]
        have htlLen := QResetFields.toResetBits_length tl
        refine ⟨resetTree_matches_of_bits hd _ fun i hi => ?_,
                resetFields_matches_of_bits tl _ fun i hi => ?_⟩
        · have hiTot := h (QType.sizeStruct rest + i) (by simp; omega)
          refine (resetBitMatches_congr ?_ ?_).mp hiTot
          · change (QResetFields.toResetBits tl ++ hd.toResetBits).getD _ _ = _
            rw [list_append_getD_right _ _ _ (by omega)]; congr 1; omega
          · rw [BitVec.getLsbD_extractLsb']; simp [hi]
        · have hiTot := h i (by simp; omega)
          refine (resetBitMatches_congr ?_ ?_).mp hiTot
          · change (QResetFields.toResetBits tl ++ hd.toResetBits).getD _ _ = _
            exact list_append_getD_left _ _ _ (by omega)
          · rw [BitVec.getLsbD_extractLsb']; simp [hi]

  private theorem resetArray_matches_of_bits {t : QType} :
      {n : Nat} → (elems : QResetArray t n) → (bv : BitVec (t.size * n)) →
      (∀ (i : Nat), i < t.size * n →
        resetBitMatches ((QResetArray.toResetBits elems).getD i .undef) (bv.getLsbD i)) →
      QResetArray.matchesState elems (QType.unpackArrayWith t.unpack n bv)
    | 0, .nil, _, _ => trivial
    | n + 1, .cons hd tl, bv, h => by
        dsimp only [QResetArray.matchesState, QType.unpackArrayWith]
        have hhdLen := hd.toResetBits_length
        refine ⟨resetTree_matches_of_bits hd _ fun i hi => ?_,
                resetArray_matches_of_bits tl _ fun i hi => ?_⟩
        · have hiTot := h i (by rw [Nat.mul_succ]; omega)
          refine (resetBitMatches_congr ?_ ?_).mp hiTot
          · change (hd.toResetBits ++ QResetArray.toResetBits tl).getD _ _ = _
            exact list_append_getD_left _ _ _ (by omega)
          · rw [BitVec.getLsbD_extractLsb']; simp [hi]
        · have hiTot := h (t.size + i) (by rw [Nat.mul_succ]; omega)
          refine (resetBitMatches_congr ?_ ?_).mp hiTot
          · change (hd.toResetBits ++ QResetArray.toResetBits tl).getD _ _ = _
            rw [list_append_getD_right _ _ _ (by omega)]; congr 1; omega
          · rw [BitVec.getLsbD_extractLsb']; simp [hi]
end

mutual
  private theorem bits_of_resetTree_matches :
      {t : QType} → (r : QResetTree t) → (st : t.interp) →
      r.matchesState st →
      ∀ (i : Nat), i < t.size →
        resetBitMatches (r.toResetBits.getD i .undef) ((t.pack st).getLsbD i)
    | t, .det _, st, h, i, hi => by
        dsimp only [QResetTree.matchesState] at h; subst h
        dsimp only [QResetTree.toResetBits]
        rw [bitsToResetBits_getD (t.pack st) hi]
        cases (t.pack st).getLsbD i <;> simp [resetBitMatches]
    | t, .undef _, _, _, i, hi => by
        have hlen : i < (List.replicate t.size QResetBit.undef).length := by simp [hi]
        simp [QResetTree.toResetBits, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlen, resetBitMatches]
    | @QType.pair ta tb, .pair ra rb, (sa, sb), hm, i, hi => by
        rcases hm with ⟨ha, hb⟩
        have hrbLen : rb.toResetBits.length = tb.size := rb.toResetBits_length
        by_cases hlt : i < tb.size
        · refine (resetBitMatches_congr ?_ ?_).mpr (bits_of_resetTree_matches rb sb hb i hlt)
          · dsimp only [QResetTree.toResetBits]
            exact list_append_getD_left _ _ _ (by omega)
          · simp [BitVec.getLsbD_append, hlt]
        · have hiA : i - tb.size < ta.size := by simp at hi; omega
          refine (resetBitMatches_congr ?_ ?_).mpr
            (bits_of_resetTree_matches ra sa ha (i - tb.size) hiA)
          · dsimp only [QResetTree.toResetBits]
            rw [list_append_getD_right _ _ _ (by omega)]; congr 1; omega
          · simp [BitVec.getLsbD_append, hlt]
    | _, .struct _ rfs, st, h, i, hi => bits_of_resetFields rfs st h i hi
    | _, .array elems, arr, h, i, hi => bits_of_resetArray elems arr h i hi

  private theorem bits_of_resetFields :
      {fs : QStruct} → (rfs : QResetFields fs) → (st : QType.interpStruct fs) →
      QResetFields.matchesState rfs st →
      ∀ (i : Nat), i < QType.sizeStruct fs →
        resetBitMatches ((QResetFields.toResetBits rfs).getD i .undef)
          ((QType.packStruct fs st).getLsbD i)
    | [], .nil, _, _, _, hi => nomatch hi
    | (_, t) :: rest, .cons hd tl, (sv, srest), hm, i, hi => by
        rcases hm with ⟨hhd, htl⟩
        have htlLen := QResetFields.toResetBits_length tl
        by_cases hlt : i < QType.sizeStruct rest
        · refine (resetBitMatches_congr ?_ ?_).mpr (bits_of_resetFields tl srest htl i hlt)
          · change (QResetFields.toResetBits tl ++ hd.toResetBits).getD _ _ = _
            exact list_append_getD_left _ _ _ (by omega)
          · simp [BitVec.getLsbD_append, hlt]
        · have hiHd : i - QType.sizeStruct rest < t.size := by simp at hi; omega
          refine (resetBitMatches_congr ?_ ?_).mpr
            (bits_of_resetTree_matches hd sv hhd (i - QType.sizeStruct rest) hiHd)
          · change (QResetFields.toResetBits tl ++ hd.toResetBits).getD _ _ = _
            rw [list_append_getD_right _ _ _ (by omega)]; congr 1; omega
          · simp [BitVec.getLsbD_append, hlt]

  private theorem bits_of_resetArray {t : QType} :
      {n : Nat} → (elems : QResetArray t n) → (arr : QVec t.interp n) →
      QResetArray.matchesState elems arr →
      ∀ (i : Nat), i < t.size * n →
        resetBitMatches ((QResetArray.toResetBits elems).getD i .undef)
          ((QType.packArrayWith t.pack n arr).getLsbD i)
    | 0, .nil, .nil, _, _, hi => by simp only [Nat.mul_zero] at hi; omega
    | n + 1, .cons hd tl, .cons sh st, hm, i, hi => by
        rcases hm with ⟨hhd, htl⟩
        have hhdLen := hd.toResetBits_length
        by_cases hlt : i < t.size
        · refine (resetBitMatches_congr ?_ ?_).mpr (bits_of_resetTree_matches hd sh hhd i hlt)
          · change (hd.toResetBits ++ QResetArray.toResetBits tl).getD _ _ = _
            exact list_append_getD_left _ _ _ (by omega)
          · simp [QType.packArrayWith, BitVec.getLsbD_append, hlt]
        · have hiTl : i - t.size < t.size * n := by rw [Nat.mul_succ] at hi; omega
          refine (resetBitMatches_congr ?_ ?_).mpr
            (bits_of_resetArray tl st htl (i - t.size) hiTl)
          · change (hd.toResetBits ++ QResetArray.toResetBits tl).getD _ _ = _
            rw [list_append_getD_right _ _ _ (by omega)]; congr 1; omega
          · simp [QType.packArrayWith, BitVec.getLsbD_append, hlt]
end

theorem QResetTree.initOk_of_matchesState {t : QType} (r : QResetTree t) (st : t.interp)
    (hm : r.matchesState st) :
    latchResetsMatch (QResetTree.toLatchResets r) (packBits (ws := [t.size]) (t.pack st, ())) := by
  intro i
  have hiLt : i.val < t.size := by
    have := i.isLt; simp only [List.sum_cons, List.sum_nil] at this; omega
  have hbit := bits_of_resetTree_matches r st hm i.val hiLt
  have hlen : i.val < r.toResetBits.length := by rw [r.toResetBits_length]; exact hiLt
  have hgetArr : (QResetTree.toLatchResets r).getD i.val .undef =
      QResetBit.toLatchReset (r.toResetBits[i.val]'hlen) := by
    simp [QResetTree.toLatchResets, Array.getD_eq_getD_getElem?, hlen]
  have hgetLst : r.toResetBits.getD i.val .undef = r.toResetBits[i.val]'hlen := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rw [hgetArr]; rw [hgetLst] at hbit
  simp only [packBits, hiLt, ↓reduceDIte]
  cases hr : r.toResetBits[i.val]'hlen <;> rw [hr] at hbit
  · exact hbit
  · exact hbit
  · trivial

theorem QResetTree.matchesState_of_initOk {t : QType} (r : QResetTree t) (bv : BitVec t.size)
    (hinit : latchResetsMatch (QResetTree.toLatchResets r) (packBits (ws := [t.size]) (bv, ()))) :
    r.matchesState (t.unpack bv) := by
  apply resetTree_matches_of_bits r bv
  intro i hi
  have hiOk := hinit ⟨i, by simp [hi]⟩
  have hlen : i < r.toResetBits.length := by rw [r.toResetBits_length]; exact hi
  have hgetArr : (QResetTree.toLatchResets r).getD i .undef =
      QResetBit.toLatchReset (r.toResetBits[i]'hlen) := by
    simp [QResetTree.toLatchResets, Array.getD_eq_getD_getElem?, hlen]
  have hgetLst : r.toResetBits.getD i .undef = r.toResetBits[i]'hlen := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rw [hgetArr] at hiOk; rw [hgetLst]
  simp only [packBits, hi, ↓reduceDIte] at hiOk
  cases hr : r.toResetBits[i]'hlen <;> rw [hr] at hiOk
  · exact hiOk
  · exact hiOk
  · trivial

/-! ## 9. Top-Level `flattenQFns` & `flattenQSeq` Soundness and `checkWf` Theorems -/

private theorem init_memoOk (n : Nat) (widths : Array Nat) (env : Array (Σ w : Nat, BitVec w)) :
    MemoOk [] (FlatBuilder.init n) widths env where
  nodup := List.nodup_nil
  fnBd _ h := nomatch h
  entriesOk _ h := nomatch h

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
  have hm0 := init_memoOk 1 widths0 env0
  have hraw0 : RawSlotOk widths0 env0 a.size 0 raw :=
    ⟨by simp [widths0, checkSlotWidth], by simp [env0, lookupBv]⟩
  obtain ⟨w1, e1, s1, hinOk⟩ :=
    canonicalizeSlot_ok a (FlatBuilder.init 1) widths0 env0 0 raw hb0 hm0 hraw0
  have hrel := hwf QType.interp QSlot QType.interpFn QFlatFn
  obtain ⟨_, w2, e2, _, hb2, _, _, houtOk⟩ :=
    flattenFnsAt_ok hrel [] _ w1 e1 _ (a.unpack raw) s1.bOk s1.mOk (fun _ h => nomatch h) hinOk
  refine ⟨w2, by simpa +zetaDelta using hb2.wf, ?_⟩
  have hevEq := hb2.ev
  simpa +zetaDelta [hevEq] using houtOk

/-- Every well-formed Quartz `QFns` flattens to a structurally valid `WordCombModule`. -/
theorem flattenQFns_checkWf {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) :
    (flattenQFns fs).checkWf = true := by
  obtain ⟨widths', hopsWf, houtOk⟩ := flattenQFns_core fs hwf 0#a.size
  unfold WordModule.checkWf
  have hhdr : ([a.size] ++ ([] : List Nat)).toArray = #[a.size] := rfl
  rw [hhdr, hopsWf]
  have h1 := houtOk.1
  dsimp only [flattenQFns, WordModule.ofComb, Array.getD] at h1
  simp [flattenQFns, WordModule.ofComb, checkSlotsList, checkBadSlots]
  exact h1

/-- Raw bitvector combinational soundness of `flattenQFns` (including non-canonical `Either`
inputs via `canonicalizeSlot`). -/
theorem flattenQFns_sound_raw {a b : QType}
    (fs : ∀ var fn, QFns var fn a b) (hwf : QFns.Wf fs) (raw : BitVec a.size) :
    (flattenQFns fs).evalComb (raw, ()) =
      (b.pack ((fs QType.interp QType.interpFn).interp (a.unpack raw)), ()) := by
  obtain ⟨_, _, houtOk⟩ := flattenQFns_core fs hwf raw
  unfold WordModule.evalComb WordModule.step readHVecBv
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
    let st := State.unpack raw_st
    let inp := In.unpack raw_inp
    let (st', out) := m.stepFn st inp
    ∃ widths',
      checkWordOpsWf #[In.size, State.size] wm.stmts.toList = some widths' ∧
      wm.badSlots.size = m.bads.length ∧
      checkBadSlots widths' wm.badSlots.toList = true ∧
      SlotOk widths' (wm.evalEnv (raw_inp, ()) (raw_st, ())) State
        (wm.nextRegSlots.getD 0 0) st' ∧
      SlotOk widths' (wm.evalEnv (raw_inp, ()) (raw_st, ())) Out
        (wm.outSlots.getD 0 0) out ∧
      ∀ k (hk : k < m.bads.length),
        SlotOk widths' (wm.evalEnv (raw_inp, ()) (raw_st, ())) .bool
          (wm.badSlots.getD k 0)
          (((m.bads[k]'hk) QType.interp QType.interpFn).interp (st, inp)) := by
  dsimp only [flattenQSeq, WordModule.evalEnv, pushHVec, FlatBuilder.toStmts]
  let widths0 : Array Nat := #[In.size, State.size]
  let env0 : Array (Σ w : Nat, BitVec w) := #[⟨In.size, raw_inp⟩, ⟨State.size, raw_st⟩]
  have hb0 : BuilderOk widths0 env0 (FlatBuilder.init 2) widths0 env0 :=
    { wf := rfl, ev := rfl, szW := rfl, szE := rfl, memoFnBd := fun _ h => nomatch h }
  have hm0 := init_memoOk 2 widths0 env0
  have hraw0 : RawSlotOk widths0 env0 In.size 0 raw_inp :=
    ⟨by simp [widths0, checkSlotWidth], by simp [env0, lookupBv]⟩
  have hraw1 : RawSlotOk widths0 env0 State.size 1 raw_st :=
    ⟨by simp [widths0, checkSlotWidth], by simp [env0, lookupBv]⟩
  let p1 := canonicalizeSlot In (FlatBuilder.init 2) 0
  obtain ⟨w1, e1, s1, hinOk⟩ :=
    canonicalizeSlot_ok In (FlatBuilder.init 2) widths0 env0 0 raw_inp hb0 hm0 hraw0
  let p2 := canonicalizeSlot State p1.1 1
  obtain ⟨w2, e2, s2, hstOk⟩ :=
    canonicalizeSlot_ok State p1.1 w1 e1 1 raw_st s1.bOk s1.mOk (hraw1.mono s1.ext)
  have hinOk2 := hinOk.mono s2.ext
  let p3 := p2.1.emit (.concat State.size In.size p2.2 p1.2)
  obtain ⟨w3, e3, s3, hpairInOk⟩ := emit_out s2.bOk s2.mOk
    (.pair State In) (State.unpack raw_st, In.unpack raw_inp)
    (.concat State.size In.size p2.2 p1.2) (by flat_wf [hstOk.1, hinOk2.1]) rfl
    (by flat_eval; rw [hstOk.2, hinOk2.2])
  have hrelStep := hwf.1 QType.interp QSlot QType.interpFn QFlatFn
  let p4 := flattenFnsAt (m.step QSlot QFlatFn) p3.1 p3.2
  obtain ⟨Γm4, w4, e4, _, hb4, hext4, hm4, hpairOutOk⟩ :=
    flattenFnsAt_ok hrelStep [] p3.1 w3 e3 p3.2 (State.unpack raw_st, In.unpack raw_inp)
      s3.bOk s3.mOk (fun _ h => nomatch h) hpairInOk
  let st' := (m.stepFn (State.unpack raw_st) (In.unpack raw_inp)).1
  let out := (m.stepFn (State.unpack raw_st) (In.unpack raw_inp)).2
  have hstepEq : (m.step QType.interp QType.interpFn).interp
      (State.unpack raw_st, In.unpack raw_inp) = (st', out) := rfl
  rw [hstepEq] at hpairOutOk
  let p5 := p4.1.emit (.extract (State.size + Out.size) Out.size State.size p4.2)
  obtain ⟨w5, e5, s5, hnextStOk⟩ := emit_out hb4 hm4 State st'
    (.extract (State.size + Out.size) Out.size State.size p4.2)
    (by flat_wf [hpairOutOk.1]) rfl
    (by flat_eval; rw [hpairOutOk.2]; exact bv_extract_hi _ _)
  have hpairOutOk5 := hpairOutOk.mono s5.ext
  let p6 := p5.1.emit (.extract (State.size + Out.size) 0 Out.size p4.2)
  obtain ⟨w6, e6, s6, houtOk⟩ := emit_out s5.bOk s5.mOk Out out
    (.extract (State.size + Out.size) 0 Out.size p4.2)
    (by flat_wf [hpairOutOk5.1]) rfl
    (by flat_eval; rw [hpairOutOk5.2]; exact bv_extract_lo _ _)
  have hpairInOk6 := hpairInOk.mono ((hext4.trans s5.ext).trans s6.ext)
  obtain ⟨_, w7, e7, hb7, hext7, _, hbadLen, hbadChk, hbadsOk⟩ :=
    flattenBadsAt_ok p3.2 (State.unpack raw_st) (In.unpack raw_inp) m.bads hwf.2
      Γm4 p6.1 w6 e6 [] s6.bOk s6.mOk hpairInOk6 (fun _ h => nomatch h)
  have hnextStOk7 := hnextStOk.mono (s6.ext.trans hext7)
  have houtOk7 := houtOk.mono hext7
  refine ⟨w7, by simpa +zetaDelta using hb7.wf, by simpa +zetaDelta using hbadLen,
    by simpa +zetaDelta using hbadChk, ?_, ?_, ?_⟩
  · have hevEq := hb7.ev; simpa +zetaDelta [hevEq] using hnextStOk7
  · have hevEq := hb7.ev; simpa +zetaDelta [hevEq] using houtOk7
  · intro k hk
    have h1 := hbadsOk k hk
    simp only [List.length_nil, Nat.zero_add] at h1 hbadLen
    have hkLt : k < (flattenBadsAt p3.2 m.bads p6.1 []).2.length := by omega
    have hgetD : (flattenBadsAt p3.2 m.bads p6.1 []).2.toArray.getD k 0 =
        (flattenBadsAt p3.2 m.bads p6.1 []).2.getD k 0 := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hkLt]
    dsimp +zetaDelta only at hgetD hb7 h1 ⊢
    rw [hgetD]; have hevEq := hb7.ev; simpa [hevEq] using h1

/-- Every well-formed `QSeqModule` flattens to a structurally valid `WordModule`. -/
theorem flattenQSeq_checkWf {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf) :
    (flattenQSeq m).checkWf = true := by
  obtain ⟨widths', hopsWf, _, hbadChk, hnextOk, houtOk, _⟩ :=
    flattenQSeq_core m hwf 0#State.size 0#In.size
  unfold WordModule.checkWf
  have hlr : (flattenQSeq m).latchReset.size = [State.size].sum := by
    simp [flattenQSeq, QResetTree.toLatchResets_size]
  have hhdr : ([In.size] ++ [State.size]).toArray = #[In.size, State.size] := rfl
  rw [hhdr, hopsWf]
  simp only [hlr, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨⟨⟨by simp [flattenQSeq], by simp [flattenQSeq]⟩, ?_⟩, ?_⟩, hbadChk⟩
  · simp only [checkSlotsList, Bool.and_true]; exact hnextOk.1
  · simp only [checkSlotsList, Bool.and_true]; exact houtOk.1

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
  unfold WordModule.step readHVecBv
  exact Prod.ext (Prod.ext hnextOk.2 rfl) (Prod.ext houtOk.2 rfl)

/-- Exact bit-packed single-cycle step equivalence between `QSeqModule.stepFn` and `flattenQSeq`. -/
theorem flattenQSeq_sound {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (st : State.interp) (inp : In.interp) :
    let (st', out) := m.stepFn st inp
    (flattenQSeq m).step (In.pack inp, ()) (State.pack st, ()) =
      ((State.pack st', ()), (Out.pack out, ())) := by
  have h := flattenQSeq_sound_raw m hwf (State.pack st) (In.pack inp)
  simpa [QType.unpack_pack] using h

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
      rw [flattenQSeq_sound m hwf (m.stateAt s0 inputs k) (inputs k)]
      rfl

/-- Multi-cycle `outAt` / `runTrace` output correspondence for `flattenQSeq`. -/
theorem flattenQSeq_outAt {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    (s0 : State.interp) (inputs : Nat → In.interp) (k : Nat) :
    ((flattenQSeq m).runTrace (State.pack s0, ()) (fun t => (In.pack (inputs t), ())) k).2 =
      (Out.pack (m.outAt s0 inputs k), ()) := by
  rw [WordModule.runTrace_snd, flattenQSeq_stateAt m hwf s0 inputs k]
  unfold QSeqModule.outAt
  rw [flattenQSeq_sound m hwf (m.stateAt s0 inputs k) (inputs k)]
  rfl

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
  unfold WordModule.evalBad
  rw [hslot]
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
