/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.RegaStack
public import LeanQbe.T.RegaLabClean
import LeanQbe.T.RegaProofKit
import LeanQbe.T.RegaLemmas1
import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.RegaLemmas4Base
import LeanQbe.T.RegaLemmasRemat
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.Tactic
/-!
# Soundness & Label-Cleanliness of Stack-Argument Lowering (`LeanQbe.T.RegaStackLemmas`)
Verifies `LeanQbe.T.Rega.lowerFnStack` against `Target.FnSpecRoStack` (SLRO + owned-clobbered
native stack arguments) and proves structural label cleanliness / uniqueness:
* `lowerFnStack_labelsUnique`, `lowerFnStack_label_mem`, `lowerFnStack_head_label`.
* `lowerFnStack_tables_ro_correct`.
-/
set_option autoImplicit false
namespace LeanQbe.T
namespace Rega
open Std Std.ExtHashMap
private abbrev hL {I : Isa} (h : I.Hints) : I.Hints := h.toLocalHints
private theorem cs_not_callClob {T : Target} {r : T.Reg} (hr : r ∈ T.frame.calleeSaved) :
    r ∉ T.frame.sp :: (T.frame.raRegs ++ T.frame.scratch) := by
  simp only [List.mem_cons, List.mem_append, not_or]
  exact ⟨cs_ne_sp hr, cs_not_ra hr, cs_not_scratch hr⟩
private theorem abi_not_callClob {T : Target} {r : T.Reg} (ha : IsAbi T r) :
    r ∉ T.frame.sp :: (T.frame.raRegs ++ T.frame.scratch) := by
  simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨ha.ne_sp, ha.not_ra, ha.not_scratch⟩
private theorem FT_congr_app {T : Target} {host : T.mach.Host} {fn : Sym} {ft : Option Nat}
    {k : Nat} {a b : List T.Directive} (h : FT T host fn ft (k + (a ++ b).length)) :
    FT T host fn ft (k + a.length + b.length) :=
  FT_congr (by rw [List.length_append, Nat.add_assoc]) h
private theorem run_congr_app {T : Target} {host : T.mach.Host} {k : Nat} {a b : List T.Directive}
    {s : T.mach.MData} {post : T.mach.State → Prop}
    (h : T.mach.Run host (k + (a ++ b).length) s post) :
    T.mach.Run host (k + a.length + b.length) s post :=
  run_congr (by rw [List.length_append, Nat.add_assoc]) h
private theorem err_ne_ok {ε α : Type} {e : ε} {a : α} {P : Prop}
    (h : Except.error e = Except.ok a) : P := by cases h
private theorem none_ne_some {α : Type} {a : α} {P : Prop}
    (h : (none : Option α) = some a) : P := by cases h
private theorem lowerTail_elim {I : Isa} {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {mc tail : List I.Directive} {ts : List Ty} {args : Tup (Arg VNat) ts}
    {locs : Tup (AbiReg I.Reg I.VReg) ts} {st : SymState I} {nv nl ip : Nat}
    {c : List I.Directive} {nv' nl' ip' : Nat} {P : Prop}
    (hl : lowerTail I h E st mc tail args locs nv nl ip tables usesYmm = .ok (c, nv', nl', ip'))
    (hk : ∀ tgts sc st', abiTargets I args locs = some tgts →
      shuffle I h.nslots h.saved st tgts (h.deadFlags.getD ip false) = some (sc, st') →
      c = mc ++ sc ++ canonAbiCode I locs (abiSkips I st'.regs st'.zeroExt32 args locs) ++
        I.frame.epilogueVzero (usesYmm && abiVecs128Ok ts) ++
        fnRestoreEpilogue I h E tables ++ tail → nv' = nv → nl' = nl → ip' = ip + 1 → P) : P := by
  dsimp only [lowerTail] at hl; revert hl
  cases hat : abiTargets I args locs with | none => exact err_ne_ok | some tgts =>
  dsimp only; cases hsh : shuffle I h.nslots h.saved st tgts (h.deadFlags.getD ip false) with
  | none => exact err_ne_ok | some p =>
  intro hl; cases hl; exact hk tgts p.1 p.2 hat hsh rfl rfl rfl rfl

private def effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable)
    (k_in : Nat) : Ext :=
  { callees := [], exits := E.exits, hasStackAlloc := !(isZeroLeafStack I h E tables k_in) }
private theorem isZeroLeaf_effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable)
    (k_in : Nat) : isZeroLeaf I (hL h) (effExtStack I h E tables k_in) [] = isZeroLeafStack
    I h E tables k_in := by
  cases hz : isZeroLeafStack I h E tables k_in with
  | false => simp [isZeroLeaf, effExtStack, hz]
  | true =>
    have hz' := hz; simp only [isZeroLeafStack, isZeroLeaf, Bool.and_eq_true] at hz'
    simp [isZeroLeaf, effExtStack, hz, Hints.toLocalHints_totalSlots, hz'.1.1.1.1.1.1.1,
      hz'.1.1.1.1.1.1.2]
private theorem effFrame_effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable)
    (k_in : Nat) : effFrame I (hL h) (effExtStack I h E tables k_in) [] =
      effFrameStack I h E tables k_in := by
  delta effFrame effFrameStack; rw [isZeroLeaf_effExtStack, Hints.toLocalHints_totalSlots]
private theorem fnPrologueSave_effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List
    CallTable) (k_in : Nat) : fnPrologueSave I (hL h) (effExtStack I h E tables k_in) [] =
    fnPrologueSaveStack I h E tables k_in := by
  delta fnPrologueSave fnPrologueSaveStack
  rw [isZeroLeaf_effExtStack, Hints.toLocalHints_frameLocalSlots, Hints.toLocalHints_totalSlots]
  cases I.frame.enterFn? <;> cases I.frame.leaveFn? <;> rfl
private theorem fnRestoreEpilogue_effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List
    CallTable) (k_in : Nat) : fnRestoreEpilogue I (hL h) (effExtStack I h E tables k_in) []
    = fnRestoreEpilogueStack I h E tables k_in := by
  delta fnRestoreEpilogue fnRestoreEpilogueStack
  rw [isZeroLeaf_effExtStack, Hints.toLocalHints_frameLocalSlots, Hints.toLocalHints_totalSlots]
  cases I.frame.enterFn? <;> cases I.frame.leaveFn? <;> rfl
section StackElim
variable {I : Isa} {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm : Bool}
  {spCur k_in : Nat} {fn : Sym} {rs : List Ty} {nv nl ip : Nat} {st : SymState I}
  {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {c : List I.Directive}
  {nv' nl' ip' : Nat} {P : Prop}
private theorem lowerExprStack_let_elim {ts : List Ty} {op : Op VNat ts} {k : Tup VNat ts → Expr
    VNat LNat rs} (hl : lowerExprStack I h E fn (.let_ op k) nv nl ip st ft fwd fwdTgts tables
    usesYmm spCur k_in = .ok (c, nv', nl', ip')) (hk : ∀ mc st1 co st2 ck, stepPre I (hL h)
    ip st = some (mc, st1) → lowerOp I (hL h) nv ip st1 op (deferJnzNext I (hL h) fn
    nv nl ip st1 op (k (Tup.levels ts nv)) || deferLeaNext I (hL h) nv ip st1 op (k
    (Tup.levels ts nv)) || deferExtraNext I (hL h) fn nv nl ip st1 op (k (Tup.levels ts
    nv))) ((hL h).mulHiIps.getD ip false) = some (co, st2) → lowerExprStack I h E fn (k
    (Tup.levels ts nv)) (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur k_in =
    .ok (ck, nv', nl', ip') → c = (mc ++ co) ++ ck → P) : P := by
  have hl : (let h' := hL h; match stepPre I h' ip st with
    | none => Except.error "let: pre"
    | some (mc, st1) => let k' := k (Tup.levels ts nv)
      let df := deferJnzNext I h' fn nv nl ip st1 op k' || deferLeaNext I h' nv ip st1 op k' ||
        deferExtraNext I h' fn nv nl ip st1 op k'
      match lowerOp I h' nv ip st1 op df (h'.mulHiIps.getD ip false) with
      | none => Except.error "let: op"
      | some (c, st2) => prepend (mc ++ c) (lowerExprStack I h E fn k' (nv + ts.length) nl (ip + 1)
          st2 ft fwd fwdTgts tables usesYmm spCur k_in)) = .ok (c, nv', nl', ip') := by
    rw [← hl]; delta lowerExprStack lowerExprStack._f; rfl
  dsimp only at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  dsimp only; cases hop : lowerOp I (hL h) nv ip p.2 op _ ((hL h).mulHiIps.getD ip false) with
  | none => exact err_ne_ok | some p2 =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl; exact hk p.1 p.2 p2.1 p2.2 ck hp hop hlk hceq
private theorem lowerExprStack_roAddr_elim {sym : Sym} {k : VNat i64 → Expr VNat LNat rs} (hl :
    lowerExprStack I h E fn (.roAddr sym k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
    .ok (c, nv', nl', ip')) (hk : ∀ mc st1 co st2 ck, stepPre I (hL h) ip st = some (mc, st1) →
    lowerRoAddr I (hL h) nv st1 sym = some (co, st2) → lowerExprStack I h E fn (k nv) (nv + 1) nl
    (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur k_in = .ok (ck, nv', nl', ip') →
    c = (mc ++ co) ++ ck → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  dsimp only
  cases hro : lowerRoAddr I (hL h) nv p.2 sym with | none => exact err_ne_ok | some p2 =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl; exact hk p.1 p.2 p2.1 p2.2 ck hp hro hlk hceq
private theorem lowerExprStack_load_elim {t : Ty} {a : Arg VNat i64} {k : VNat t → Expr VNat LNat
    rs} (hl : lowerExprStack I h E fn (.load t a k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur
    k_in = .ok (c, nv', nl', ip')) (hk : ∀ mc st1 co st2 ck, stepPre I (hL h) ip st = some (mc, st1)
    → lowerLoad I (hL h) nv ip st1 t a (loadSextNext I (hL h) nv ip st1 t a (k nv)) = some (co, st2)
    → lowerExprStack I h E fn (k nv) (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur
    k_in = .ok (ck, nv', nl', ip') → c = (mc ++ co) ++ ck → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  dsimp only; cases hld : lowerLoad I (hL h) nv ip p.2 t a (loadSextNext I (hL h) nv ip p.2 t a
      (k nv)) with | none => exact err_ne_ok | some p2 =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl; exact hk p.1 p.2 p2.1 p2.2 ck hp hld hlk hceq
private theorem lowerExprStack_store_elim {t : Ty} {v : Arg VNat t} {a : Arg VNat i64} {k : Expr
    VNat LNat rs} (hl : lowerExprStack I h E fn (.store v a k) nv nl ip st ft fwd fwdTgts tables
    usesYmm spCur k_in = .ok (c, nv', nl', ip')) (hk : ∀ mc st1 co st2 ck, stepPre I (hL h) ip st =
    some (mc, st1) → lowerStore I st1 ((hL h).variant.getD ip .default) t v a = some (co, st2) →
    lowerExprStack I h E fn k nv nl (ip + 1) st2 ft fwd fwdTgts tables usesYmm spCur k_in = .ok (ck,
    nv', nl', ip') → c = (mc ++ co) ++ ck → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  dsimp only; cases hst : lowerStore I p.2 ((hL h).variant.getD ip .default) t v a with
  | none => exact err_ne_ok | some p2 =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl; exact hk p.1 p.2 p2.1 p2.2 ck hp hst hlk hceq
private theorem lowerExprStack_jnz_imm_elim {b : Bool} {t e : Expr VNat LNat rs} (hl :
    lowerExprStack I h E fn (.jnz (.imm b) t e) nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in
    = .ok (c, nv', nl', ip')) (hk : ∀ mc st1 cb, stepPre I (hL h) ip st = some (mc, st1) →
    lowerExprStack I h E fn (if b then t else e) nv nl (ip + 1) st1 ft fwd fwdTgts tables usesYmm
    spCur k_in = .ok (cb, nv', nl', ip') → c = mc ++ cb → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  intro hl; obtain ⟨cb, hlb, rfl⟩ := prepend_ok hl; cases b <;> exact hk p.1 p.2 cb hp hlb rfl
private theorem lowerExprStack_group_elim {sig : List (List Ty)}
    {bodies : Tup LNat sig → Blocks VNat LNat rs sig} {k : Tup LNat sig → Expr VNat LNat rs}
    (hl : lowerExprStack I h E fn (.group bodies k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur
      k_in = .ok (c, nv', nl', ip')) (hk : ∀ ck nv1 nl1 ip1 cb,
      let fr := findGroupFwds I (hL h) st (bodies (Tup.levels sig nl))
        (k (Tup.levels sig nl)) nv nl ip fwd fwdTgts
      lowerExprStack I h E fn (k (Tup.levels sig nl)) nv (nl + sig.length) ip st
        (firstNonFwd fr.1 (bodies (Tup.levels sig nl)) nl ft) fr.1 fr.2 tables usesYmm spCur k_in =
        .ok (ck, nv1, nl1, ip1) →
      lowerBlocksStack I h E fn (bodies (Tup.levels sig nl)) nl nv1 nl1 ip1 st.defs st.vecWidths
        ft fr.1 fr.2 tables usesYmm spCur k_in = .ok (cb, nv', nl', ip') →
      c = ck ++ cb → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hlk : lowerExprStack I h E fn (k (Tup.levels sig nl)) nv (nl + sig.length) ip st _ _ _
      tables usesYmm spCur k_in with | error _ => exact err_ne_ok | ok p =>
  intro hl; obtain ⟨cb, hpb, hceq⟩ := prepend_ok hl
  exact hk p.1 p.2.1 p.2.2.1 p.2.2.2 cb hlk hpb hceq
private theorem lowerExprStack_call_elim {as bs : List Ty} {f : Sym} {args : Tup (Arg VNat) as} {k :
    Tup VNat bs → Expr VNat LNat rs} {ihint : InlineHint} (hl : lowerExprStack I h E fn (.call f
    args k ihint) nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in = .ok (c, nv', nl', ip')) (hk
    : ∀ mc st1 argLocs retLocs tgts sc st2 st4 ck, stepPre I (hL h) ip st = some (mc, st1) →
    (calleeAllowed E f as bs && Nat.ble (I.stackArgCount as) h.outSlots) = true → I.assignArgsStack
    as = some argLocs → I.assignRets bs = some retLocs → abiTargetsStack I args argLocs = some tgts
    → shuffle I (hL h).nslots (hL h).saved st1 tgts ((hL h).deadFlags.getD
    ip false) = some (sc, st2) → bindAbiParams I retLocs nv (afterCallStateStack I h.saved
    (I.stackArgCount as) st2) = some st4 → lowerExprStack I h E fn (k (Tup.levels bs nv)) (nv +
    bs.length) nl (ip + 1) st4 ft fwd fwdTgts tables usesYmm spCur k_in = .ok (ck, nv', nl', ip') →
    c = (mc ++ sc ++ canonAbiCodeStack I argLocs (abiSkipsStack I st2.regs st2.zeroExt32 args
    argLocs) ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++ I.frame.call f) ++ ck → P) : P
    := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  dsimp only; cases hgd : (calleeAllowed E f as bs && Nat.ble (I.stackArgCount as) h.outSlots) with
  | false => exact err_ne_ok | true =>
  cases hal : I.assignArgsStack as with | none => exact err_ne_ok | some argLocs =>
  cases hrl : I.assignRets bs with | none => exact err_ne_ok | some retLocs =>
  dsimp only
  cases htg : abiTargetsStack I args argLocs with | none => exact err_ne_ok | some tgts =>
  dsimp only; cases hsh : shuffle I (hL h).nslots (hL h).saved p.2 tgts
      ((hL h).deadFlags.getD ip false) with | none => exact err_ne_ok | some p2 =>
  dsimp only; cases hb : bindAbiParams I retLocs nv
      (afterCallStateStack I h.saved (I.stackArgCount as) p2.2) with
  | none => exact err_ne_ok | some st4 =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl
  exact hk p.1 p.2 argLocs retLocs tgts p2.1 p2.2 st4 ck hp hgd hal hrl htg hsh hb hlk hceq
private theorem lowerExprStack_callTable_elim {as bs : List Ty} {tbl : CallTable} {idx : Arg VNat
    i32} {args : Tup (Arg VNat) as} {k : Tup VNat bs → Expr VNat LNat rs} (hl : lowerExprStack I h E
    fn (.callTable tbl idx args k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in = .ok (c,
    nv', nl', ip')) (hk : ∀ mc st1 idxReg argLocs retLocs idxSa tgts sc st2 st4 ck, stepPre I
    (hL h) ip st = some (mc, st1) → I.frame.callIdxReg? = some idxReg → (I.isLegalTy i32 &&
    tables.any (CallTable.beq tbl) && tbl.targets.all (fun f => calleeAllowed E f as bs) && Nat.ble
    (I.stackArgCount as) h.outSlots) = true → I.assignArgsStack as = some argLocs → I.assignRets bs
    = some retLocs → toSymArg I i32 idx = some idxSa → abiTargetsStack I args argLocs = some tgts →
    shuffle I (hL h).nslots (hL h).saved st1 ((idxSa, .gpr idxReg) :: tgts)
    ((hL h).deadFlags.getD ip false) = some (sc, st2) → bindAbiParams I retLocs nv
    (afterCallStateStack I h.saved (I.stackArgCount as) st2) = some st4 → lowerExprStack I h E fn (k
    (Tup.levels bs nv)) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts tables usesYmm spCur k_in =
    .ok (ck, nv', nl', ip') → c = (mc ++ sc ++ canonAbiCodeStack I argLocs (abiSkipsStack I st2.regs
    st2.zeroExt32 args argLocs) ++ (if abiHeld I st2.regs st2.zeroExt32 i32 idxReg idxSa then []
    else (I.frame.canonAbi i32 idxReg).1) ++ I.frame.preCallVzero (usesYmm && abiVecs128Ok as) ++
    I.frame.callTable tbl.name idxReg) ++ ck → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  dsimp only; cases hir : I.frame.callIdxReg? with | none => exact err_ne_ok | some idxReg =>
  dsimp only; cases htbl : (I.isLegalTy i32 && tables.any (CallTable.beq tbl) &&
      tbl.targets.all (fun f => calleeAllowed E f as bs) &&
      Nat.ble (I.stackArgCount as) h.outSlots) with | false => exact err_ne_ok | true =>
  cases hal : I.assignArgsStack as with | none => exact err_ne_ok | some argLocs =>
  cases hrl : I.assignRets bs with | none => exact err_ne_ok | some retLocs =>
  cases hsa : toSymArg I i32 idx with | none => exact err_ne_ok | some idxSa =>
  dsimp only
  cases htg : abiTargetsStack I args argLocs with | none => exact err_ne_ok | some tgts =>
  dsimp only; cases hsh : shuffle I (hL h).nslots (hL h).saved p.2 ((idxSa, .gpr idxReg) :: tgts)
      ((hL h).deadFlags.getD ip false) with | none => exact err_ne_ok | some p2 =>
  dsimp only; cases hb : bindAbiParams I retLocs nv
      (afterCallStateStack I h.saved (I.stackArgCount as) p2.2) with
  | none => exact err_ne_ok | some st4 =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl
  exact hk p.1 p.2 idxReg argLocs retLocs idxSa tgts p2.1 p2.2 st4 ck
    hp hir htbl hal hrl hsa htg hsh hb hlk hceq
private theorem lowerExprStack_stackalloc_elim {ts : List Ty} {size align : Nat}
    {body : VNat i64 → LNat ts → Expr VNat LNat rs} {k : Tup VNat ts → Expr VNat LNat rs}
    (hl : lowerExprStack I h E fn (.stackalloc size align body k) nv nl ip st ft fwd fwdTgts tables
      usesYmm spCur k_in = .ok (c, nv', nl', ip'))
    (hk : ∀ mc st1 spOffFn rd en cb nv1 nl1 ip1 baseSt initSt ck,
      stepPre I (hL h) ip st = some (mc, st1) → I.frame.spOff? = some spOffFn →
      (E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) = true →
      Nat.ble (stackAlignUp spCur align + size) (hL h).allocBytes = true →
      (hL h).dest.find? nv = some (.gpr rd) →
      (isAllocGpr I (hL h).saved rd && !(I.frame.scratch.contains rd) && rd != I.frame.sp) = true →
      (hL h).entry.find? nl = some en → entryScopeOk nv en = true →
      lowerExprStack I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1) { st1 with
          regs := (.var nv, .gpr rd) ::
            killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
          memDefs := .empty, zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
          flags := none, scrConsts := [], scrAddr := none }
        (some nl) .empty .empty tables usesYmm (stackAlignUp spCur align + size) k_in =
        .ok (cb, nv1, nl1, ip1) →
      buildEntryBaseZ I (hL h).nslots st1.vecWidths en.live en.liveZ
        { regs := [], slots := .empty, defs := st1.defs, vecWidths := st1.vecWidths } =
        some baseSt →
      bindBlockParamsZ I (hL h).nslots ts en.ploc en.plocZ nv1 baseSt = some initSt →
      lowerExprStack I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length) nl1 ip1 initSt ft fwd
        fwdTgts tables usesYmm spCur k_in = .ok (ck, nv', nl', ip') →
      c = (mc ++ spOffFn rd (if (hL h).allocBytes == 0 then 0
        else 8 * (hL h).slabBaseSlot + stackAlignUp spCur align) ++ cb ++
        [I.frame.label (lname fn nl)]) ++ ck → P) : P := by
  let h' := hL h; let relOff := stackAlignUp spCur align; let spNext := relOff + size
  let ptrOff := if h'.allocBytes == 0 then 0 else 8 * h'.slabBaseSlot + relOff
  let tail (mc : List I.Directive) (st1 : SymState I) (spOffFn : I.Reg → Nat → List I.Directive)
      (rd : I.Reg) (en : Entry I.Reg I.VReg I.Cond) : Res I :=
    match lowerExprStack I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1)
        { st1 with
          regs := (.var nv, .gpr rd) :: killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
          memDefs := .empty, zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
          flags := none, scrConsts := [], scrAddr := none }
        (some nl) .empty .empty tables usesYmm spNext k_in with
    | Except.error err => Except.error err
    | Except.ok (cb, nv1, nl1, ip1) => match buildEntryBaseZ I h'.nslots st1.vecWidths en.live
        en.liveZ { regs := [], slots := .empty, defs := st1.defs, vecWidths := st1.vecWidths } with
      | none => Except.error "stackalloc: live"
      | some baseSt => match bindBlockParamsZ I h'.nslots ts en.ploc en.plocZ nv1 baseSt with
        | none => Except.error "stackalloc: plocs"
        | some initSt => prepend (mc ++ spOffFn rd ptrOff ++ cb ++ [I.frame.label (lname fn nl)])
            (lowerExprStack I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length) nl1 ip1 initSt ft
              fwd fwdTgts tables usesYmm spCur k_in)
  have hl : (match stepPre I h' ip st with
    | none => Except.error "stackalloc: pre"
    | some (mc, st1) => match I.frame.spOff? with
      | none => Except.error "stackalloc: target"
      | some spOffFn => if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64)
        then Except.error "stackalloc: ok"
        else if !Nat.ble spNext h'.allocBytes then Except.error "stackalloc: bounds"
        else match h'.dest.find? nv with
          | some (.gpr rd) => if !(isAllocGpr I h'.saved rd && !(I.frame.scratch.contains rd) &&
              rd != I.frame.sp) then Except.error "stackalloc: dst"
            else match h'.entry.find? nl with
              | none => Except.error "stackalloc: entry"
              | some en => if !entryScopeOk nv en then Except.error "stackalloc: scope"
                else tail mc st1 spOffFn rd en
          | _ => Except.error "stackalloc: dst") = .ok (c, nv', nl', ip') := by
    rw [← hl]; dsimp only [tail, h', relOff, spNext, ptrOff]; delta lowerExprStack lowerExprStack._f
    rfl
  revert hl; cases hp : stepPre I h' ip st with | none => exact err_ne_ok | some p =>
  rcases p with ⟨mc, st1⟩; dsimp (config := { zeta := false }) only
  cases hspOff : I.frame.spOff? with | none => exact err_ne_ok | some spOffFn =>
  dsimp (config := { zeta := false }) only
  cases hokG : (E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) with
  | false => exact err_ne_ok | true =>
  cases hbd : Nat.ble spNext h'.allocBytes with | false => exact err_ne_ok | true =>
  cases hdst : h'.dest.find? nv with | none => exact err_ne_ok | some loc =>
  cases loc with | vec _ | flag _ | slot _ _ => exact err_ne_ok | gpr rd =>
  dsimp (config := { zeta := false }) only
  cases hrd : (isAllocGpr I h'.saved rd && !(I.frame.scratch.contains rd) && rd != I.frame.sp) with
  | false => exact err_ne_ok | true =>
  cases hen : h'.entry.find? nl with | none => exact err_ne_ok | some en =>
  dsimp (config := { zeta := false }) only
  cases hsc : entryScopeOk nv en with | false => exact err_ne_ok | true =>
  dsimp only [tail]; cases hlb : lowerExprStack I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1) _
      (some nl) .empty .empty tables usesYmm spNext k_in with
  | error _ => exact err_ne_ok | ok p2 =>
  rcases p2 with ⟨cb, nv1, nl1, ip1⟩; dsimp (config := { zeta := false }) only
  cases hbe : buildEntryBaseZ I h'.nslots st1.vecWidths en.live en.liveZ
      { regs := [], slots := .empty, defs := st1.defs, vecWidths := st1.vecWidths } with
  | none => exact err_ne_ok | some baseSt =>
  dsimp (config := { zeta := false }) only
  cases hbp : bindBlockParamsZ I h'.nslots ts en.ploc en.plocZ nv1 baseSt with
  | none => exact err_ne_ok | some initSt =>
  intro hl; obtain ⟨ck, hlk, hceq⟩ := prepend_ok hl
  exact hk mc st1 spOffFn rd en cb nv1 nl1 ip1 baseSt initSt ck
    hp hspOff hokG hbd hdst hrd hen hsc hlb hbe hbp hlk hceq
private theorem lowerExprStack_jnz_var_elim {cx : VNat .bool} {t e : Expr VNat LNat rs} (hl :
    lowerExprStack I h E fn (.jnz (.var cx) t e) nv nl ip st ft fwd fwdTgts tables usesYmm spCur
    k_in = .ok (c, nv', nl', ip')) (hk : ∀ mc st1 cond inv tgt br stBr ce nv1 nl1 ip1 ct nv2 nl2 ip2
    cf, stepPre I (hL h) ip st = some (mc, st1) → findJnzCond I (hL h).nslots st1 cx
    = some cond → jnzSetup I (hL h) fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd
    = some (inv, tgt, br, stBr) → lowerExprStack I h E fn e nv (nl + 1) (ip + 1) stBr
      (if inv then (match tgt with | some j => some (tgtLab fwd j) | none => ft)
       else (match tgt with | some _ => ft | none => none)) fwd fwdTgts tables usesYmm spCur k_in =
      .ok (ce, nv1, nl1, ip1) → lowerExprStack I h E fn t nv1 nl1 ip1 stBr
      (if inv then (match tgt with | some _ => ft | none => none)
       else (match tgt with | some j => some (tgtLab fwd j) | none => ft)) fwd fwdTgts
      tables usesYmm spCur k_in = .ok (ct, nv2, nl2, ip2) → (if inv then finishJnzBranch I fn nl tgt
      e br ct ce nv2 nl2 ip2 else finishJnzBranch I fn nl tgt t br ce ct nv2 nl2 ip2) = .ok (cf,
      nv', nl', ip') → c = mc ++ cf → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  rcases p with ⟨mc, st1⟩; dsimp only
  cases hfc : findJnzCond I (hL h).nslots st1 cx with | none => exact err_ne_ok | some cond =>
  dsimp only
  cases hs : jnzSetup I (hL h) fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond fwd with
  | none => exact err_ne_ok | some p2 =>
  rcases p2 with ⟨inv, tgt, br, stBr⟩; dsimp only
  cases hle : lowerExprStack I h E fn e nv (nl + 1) (ip + 1) stBr _ fwd fwdTgts tables usesYmm
      spCur k_in with | error _ => exact err_ne_ok | ok p3 =>
  rcases p3 with ⟨ce, nv1, nl1, ip1⟩; dsimp only
  cases hlt : lowerExprStack I h E fn t nv1 nl1 ip1 stBr _ fwd fwdTgts tables usesYmm spCur k_in
      with | error _ => exact err_ne_ok | ok p4 =>
  rcases p4 with ⟨ct, nv2, nl2, ip2⟩; intro hl; obtain ⟨cf, hfin, hceq⟩ := prepend_ok hl
  exact hk mc st1 cond inv tgt br stBr ce nv1 nl1 ip1 ct nv2 nl2 ip2 cf hp hfc hs hle hlt hfin hceq
private theorem lowerExprStack_jump_elim {ts : List Ty} {j : LNat ts} {args : Tup (Arg VNat) ts}
    (hl : lowerExprStack I h E fn (.jump (rs := rs) j args) nv nl ip st ft fwd fwdTgts tables
      usesYmm spCur k_in = .ok (c, nv', nl', ip'))
    (hk : ∀ mc st1 en argTgts sc st2, stepPre I (hL h) ip st = some (mc, st1) →
      (hL h).entry.find? j = some en → jumpTargets I args en.ploc = some argTgts →
      (en.live ++ argTgts).all (fun p => jumpLocOk I (hL h).nslots p.2) = true →
      shuffle I (hL h).nslots (hL h).saved st1 (en.live ++ argTgts)
        ((hL h).deadFlags.getD ip false) = some (sc, st2) →
      entryZOk I st2 en argTgts = true → c = mc ++ sc ++ (if ft == some (tgtLab fwd j) then []
        else I.gpr.jmp (lname fn (tgtLab fwd j))) → nv' = nv → nl' = nl → ip' = ip + 1 → P) :
    P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  rcases p with ⟨mc, st1⟩
  cases hen : (hL h).entry.find? j with | none => exact err_ne_ok | some en =>
  dsimp only
  cases hjt : jumpTargets I args en.ploc with | none => exact err_ne_ok | some argTgts =>
  dsimp only; cases hlocs : (en.live ++ argTgts).all (fun p => jumpLocOk I (hL h).nslots p.2) with
  | false => exact err_ne_ok | true =>
  cases hsh : shuffle I (hL h).nslots (hL h).saved st1 (en.live ++ argTgts)
      ((hL h).deadFlags.getD ip false) with | none => exact err_ne_ok | some p2 =>
  rcases p2 with ⟨sc, st2⟩; dsimp only
  cases hez : entryZOk I st2 en argTgts with | false => exact err_ne_ok | true =>
  intro hl; cases hl; exact hk mc st1 en argTgts sc st2 hp hen hjt hlocs hsh hez rfl rfl rfl rfl
private theorem lowerTailStack_ok {mc tail : List I.Directive} {ts : List Ty}
    {args : Tup (Arg VNat) ts} {locs : Tup (AbiReg I.Reg I.VReg) ts}
    {r : List I.Directive × Nat × Nat × Nat}
    (hl : lowerTailStack I h E st mc tail args locs nv nl ip tables usesYmm k_in = .ok r) :
    lowerTail I (hL h) (effExtStack I h E tables k_in) st mc tail args locs nv nl ip []
      usesYmm = .ok r := by
  delta lowerTailStack at hl; dsimp only at hl; revert hl
  cases hat : abiTargets I args locs with | none => exact err_ne_ok | some tgts =>
  dsimp only; cases hsh : shuffle I (hL h).nslots (hL h).saved st tgts
      ((hL h).deadFlags.getD ip false) with | none => exact err_ne_ok | some p =>
  intro hl; delta lowerTail; rw [hat]; dsimp only; rw [hsh, fnRestoreEpilogue_effExtStack]; exact hl
private theorem lowerExprStack_ret_elim {vs : Tup (Arg VNat) rs}
    {r : List I.Directive × Nat × Nat × Nat} (hl : lowerExprStack I h E fn (.ret vs) nv nl ip st ft
      fwd fwdTgts tables usesYmm spCur k_in = .ok r) (hk : ∀ mc st1 rL, stepPre I (hL h) ip
      st = some (mc, st1) → I.assignRets rs = some rL → lowerTail I (hL h)
      (effExtStack I h E tables k_in) st1 mc I.frame.ret vs rL nv nl ip [] usesYmm = .ok r → P) :
    P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  cases har : I.assignRets rs with | none => exact err_ne_ok | some rL =>
  intro hl; exact hk p.1 p.2 rL hp har (lowerTailStack_ok hl)
private theorem lowerExprStack_exit_elim {as : List Ty} {f : Sym} {args : Tup (Arg VNat) as}
    {r : List I.Directive × Nat × Nat × Nat} (hl : lowerExprStack I h E fn (.exit (rs := rs) f args)
      nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in = .ok r) (hk : ∀ mc st1 aL, stepPre I
      (hL h) ip st = some (mc, st1) → I.assignArgs as = some aL → E.exits.contains f = true
      → lowerTail I (hL h) (effExtStack I h E tables k_in) st1 mc (I.frame.exitJmp f) args
      aL nv nl ip [] usesYmm = .ok r → P) : P := by
  dsimp only [lowerExprStack] at hl; revert hl
  cases hp : stepPre I (hL h) ip st with | none => exact err_ne_ok | some p =>
  cases haa : I.assignArgs as with | none => exact err_ne_ok | some aL =>
  dsimp only; cases hex : E.exits.contains f with | false => exact err_ne_ok | true =>
  intro hl; exact hk p.1 p.2 aL hp haa hex (lowerTailStack_ok hl)
private theorem lowerBlocksStack_cons_none_elim {ts : List Ty} {sig : List (List Ty)}
    {b : Tup VNat ts → Expr VNat LNat rs} {bs : Blocks VNat LNat rs sig} {lid : Nat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} (hfw : fwd.find? lid = none) (hl : lowerBlocksStack
      I h E fn (.cons b bs) lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur k_in = .ok (c,
      nv', nl', ip')) (hk : ∀ en baseSt initSt cbb nv1 nl1 ip1 cr, (hL h).entry.find? lid =
      some en → entryScopeOk nv en = true → buildEntryBaseZ I (hL h).nslots vw en.live
      en.liveZ { regs := [], slots := .empty, defs := defs, vecWidths := vw } = some baseSt →
      bindBlockParamsZ I (hL h).nslots ts en.ploc en.plocZ nv baseSt = some initSt →
      lowerExprStack I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt
        (firstNonFwd fwd bs (lid + 1) ft) fwd fwdTgts tables usesYmm spCur k_in =
        .ok (cbb, nv1, nl1, ip1) →
      lowerBlocksStack I h E fn bs (lid + 1) nv1 nl1 ip1 defs vw ft fwd fwdTgts tables usesYmm
        spCur k_in = .ok (cr, nv', nl', ip') → c = (I.frame.label (lname fn lid) :: cbb) ++ cr →
      P) : P := by
  dsimp only [lowerBlocksStack] at hl; rw [hfw] at hl; dsimp only at hl; revert hl
  cases hen : (hL h).entry.find? lid with | none => exact err_ne_ok | some en =>
  dsimp only; cases hsc : entryScopeOk nv en with | false => exact err_ne_ok | true =>
  cases hbb : buildEntryBaseZ I (hL h).nslots vw en.live en.liveZ
      { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
  | none => exact err_ne_ok | some baseSt =>
  dsimp only; cases hbp : bindBlockParamsZ I (hL h).nslots ts en.ploc en.plocZ nv baseSt with
  | none => exact err_ne_ok | some initSt =>
  dsimp only
  cases hlb : lowerExprStack I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt
      (firstNonFwd fwd bs (lid + 1) ft) fwd fwdTgts tables usesYmm spCur k_in with
  | error _ => exact err_ne_ok | ok p =>
  rcases p with ⟨cbb, nv1, nl1, ip1⟩; intro hl; obtain ⟨cr, hr, hceq⟩ := prepend_ok hl
  exact hk en baseSt initSt cbb nv1 nl1 ip1 cr hen hsc hbb hbp hlb hr hceq
private theorem lowerBlocksStack_cons_some_elim {ts : List Ty} {sig : List (List Ty)} {b : Tup VNat
    ts → Expr VNat LNat rs} {bs : Blocks VNat LNat rs sig} {lid fwdTgt : Nat} {defs : Trie DefFact}
    {vw : Trie SlotWidth} (hfw : fwd.find? lid = some fwdTgt) (hl : lowerBlocksStack I h E fn (.cons
    b bs) lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur k_in = .ok (c, nv', nl', ip'))
    (hk : ∀ j', blockTrampoline? I (hL h) defs vw lid nv ip b = some j' → ((tgtLab fwd
    j').beq fwdTgt && (fwd.find? fwdTgt).isNone) = true → lowerBlocksStack I h E fn bs (lid + 1) (nv
    + ts.length) nl (ip + 1) defs vw ft fwd fwdTgts tables usesYmm spCur k_in = .ok (c, nv', nl',
    ip') → P) : P := by
  dsimp only [lowerBlocksStack] at hl; rw [hfw] at hl; dsimp only at hl; revert hl
  cases hbt : blockTrampoline? I (hL h) defs vw lid nv ip b with
  | none => exact err_ne_ok | some j' =>
  dsimp only; cases hgd : ((tgtLab fwd j').beq fwdTgt && (fwd.find? fwdTgt).isNone) with
  | false => exact err_ne_ok | true =>
  intro hl; exact hk j' hbt hgd hl
end StackElim
/-! ## 1. `StackArgsMem` → `∃ ws, StackWordsHold ∧ array64` -/
private theorem bv64_add_8_succ (base : BitVec 64) (si : Nat) :
    base + BitVec.ofNat 64 (8 * si) + 8 = base + BitVec.ofNat 64 (8 * (si + 1)) := by
  rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add, Nat.mul_succ]
/-- Extract a contiguous 64-bit word array satisfying `StackWordsHold` from `StackArgsMem`. -/
private theorem assignSigStack_cons_elim {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg}
    {vs : List I.VReg} {si : Nat} {loc : AbiLoc I.Reg I.VReg t} {ls : Tup (AbiLoc I.Reg I.VReg) ts}
    {P : Prop} (h : I.assignSigStack (t :: ts) gs vs si = some (loc, ls))
    (hgpr : ∀ r gs', gs = r :: gs' → loc = .gpr r → I.assignSigStack ts gs' vs si = some ls →
      (t = .bool ∨ ∃ n ∈ I.frame.bitWidths, t = .bits n) → P)
    (hstk : gs = [] → loc = .stack si → I.assignSigStack ts [] vs (si + 1) = some ls →
      ¬IsVecBankTy t → P)
    (hvec : ∀ v vs', vs = v :: vs' → loc = .vec v → I.assignSigStack ts gs vs' si = some ls →
      I.vec.isAbiVec t = true → ((∃ f, t = .float f) ∨ (∃ a b, t = .pair a b)) → P) : P := by
  cases t with
  | bool => cases gs with
    | nil =>
      obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hstk rfl rfl hl id
    | cons r gs' =>
      obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hgpr r gs' rfl rfl hl (.inl rfl)
  | bits n =>
    cases gs with
    | nil =>
      dsimp only [Isa.assignSigStack] at h; rega_peelF hb at h
      obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hstk rfl rfl hl id
    | cons r gs' =>
      dsimp only [Isa.assignSigStack] at h; rega_peelF hb at h
      obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact hgpr r gs' rfl rfl hl (.inr ⟨n, List.contains_iff_mem.mp hb, rfl⟩)
  | float f | pair a b => cases vs with
    | nil => cases h
    | cons v vs' =>
      dsimp only [Isa.assignSigStack] at h; rega_peelF hv at h
      obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      first | exact hvec v vs' rfl rfl hl hv (.inl ⟨f, rfl⟩)
            | exact hvec v vs' rfl rfl hl hv (.inr ⟨a, b, rfl⟩)
private theorem stackArgsMem_to_exists_array64 (I : Isa) (base : BitVec 64) : ∀ {ts : List Ty} {gs :
    List I.Reg} {vs : List I.VReg} {si : Nat} {locs : Tup (AbiLoc I.Reg I.VReg) ts} {args : Tup Val
    ts} {M : Mem 64}, I.assignSigStack ts gs vs si = some locs → StackArgsMem base locs args M → ∃
    ws : List (BitVec 64), StackWordsHold si ws locs args ∧ array64 (base + BitVec.ofNat 64 (8 *
    si)) ws M := by
  intro ts; induction ts with
  | nil => intro _ _ _ locs args _ _ hmem; cases locs; cases args; exact ⟨[], rfl, hmem⟩
  | cons t ts ih =>
    intro gs vs si locs args M h hmem; rcases locs with ⟨loc, ls⟩; rcases args with ⟨a, args⟩
    refine assignSigStack_cons_elim h (fun _ _ _ hloc h' _ => by subst hloc; exact ih h' hmem)
      (fun _ hloc h' _ => ?_) (fun _ _ _ hloc h' _ _ => by subst hloc; exact ih h' hmem)
    subst hloc; obtain ⟨m1, m2, hu, hd, ⟨w, hgw, hcell⟩, hrest⟩ := sep_iff.mp hmem
    obtain ⟨ws', hws', harr⟩ := ih h' hrest
    exact ⟨w :: ws', ⟨rfl, hgw, hws'⟩, by
      rw [array64_cons, bv64_add_8_succ]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hcell, harr⟩⟩
/-! ## 2. Frame-Bridging (`effExtStack`) & Separation-Logic Helpers -/
private def StackHyps (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Ext)
    (Γ : Env) (s₀ : T.mach.MData) (n nX k_in : Nat) (bound : Sym → Nat) (tables : List CallTable)
    (ro : RoState) : Prop :=
  FrameStackOk T ∧ T.LabelsUnique host ∧ T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp) ∧
  effFrameStack T.toIsa hints E tables k_in ≤ n ∧ n + T.frame.raBytes + 8 * k_in ≤ 2 ^ 64 ∧
  (∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved) ∧ hints.saved.Nodup ∧
  (∀ g as bs, (g, as, bs) ∈ E.callees → T.FnSpecRoStack host ro g (Γ g as bs) (bound g) nX ∧
    effFrameStack T.toIsa hints E tables k_in + T.frame.raBytes + bound g ≤ n) ∧
  (∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) ∧ T.TablesOk host tables ∧ T.RoAddrOk host ro
open LeanQbe.T.FC.Fields in fc_fields StackHyps =>
  frameStackOk, unique, spE, frame_le, stack_bound, saved_cs, saved_nodup,
  callees, exits, tablesOk, roAddrOk
private theorem StackHyps.toBase {T : Target} {host : T.mach.Host} {hints : T.toIsa.Hints}
    {E : Ext} {Γ : Env} {s₀ : T.mach.MData} {n nX k_in : Nat} {bound : Sym → Nat}
    {tables : List CallTable} {ro : RoState}
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro) :
    Hyps T host (hL hints) (effExtStack T.toIsa hints E tables k_in) Γ s₀ n nX bound [] ro where
  unique := hy.unique; spE := hy.spE; frame_le := effFrame_effExtStack .. ▸ hy.frame_le
  frame_bound := effFrame_effExtStack .. ▸ Nat.le_trans (Nat.add_le_add_right hy.frame_le
    T.frame.raBytes) (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound)
  stack_bound := Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound
  saved_cs := hy.saved_cs; saved_nodup := hy.saved_nodup; callees := fun _ _ _ h => nomatch h
  exits := hy.exits; tablesOk := T.TablesOk_nil host; roAddrOk := hy.roAddrOk
private theorem array64_split_at (a : BitVec 64) (xs : List (BitVec 64)) {j : Nat}
    (hj : j < xs.length) : array64 a xs = (cell64 (a + BitVec.ofNat 64 (8 * j)) xs[j] ⋆
      (array64 a (xs.take j) ⋆ array64 (a + BitVec.ofNat 64 (8 * (j + 1))) (xs.drop (j + 1)))) := by
  have h1 := array64_splice_eq a (xs.take j) [xs[j]] (xs.drop (j + 1))
  rwa [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
    List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hj), List.length_singleton,
    array64_single] at h1
private theorem exitStack_split {T : Target} {sp : BitVec 64} {n k : Nat}
    (hn : n + T.frame.raBytes + 8 * k ≤ 2 ^ 64) : T.ExitStack sp n k =
      (T.Exit sp n ⋆ region (sp + BitVec.ofNat 64 T.frame.raBytes) (8 * k)) := by
  unfold Target.ExitStack Target.Exit
  rw [region_split hn, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
/-! ## 3. Label-Cleanliness & Label-Uniqueness for `lowerFnStack` -/
section Labels
variable {I : Isa}
private theorem loadInStackArgsGo_clean (hcl : LabelClean I) (h : I.Hints) (tmp : I.Reg) :
    ∀ (j count : Nat), NoLab I (loadInStackArgsGo I h tmp j count)
  | _, 0 => NoLab.nil
  | j, count + 1 => ((hcl.slotLd _ _).append (hcl.slotSt _ _)).append
      (loadInStackArgsGo_clean hcl h tmp (j + 1) count)
private theorem canonAbiCodeStack_clean (hcl : LabelClean I) :
    ∀ {ts : List Ty} (locs : Tup (AbiLoc I.Reg I.VReg) ts) (sk : List Bool),
      NoLab I (canonAbiCodeStack I locs sk)
  | [], (), _ => NoLab.nil
  | _ :: _, (.gpr _, ls), sk => by
    dsimp only [canonAbiCodeStack]; refine NoLab.append ?_ (canonAbiCodeStack_clean hcl ls sk.tail)
    cases sk.headD false <;> first | exact hcl.canonAbi _ _ | exact NoLab.nil
  | _ :: _, (.vec _, ls), sk | _ :: _, (.stack _, ls), sk => canonAbiCodeStack_clean hcl ls sk.tail
private theorem fnPrologueSaveStack_clean (hcl : LabelClean I) (h : I.Hints) (E : Ext)
    (tables : List CallTable) (k_in : Nat) : NoLab I (fnPrologueSaveStack I h E tables k_in) := by
  rw [← fnPrologueSave_effExtStack]
  exact fnPrologueSave_clean hcl (hL h) (effExtStack I h E tables k_in) []
private theorem labels_step {I : Isa} {fn : Sym} {nv nv1 nv' nl nl' : Nat}
    {mc c1 ck c : List I.Directive} (hle : nv ≤ nv1) (hceq : c = (mc ++ c1) ++ ck)
    (hrec : nv1 ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') ck))
    (hc : LabelClean I → NoLab I mc ∧ NoLab I c1) :
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c) :=
  ⟨Nat.le_trans hle hrec.1, hrec.2.1,
   fun hcl => hceq ▸ (hrec.2.2 hcl).pre ((hc hcl).1.append (hc hcl).2)⟩
mutual
private theorem lowerExprStack_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {k_in : Nat} {fn : Sym} {rs : List Ty}
    (e : Expr VNat LNat rs) {nv nl ip : Nat} {st : SymState I} {ft : Option Nat}
    {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {c : List I.Directive} {nv' nl' ip' : Nat}
    (he : lowerExprStack I h E fn e nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
      .ok (c, nv', nl', ip')) :
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c) := by
  cases e with
  | let_ op k =>
    exact lowerExprStack_let_elim he fun _ _ _ _ _ hpre hop hr hceq =>
      labels_step (Nat.le_add_right _ _) hceq (lowerExprStack_labels_aux _ hr) fun hcl =>
        ⟨stepPre_clean hcl hpre, lowerOp_clean hcl hop⟩
  | roAddr sym k =>
    exact lowerExprStack_roAddr_elim he fun _ _ _ _ _ hpre hro hr hceq =>
      labels_step (Nat.le_succ _) hceq (lowerExprStack_labels_aux (k nv) hr) fun hcl =>
        ⟨stepPre_clean hcl hpre, lowerRoAddr_clean hcl hro⟩
  | fnAddr _ _ | callInd _ _ _ => exact err_ne_ok he
  | load t a k =>
    exact lowerExprStack_load_elim he fun _ _ _ _ _ hpre hld hr hceq => labels_step (Nat.le_succ _)
      hceq (lowerExprStack_labels_aux (k nv) hr) fun hcl =>
        ⟨stepPre_clean hcl hpre, lowerLoad_clean hcl hld⟩
  | store v a k =>
    exact lowerExprStack_store_elim he fun _ _ _ _ _ hpre hst hr hceq => labels_step (Nat.le_refl _)
      hceq (lowerExprStack_labels_aux k hr) fun hcl =>
        ⟨stepPre_clean hcl hpre, lowerStore_clean hcl hst⟩
  | call _ args k _ =>
    refine lowerExprStack_call_elim he fun _ _ _ _ _ _ _ _ _ hpre _ _ _ _ hsh _ hr hceq => ?_
    subst hceq; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl => (h3 hcl).pre (((((stepPre_clean
      hcl hpre).append (shuffle_clean hcl hsh)).append (canonAbiCodeStack_clean hcl _ _)).append
      (preCallVzero_clean hcl _)).append (hcl.call _))⟩
  | callTable tbl idx args k =>
    refine lowerExprStack_callTable_elim he fun _ _ idxReg _ _ iSa _ _ st2 _ _
      hpre hidxR _ _ _ _ _ hsh _ hr hceq => ?_; subst hceq
    obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2, fun hcl => (h3 hcl).pre ((((((stepPre_clean
      hcl hpre).append (shuffle_clean hcl hsh)).append (canonAbiCodeStack_clean hcl _ _)).append
      ?_).append (preCallVzero_clean hcl _)).append (hcl.callTable idxReg tbl.name hidxR))⟩
    cases abiHeld I st2.regs st2.zeroExt32 i32 idxReg iSa <;>
      first | exact hcl.canonAbi i32 idxReg | exact NoLab.nil
  | stackalloc size align body k =>
    refine lowerExprStack_stackalloc_elim he fun _ _ spOffFn rd _ _ _ nl1 _ _ _ _
      hpre hsp _ _ _ _ _ _ hb _ _ hr hceq => ?_; subst hceq
    obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux (body nv nl) hb
    obtain ⟨b1, b2, b3⟩ := lowerExprStack_labels_aux _ hr
    have hnl_nl1 : nl ≤ nl1 := Nat.le_trans (Nat.le_succ _) a2
    exact ⟨Nat.le_trans (Nat.le_succ _) (Nat.le_trans a1 (Nat.le_trans (Nat.le_add_right _ _) b1)),
      Nat.le_trans hnl_nl1 b2, fun hcl => ((((a3 hcl).pre ((stepPre_clean hcl hpre).append
      (hcl.spOff spOffFn rd _ hsp))).append ((LabOk.single hcl _).mono fun _ hl => ⟨nl, Nat.le_refl
      _, Nat.lt_succ_self _, hl⟩) (fun _ ha hb' => lrange_disj ha hb' (Or.inr (Nat.le_refl _))) (fun
      _ h' => h'.elim (fun ha => lrange_mono ha (Nat.le_succ nl) (Nat.le_refl _)) (fun hb' =>
      lrange_mono hb' (Nat.le_refl _) a2))).append (b3 hcl) (fun _ ha hb' => lrange_disj ha hb'
      (Or.inl (Nat.le_refl _))) (fun _ h' => h'.elim (fun ha => lrange_mono ha (Nat.le_refl _) b2)
      (fun hb' => lrange_mono hb' hnl_nl1 (Nat.le_refl _))))⟩
  | jnz cond t e =>
    cases cond with
    | imm b =>
      refine lowerExprStack_jnz_imm_elim he fun _ _ _ hpre hr hceq => ?_; subst hceq
      cases b <;> dsimp only [ite, dite] at hr <;> (
        obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
        exact ⟨h1, h2, fun hcl => (h3 hcl).pre (stepPre_clean hcl hpre)⟩)
    | var cx =>
      refine lowerExprStack_jnz_var_elim he fun _ _ _ inv _ _ _ _ _ _ _ _ _ _ _ _
        hpre _ hs he₁ he₂ hr hceq => ?_; subst hceq
      obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux e he₁
      obtain ⟨b1, b2, b3⟩ := lowerExprStack_labels_aux t he₂
      cases inv <;> (
        obtain ⟨rfl, rfl, hc⟩ := finishJnz_ok hr
        exact ⟨Nat.le_trans a1 b1, Nat.le_trans (Nat.le_succ _) (Nat.le_trans a2 b2), fun hcl =>
          (LabOk.jnz hcl (jnzSetup_clean hcl hs) ⟨Nat.lt_succ_self _, a2, b2⟩ (a3 hcl) (b3 hcl)
            (by rcases hc with h | h <;> simp [h])).pre (stepPre_clean hcl hpre)⟩)
  | jump j args =>
    refine lowerExprStack_jump_elim he fun _ _ _ _ _ _ hpre _ _ _ hsh _ hceq hnve hnle _ => ?_
    subst hceq hnve hnle
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun hcl =>
      LabOk.clean (((stepPre_clean hcl hpre).append (shuffle_clean hcl hsh)).append ?_)⟩
    cases ft == some (tgtLab fwd j) <;> first | exact hcl.jmp _ | exact NoLab.nil
  | ret _ =>
    exact lowerExprStack_ret_elim he fun _ _ _ hpre _ hlt => by
      obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec hlt
      exact ⟨Nat.le_refl _, Nat.le_refl _,
        fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl hpre) hcl.ret)⟩
  | exit _ _ =>
    exact lowerExprStack_exit_elim he fun _ _ _ hpre _ _ hlt => by
      obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec hlt
      exact ⟨Nat.le_refl _, Nat.le_refl _,
        fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl hpre) (hcl.exitJmp _))⟩
  | hlt =>
    dsimp only [lowerExprStack] at he; cases he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => LabOk.clean NoLab.nil⟩
  | group bodies k =>
    exact lowerExprStack_group_elim he fun _ _ nl1 _ _ he₁ hr hceq => by
      subst hceq; obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux _ he₁
      obtain ⟨b1, b2, b3⟩ := lowerBlocksStack_labels_aux _ hr
      have hnl_nl1 : nl ≤ nl1 := Nat.le_trans (Nat.le_add_right _ _) a2
      exact ⟨Nat.le_trans a1 b1, Nat.le_trans hnl_nl1 b2, fun hcl => (a3 hcl).append (b3 hcl a2)
        (fun _ h1 h2 => h2.elim (fun h2 => lrange_disj h1 h2 (Or.inr (Nat.le_refl _)))
          (fun h2 => lrange_disj h1 h2 (Or.inl (Nat.le_refl _))))
        (fun _ h => by rcases h with h | h | h
                       · exact lrange_mono h (Nat.le_add_right _ _) b2
                       · exact lrange_mono h (Nat.le_refl _) (Nat.le_trans a2 b2)
                       · exact lrange_mono h hnl_nl1 (Nat.le_refl _))⟩
termination_by structural e
private theorem lowerBlocksStack_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {k_in : Nat} {fn : Sym} {rs : List Ty}
    {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig) {lid nv nl ip : Nat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} {ft : Option Nat} {fwd : Trie Nat}
    {fwdTgts : Trie Bool} {spCur : Nat} {c : List I.Directive} {nv' nl' ip' : Nat}
    (he : lowerBlocksStack I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur
      k_in = .ok (c, nv', nl', ip')) : nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → lid + sig.length ≤ nl →
      LabOk I (fun l => lrange fn lid (lid + sig.length) l ∨ lrange fn nl nl' l) c) := by
  cases bs with
  | nil =>
    dsimp only [lowerBlocksStack] at he; cases he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => LabOk.clean NoLab.nil⟩
  | cons b bs =>
    rename_i ts sig'; have hlen : lid + (ts :: sig').length = (lid + 1) + sig'.length := by
      rw [List.length_cons, Nat.add_comm sig'.length 1, ← Nat.add_assoc]
    cases hfw : fwd.find? lid with
    | some _ =>
      refine lowerBlocksStack_cons_some_elim hfw he fun _ _ _ hr => ?_
      obtain ⟨b1, b2, b3⟩ := lowerBlocksStack_labels_aux bs hr
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) b1, b2, fun hcl hlid => ?_⟩; rw [hlen] at hlid ⊢
      exact (b3 hcl hlid).mono fun _ hl =>
        hl.imp (fun h => lrange_mono h (Nat.le_succ lid) (Nat.le_refl _)) id
    | none =>
      refine lowerBlocksStack_cons_none_elim hfw he fun _ _ _ cb nv1 nl1 ip1 _ _ _ _ _ he₁ hr hceq
        => ?_; subst hceq
      obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux _ he₁
      obtain ⟨b1, b2, b3⟩ := lowerBlocksStack_labels_aux bs hr
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans a1 b1), Nat.le_trans a2 b2,
        fun hcl hlid => ?_⟩; rw [hlen] at hlid ⊢
      refine ((LabOk.single hcl _).mono (S' := lrange fn lid (lid + 1))
        fun _ hl => ⟨lid, Nat.le_refl _, Nat.lt_succ_self _, hl⟩).append
        ((a3 hcl).append (b3 hcl (Nat.le_trans hlid a2))
          (fun _ h1 h2 => h2.elim (fun h2 => lrange_disj h1 h2 (Or.inr hlid))
            (fun h2 => lrange_disj h1 h2 (Or.inl (Nat.le_refl _)))) (fun _ h => h))
        (fun _ h1 h2 => by
          rcases h2 with h2 | h2 | h2
          · exact lrange_disj h1 h2 (Or.inl (Nat.le_trans (Nat.le_add_right _ _) hlid))
          · exact lrange_disj h1 h2 (Or.inl (Nat.le_refl _))
          · exact lrange_disj h1 h2 (Or.inl (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hlid
            a2))))
        (fun _ h => by rcases h with h | h | h | h
                       · exact Or.inl (lrange_mono h (Nat.le_refl _) (Nat.le_add_right _ _))
                       · exact Or.inr (lrange_mono h (Nat.le_refl _) b2)
                       · exact Or.inl (lrange_mono h (Nat.le_succ lid) (Nat.le_refl _))
                       · exact Or.inr (lrange_mono h a2 (Nat.le_refl _)))
termination_by structural bs
end
private theorem lowerExprStack_nv_le {h : I.Hints} {E : Ext} {tables : List CallTable} {usesYmm :
    Bool} {k_in : Nat} {fn : Sym} {rs : List Ty} {e : Expr VNat LNat rs} {nv nl ip : Nat} {st :
    SymState I} {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {c : List
    I.Directive} {nv' nl' ip' : Nat} (he : lowerExprStack I h E fn e nv nl ip st ft fwd fwdTgts
    tables usesYmm spCur k_in = .ok (c, nv', nl', ip')) : nv ≤ nv' ∧ nl ≤ nl' :=
  have hl := lowerExprStack_labels_aux e he; ⟨hl.1, hl.2.1⟩
/-- Peel all validation and lowering steps of `lowerFnStack` without `split`. -/
private theorem lowerFnStack_elim {hints : I.Hints} {E : Ext} {tables : List CallTable} {f : Fn}
    {code : List I.Directive} {P : Prop} (hf : lowerFnStack I hints E f tables = .ok code)
    (hk : ∀ argL retL unpackCode st0 c nv' nl' ip',
      (listNodup hints.saved = true ∧ ∀ r ∈ hints.saved, I.frame.calleeSaved.contains r = true) →
      I.assignArgsStack f.as = some argL → I.assignRets f.rs = some retL →
      ((I.stackArgCount f.as = 0 ∧ unpackCode = []) ∨
        (I.stackArgCount f.as ≠ 0 ∧ I.stackArgCount f.as ≤ hints.nslots ∧
          ∃ tmp, I.frame.callIdxReg? = some tmp ∧
            unpackCode = loadInStackArgs I hints tmp (I.stackArgCount f.as))) →
      bindAbiParamsStack I hints.outSlots hints.nslots argL 0
        { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } = some st0 →
      lowerExprStack I hints E f.name (f.body VNat LNat (Tup.levels f.as 0))
        f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm (hL hints) f) 0
        (I.stackArgCount f.as) = .ok (c, nv', nl', ip') →
      code = I.frame.label f.name ::
        (fnPrologueSaveStack I hints E tables (I.stackArgCount f.as) ++ unpackCode ++ c) → P) : P
          := by
  dsimp only [lowerFnStack] at hf; revert hf
  cases hsv : (listNodup hints.saved && hints.saved.all (I.frame.calleeSaved.contains ·)) with
  | false => exact err_ne_ok | true =>
  simp only [Bool.and_eq_true, List.all_eq_true] at hsv
  cases haa : I.assignArgsStack f.as with | none => exact err_ne_ok | some argL =>
  cases har : I.assignRets f.rs with | none => exact err_ne_ok | some retL =>
  dsimp only; let u : Except String (List I.Directive) :=
    if I.stackArgCount f.as == 0 then Except.ok []
    else if !Nat.ble (I.stackArgCount f.as) hints.nslots then Except.error "fn: stack arg slots"
    else match I.frame.callIdxReg? with
      | none => Except.error "fn: stack arg tmp"
      | some tmp => Except.ok (loadInStackArgs I hints tmp (I.stackArgCount f.as))
  change (match u with | Except.error e => Except.error e | Except.ok uc => _) = Except.ok code → _
  cases huc : u with | error _ => exact err_ne_ok | ok unpackCode =>
  dsimp only; have hucSpec : (I.stackArgCount f.as = 0 ∧ unpackCode = []) ∨
      (I.stackArgCount f.as ≠ 0 ∧ I.stackArgCount f.as ≤ hints.nslots ∧
        ∃ tmp, I.frame.callIdxReg? = some tmp ∧
          unpackCode = loadInStackArgs I hints tmp (I.stackArgCount f.as)) := by
    dsimp only [u] at huc; revert huc
    cases h0 : (I.stackArgCount f.as == 0) with
    | true => intro huc; cases huc; exact Or.inl ⟨beq_iff_eq.mp h0, rfl⟩
    | false =>
      cases hble : Nat.ble (I.stackArgCount f.as) hints.nslots with
      | false => exact err_ne_ok | true =>
      cases htmp : I.frame.callIdxReg? with | none => exact err_ne_ok | some tmp =>
      intro huc; cases huc
      exact Or.inr ⟨fun h => by simp [h] at h0, Nat.ble_eq.mp hble, tmp, rfl, rfl⟩
  cases hb : bindAbiParamsStack I hints.outSlots hints.nslots argL 0
      { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
  | none => exact err_ne_ok | some st0 =>
  dsimp only; cases hle : lowerExprStack I hints E f.name (f.body VNat LNat (Tup.levels f.as 0))
      f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm (hL hints) f) 0
      (I.stackArgCount f.as) with | error _ => exact err_ne_ok | ok p =>
  intro hf; cases hf
  exact hk argL retL unpackCode st0 p.1 p.2.1 p.2.2.1 p.2.2.2 hsv haa har hucSpec hb hle rfl
private theorem lowerFnStack_labOk {hints : I.Hints} {E : Ext} {tables : List CallTable} {f : Fn}
    {code : List I.Directive} (hcl : LabelClean I) (hf : lowerFnStack I hints E f tables = .ok code)
    : LabOk I (fun l => l = f.name ∨ ∃ j, l = lname f.name j) code :=
  lowerFnStack_elim hf fun _ _ unpackCode _ c _ _ _ _ _ _ hucSpec _ hle hceq => by
    subst hceq; have hucC : NoLab I unpackCode := by
      rcases hucSpec with ⟨_, rfl⟩ | ⟨_, _, tmp, _, rfl⟩
      · exact NoLab.nil
      · exact loadInStackArgsGo_clean hcl hints tmp 0 _
    exact (LabOk.single hcl f.name).append (((lowerExprStack_labels_aux _ hle).2.2 hcl).pre
      ((fnPrologueSaveStack_clean hcl hints E tables (I.stackArgCount f.as)).append hucC))
      (fun _ h1 h2 => h2.elim fun _ h => lname_ne (h.2.2 ▸ h1))
      (fun _ h => h.imp id fun h2 => h2.elim fun j h => ⟨j, h.2.2⟩)
/-- Labels of a function lowered by `lowerFnStack` are pairwise distinct. -/
public theorem lowerFnStack_labelsUnique {hints : I.Hints} {E : Ext} {tables : List CallTable}
    {f : Fn} {code : List I.Directive} (hcl : LabelClean I)
    (h : lowerFnStack I hints E f tables = .ok code) :
    ∀ (i j : Nat) l, code[i]? = some (I.frame.label l) →
      code[j]? = some (I.frame.label l) → i = j := (lowerFnStack_labOk hcl h).1
/-- Every label emitted by `lowerFnStack` is either `f.name` or `lname f.name j`. -/
public theorem lowerFnStack_label_mem {hints : I.Hints} {E : Ext} {tables : List CallTable}
    {f : Fn} {code : List I.Directive} (hcl : LabelClean I)
    (h : lowerFnStack I hints E f tables = .ok code) {l : Sym} (hm : I.frame.label l ∈ code) :
    l = f.name ∨ ∃ j, l = lname f.name j := (lowerFnStack_labOk hcl h).2 l hm
/-- Every successfully lowered `lowerFnStack` code list begins with `I.frame.label f.name`. -/
public theorem lowerFnStack_head_label {hints : I.Hints} {E : Ext} {tables : List CallTable}
    {f : Fn} {code : List I.Directive} (h : lowerFnStack I hints E f tables = .ok code) :
    code.head? = some (I.frame.label f.name) :=
  lowerFnStack_elim h fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hceq => hceq ▸ rfl
end Labels
/-! ## 4. Function Entry & Incoming Stack-Argument Unpacking -/
section StackCore
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop}
  {hints : T.toIsa.Hints} {E : Ext} {tables : List CallTable} {ro : RoState} {usesYmm : Bool}
  {Γ : Env} {fn : Sym} {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX k_in : Nat}
  {Rf : Mem 64 → Prop} {bound : Sym → Nat} {rs : List Ty} {Q : Post rs} {X : XPost}
private theorem assignSigStack_gpr {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg} {vs : List
    I.VReg} {si : Nat} {r : I.Reg} {ls : Tup (AbiLoc I.Reg I.VReg) ts} (h : I.assignSigStack (t ::
    ts) gs vs si = some (.gpr r, ls)) : ∃ gs', gs = r :: gs' ∧ I.assignSigStack ts gs' vs si = some
    ls ∧ (t = .bool ∨ ∃ n ∈ I.frame.bitWidths, t = .bits n) :=
  assignSigStack_cons_elim h (fun _ _ h1 h2 h3 h4 => by cases h2; exact ⟨_, h1, h3, h4⟩)
    (fun _ h2 _ _ => by cases h2) (fun _ _ _ h2 _ _ _ => by cases h2)
private theorem assignSigStack_vec {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg} {vs : List
    I.VReg} {si : Nat} {v : I.VReg} {ls : Tup (AbiLoc I.Reg I.VReg) ts} (h : I.assignSigStack (t ::
    ts) gs vs si = some (.vec v, ls)) : ∃ vs', vs = v :: vs' ∧ I.assignSigStack ts gs vs' si = some
    ls ∧ I.vec.isAbiVec t = true ∧ ((∃ f, t = .float f) ∨ (∃ a b, t = .pair a b)) :=
  assignSigStack_cons_elim h (fun _ _ _ h2 _ _ => by cases h2) (fun _ h2 _ _ => by cases h2)
    (fun _ _ h1 h2 h3 h4 h5 => by cases h2; exact ⟨_, h1, h3, h4, h5⟩)
private theorem assignSigStack_stack {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg}
    {vs : List I.VReg} {si j : Nat} {ls : Tup (AbiLoc I.Reg I.VReg) ts}
    (h : I.assignSigStack (t :: ts) gs vs si = some (.stack j, ls)) :
    gs = [] ∧ j = si ∧ I.assignSigStack ts [] vs (si + 1) = some ls ∧ ¬IsVecBankTy t :=
  assignSigStack_cons_elim h (fun _ _ _ h2 _ _ => by cases h2)
    (fun h1 h2 h3 h4 => by cases h2; exact ⟨h1, rfl, h3, h4⟩) (fun _ _ _ h2 _ _ _ => by cases h2)
private def filterRegArgs {R V : Type} : {ts : List Ty} → Tup (AbiLoc R V) ts → Tup Val ts →
    (ts' : List Ty) × Tup (AbiReg R V) ts' × Tup Val ts'
  | [], (), () => ⟨[], (), ()⟩
  | t :: _, (.gpr r, ls), (v, vs) =>
    let ⟨ts', ls', vs'⟩ := filterRegArgs ls vs; ⟨t :: ts', (.gpr r, ls'), (v, vs')⟩
  | t :: _, (.vec r, ls), (v, vs) =>
    let ⟨ts', ls', vs'⟩ := filterRegArgs ls vs; ⟨t :: ts', (.vec r, ls'), (v, vs')⟩
  | _ :: _, (.stack _, ls), (_, vs) => filterRegArgs ls vs
private theorem assignSig_gpr {I : Isa} {t : Ty} {ts : List Ty} {r : I.Reg} {gs : List I.Reg}
    {vs : List I.VReg} {ls : Tup (AbiReg I.Reg I.VReg) ts}
    (hty : t = .bool ∨ ∃ n ∈ I.frame.bitWidths, t = .bits n) (h : I.assignSig ts gs vs = some ls) :
    I.assignSig (t :: ts) (r :: gs) vs = some (.gpr r, ls) := by
  rcases hty with rfl | ⟨w, hw, rfl⟩
  · dsimp only [Isa.assignSig]; rw [h]; rfl
  · dsimp only [Isa.assignSig]; rw [List.contains_iff_mem.mpr hw, ite_eq_left rfl, h]; rfl
private theorem assignSig_vec {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg} {v : I.VReg} {vs :
    List I.VReg} {ls : Tup (AbiReg I.Reg I.VReg) ts} (hv : I.vec.isAbiVec t = true) (hft : (∃ f, t =
    .float f) ∨ (∃ a b, t = .pair a b)) (h : I.assignSig ts gs vs = some ls) : I.assignSig (t :: ts)
    gs (v :: vs) = some (.vec v, ls) := by
  rcases hft with ⟨f, rfl⟩ | ⟨a, b, rfl⟩ <;>
    (dsimp only [Isa.assignSig]; rw [hv, ite_eq_left rfl, h]; rfl)
private theorem filterRegArgs_toLoc {s : T.mach.MData} : ∀ {ts : List Ty} {locs : Tup (AbiLoc T.Reg
    T.VReg) ts} {xs : Tup Val ts}, TRel (T.mach.AbiHolds s) (filterRegArgs locs xs).2.1
    (filterRegArgs locs xs).2.2 → TRel (T.mach.AbiLocRegHolds s) locs xs := by
  intro ts; induction ts with
  | nil => intro locs xs _; cases locs; cases xs; exact .nil
  | cons _ _ ih =>
    intro locs xs h; rcases locs with ⟨l, ls⟩; rcases xs with ⟨x, xs⟩
    cases l with
    | gpr _ | vec _ =>
      dsimp only [filterRegArgs] at h; cases h with | cons h1 h2 => exact .cons h1 (ih h2)
    | stack _ => dsimp only [filterRegArgs] at h; exact .cons trivial (ih h)
private theorem filterRegArgs_ok {outSlots nslots : Nat}
    {ts : List Ty} {gs : List T.Reg} {vs : List T.VReg} {si nv : Nat}
    {locs : Tup (AbiLoc T.Reg T.VReg) ts} {xs : Tup Val ts} {st st' : SymState T.toIsa}
    (hal : T.toIsa.assignSigStack ts gs vs si = some locs)
    (htr : TRel (T.mach.AbiLocRegHolds s₀) locs xs)
    (hb : bindAbiParamsStack T.toIsa outSlots nslots locs nv st = some st') :
    let ⟨ts', locs', xs'⟩ := filterRegArgs locs xs
    T.toIsa.assignSig ts' gs vs = some locs' ∧ TRel (T.mach.AbiHolds s₀) locs' xs' ∧
    ∀ nv0 st0, ∃ st1, bindAbiParams T.toIsa locs' nv0 st0 = some st1 ∧
      (∀ p ∈ st0.regs, p ∈ st1.regs) ∧
      ∀ s1 σ1 G nv1, (∀ p ∈ Tup.zip xs' (Tup.levels ts' nv0), p ∈ G) →
        Agree T G nv1 st1 s1 σ1 → TRel (T.mach.AbiHolds s1) locs' xs' := by
  induction htr generalizing gs vs si nv st with
  | nil => exact ⟨rfl, .nil, fun _ st0 => ⟨st0, rfl, fun _ h => h, fun _ _ _ _ _ _ => .nil⟩⟩
  | @cons t ts l x ls xs hr0 hr' ih =>
    cases l with
    | gpr r =>
      obtain ⟨gs', rfl, hal', hty⟩ := assignSigStack_gpr hal; dsimp only [bindAbiParamsStack] at hb
      refine ite_else_none_some hb fun hg hb => ?_
      obtain ⟨ih1, ih2, ih3⟩ := ih hal' hb
      dsimp only [filterRegArgs]; refine ⟨?_, .cons hr0 ih2, fun nv0 st0 => ?_⟩
      · exact assignSig_gpr hty ih1
      · obtain ⟨st1, hb1, hsub, hextr⟩ := ih3 (nv0 + 1) _
        refine ⟨st1, by dsimp only [bindAbiParams]; rw [ite_eq_left hg]; exact hb1,
          fun p hp => hsub p (List.mem_cons_of_mem _ hp), fun s1 σ1 G nv1 hG hA =>
            .cons ((hA.regs (.var nv0, .gprZ r) (hsub _ List.mem_cons_self)).2 t x
              (hG _ List.mem_cons_self))
              (hextr s1 σ1 G nv1 (fun p hp => hG p (List.mem_cons_of_mem _ hp)) hA)⟩
    | vec v =>
      obtain ⟨vs', rfl, hal', hv, hft⟩ := assignSigStack_vec hal
      dsimp only [bindAbiParamsStack] at hb; obtain ⟨w, hw, hb'⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨ih1, ih2, ih3⟩ := ih hal' hb'
      dsimp only [filterRegArgs]; refine ⟨?_, .cons hr0 ih2, fun nv0 st0 => ?_⟩
      · exact assignSig_vec hv hft ih1
      · obtain ⟨st1, hb1, hsub, hextr⟩ := ih3 (nv0 + 1) _
        refine ⟨st1, by dsimp only [bindAbiParams]; rw [hw]; exact hb1,
          fun p hp => hsub p (List.mem_cons_of_mem _ hp), fun s1 σ1 G nv1 hG hA =>
            .cons (hA.regs (.var nv0, .vec v) (hsub _ List.mem_cons_self) t x
              (hG _ List.mem_cons_self)).2
              (hextr s1 σ1 G nv1 (fun p hp => hG p (List.mem_cons_of_mem _ hp)) hA)⟩
    | stack _ =>
      obtain ⟨rfl, rfl, hal', _⟩ := assignSigStack_stack hal; dsimp only [bindAbiParamsStack] at hb
      exact ite_else_none_some hb fun _ hb => ih hal' hb
private theorem loadInStackArgsGo_ok {tmp : T.Reg} {σ_in : List (BitVec 64)} {m : Mem 64} {RfRest :
    Mem 64 → Prop} (hfs : FrameStackOk T) (htmp : T.frame.callIdxReg? = some tmp) (hspOk :
    T.frameSpec.spOk (base T (hL hints) s₀)) : ∀ (count j k : Nat) (s : T.mach.MData) (σ :
      List (BitVec
    64)), j + count ≤ hints.nslots → j + count = σ_in.length → Inv T (hL hints) s₀ ra n (array64
    (T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes) σ_in ⋆ RfRest) m s σ false → (∀
    j' < j, σ[hints.outSlots + j']? = σ_in[j']?) → (loadInStackArgsGo T.toIsa hints tmp j
    count).IsInfixAt (T.mach.prog host) k → (∀ s' σ', Inv T (hL hints) s₀ ra n (array64
      (T.mach.getGpr s₀
    T.frame.sp + BitVec.ofNat 64 T.frame.raBytes) σ_in ⋆ RfRest) m s' σ' false → (∀ j' < j + count,
    σ'[hints.outSlots + j']? = σ_in[j']?) → T.mach.KeepsGpr s s' (tmp :: T.frame.scratch) → (∀ v,
    T.mach.getVec s' v = T.mach.getVec s v) → T.mach.Run host (k + (loadInStackArgsGo T.toIsa hints
    tmp j count).length) s' post) → T.mach.Run host k s post := by
  intro count; induction count with
  | zero =>
    intro j k s σ _ _ hI hprev _ kont
    have hk := kont s σ hI (by simpa [Nat.add_zero] using hprev) (fun _ _ => rfl) (fun _ => rfl)
    dsimp only [loadInStackArgsGo, List.length_nil, Nat.add_zero] at hk; exact hk
  | succ count ih =>
    intro j k s σ hbd hlen hI hprev hc kont
    let b := base T (hL hints) s₀; let spIn := T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64
      T.frame.raBytes
    have hdisj := T.frameSpec.callIdxReg_disj htmp
    have htmpScr := hdisj.2.2.1; have htmpCs := hdisj.2.2.2.1; have htmpSp := hdisj.2.2.2.2.2
    obtain ⟨hσ, hsp, hcs, hmem, hsub, hnd, -⟩ := hI
    have hsp' : T.mach.getGpr s T.frame.sp = b := hsp
    have hbd' : j + 1 + count ≤ hints.nslots := Nat.add_right_comm j count 1 ▸ hbd
    have hlen' : j + 1 + count = σ_in.length := Nat.add_right_comm j count 1 ▸ hlen
    have hj_in : j < σ_in.length := hlen ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.add_comm count 1 ▸ Nat.add_assoc j 1 count ▸ Nat.le_add_right _ count)
    have hmem' : T.mach.mem s =⋆
        Eq m ⋆ (array64 b σ ⋆ Fr T (hL hints) s₀ ra n (array64 spIn σ_in ⋆ RfRest)) := hmem
    have haddr : b + BitVec.ofNat 64 (8 * T.toIsa.inArgSlot hints j) =
        spIn + BitVec.ofNat 64 (8 * j) := by
      simp only [b, spIn, base, frame, Isa.inArgSlot, Hints.toLocalHints_totalSlots]
      rw [Nat.mul_add, Nat.mul_div_cancel' (hfs hints.totalSlots), BitVec.ofNat_add,
        BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    obtain ⟨hc12, hc3⟩ := (show ((T.frame.slotLd tmp (T.toIsa.inArgSlot hints j) ++
        T.frame.slotSt (hints.outSlots + j) tmp) ++
        loadInStackArgsGo T.toIsa hints tmp (j + 1) count).IsInfixAt _ k from hc).append
    obtain ⟨hc1, hc2⟩ := hc12.append
    refine T.frameSpec.slotLd_spec htmpScr (hsp' ▸ hspOk) (by
      have h1 := hmem'; unfold Fr at h1; rw [array64_split_at _ σ_in hj_in] at h1
      rw [hsp', haddr]; dsimp only [spIn, b] at h1 ⊢; fperm h1 :
      T.mach.mem s =⋆ cell64 (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 (8 * T.toIsa.inArgSlot
      hints j)) σ_in[j] ⋆ (Eq m ⋆ array64 b σ ⋆ csSaved T (hL hints) s₀ ra ⋆ region
        (T.mach.getGpr s₀
      T.frame.sp - BitVec.ofNat 64 n) (n - frame T (hL hints)) ⋆ (array64 spIn (σ_in.take j)
        ⋆ array64 (spIn
      + BitVec.ofNat 64 (8 * (j + 1))) (σ_in.drop (j + 1))) ⋆ RfRest)) hc1 fun s1 h1 hfr1 => ?_
    have hr1 := h1.1; have hm1 := h1.2; have hsp1 : T.mach.getGpr s1 T.frame.sp = b := by
      rw [hfr1.1 _ (by simp [htmpSp.symm, T.frameSpec.sp_disj.1]), hsp']
    have hσlen : σ.length = hints.nslots + hints.outSlots := hσ
    have hj_ns : j < hints.nslots := Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.le_trans (Nat.le_add_right _ count) hbd')
    have hidx : hints.outSlots + j < σ.length := by
      rw [hσlen, Nat.add_comm hints.nslots]; exact Nat.add_lt_add_left hj_ns _
    let Gst := array64 b (σ.take (hints.outSlots + j)) ⋆
      array64 (b + BitVec.ofNat 64 (8 * (hints.outSlots + j + 1)))
        (σ.drop (hints.outSlots + j + 1)) ⋆ Eq m ⋆ Fr T (hL hints) s₀ ra n (array64 spIn
          σ_in ⋆ RfRest)
    refine T.frameSpec.slotSt_spec htmpScr (hsp1 ▸ hspOk) (by
      rw [hm1, hsp1]; have h1 := hmem'; rw [array64_split_at _ σ hidx] at h1
      exact sep_mono (fun _ => cell64_region) (by
        dsimp only [Gst]; fperm h1 :
        (cell64 (b + BitVec.ofNat 64 (8 * (hints.outSlots + j))) σ[hints.outSlots + j] ⋆ Gst)
        (T.mach.mem s)) :
      T.mach.mem s1 =⋆ region (T.mach.getGpr s1 T.frame.sp +
      BitVec.ofNat 64 (8 * (hints.outSlots + j))) 8 ⋆ Gst) hc2 fun s2 hm2 hfr2 => ?_
    let σ1 := splice σ (hints.outSlots + j) 1 [σ_in[j]]
    have hI2 : Inv T (hL hints) s₀ ra n (array64 spIn σ_in ⋆ RfRest) m s2 σ1 false := by
      refine ⟨(length_splice (Nat.succ_le_of_lt hidx) rfl).trans hσ,
        by show T.mach.getGpr s2 T.frame.sp = b; rw [hfr2.1 _ T.frameSpec.sp_disj.1, hsp1],
        fun r hr hns => by
          rw [hfr2.1 r (cs_not_scratch hr),
            hfr1.1 r (by simp [show r ≠ tmp from fun e => htmpCs (e ▸ hr), cs_not_scratch hr])]
          exact hcs r hr hns, ?_, hsub, hnd, fun h => by cases h⟩
      change T.mach.mem s2 =⋆ Eq m ⋆ (array64 b σ1 ⋆ Fr T (hL hints) s₀ ra n _)
      have h1 := array64_splice_eq b (σ.take (hints.outSlots + j)) [σ_in[j]]
        (σ.drop (hints.outSlots + j + 1))
      rw [List.length_take_of_le (Nat.le_of_lt hidx), List.length_singleton, array64_single] at h1
      rw [hsp1] at hm2; rw [show array64 b σ1 = _ from h1, ← hr1]
      dsimp only [Gst] at hm2; fperm hm2
    refine ih (j + 1) _ s2 σ1 hbd' hlen' hI2
      (fun j' hj' => by
        have hw1 : ([σ_in[j]] : List (BitVec 64)).length = 1 := rfl
        by_cases he : j' = j
        · subst he
          have hg := getElem?_splice (σ := σ) (i := hints.outSlots + j') (k := 1) (ws := [σ_in[j']])
            (Nat.succ_le_of_lt hidx) hw1 (hints.outSlots + j')
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self,
            List.getElem?_cons_zero] at hg
          rw [hg, List.getElem?_eq_getElem hj_in]
        · have hj'_lt : j' < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj') he
          rw [getElem?_splice_disj (Nat.succ_le_of_lt hidx) hw1
            (Or.inl (Nat.add_lt_add_left hj'_lt _))]
          exact hprev j' hj'_lt)
      (by simpa [List.length_append, Nat.add_assoc] using hc3) fun s' σ' hI' hprev' hk' hv' => ?_
    have hk := kont s' σ' hI' (by simpa [Nat.add_assoc, Nat.add_comm 1] using hprev')
      (fun r hr => by
        simp only [List.mem_cons, not_or] at hr
        rw [hk' r (by simp [hr.1, hr.2]), hfr2.1 r hr.2, hfr1.1 r (by simp [hr.1, hr.2])])
      (fun v => (hv' v).trans ((hfr2.2.1 v List.not_mem_nil).trans (hfr1.2.1 v List.not_mem_nil)))
    rwa [show k + (loadInStackArgsGo T.toIsa hints tmp j (count + 1)).length =
      k + (T.frame.slotLd tmp (T.toIsa.inArgSlot hints j)).length +
        (T.frame.slotSt (hints.outSlots + j) tmp).length +
        (loadInStackArgsGo T.toIsa hints tmp (j + 1) count).length by
      dsimp only [loadInStackArgsGo]; simp only [List.length_append, Nat.add_assoc]] at hk
private theorem bindAbiParamsStack_memDefs {I : Isa} {outSlots nslots : Nat}
    (ts : List Ty) (locs : Tup (AbiLoc I.Reg I.VReg) ts) (nv : Nat) (st st' : SymState I)
    (hb : bindAbiParamsStack I outSlots nslots locs nv st = some st') :
    st'.memDefs = st.memDefs := by
  induction ts generalizing nv st with
  | nil => cases hb; rfl
  | cons _ _ ih =>
    rcases locs with ⟨loc, ls⟩
    cases loc with
    | gpr _ | stack _ =>
      dsimp only [bindAbiParamsStack] at hb; rega_peelF _ at hb
      exact (ih ls (nv + 1) _ hb).trans rfl
    | vec _ =>
      dsimp only [bindAbiParamsStack] at hb; obtain ⟨_, _, hb'⟩ := Option.bind_eq_some_iff.mp hb
      exact (ih ls (nv + 1) _ hb').trans rfl
private theorem bindAbiParamsStack_aux {outSlots nslots : Nat} {s : T.mach.MData} {σ : List (BitVec
    64)} : ∀ (ts : List Ty) (xs : Tup Val ts) (locs : Tup (AbiLoc T.Reg T.VReg) ts) (si : Nat) (ws :
    List (BitVec 64)) (G : VCtx) (nv : Nat) (st st' : SymState T.toIsa), st.subZext = .empty →
    bindAbiParamsStack T.toIsa outSlots nslots locs nv st = some st' → TRel (T.mach.AbiLocRegHolds
    s) locs xs → StackWordsHold si ws locs xs → (∀ d w, ws[d]? = some w → σ[outSlots + (si + d)]? =
    some w) → Agree T G nv st s σ → Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length)
    st' s σ := by
  intro ts xs locs si ws G nv st st' hsz hb htr
  induction htr generalizing si ws G nv st with
  | nil => intro _ _ hA; dsimp only [bindAbiParamsStack] at hb; cases hb; exact hA
  | @cons t ts loc x locs xs hr0 hr' ih =>
    intro hsw hσw hA
    have fin : ∀ si' ws' (st1 : SymState T.toIsa), bindAbiParamsStack T.toIsa outSlots nslots locs
      (nv + 1) st1 = some st' → st1.subZext = .empty → StackWordsHold si' ws' locs xs → (∀ d w,
      ws'[d]? = some w → σ[outSlots + (si' + d)]? = some w) → Agree T (⟨t, x, nv⟩ :: G) (nv + 1) st1
      s σ → Agree T (Tup.zip (x, xs) (Tup.levels (t :: ts) nv) ++ G) (nv + (t :: ts).length) st' s σ
      := fun si' ws' st1 hb1 hsz1 hsw1 hσw1 hA1 => (ih si' ws' (⟨t, x, nv⟩ :: G) (nv + 1) st1 hsz1
      hb1 hsw1 hσw1 hA1).congrG (fun _ => List.perm_middle.mem_iff) (by rw [List.length_cons,
      Nat.add_comm ts.length 1, ← Nat.add_assoc])
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → SymArg.var nv ≠ .var y :=
      fun _ _ _ h => by rw [hsz] at h; cases h
    cases loc with
    | gpr r =>
      dsimp only [bindAbiParamsStack] at hb; rega_peelF hg at hb
      have hreg : RegLocOk T.mach (⟨t, x, nv⟩ :: G) s (.var nv) (.gprZ r) :=
        ⟨fun _ _ hm => mem_head_cases hA.ctx_lt hm (fun t v => GprHolds (T.mach.getGpr s r) t v)
           hr0.toGprHolds,
         fun _ _ hm => mem_head_cases hA.ctx_lt hm
           (fun t v => AbiGprHolds (T.mach.getGpr s r) t v) hr0⟩
      refine fin si ws _ hb hsz hsw hσw ((hA.bindSame x (not_vecBank_of_isGprTy hg)).pushRegZ
        (rl := .gprZ r) hreg (scope_nv nv) _ (fun q hq => by
          by_cases ht32 : tyEq t (.bits 32) = true
          · rw [ite_eq_left ht32] at hq
            have ht32' := tyEq_iff.mp ht32; rcases List.mem_cons.mp hq with rfl | hq'
            · subst ht32'; rw [hr0.2, setWidth_32_64_val]
            · exact hA.zeroExt32_ok q (List.mem_filter.mp hq').1
          · rw [ite_eq_right ht32] at hq
            exact hA.zeroExt32_ok q hq) hnsz)
    | vec v =>
      dsimp only [bindAbiParamsStack] at hb; obtain ⟨w, hw, hb'⟩ := Option.bind_eq_some_iff.mp hb
      exact fin si ws _ hb' hsz hsw hσw ((hA.bindIns x hw).pushReg (rl := .vec v)
        (fun _ _ hm => mem_head_cases hA.ctx_lt hm
          (fun t0 v0 => t0.size ≤ SlotWidth.w512.bits ∧ VecHolds (T.mach.getVec s v) t0 v0)
          ⟨hr0.1, hr0⟩) (scope_nv nv) hnsz)
    | stack j =>
      dsimp only [bindAbiParamsStack] at hb; rega_peelF hc at hb
      have hg : isGprTy T.toIsa t = true := (Bool.and_eq_true _ _ |>.mp hc).1
      cases ws with
      | nil => exact False.elim hsw
      | cons w ws' =>
        obtain ⟨rfl, hgw, hsw'⟩ := hsw; have hA1 := hA.bindSame x (not_vecBank_of_isGprTy hg)
        exact fin (j + 1) ws' _ hb hsz hsw'
          (fun d w' hd => by
            have h1 := hσw (d + 1) w' hd
            rwa [Nat.add_comm d 1, ← Nat.add_assoc j 1 d] at h1)
          (hA1.setSlots (SlotsOk.insert (fun i se hi => ⟨hA1.slots i se hi, hA1.slots_lt i se hi⟩)
            (i := outSlots + j) (E := .gpr [.var nv])
            ⟨⟨w, by simpa only [Nat.add_zero] using hσw 0 w rfl, fun sa hsa => by
                rw [List.mem_singleton] at hsa; subst hsa
                exact fun _ _ hm => mem_head_cases hA.ctx_lt hm (fun t v => GprHolds w t v) hgw⟩,
              fun sa hsa => by
                dsimp only [SlotEntry.sas] at hsa; rw [List.mem_singleton] at hsa; subst hsa
                exact scope_nv nv⟩) fun _ _ _ h => by rw [hsz] at h; cases h)
private theorem fn_entry_stack_ok {as : List Ty}
    (hy : StackHyps T host hints E Γ s₀ n nX (T.toIsa.stackArgCount as) bound tables ro)
    {args : Tup Val as} {m : Mem 64} {R : Mem 64 → Prop} {argLocs : Tup (AbiLoc T.Reg T.VReg) as}
    (hargs : T.ArgsInStack args s₀ argLocs) (hra : T.frameSpec.raReg s₀ ra)
    (hmem : T.mach.mem s₀ =⋆ Eq m ⋆ T.EntryStack (T.mach.getGpr s₀ T.frame.sp) ra n argLocs args ⋆
      (Eq ro.mem ⋆ R)) {unpackCode : List T.Directive}
    (huc : (T.toIsa.stackArgCount as = 0 ∧ unpackCode = []) ∨
      (T.toIsa.stackArgCount as ≠ 0 ∧ T.toIsa.stackArgCount as ≤ hints.nslots ∧ ∃ tmp,
        T.frame.callIdxReg? = some tmp ∧
          unpackCode = loadInStackArgs T.toIsa hints tmp (T.toIsa.stackArgCount as)))
    {st0 : SymState T.toIsa} (hb : bindAbiParamsStack T.toIsa hints.outSlots hints.nslots argLocs 0
      { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } = some st0) {k : Nat}
    (hc : (fnPrologueSaveStack T.toIsa hints E tables (T.toIsa.stackArgCount as) ++
        unpackCode).IsInfixAt (T.mach.prog host) k)
    (kont : ∀ s' σ, Agree T (Tup.zip args (Tup.levels as 0)) as.length st0 s' σ →
      Inv T (hL hints) s₀ ra n (RfTop T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables
          (T.toIsa.stackArgCount as))
        (Eq ro.mem ⋆ (region (T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
          (8 * T.toIsa.stackArgCount as) ⋆ R)))
        m s' σ (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount as)) →
      T.mach.Run host (k + (fnPrologueSaveStack T.toIsa hints E tables
        (T.toIsa.stackArgCount as) ++ unpackCode).length) s' post) :
    T.mach.Run host k s₀ post := by
  obtain ⟨hal, htr⟩ := hargs
  let spIn := T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes
  obtain ⟨m_s, m_r, hu, hd, hsm, hmr⟩ := sep_iff.mp (by
    unfold Target.EntryStack at hmem; dsimp only [spIn]; fperm hmem :
    (StackArgsMem spIn argLocs args ⋆ (Eq m ⋆ T.Entry (T.mach.getGpr s₀ T.frame.sp) ra n ⋆
      (Eq ro.mem ⋆ R))) (T.mach.mem s₀))
  obtain ⟨σ_in, hsw, harr⟩ := stackArgsMem_to_exists_array64 T.toIsa _ hal hsm
  have hσ_in_len : σ_in.length = T.toIsa.stackArgCount as :=
    (StackWordsHold_length hsw).trans (abiLocStackCount_assignSigStack T.toIsa hal)
  obtain ⟨hc1, hc2⟩ := hc.append; have hfr := filterRegArgs_ok (s₀ := s₀) hal htr hb
  rcases hfg : filterRegArgs argLocs args with ⟨ts', locs', xs'⟩
  rw [hfg] at hfr; obtain ⟨hal', htr', hb'⟩ := hfr; obtain ⟨st1, hb1, _, hextr⟩ := hb' 0 _
  rw [← fnPrologueSave_effExtStack] at hc1 hc2 kont
  refine fn_entry_ok hy.toBase ⟨locs', hal', htr'⟩ hra (by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at harr
    have hcomb := sep_iff.mpr ⟨m_s, m_r, hu, hd, harr, hmr⟩
    dsimp only [spIn] at hcomb ⊢; fperm hcomb :
    T.mach.mem s₀ =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s₀ T.frame.sp) ra n ⋆
      (array64 spIn σ_in ⋆ (Eq ro.mem ⋆ R))) hal' hb1 hc1 fun s1 σ1 hA1 hI1 => ?_
  rw [isZeroLeaf_effExtStack] at hI1; have htr1 := hextr s1 σ1 _ _ (fun _ h => h) hA1
  rcases huc with ⟨hkz, rfl⟩ | ⟨hkz, hble, tmp, htmp, rfl⟩
  · have hσnil : σ_in = [] := List.eq_nil_of_length_eq_zero (hσ_in_len.trans hkz)
    have hA := bindAbiParamsStack_aux as args argLocs 0 σ_in [] 0 _ st0 rfl hb
      (filterRegArgs_toLoc (by rw [hfg]; exact htr1)) hsw
      (fun _ _ hd => by subst hσnil; cases hd) (Agree.init T s1 σ1)
    rw [List.append_nil, Nat.zero_add] at hA; rw [show (array64 spIn σ_in ⋆ (Eq ro.mem ⋆ R)) =
        (Eq ro.mem ⋆ (region spIn (8 * T.toIsa.stackArgCount as) ⋆ R)) by
      rw [hσnil, hkz, Nat.mul_zero, array64_nil, region_zero, emp_sep, emp_sep]] at hI1
    simpa only [List.length_append, List.length_nil, Nat.add_zero] using kont s1 σ1 hA hI1
  · have hzl : isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount as) = false := by
      cases h : isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount as) with
      | false => rfl | true => simp [isZeroLeafStack, Nat.beq_eq] at h; exact absurd h.2 hkz
    rw [hzl] at hI1
    refine loadInStackArgsGo_ok hy.frameStackOk htmp (by
        simpa [base, frame, Hints.toLocalHints_totalSlots] using
          T.frameSpec.spOk_frame _ hints.totalSlots hy.spE)
      (T.toIsa.stackArgCount as) 0 _ s1 σ1 (Nat.zero_add _ ▸ hble) (Nat.zero_add _ ▸ hσ_in_len.symm)
      (hI1.reframe (m' := m) (Rf' := array64 spIn σ_in ⋆ (slabRegion T (hL hints) s₀ ⋆ (Eq
        ro.mem ⋆ R))) fun _ hM => by
        simp only [RfTop, Bool.false_eq_true, ↓reduceIte] at hM
        dsimp only [spIn] at hM ⊢; fperm hM)
      (fun _ h => absurd h (Nat.not_lt_zero _)) hc2 fun s2 σ2 hI2 hσ2 hk2 hv2 => ?_
    have hdisj := T.frameSpec.callIdxReg_disj htmp
    have hA := bindAbiParamsStack_aux as args argLocs 0 σ_in [] 0 _ st0 rfl hb
      (filterRegArgs_toLoc (by rw [hfg]; exact trel_keep abiHolds_keep (fun r hr =>
        let hrA := abiGprs_sub hal' r hr
        hk2 r (by simp [show r ≠ tmp from fun e => hdisj.2.1 (e ▸ hrA),
          IsAbi.not_scratch (.inl hrA)])) hv2 htr1)) hsw
      (fun d w hd => by
        have hlt := (List.getElem?_eq_some_iff.mp hd).1
        simpa [Nat.zero_add, hd] using hσ2 d (Nat.zero_add _ ▸ hσ_in_len ▸ hlt)) (Agree.init T s2
          σ2)
    rw [List.append_nil, Nat.zero_add] at hA; have h8k : 8 * σ_in.length ≤ 2 ^ 64 :=
      hσ_in_len.symm ▸ Nat.le_trans (Nat.le_add_left _ _) hy.stack_bound
    have := kont s2 σ2 hA (by
      rw [hzl]; refine hI2.reframe fun M hM => ?_; simp only [RfTop, Bool.false_eq_true, ↓reduceIte]
      have hreg := sep_mono (fun _ ha => hσ_in_len ▸ array64_toRegion _ σ_in _ h8k ha) (by
        dsimp only [spIn] at hM ⊢; fperm hM :
        (array64 spIn σ_in ⋆ (Eq m ⋆ slabRegion T (hL hints) s₀ ⋆ (Eq ro.mem ⋆ R))) M)
      dsimp only [spIn] at hreg; fperm hreg)
    rwa [List.length_append, ← Nat.add_assoc] at this
/-! ## 5. Outgoing Stack-Argument Calls (`callStack_ok`, `callTableStack_ok`) -/
private theorem filterRegCall_ok {G : VCtx} {ts : List Ty} {gs : List T.Reg} {vs : List T.VReg} {si
    : Nat} {locs : Tup (AbiLoc T.Reg T.VReg) ts} {args₁ : Tup (Arg Val) ts} {args₂ : Tup (Arg VNat)
    ts} {tgts : List (SymArg × T.toIsa.Loc)} {P : Prop} (ha : T.toIsa.assignSigStack ts gs vs si =
    some locs) (hrel : TRel (ArgRel G) args₁ args₂) (htg : abiTargetsStack T.toIsa args₂ locs = some
    tgts) (hk : ∀ (ts' : List Ty) (locs' : Tup (AbiReg T.Reg T.VReg) ts') (args₁' : Tup (Arg Val)
    ts') (args₂' : Tup (Arg VNat) ts') tgts', T.toIsa.assignSig ts' gs vs = some locs' → TRel
    (ArgRel G) args₁' args₂' → abiTargets T.toIsa args₂' locs' = some tgts' → (∀ p ∈ tgts', p ∈
    tgts) → (∀ R Z, canonAbiCodeStack T.toIsa locs (abiSkipsStack T.toIsa R Z args₂ locs) =
    canonAbiCode T.toIsa locs' (abiSkips T.toIsa R Z args₂' locs')) → (∀ s, TRel (T.mach.AbiHolds s)
    locs' (vals args₁') → TRel (T.mach.AbiLocRegHolds s) locs (vals args₁)) → (abiVecs128Ok ts =
    true → abiVecs128Ok ts' = true) → P) : P := by
  induction hrel generalizing gs vs si tgts P with
  | nil =>
    cases locs; cases htg
    exact hk [] () () () [] rfl .nil rfl (fun _ h => h) (fun _ _ => rfl) (fun _ _ => .nil) id
  | @cons t ts a₁ a as₁ as₂ h1 h2 ih =>
    rcases locs with ⟨l, ls⟩; dsimp only [abiTargetsStack] at htg
    obtain ⟨sa, hsa, htg⟩ := Option.bind_eq_some_iff.mp htg
    obtain ⟨rest, hr, htg⟩ := Option.map_eq_some_iff.mp htg; subst htg
    cases l with
    | gpr r =>
      obtain ⟨_, rfl, ha', hty⟩ := assignSigStack_gpr ha
      exact ih ha' hr fun ts' ls' as₁' as₂' tgts' ih1 ih2 htg' hsub ihc iha ihv =>
        hk (t :: ts') (.gpr r, ls') (a₁, as₁') (a, as₂') ((sa, .gpr r) :: tgts')
          (assignSig_gpr hty ih1) (.cons h1 ih2) (by dsimp only [abiTargets]; rw [hsa, htg'])
          (fun p hp => List.mem_cons.mpr ((List.mem_cons.mp hp).imp id (hsub p)))
          (fun R Z => by dsimp only [canonAbiCodeStack, canonAbiCode, abiSkipsStack, abiSkips,
            List.headD_cons, List.tail_cons]; rw [hsa, ihc R Z]; rfl)
          (fun s h => by cases h with | cons x1 x2 => exact .cons x1 (iha s x2))
          (fun hv => by simp only [abiVecs128Ok, List.all_cons, Bool.and_eq_true] at hv ⊢
                        exact ⟨hv.1, ihv hv.2⟩)
    | vec v =>
      obtain ⟨_, rfl, ha', hv, hft⟩ := assignSigStack_vec ha
      exact ih ha' hr fun ts' ls' as₁' as₂' tgts' ih1 ih2 htg' hsub ihc iha ihv =>
        hk (t :: ts') (.vec v, ls') (a₁, as₁') (a, as₂') ((sa, .vec v) :: tgts')
          (assignSig_vec hv hft ih1) (.cons h1 ih2) (by dsimp only [abiTargets]; rw [hsa, htg'])
          (fun p hp => List.mem_cons.mpr ((List.mem_cons.mp hp).imp id (hsub p)))
          (fun R Z => by dsimp only [canonAbiCodeStack, canonAbiCode, abiSkipsStack, abiSkips,
            List.tail_cons]; exact ihc R Z)
          (fun s h => by cases h with | cons x1 x2 => exact .cons x1 (iha s x2))
          (fun hv => by simp only [abiVecs128Ok, List.all_cons, Bool.and_eq_true] at hv ⊢
                        exact ⟨hv.1, ihv hv.2⟩)
    | stack _ =>
      obtain ⟨rfl, rfl, ha', _⟩ := assignSigStack_stack ha
      exact ih ha' hr fun ts' ls' as₁' as₂' tgts' ih1 ih2 htg' hsub ihc iha ihv =>
        hk ts' ls' as₁' as₂' tgts' ih1 ih2 htg' (fun p hp => List.mem_cons_of_mem _ (hsub p hp))
          (fun R Z => by
            dsimp only [canonAbiCodeStack, abiSkipsStack, List.tail_cons]; exact ihc R Z)
          (fun s h => .cons trivial (iha s h))
          (fun hv => ihv ((by simpa [abiVecs128Ok] using hv : _ ∧ _).2))
private theorem stackWordsHold_of_targets {G : VCtx} {s : T.mach.MData} {σ : List (BitVec 64)} : ∀
    {ts : List Ty} {gs : List T.Reg} {vs : List T.VReg} {si : Nat} {args₁ : Tup (Arg Val) ts} {args
    : Tup (Arg VNat) ts} {locs : Tup (AbiLoc T.Reg T.VReg) ts} {tgts : List (SymArg × T.toIsa.Loc)},
    T.toIsa.assignSigStack ts gs vs si = some locs → TRel (ArgRel G) args₁ args → abiTargetsStack
    T.toIsa args locs = some tgts → (∀ p ∈ tgts, LocOk T.mach G s σ p.1 p.2) → si + abiLocStackCount
    locs ≤ σ.length → StackWordsHold si ((σ.drop si).take (abiLocStackCount locs)) locs (vals args₁)
    := by
  intro ts gs vs si args₁ args locs tgts ha hrel; induction hrel generalizing gs vs si tgts with
  | nil => intro _ _ _; cases locs; delta abiLocStackCount; dsimp only; rw [List.take_zero]; trivial
  | @cons t ts a₁ a as₁ as h1 h2 ih =>
    intro htg hok hle; rcases locs with ⟨l, ls⟩; dsimp only [abiTargetsStack] at htg
    obtain ⟨sa, hsa, htg⟩ := Option.bind_eq_some_iff.mp htg
    obtain ⟨rest, hr, htg⟩ := Option.map_eq_some_iff.mp htg; subst htg
    have hok' := fun p hp => hok p (List.mem_cons_of_mem _ hp)
    cases l with
    | gpr _ => obtain ⟨_, rfl, ha', _⟩ := assignSigStack_gpr ha; exact ih ha' hr hok' hle
    | vec _ => obtain ⟨_, rfl, ha', _, _⟩ := assignSigStack_vec ha; exact ih ha' hr hok' hle
    | stack j =>
      obtain ⟨rfl, hj, ha', hnv⟩ := assignSigStack_stack ha; subst j
      dsimp only [abiLocStackCount] at hle ⊢
      have hle' : si + 1 + abiLocStackCount ls ≤ σ.length := by
        rwa [Nat.add_comm (abiLocStackCount ls) 1, ← Nat.add_assoc] at hle
      have hsi := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ _) hle')
      rcases locVal_of_locOk h1 hsa (hok _ List.mem_cons_self) with ⟨_, hvty⟩ | ⟨_, _, hσx, hgx⟩
      · exact absurd hvty hnv
      · rw [List.getElem?_eq_getElem hsi] at hσx; cases hσx
        rw [List.drop_eq_getElem_cons hsi, List.take_succ_cons]
        exact ⟨rfl, hgx, ih ha' hr hok' hle'⟩
private theorem vzero_abi_ok_s {usesYmm : Bool} {ts ts' : List Ty} {locs : Tup (AbiReg T.Reg T.VReg)
    ts'} {xs : Tup Val ts'} {k : Nat} {s : T.mach.MData} (hv128 : abiVecs128Ok ts = true →
    abiVecs128Ok ts' = true) (hc : (T.frame.preCallVzero (usesYmm && abiVecs128Ok ts)).IsInfixAt
    (T.mach.prog host) k) (hab : TRel (T.mach.AbiHolds s) locs xs) (kont : ∀ s', TRel
    (T.mach.AbiHolds s') locs xs → (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) → T.mach.mem s' =
    T.mach.mem s → T.mach.Run host (k + (T.frame.preCallVzero (usesYmm && abiVecs128Ok ts)).length)
    s' post) : T.mach.Run host k s post := by
  have hkeep : ∀ {s' : T.mach.MData} {ts0 : List Ty} {ls0 : Tup (AbiReg T.Reg T.VReg) ts0}
      {xs0 : Tup Val ts0}, (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) →
      (∀ vr, (T.mach.getVec s' vr).setWidth 128 = (T.mach.getVec s vr).setWidth 128) →
      abiVecs128Ok ts0 = true → TRel (T.mach.AbiHolds s) ls0 xs0 →
      TRel (T.mach.AbiHolds s') ls0 xs0 := by
    intro s' ts0 ls0 xs0 hkg hlow h128 h; induction h with
    | nil => exact .nil
    | @cons t _ l _ _ _ h1 _ ih =>
      simp only [abiVecs128Ok, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h128
      refine .cons ?_ (ih h128.2); cases l with
      | gpr r => dsimp only [Machine.AbiHolds] at h1 ⊢; rwa [hkg r]
      | vec vr =>
        have hsw : ∀ bv : BitVec 512, bv.setWidth t.size = (bv.setWidth 128).setWidth t.size :=
          fun bv => BitVec.eq_of_getLsbD_eq fun i hi => by
            simp only [BitVec.getLsbD_setWidth, hi, Nat.lt_of_lt_of_le hi h128.1, decide_true,
              Bool.true_and]
        exact ⟨h1.1, by rw [hsw (T.mach.getVec s' vr), hlow vr, ← hsw (T.mach.getVec s vr), h1.2]⟩
  dsimp only [FrameIsa.preCallVzero] at hc kont; cases hdo : usesYmm && abiVecs128Ok ts with
  | false =>
    simpa only [hdo, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] using
      kont s hab (fun _ => rfl) rfl
  | true =>
    have h128 := hv128 ((Bool.and_eq_true _ _).mp hdo).2; cases hvz : T.frame.preCallVzero? with
    | none =>
      simpa only [hdo, hvz, ↓reduceIte, Option.getD_none, List.length_nil, Nat.add_zero] using
        kont s hab (fun _ => rfl) rfl
    | some vz =>
      simp only [hdo, hvz, ↓reduceIte, Option.getD_some] at hc kont
      obtain ⟨_, hft⟩ := T.frameSpec.spec.preCallVzero_spec hvz
      exact hft hc fun s' h' hfr => kont s' (hkeep (fun r => hfr.1 r List.not_mem_nil)
        h'.1 h128 hab) (fun r => hfr.1 r List.not_mem_nil) h'.2
private theorem afterCallStateStack_memDefs (I : Isa) (saved : List I.Reg) (k_out : Nat)
    (st : SymState I) : (afterCallStateStack I saved k_out st).memDefs = .empty := by
  dsimp only [afterCallStateStack]; cases k_out == 0 <;> rfl
private theorem callStack_hsw {G : VCtx} {as : List Ty} {args₁ : Tup (Arg Val) as}
    {args₂ : Tup (Arg VNat) as} {argLocs : Tup (AbiLoc T.Reg T.VReg) as}
    {tgts : List (SymArg × T.toIsa.Loc)} {s : T.mach.MData} {σ : List (BitVec 64)}
    (hal : T.toIsa.assignArgsStack as = some argLocs) (hargs : TRel (ArgRel G) args₁ args₂)
    (htg : abiTargetsStack T.toIsa args₂ argLocs = some tgts)
    (hok : ∀ p ∈ tgts, LocOk T.mach G s σ p.1 p.2)
    (hkOut : T.toIsa.stackArgCount as ≤ hints.outSlots)
    (hσlen : σ.length = hints.nslots + hints.outSlots) :
    StackWordsHold 0 (σ.take (T.toIsa.stackArgCount as)) argLocs (vals args₁) := by
  have hcnt : abiLocStackCount argLocs = T.toIsa.stackArgCount as :=
    abiLocStackCount_assignSigStack T.toIsa hal
  simpa [hcnt] using stackWordsHold_of_targets hal hargs htg hok
    (by rw [Nat.zero_add, hcnt, hσlen]; exact Nat.le_trans hkOut (Nat.le_add_left _ _))
private theorem callStack_post_ok {RfInv : Mem 64 → Prop} (hy : StackHyps T host hints E Γ s₀ n nX
    k_in bound tables ro) {G : VCtx} {nv : Nat} {f : Sym} {as bs : List Ty} {args₁ : Tup (Arg Val)
    as} {argLocs : Tup (AbiLoc T.Reg T.VReg) as} (hal : T.toIsa.assignArgsStack as = some argLocs)
    {retLocs : Tup (AbiReg T.Reg T.VReg) bs} (hrl : T.toIsa.assignRets bs = some retLocs) (hkOut :
    T.toIsa.stackArgCount as ≤ hints.outSlots) {st st' : SymState T.toIsa} (hb : bindAbiParams
    T.toIsa retLocs nv (afterCallStateStack T.toIsa hints.saved (T.toIsa.stackArgCount as) st) =
    some st') {kRet : Nat} {s s1 s2 : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64} (hzl :
      (isZeroLeafStack T.toIsa hints E tables k_in) =
    false) (hf : T.FnSpecRoStack host ro f (Γ f as bs) (bound f) nX) (hbd : frame T (hL hints) +
    T.frame.raBytes + bound f ≤ n) (hA : Agree T G nv st s σ) (hcs1 : ∀ r ∈ T.frame.calleeSaved,
    T.mach.getGpr s1 r = T.mach.getGpr s r) (hI1 : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆
      RfInv) m s1 σ
    false) (hsp2 : T.mach.getGpr s2 T.frame.sp = base T (hL hints) s₀ - BitVec.ofNat 64
      T.frame.raBytes)
    (hcs2 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s2 r = T.mach.getGpr s1 r) (hab2 : TRel
    (T.mach.AbiLocRegHolds s2) argLocs (vals args₁)) (hsw2 : StackWordsHold 0 (σ.take
    (T.toIsa.stackArgCount as)) argLocs (vals args₁)) (hra2 : T.frameSpec.raReg s2 (T.mach.addrOf
    host kRet)) (hm2 : T.mach.mem s2 =⋆ T.frameSpec.RetAddr (T.mach.getGpr s2 T.frame.sp)
    (T.mach.addrOf host kRet) ⋆ (Eq m ⋆ region (base T (hL hints) s₀ - BitVec.ofNat 64
      T.frame.raBytes -
    BitVec.ofNat 64 (bound f)) (bound f) ⋆ ((array64 (base T (hL hints) s₀) σ ⋆ csSaved T
      (hL hints) s₀ ra ⋆ region
    (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n) (n - frame T (hL hints) - (bound f +
    T.frame.raBytes))) ⋆ (Eq ro.mem ⋆ RfInv)))) {P : Post bs} {X' : XPost} (hspec : Γ f as bs (vals
    args₁) m P X') (hX : ∀ g cs xs m', X' g cs xs m' → ∃ m_fn, X g cs xs m_fn ∧ ∀ M, (Eq m' ⋆ RfInv)
    M → (Eq m_fn ⋆ (slabRegion T (hL hints) s₀ ⋆ Rf)) M) (kont : ∀ (rets : Tup Val bs) (m' :
      Mem 64) s' σ',
    P rets m' → Agree T (Tup.zip rets (Tup.levels bs nv) ++ G) (nv + bs.length) st' s' σ' → Inv T
      (hL hints)
    s₀ ra n (Eq ro.mem ⋆ RfInv) m' s' σ' (isZeroLeafStack T.toIsa hints E tables k_in) → T.mach.Run
      host kRet s' (FnPost T host s₀ ra n nX (Eq
    ro.mem ⋆ Rf) Q X)) : Eventually (T.mach.step host) (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q
    X) (T.mach.mkState s2 (T.mach.labelAddr host f)) := by
  obtain ⟨hσ, _, hcsI, _, hsub, hnd, -⟩ := hI1; have hn := hy.stack_bound
  have hσlen : σ.length = hints.nslots + hints.outSlots := hσ
  have hkLeσ : T.toIsa.stackArgCount as ≤ σ.length :=
    hσlen.symm ▸ Nat.le_trans hkOut (Nat.le_add_left _ _)
  have h8k : 8 * T.toIsa.stackArgCount as ≤ frame T (hL hints) := by
    have h1 : 8 * (hL hints).totalSlots ≤ frame T (hL hints) := T.frameSpec.slots_le_frameSize _
    have h2 : hints.nslots + hints.outSlots ≤ (hL hints).totalSlots :=
      hints_nslots_le_totalSlots (hL hints)
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_trans hkOut
      (Nat.le_add_left _ _)) h2)) h1
  have hsp2Add : T.mach.getGpr s2 T.frame.sp + BitVec.ofNat 64 T.frame.raBytes = base T
    (hL hints) s₀ := by
    rw [hsp2, BitVec.sub_add_cancel]
  have hσArr := array64_append (base T (hL hints) s₀)
    (σ.take (T.toIsa.stackArgCount as)) (σ.drop (T.toIsa.stackArgCount as))
  rw [List.take_append_drop, List.length_take_of_le hkLeσ] at hσArr
  let TailFr : Mem 64 → Prop :=
    array64 (base T (hL hints) s₀ + BitVec.ofNat 64 (8 * T.toIsa.stackArgCount as))
      (σ.drop (T.toIsa.stackArgCount as)) ⋆ csSaved T (hL hints) s₀ ra ⋆
    region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
      (n - frame T (hL hints) - (bound f + T.frame.raBytes))
  refine eventually_trans _ _ _ _ (hf (vals args₁) m P X' hspec argLocs s2 _ (TailFr ⋆ RfInv) ⟨hal,
    hab2⟩ hra2 (by
      rw [hsp2]; simpa [base, frame, Hints.toLocalHints_totalSlots] using
        T.frameSpec.spEntry_call _ hints.totalSlots hy.spE) (by
      rw [hσArr] at hm2; unfold Target.EntryStack
      have hst := sep_mono (P' := StackArgsMem (T.mach.getGpr s2 T.frame.sp +
        BitVec.ofNat 64 T.frame.raBytes) argLocs (vals args₁)) (fun _ ha => stackArgsMem_of_array64
        T.toIsa _ hal hsw2 (by
          rwa [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hsp2Add])) (by
        unfold Target.Entry; dsimp only [TailFr]; rw [hsp2]; rw [hsp2] at hm2; fperm hm2 :
        (array64 (base T (hL hints) s₀) (σ.take (T.toIsa.stackArgCount as)) ⋆ (Eq m ⋆
        T.Entry (T.mach.getGpr s2 T.frame.sp) (T.mach.addrOf host kRet) (bound f) ⋆
        (Eq ro.mem ⋆ (TailFr ⋆ RfInv)))) (T.mach.mem s2))
      fperm hst)) ?_
  rintro st0 (⟨hpc, rets, m', hP, ⟨locs', hl', hrets⟩, ⟨hres, hspr⟩, hmx⟩ |
    ⟨sym', cs, xs, m', hX', hdef, hpc, has, hspE', ra', n', F, hnX, hb', hra', hmx⟩)
  · rw [hrl, Option.some.injEq] at hl'; subst hl'
    have hkeep : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr (T.mach.data st0) r = T.mach.getGpr s1 r
      := fun r hr => (hres r hr).trans (hcs2 r hr)
    have hcsK : ∀ r ∈ hints.saved, T.mach.getGpr (T.mach.data st0) r = T.mach.getGpr s r :=
      fun r hr => (hkeep r (hsub r hr)).trans (hcs1 r (hsub r hr))
    have hbf_ra_le_n : bound f + T.frame.raBytes + 8 * T.toIsa.stackArgCount as ≤ n := by
      have h1 : frame T (hL hints) + (T.frame.raBytes + bound f) ≤ n := Nat.add_assoc _ _ _
        ▸ hbd
      have h2 := Nat.le_trans (Nat.add_le_add_right h8k _) h1
      rw [Nat.add_comm (8 * _), Nat.add_comm T.frame.raBytes] at h2; exact h2
    have hn_le64 : n ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hn)
    have hbf_64 : bound f + T.frame.raBytes + 8 * T.toIsa.stackArgCount as ≤ 2 ^ 64 :=
      Nat.le_trans hbf_ra_le_n hn_le64
    have h8k_64 : 8 * T.toIsa.stackArgCount as ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) hbf_64
    have h0k_le : 0 + T.toIsa.stackArgCount as ≤ σ.length := Nat.zero_add _ ▸ hkLeσ
    rw [exitStack_split hbf_64, hsp2Add] at hmx
    obtain ⟨σ_clob, hclob_len, hmx2⟩ := region_array64_sep h8k_64 (by fperm hmx : (region (base T
      (hL hints)
      s₀) (8 * T.toIsa.stackArgCount as) ⋆ (Eq m' ⋆ T.Exit (T.mach.getGpr s2 T.frame.sp) (bound f) ⋆
      (Eq ro.mem ⋆ (TailFr ⋆ RfInv)))) (T.mach.mem (T.mach.data st0)))
    let σ' := splice σ 0 (T.toIsa.stackArgCount as) σ_clob
    have hA_base : Agree T G nv (afterCallState T.toIsa hints.saved st) (T.mach.data st0) σ :=
      hA.afterCall hcsK
    have hA' : Agree T G nv (afterCallStateStack T.toIsa hints.saved (T.toIsa.stackArgCount as) st)
        (T.mach.data st0) σ' := by
      dsimp only [afterCallStateStack]; by_cases hkz : T.toIsa.stackArgCount as = 0
      · have hnil := List.eq_nil_of_length_eq_zero (hclob_len.trans hkz)
        simp only [hkz, beq_self_eq_true, ↓reduceIte, show σ' = σ by simp [σ', splice, hkz, hnil]]
        exact hA_base
      · simp only [beq_false_of_ne hkz, Bool.false_eq_true, ↓reduceIte]
        exact { hA_base with
          slots := fun j se hj =>
            SlotOk.splice h0k_le hclob_len (clearSlotRange_find hj).2
              (hA_base.slots j se (clearSlotRange_find hj).1)
          slots_lt := fun j se hj => hA_base.slots_lt j se (clearSlotRange_sub hj)
          subZext_ok := fun _ _ _ h => by cases h }
    have hI' : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfInv) m' (T.mach.data st0) σ' false := by
      refine ⟨(length_splice h0k_le hclob_len).trans hσ,
        by show T.mach.getGpr (T.mach.data st0) T.frame.sp = base T (hL hints) s₀
           rw [hspr, hsp2, BitVec.sub_add_cancel],
        fun r hr hns => (hkeep r hr).trans (hcsI r hr hns), ?_, hsub, hnd, fun h => by cases h⟩
      change T.mach.mem (T.mach.data st0) =⋆ Eq m' ⋆
        (array64 (base T (hL hints) s₀) σ' ⋆ Fr T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfInv))
      unfold Fr; rw [callee_split hbd hn_le64]
      have hσ'Eq := array64_append (base T (hL hints) s₀) σ_clob (σ.drop (T.toIsa.stackArgCount as))
      rw [hclob_len] at hσ'Eq
      rw [show σ' = σ_clob ++ σ.drop (T.toIsa.stackArgCount as) by simp [σ', splice], hσ'Eq]
      unfold Target.Exit at hmx2
      rw [region_split (Nat.le_trans (Nat.le_add_right _ _) hbf_64), BitVec.sub_add_cancel] at hmx2
      dsimp only [TailFr] at hmx2; rw [hsp2] at hmx2; fperm hmx2
    have := kont rets m' _ σ' hP (bindAbiParams_ok hb hrets hA') (by rw [hzl]; exact hI')
    rw [← T.mach.mk_eta st0, hpc]; exact this
  · obtain ⟨m_fn, hXfn, hmap⟩ := hX sym' cs xs m' hX'
    have hmx2 := sep_mono hmap (by fperm hmx : ((Eq m' ⋆ RfInv) ⋆
      (T.Entry (T.mach.getGpr (T.mach.data st0) T.frame.sp) ra' n' ⋆
        (F ⋆ (Eq ro.mem ⋆ TailFr)))) (T.mach.mem (T.mach.data st0)))
    exact .done _ (Or.inr ⟨sym', cs, xs, m_fn, hXfn, hdef, hpc, has, hspE', ra', n',
      F ⋆ (TailFr ⋆ slabRegion T (hL hints) s₀), hnX, hb', hra', by fperm hmx2⟩)
private theorem callStack_canon_ok {RfInv : Mem 64 → Prop} {G : VCtx} {nv k : Nat} {as : List Ty}
    {args₁ : Tup (Arg Val) as} {args : Tup (Arg VNat) as} {locs : Tup (AbiReg T.Reg T.VReg) as}
    {tgts : List (SymArg × T.toIsa.Loc)} {st : SymState T.toIsa} {s : T.mach.MData} {σ : List
    (BitVec 64)} {m : Mem 64} (hal : T.toIsa.assignArgs as = some locs) (hrel : TRel (ArgRel G)
    args₁ args) (htg : abiTargets T.toIsa args locs = some tgts) (hok : ∀ p ∈ tgts, LocOk T.mach G s
    σ p.1 p.2) (hA : Agree T G nv st s σ) (hI : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfInv)
      m s σ false)
    (hc1 : (canonAbiCode T.toIsa locs (abiSkips T.toIsa st.regs st.zeroExt32 args locs)).IsInfixAt
    (T.mach.prog host) k) (kont : ∀ s1, TRel (T.mach.AbiHolds s1) locs (vals args₁) →
    T.mach.KeepsGpr s s1 (T.frame.argRegs ++ T.frame.scratch) → (∀ r ∈ T.frame.calleeSaved,
    T.mach.getGpr s1 r = T.mach.getGpr s r) → Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfInv) m
      s1 σ false →
    T.mach.Run host (k + (canonAbiCode T.toIsa locs (abiSkips T.toIsa st.regs st.zeroExt32 args
    locs)).length) s1 post) : T.mach.Run host k s post :=
  canon_ok hal T.frameSpec.argRegs_nodup (fun _ hr => IsAbi.not_scratch (.inl hr))
    (pre_of_targets hrel htg hok) (skipOk_of_abiSkips hA hrel) hc1 fun s1 hab1 hk1 _ hm1 =>
      kont s1 hab1 hk1
        (fun r hr => hk1 r (by simp only [List.mem_append, not_or]
                               exact ⟨fun h => IsAbi.not_cs (.inl h) hr, cs_not_scratch hr⟩))
        (Inv.keep hI hm1 fun r hr =>
          hk1 r (by simp only [List.mem_append, not_or]
                    exact ⟨fun h => (isMoveGpr_abi hr).1 (.inl h), (isMoveGpr_abi hr).2⟩))
/-! ## 6. `Wf.induct` Soundness of `lowerExprStack` & `lowerBlocksStack` -/
private def MotiveStack (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Ext) (tables
    : List CallTable) (ro : RoState) (Γ : Env) (fn : Sym) (s₀ : T.mach.MData) (ra : T.mach.Addr) (n
    nX k_in : Nat) (Rf : Mem 64 → Prop) {rs : List Ty} (Q : Post rs) (X : XPost) (usesYmm : Bool) (G
    : VCtx) (D : Ctx Cont LNat) (e₁ : Expr Val Cont rs) (e₂ : Expr VNat LNat rs) : Prop :=
  let h' := (hL hints); let E' := effExtStack T.toIsa hints E tables k_in
  let zl := isZeroLeafStack T.toIsa hints E tables k_in
  ∀ (nv nl ip : Nat) (st : SymState T.toIsa) (ft : Option Nat) (fwd : Trie Nat)
    (fwdTgts : Trie Bool) (spCur : Nat) (Rest : Mem 64 → Prop) (Q_cur : Post rs) (X_cur : XPost)
    (c : List T.Directive) (nv' nl' ip' k : Nat) (s : T.mach.MData) (σ : List (BitVec 64))
    (m : Mem 64),
  lowerExprStack T.toIsa hints E fn e₂ nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
    .ok (c, nv', nl', ip') →
  c.IsInfixAt (T.mach.prog host) k → FT T host fn ft (k + c.length) →
  FwdBound nl fwd fwdTgts → DScope nl D → SlabRec T h' E' [] s₀ Rf Q X spCur Rest Q_cur X_cur →
  DOk T host h' E' [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
    (Eq ro.mem ⋆ RfAt T h' s₀ zl spCur Rest) Q X fwd G D →
  Agree T G nv st s σ → MemDefsOk G (roLoadMem ro.mem m) nv st.memDefs →
  Inv T h' s₀ ra n (Eq ro.mem ⋆ RfAt T h' s₀ zl spCur Rest) m s σ zl → wpRo ro Γ Q_cur X_cur e₁ m →
  T.mach.Run host k s (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)
private theorem lowerBlocksStack_labelPos {I : Isa} {h : I.Hints} {E : Ext} {tables : List
    CallTable} {usesYmm : Bool} {k_in : Nat} {fn : Sym} {prog : List I.Directive} : ∀ {sig : List
    (List Ty)} (bs : Blocks VNat LNat rs sig) {lid nv nl ip : Nat} {defs : Trie DefFact} {vw : Trie
    SlotWidth} {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {cb : List
    I.Directive} {nv' nl' ip' kb : Nat}, lowerBlocksStack I h E fn bs lid nv nl ip defs vw ft fwd
    fwdTgts tables usesYmm spCur k_in = .ok (cb, nv', nl', ip') → cb.IsInfixAt prog kb → (∀ i, i <
    sig.length → fwd.find? (lid + i) = none → ∃ k : Nat, prog[k]? = some (I.frame.label (lname fn
    (lid + i)))) ∧ ((∀ j, ft = some j → prog[kb + cb.length]? = some (I.frame.label (lname fn j))) →
    ∀ j, firstNonFwd fwd bs lid ft = some j → prog[kb]? = some (I.frame.label (lname fn j))) := by
  intro sig; induction sig with
  | nil =>
    intro bs lid nv nl ip defs vw ft fwd fwdTgts spCur cb nv' nl' ip' kb hl _; cases bs
    dsimp only [lowerBlocksStack] at hl
    simp only [Except.ok.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, -⟩ := hl
    exact ⟨fun _ hi _ => absurd hi (Nat.not_lt_zero _),
      fun hft j hj => by dsimp only [firstNonFwd] at hj; simpa [Nat.add_zero] using hft j hj⟩
  | cons ts sig ih =>
    intro bs lid nv nl ip defs vw ft fwd fwdTgts spCur cb nv' nl' ip' kb hl hc
    cases bs with
    | cons b bs =>
    cases hfw : fwd.find? lid with
    | some _ =>
      refine lowerBlocksStack_cons_some_elim hfw hl fun _ _ _ hr => ?_; have ih1 := ih bs hr hc
      refine ⟨fun i hi hni => ?_, fun hft j hj => by
        dsimp only [firstNonFwd] at hj; rw [hfw] at hj; exact ih1.2 hft j hj⟩
      cases i with
      | zero => rw [Nat.add_zero, hfw] at hni; cases hni
      | succ i =>
        obtain ⟨k, hk⟩ := ih1.1 i (Nat.lt_of_succ_lt_succ hi) (by rwa [Nat.add_right_comm lid 1 i])
        exact ⟨k, by rwa [Nat.add_right_comm lid 1 i] at hk⟩
    | none =>
      refine lowerBlocksStack_cons_none_elim hfw hl fun _ _ _ _ _ _ _ cr _ _ _ _ _ hr hceq => ?_
      subst hceq; have hhead := (List.IsInfixAt.cons (List.IsInfixAt.append hc).1).1
      have ih1 := ih bs hr (List.IsInfixAt.append hc).2
      refine ⟨fun i hi hni => ?_, fun _ j hj => by
        dsimp only [firstNonFwd] at hj; rw [hfw] at hj; cases hj; exact hhead⟩
      cases i with
      | zero => exact ⟨kb, by simpa using hhead⟩
      | succ i =>
        obtain ⟨k, hk⟩ := ih1.1 i (Nat.lt_of_succ_lt_succ hi) (by rwa [Nat.add_right_comm lid 1 i])
        exact ⟨k, by rwa [Nat.add_right_comm lid 1 i] at hk⟩
private def defaultValTup_s : (ts : List Ty) → Tup Val ts
  | [] => () | _ :: ts => (default, defaultValTup_s ts)
private def RawJumpOk_s (D : Ctx Cont LNat) (lo hi : Nat) (raw : Trie Nat) : Prop :=
  ∀ x y, raw.find? x = some y → lo ≤ x ∧ x < hi ∧ ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', y⟩ ∈ D
private theorem wf_jump_right_s {G : VCtx} {D : Ctx Cont LNat}
    {e₁ : Expr Val Cont rs} {ts : List Ty} {j₂ : Nat} {args₂ : Tup (Arg VNat) ts}
    (h : Wf G D e₁ (.jump j₂ args₂)) : ∃ (J₁ : Cont ts) (args₁ : Tup (Arg Val) ts),
      e₁ = .jump J₁ args₁ ∧ ⟨ts, J₁, j₂⟩ ∈ D ∧ TRel (ArgRel G) args₁ args₂ := by
  cases h with
  | jump hj hargs => exact ⟨_, _, rfl, hj, hargs⟩
private theorem blockTrampoline_spec {I : Isa} {h : I.Hints} {defs : Trie DefFact}
    {vw : Trie SlotWidth} {lid nv ip : Nat} {ts : List Ty} {b : Tup VNat ts → Expr VNat LNat rs}
    {j' : Nat} {P : Prop} (hbt : blockTrampoline? I h defs vw lid nv ip b = some j')
    (hk : ∀ (ts' : List Ty) en baseSt initSt (args' : Tup (Arg VNat) ts') st1 en' argTgts st2,
      h.entry.find? lid = some en → entryScopeOk nv en = true →
      buildEntryBaseZ I h.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } = some baseSt →
      bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt = some initSt →
      b (Tup.levels ts nv) = .jump j' args' → stepPre I h ip initSt = some ([], st1) →
      h.entry.find? j' = some en' → jumpTargets I args' en'.ploc = some argTgts →
      shuffle I h.nslots h.saved st1 (en'.live ++ argTgts) = some ([], st2) →
      entryZOk I st2 en' argTgts = true → P) : P := by
  delta blockTrampoline? at hbt; revert hbt
  cases hen : h.entry.find? lid with | none => exact none_ne_some | some en =>
  dsimp only; cases hsc : entryScopeOk nv en with | false => exact none_ne_some | true =>
  cases hbe : buildEntryBaseZ I h.nslots vw en.live en.liveZ
      { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
  | none => exact none_ne_some | some baseSt =>
  dsimp only; cases hbp : bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt with
  | none => exact none_ne_some | some initSt =>
  dsimp only; cases heqb : b (Tup.levels ts nv) with
  | jump j'' args' =>
    dsimp only; cases hpre : stepPre I h ip initSt with | none => exact none_ne_some | some p1 =>
    rcases p1 with ⟨mc, st1⟩
    cases mc with | cons _ _ => exact none_ne_some | nil =>
    cases hen' : h.entry.find? j'' with | none => exact none_ne_some | some en' =>
    dsimp only
    cases hjt : jumpTargets I args' en'.ploc with | none => exact none_ne_some | some argTgts =>
    dsimp only; cases hok : (en'.live ++ argTgts).all (fun p => jumpLocOk I h.nslots p.2) with
    | false => exact none_ne_some | true =>
    cases hsh : shuffle I h.nslots h.saved st1 (en'.live ++ argTgts) with
    | none => exact none_ne_some | some p2 =>
    rcases p2 with ⟨sc, st2⟩
    cases sc with | cons _ _ => exact none_ne_some | nil =>
    intro hbt; obtain ⟨hez, rfl⟩ := ite_some_none_eq_some hbt
    exact hk _ en baseSt initSt args' st1 en' argTgts st2 hen hsc hbe hbp heqb hpre hen' hjt hsh hez
  | _ => exact none_ne_some
private def RawInv (D : Ctx Cont LNat) (lo hi : Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (raw : Trie Nat) (lids : List Nat) : Prop :=
  RawJumpOk_s D lo hi raw ∧ (∀ x ∈ lids, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
    (fwd.find? x).isNone = true ∧ fwdTgts.find? x ≠ some true) ∧
  (∀ x, (raw.find? x).isSome = true → x ∈ lids) ∧ lids.Nodup
private theorem collectRawFwds_aux_s {G : VCtx} {D : Ctx Cont LNat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} {fwd : Trie Nat} {fwdTgts : Trie Bool} :
    ∀ {sig : List (List Ty)} {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks VNat LNat rs sig}
      (_hbs : WfB G D bs₁ bs₂) (lo lid nv nl ip : Nat) (_hle : lo ≤ lid)
      (raw0 : Trie Nat) (lids0 : List Nat), RawInv D lo lid fwd fwdTgts raw0 lids0 →
    let res := collectRawFwds T.toIsa (hL hints) defs vw fwd fwdTgts bs₂ lid nv nl ip raw0
      lids0
    RawInv D lo (lid + sig.length) fwd fwdTgts res.1 res.2 := by
  intro sig; induction sig with
  | nil =>
    intro bs₁ bs₂ hbs lo lid nv nl ip _ raw0 lids0 h; cases hbs
    dsimp only [collectRawFwds, List.length_nil]; rw [Nat.add_zero]; exact h
  | cons ts0 sig ih =>
    intro bs₁ bs₂ hbs lo lid nv nl ip hle raw0 lids0 hinv
    cases bs₁ with | cons b₁ bs₁ => cases bs₂ with | cons b₂ bs₂ =>
    cases hbs with
    | cons hb0 hbs' =>
    rcases hinv with ⟨hR0, hL0, hM0, hNd⟩; dsimp only [collectRawFwds]
    have hnotin : lid ∉ lids0 := fun hm => absurd (hL0 lid hm).2.1 (Nat.lt_irrefl _)
    let p1 : Trie Nat × List Nat := if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
        match blockTrampoline? T.toIsa (hL hints) defs vw lid nv ip b₂ with
        | some j' => (raw0.insert lid j', lid :: lids0) | none => (raw0, lids0)
      else (raw0, lids0)
    have hkeep : RawInv D lo (lid + 1) fwd fwdTgts raw0 lids0 :=
      ⟨fun x y hx => have h := hR0 x y hx; ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩,
       fun x hx => have h := hL0 x hx; ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩, hM0, hNd⟩
    have hR1 : RawInv D lo (lid + 1) fwd fwdTgts p1.1 p1.2 := by
      dsimp only [p1]
      by_cases hgd : ((fwd.find? lid).isNone && !(fwdTgts.getD lid false)) = true
      · rw [ite_eq_left hgd]; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
        have hft : fwdTgts.find? lid ≠ some true := fun h => by simp [Trie.getD, h] at hgd
        cases hbt : blockTrampoline? T.toIsa (hL hints) defs vw lid nv ip b₂ with
        | none => exact hkeep
        | some j' =>
          refine ⟨fun x y hx => ?_, fun x hx => ?_, fun x hx => ?_,
            List.nodup_cons.mpr ⟨hnotin, hNd⟩⟩
          · by_cases hxl : x = lid
            · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
              refine blockTrampoline_spec hbt fun _ _ _ _ _ _ _ _ _ _ _ _ _ heqb _ _ _ _ _ => ?_
              have hwf := hb0 (defaultValTup_s ts0) (Tup.levels ts0 nv); rw [heqb] at hwf
              obtain ⟨J', _, _, hj, _⟩ := wf_jump_right_s hwf
              exact ⟨hle, Nat.lt_succ_self _, _, J', hj⟩
            · rw [Trie.find?_insert_ne _ _ hxl] at hx; exact hkeep.1 x y hx
          · exact (List.mem_cons.mp hx).elim (fun h => by
              subst h
              exact ⟨hle, Nat.lt_succ_self _, by simp [Trie.find?_insert_self], hgd.1, hft⟩)
              (fun hx' =>
                have h := hL0 x hx'
                ⟨h.1, Nat.lt_succ_of_lt h.2.1,
                  by simpa [Trie.find?_insert_ne _ _ (Nat.ne_of_lt h.2.1)] using h.2.2.1,
                  h.2.2.2.1, h.2.2.2.2⟩)
          · by_cases hxl : x = lid
            · subst hxl; exact List.mem_cons_self
            · rw [Trie.find?_insert_ne _ _ hxl] at hx; exact List.mem_cons_of_mem _ (hM0 x hx)
      · rw [ite_eq_right hgd]; exact hkeep
    rcases exprIpCount (b₂ (Tup.levels ts0 nv)) (nv + ts0.length) nl with ⟨nv1, nl1, d⟩
    have ih1 := ih hbs' lo (lid + 1) nv1 nl1 (ip + d) (Nat.le_succ_of_le hle) p1.1 p1.2 hR1
    rwa [List.length_cons, Nat.add_comm sig.length 1, ← Nat.add_assoc]
private def FoldInv (lo hi : Nat) (raw fwd f : Trie Nat) (ft : Trie Bool) : Prop :=
  FwdBound hi f ft ∧ (∀ x < lo, f.find? x = fwd.find? x) ∧
  (∀ x, lo ≤ x → (f.find? x).isSome = true → x < hi ∧ (raw.find? x).isSome = true) ∧
  (∀ x y, lo ≤ x → f.find? x = some y →
    ∃ fuel, resolveTrampoline raw fwd fuel x = some y ∧ raw.find? y = none ∧
      fwd.find? y = none ∧ y ≠ x)
private theorem foldGroupFwds_inv_s {lo hi : Nat} {raw fwd : Trie Nat} {fwdTgts : Trie Bool}
    (_hFb0 : FwdBound lo fwd fwdTgts) (xs : List Nat) (f : Trie Nat) (ft : Trie Bool)
    (hinv : FoldInv lo hi raw fwd f ft)
    (hXs : ∀ x ∈ xs, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
      f.find? x = none ∧ ft.find? x ≠ some true) (hNd : xs.Nodup) :
    let res := xs.foldl (fun (p : Trie Nat × Trie Bool) lid =>
      match resolveTrampoline raw fwd (hi - lo + 1) lid with
      | some m => if (raw.find? m).isNone && (fwd.find? m).isNone && m != lid then
          (p.1.insert lid m, p.2.insert m true) else p
      | none => p) (f, ft)
    FoldInv lo hi raw fwd res.1 res.2 := by
  induction xs generalizing f ft with
  | nil => exact hinv
  | cons lid xs ih =>
    obtain ⟨hFb, hEq, hRaw, hRes⟩ := hinv
    obtain ⟨hlo, hhi, hrawL, _, hftL⟩ := hXs lid List.mem_cons_self
    have hNd' := List.nodup_cons.mp hNd; dsimp only [List.foldl]
    have hskip := ih f ft ⟨hFb, hEq, hRaw, hRes⟩
      (fun x hx => hXs x (List.mem_cons_of_mem _ hx)) hNd'.2
    cases hres : resolveTrampoline raw fwd (hi - lo + 1) lid with
    | none => exact hskip
    | some m =>
      dsimp only; by_cases hgd : ((raw.find? m).isNone && (fwd.find? m).isNone && m != lid) = true
      · simp only [hgd, ↓reduceIte]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at hgd
        obtain ⟨⟨hrm, hfm⟩, hml⟩ := hgd; have hf_m : f.find? m = none := by
          cases hcm : f.find? m with | none => rfl | some _ =>
          by_cases hmlo : m < lo
          · rw [hEq m hmlo, hfm] at hcm; cases hcm
          · have h1 := (hRaw m (Nat.le_of_not_lt hmlo) (by simp [hcm])).2; rw [hrm] at h1; cases h1
        refine ih _ _ ⟨⟨fun x y hx => ?_, fun x hx => ?_⟩,
          fun x hx => by rw [Trie.find?_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hlo)),
            hEq x hx],
          fun x hx hsm => if hxl : x = lid then hxl ▸ ⟨hhi, hrawL⟩ else
            hRaw x hx (by rwa [Trie.find?_insert_ne _ _ hxl] at hsm),
          fun x y hx hxy => if hxl : x = lid then by
              subst hxl; rw [Trie.find?_insert_self] at hxy; cases hxy
              exact ⟨hi - lo + 1, hres, hrm, hfm, hml⟩
            else hRes x y hx (by rwa [Trie.find?_insert_ne _ _ hxl] at hxy)⟩
          (fun x hx => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hXs x (List.mem_cons_of_mem _ hx)
            have hxm : x ≠ m := fun he => by subst he; rw [hrm] at h3; cases h3
            have hxl : x ≠ lid := fun he => hNd'.1 (he ▸ hx)
            exact ⟨h1, h2, h3, by rw [Trie.find?_insert_ne _ _ hxl]; exact h4,
              by rw [Trie.find?_insert_ne _ _ hxm]; exact h5⟩) hNd'.2
        · by_cases hxl : x = lid
          · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
            exact ⟨hhi, by rw [Trie.find?_insert_ne _ _ hml]; exact hf_m, Trie.find?_insert_self ..⟩
          · rw [Trie.find?_insert_ne _ _ hxl] at hx; obtain ⟨hxhi, hfy, hfty⟩ := hFb.1 x y hx
            have hyl : y ≠ lid := fun he => hftL (he ▸ hfty)
            refine ⟨hxhi, by rw [Trie.find?_insert_ne _ _ hyl]; exact hfy,
              if hym : y = m then hym ▸ Trie.find?_insert_self ..
              else by rw [Trie.find?_insert_ne _ _ hym]; exact hfty⟩
        · by_cases hxm : x = m
          · subst hxm; rw [Trie.find?_insert_ne _ _ hml]; exact hf_m
          · rw [Trie.find?_insert_ne _ _ hxm] at hx
            have hxl : x ≠ lid := fun he => hftL (he ▸ hx)
            rw [Trie.find?_insert_ne _ _ hxl]; exact hFb.2 x hx
      · simp only [Bool.eq_false_iff.mpr hgd, Bool.false_eq_true, ↓reduceIte]; exact hskip
private theorem resolveTrampoline_step_mem_s {RfMem : Mem 64 → Prop} {G : VCtx}
    {D D' : Ctx Cont LNat} {raw fwd fwd' : Trie Nat} {lo hi : Nat} (hRaw : RawJumpOk_s D' lo hi raw)
    (hMem : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D' → y < lo →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D) (hSc' : DScope hi D')
    (hD : DOk T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n nX
      (Eq ro.mem ⋆ Rf) RfMem Q X fwd G D) (hnl : ∀ i, i < hi - lo → fwd'.find? (lo + i) = none →
      ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn (lo + i))))
    (hNoNew : ∀ x, lo ≤ x → raw.find? x = none → fwd'.find? x = none)
    (hNoFwd : ∀ x, lo ≤ x → fwd.find? x = none) (fuel cur m : Nat)
    (hcur : ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', cur⟩ ∈ D')
    (hres : resolveTrampoline raw fwd fuel cur = some m) :
    ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn m)) := by
  induction fuel generalizing cur with
  | zero => cases hres
  | succ fuel ih =>
    dsimp only [resolveTrampoline] at hres; revert hres; cases hrc : raw.find? cur with
    | some nxt =>
      intro hres; obtain ⟨_, _, ts', J', hnxt⟩ := hRaw cur nxt hrc
      exact ih nxt ⟨ts', J', hnxt⟩ hres
    | none =>
      intro hres; cases hres; obtain ⟨ts', J', hcd⟩ := hcur
      by_cases hclo : cur < lo
      · obtain ⟨ts'', J'', hcD⟩ := hMem ts' J' cur hcd hclo; exact (hD ts'' J'' cur hcD).1
      · have hge : lo ≤ cur := Nat.le_of_not_lt hclo
        have hmc : fwd.getD cur cur = cur := by simp only [Trie.getD, hNoFwd cur hge]; rfl
        rw [hmc]; have hlt := hSc' ts' J' cur hcd
        obtain ⟨k, hk⟩ := hnl (cur - lo) (Nat.sub_lt_sub_right hge hlt)
          (by rw [Nat.add_sub_cancel' hge]; exact hNoNew cur hge hrc)
        exact ⟨k, by rwa [Nat.add_sub_cancel' hge] at hk⟩
private theorem lowerBlocksStack_closed (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D' : Ctx Cont LNat} {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {Rest :
    Mem 64 → Prop} {Q_cur : Post rs} {X_cur : XPost} (hRec : SlabRec T (hL hints)
      (effExtStack T.toIsa hints E tables k_in) [] s₀ Rf Q X spCur Rest
    Q_cur X_cur) (hD' : DOk T host (hL hints) (effExtStack T.toIsa hints E tables k_in) []
      fn s₀ ra n nX (Eq ro.mem ⋆ Rf) (Eq ro.mem ⋆ RfAt T (hL hints) s₀
    (isZeroLeafStack T.toIsa hints E tables k_in) spCur Rest) Q X fwd G D') {nvg : Nat} {stg :
      SymState T.toIsa} {sg : T.mach.MData} {σg :
    List (BitVec 64)} (hAg : Agree T G nvg stg sg σg) {sig : List (List Ty)} {bs₁ : Blocks Val Cont
    rs sig} {bs₂ : Blocks VNat LNat rs sig} (hbs : WfB G D' bs₁ bs₂) (ihb : ∀ {ts} (i : Member ts
    sig) (xs₁ : Tup Val ts) (xs₂ : Tup VNat ts), MotiveStack T host hints E tables ro Γ fn s₀ ra n
      nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) D' (bs₁.get i xs₁)
    (bs₂.get i xs₂)) (lid nv nl ip : Nat) (ft : Option Nat) (cb : List T.Directive) (nv' nl' ip' kb
    : Nat) (hle : nvg ≤ nv) (hFb : FwdBound nl fwd fwdTgts) (hSc : DScope nl D') (hpb :
    lowerBlocksStack T.toIsa hints E fn bs₂ lid nv nl ip stg.defs stg.vecWidths ft fwd fwdTgts
    tables usesYmm spCur k_in = .ok (cb, nv', nl', ip')) (hcode : cb.IsInfixAt (T.mach.prog host)
    kb) (hft : FT T host fn ft (kb + cb.length)) : ClosedRo ro Γ Q_cur X_cur bs₁ (makeLabJs T host
    (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
      (Eq ro.mem ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables k_in) spCur
      Rest) Q X fwd G sig lid) := by
  cases bs₁ with
  | nil => cases hbs; trivial
  | @cons ts sig' b₁ bs₁ =>
    cases hbs with
    | @cons _ _ _ _ _ b₂ _ bs₂ hb0 hbs' =>
    cases hfw : fwd.find? lid with
    | some fwdTgt =>
      refine lowerBlocksStack_cons_some_elim hfw hpb fun j' hbt hgd hpb => ?_
      simp only [Bool.and_eq_true, Nat.beq_eq] at hgd; dsimp only [ClosedRo, makeLabJs]
      refine ⟨fun xs₁ m' hwpb => ?_, lowerBlocksStack_closed hy hRec hD' hAg hbs'
        (fun i => ihb (.there i)) (lid + 1) (nv + ts.length) nl (ip + 1) ft cb nv' nl' ip' kb
        (Nat.le_trans hle (Nat.le_add_right _ _)) hFb hSc hpb hcode hft⟩
      refine blockTrampoline_spec hbt fun _ en baseSt initSt args' st1 en' argTgts st2
        hen hsc hbe hbp heqb hpre hen' hjt hsh hez => ?_
      have hwf := hb0 xs₁ (Tup.levels ts nv); rw [heqb] at hwf
      obtain ⟨J₁, args₁, he1, hj1, hargs1⟩ := wf_jump_right_s hwf; rw [he1] at hwpb
      obtain ⟨⟨kj', hlabj'⟩, G'', hG'', rfl⟩ := hD' _ J₁ j' hj1
      refine ⟨kj', en, by
        rw [show tgtLab fwd lid = fwdTgt by simp [tgtLab, Trie.getD, hfw], ← hgd.1]; exact hlabj',
        hen, fun s σ hlive hparams hliveZ hparamsZ hI => ?_⟩
      have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ
        (by simpa [entryScopeOk, List.all_eq_true] using hsc) hI.1 (hAg.base hle s σ)
      refine stepPre_ok hy.spE hpre List.nil_prefix
        (bindBlockParamsZ_ok hbp hparams hparamsZ hI.1 hA0) hI fun s1 σ1 hA2 hI2 =>
          shuffle_ok hy.spE hsh List.nil_prefix hA2 hI2 fun s2 σ2 hok hA3 hI3 => ?_
      simp only [List.length_nil, Nat.add_zero] at *
      obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA3 hargs1 hjt hez
      exact enter_labJ hy.toBase (fun p hp => List.mem_append_right _ (hG'' p hp))
        hargs1 hen' hjt hok hlZ hpZ hI3 hlabj' hwpb
    | none =>
      refine lowerBlocksStack_cons_none_elim hfw hpb fun en baseSt initSt cbb nv1 nl1 ip1 cr
        hen hsc hbe hbp hlb hpr hceq => ?_; subst hceq
      obtain ⟨hhead, hrest⟩ := List.IsInfixAt.append hcode
      obtain ⟨hlab, hcbb⟩ := List.IsInfixAt.cons hhead
      obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hlb; dsimp only [ClosedRo, makeLabJs]
      refine ⟨fun xs₁ m' hwpb => ⟨kb, en, by simpa [tgtLab, Trie.getD, hfw] using hlab, hen,
        fun s σ hlive hparams hliveZ hparamsZ hI => T.frameSpec.label_spec hlab ?_⟩,
        lowerBlocksStack_closed hy hRec hD' hAg hbs' (fun i => ihb (.there i)) (lid + 1) nv1 nl1 ip1
          ft cr nv' nl' ip' (kb + (T.frame.label (lname fn lid) :: cbb).length)
          (Nat.le_trans hle (Nat.le_trans (Nat.le_add_right _ _) hnv1)) (hFb.mono hnl1)
          (hSc.mono hnl1) hpr hrest
          (FT_congr (by rw [List.length_append, Nat.add_assoc]) hft)⟩
      have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ
        (by simpa [entryScopeOk, List.all_eq_true] using hsc) hI.1 (hAg.base hle s σ)
      have hmd : initSt.memDefs = .empty :=
        (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
      have hlabsR := lowerBlocksStack_labelPos (prog := T.mach.prog host) bs₂ hpr hrest
      rw [isZeroLeaf_effExtStack] at hI
      refine ihb .here xs₁ (Tup.levels ts nv) (nv + ts.length) nl ip initSt _ fwd fwdTgts spCur
        Rest Q_cur X_cur cbb nv1 nl1 ip1 (kb + 1) s σ m' hlb hcbb (fun j hj => ?_) hFb hSc hRec
        (hD'.weaken fun _ hp => List.mem_append_right _ hp)
        (bindBlockParamsZ_ok hbp hparams hparamsZ hI.1 hA0) (hmd ▸ MemDefsOk.empty _ _ _) hI hwpb
      have h1 := hlabsR.2 (fun j' hj' => by
        have hft' := hft j' hj'
        rwa [List.length_append, ← Nat.add_assoc] at hft') j hj
      rwa [List.length_cons, Nat.add_comm cbb.length 1, ← Nat.add_assoc] at h1
private theorem lowerExprStack_group_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D : Ctx Cont LNat} {sig : List (List Ty)} {b₁ : Tup Cont sig → Blocks Val Cont
    rs sig} {b₂ : Tup LNat sig → Blocks VNat LNat rs sig} {k₁ : Tup Cont sig → Expr Val Cont rs} {k₂
    : Tup LNat sig → Expr VNat LNat rs} (hb : ∀ ls₁ ls₂, WfB G (Tup.zip ls₁ ls₂ ++ D) (b₁ ls₁) (b₂
    ls₂)) (ihb : ∀ ls₁ ls₂ {ts} (i : Member ts sig) xs₁ xs₂, MotiveStack T host hints E tables ro Γ
      fn s₀ ra n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) (Tup.zip ls₁
    ls₂ ++ D) ((b₁ ls₁).get i xs₁) ((b₂ ls₂).get i xs₂)) (ihk : ∀ ls₁ ls₂, MotiveStack T host hints
      E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G (Tup.zip ls₁ ls₂ ++
    D) (k₁ ls₁) (k₂ ls₂)) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm
      G D (.group (sig := sig) b₁ k₁) (.group b₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  refine lowerExprStack_group_elim hl fun ck nv1 nl1 ip1 cb hlk hpb hceq => ?_; subst hceq
  let RfCur := Eq ro.mem ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables
    k_in) spCur Rest
  let fwdRes := findGroupFwds T.toIsa (hL hints) st (b₂ (Tup.levels sig nl)) (k₂ (Tup.levels
    sig nl)) nv nl ip fwd fwdTgts
  let fwd' := fwdRes.1; let tgts' := fwdRes.2; obtain ⟨hck, hcb⟩ := List.IsInfixAt.append hc
  have hnl1 : nl + sig.length ≤ nl1 := (lowerExprStack_nv_le hlk).2
  have hlabs := lowerBlocksStack_labelPos (prog := T.mach.prog host) (b₂ (Tup.levels sig nl))
    hpb hcb
  let D_pre := Tup.zip (makeLabJs T host (hL hints) (effExtStack T.toIsa hints E tables
    k_in) [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl) (Tup.levels sig nl) ++ D
  have hSc' : DScope (nl + sig.length) D_pre := DScope_makeLabJs (RfMem := RfCur) sig nl hSc
  let hcnt := exprIpCount (k₂ (Tup.levels sig nl)) nv (nl + sig.length)
  have hRawLids := collectRawFwds_aux_s (T := T) (hints := hints) (defs := st.defs)
    (vw := st.vecWidths) (fwd := fwd) (fwdTgts := fwdTgts)
    (hb (makeLabJs T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n
      nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl)
      (Tup.levels sig nl)) nl nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) (Nat.le_refl _) .empty []
    ⟨fun _ _ h => (by simp at h), fun _ h => (by cases h), fun _ h => (by simp at h),
      List.nodup_nil⟩
  let rawLids := collectRawFwds T.toIsa (hL hints) st.defs st.vecWidths fwd fwdTgts
    (b₂ (Tup.levels sig nl)) nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) .empty []
  have hNoFwd' : ∀ x, nl ≤ x → fwd.find? x = none := fun x hx => by
    cases h : fwd.find? x with
    | none => rfl | some _ => exact absurd (hFb.1 x _ h).1 (Nat.not_lt.mpr hx)
  have hFold := foldGroupFwds_inv_s (raw := rawLids.1) hFb rawLids.2 fwd fwdTgts
    ⟨hFb.mono (Nat.le_add_right _ _), fun _ _ => rfl,
     fun x hx hsm => (by rw [hNoFwd' x hx] at hsm; cases hsm),
     fun x y hx hxy => absurd (hFb.1 x y hxy).1 (Nat.not_lt.mpr hx)⟩
    (fun x hx => have h := hRawLids.2.1 x hx
      ⟨h.1, by simpa [Nat.add_sub_cancel_left] using h.2.1, h.2.2.1, hNoFwd' x h.1, h.2.2.2.2⟩)
        hRawLids.2.2.2
  have hFold' : FoldInv nl (nl + sig.length) rawLids.1 fwd fwd' tgts' := by
    rwa [Nat.add_sub_cancel_left] at hFold
  obtain ⟨hFb', hEq', hRaw', hRes'⟩ := hFold'
  have hNoNew : ∀ x, nl ≤ x → rawLids.1.find? x = none → fwd'.find? x = none := fun x hx hrx => by
    cases hfx : fwd'.find? x with | none => rfl | some _ =>
    have hsm := (hRaw' x hx (by rw [hfx]; rfl)).2; rw [hrx] at hsm; cases hsm
  have hMem_pre : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D_pre → y < nl →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D := fun ts' J' y hy' hylo =>
    (List.mem_append.mp hy').elim (fun h1 => absurd (by
        have hge : ∀ (sig0 : List (List Ty)) (nl0 : Nat), ⟨ts', J', y⟩ ∈ Tup.zip
            (makeLabJs T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀
              ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig0 nl0)
            (Tup.levels sig0 nl0) → nl0 ≤ y := by
          intro sig0; induction sig0 with
          | nil => intro _ h0; dsimp only [Tup.zip] at h0; cases h0
          | cons _ _ ih =>
            intro nl0 h0; dsimp only [makeLabJs, Tup.levels, Tup.zip] at h0
            simp only [List.mem_cons] at h0
            exact h0.elim (fun h => by cases h; exact Nat.le_refl _)
              (fun h => Nat.le_trans (Nat.le_succ _) (ih _ h))
        exact hge sig nl h1) (Nat.not_le.mpr hylo)) (fun h2 => ⟨ts', J', h2⟩)
  have hLabSig : ∀ i, i < sig.length → ∃ k : Nat,
      (T.mach.prog host)[k]? = some (T.frame.label (lname fn (tgtLab fwd' (nl + i)))) := by
    intro i hi; cases hfx : fwd'.find? (nl + i) with
    | none => simpa [tgtLab, Trie.getD, hfx] using hlabs.1 i hi hfx
    | some m0 =>
      obtain ⟨fuel, hres, -, -, hne⟩ := hRes' (nl + i) m0 (Nat.le_add_right _ _) hfx
      cases fuel with | zero => simp [resolveTrampoline] at hres | succ fuel' =>
      simp only [resolveTrampoline] at hres; cases hrc : rawLids.1.find? (nl + i) with
      | none =>
        rw [hrc] at hres; exact absurd (show nl + i = m0 by
          simpa [Trie.getD, hNoFwd' (nl + i) (Nat.le_add_right _ _)] using hres).symm hne
      | some nxt =>
        rw [hrc] at hres; obtain ⟨_, _, ts', J', hnxt⟩ := hRawLids.1 (nl + i) nxt hrc
        simpa [tgtLab, Trie.getD, hfx] using resolveTrampoline_step_mem_s (T := T) (host := host)
          (hints := hints) (E := E) (tables := tables) (k_in := k_in) (fn := fn) (s₀ := s₀) (ra :=
          ra) (n := n) (nX := nX) (Rf := Rf) (RfMem := RfCur) (Q := Q) (X := X) (G := G) hRawLids.1
          hMem_pre hSc' hD (fun j hj hfj => hlabs.1 j (Nat.add_sub_cancel_left nl sig.length ▸ hj)
          hfj) hNoNew hNoFwd' fuel' nxt m0 ⟨ts', J', hnxt⟩ hres
  have hD' : DOk T host (hL hints) (effExtStack T.toIsa hints E tables k_in) [] fn s₀ ra n
    nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G D_pre :=
    makeLabJs_dok sig nl hLabSig (DOk_fwd_mono hSc hEq' hD)
  dsimp only [wpRo] at hwp
  exact ihk _ (Tup.levels sig nl) nv (nl + sig.length) ip st _ fwd' tgts' spCur Rest Q_cur X_cur
    ck nv1 nl1 ip1 k s σ m hlk hck (fun j hj => hlabs.2 (fun j' hj' => by
      simpa [List.length_append, Nat.add_assoc] using hft j' hj') j hj)
    hFb' hSc' hRec hD' hA hM hI (hwp _ (lowerBlocksStack_closed hy hRec hD' hA
      (hb _ (Tup.levels sig nl)) (fun i => ihb _ (Tup.levels sig nl) i) nl nv1 nl1 ip1 ft cb nv'
      nl' ip' (k + ck.length) (lowerExprStack_nv_le hlk).1 (hFb'.mono hnl1) (hSc'.mono hnl1)
      hpb hcb (FT_congr (by simp [List.length_append, Nat.add_assoc]) hft)))
private theorem lowerExprStack_stackalloc_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound
    tables ro) {G : VCtx} {D : Ctx Cont LNat} {size align : Nat} {ts : List Ty} {b₁ : Val i64 → Cont
    ts → Expr Val Cont rs} {b₂ : VNat i64 → LNat ts → Expr VNat LNat rs} {k₁ : Tup Val ts → Expr Val
    Cont rs} {k₂ : Tup VNat ts → Expr VNat LNat rs} (ihb : ∀ p x d₁ d₂, MotiveStack T host hints E
      tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm (⟨i64, p, x⟩ :: G) [⟨ts,
    d₁, d₂⟩] (b₁ p d₁) (b₂ x d₂)) (ihk : ∀ xs₁ xs₂, MotiveStack T host hints E tables ro Γ fn s₀ ra
      n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D (.stackalloc size
      align (ts := ts) b₁ k₁) (.stackalloc size align b₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  refine lowerExprStack_stackalloc_elim hl fun mc st1 spOffFn rd en cb nv1 nl1 ip1 baseSt initSt ck
    hp hspOff hokG hbd _ hrd hen hsc hlb hbe hbp hlk hceq => ?_; subst hceq
  simp only [Bool.and_eq_true] at hokG
  have hzl : (isZeroLeafStack T.toIsa hints E tables k_in) = false := by simp [isZeroLeafStack,
    isZeroLeaf, hokG.1.1]
  have hsaOk := checkStackAllocOk_iff.mp hokG.1.2; simp only [Nat.ble_eq] at hbd
  simp only [Bool.and_eq_true, bne_iff_ne] at hrd
  have hrdNscr' : rd ∉ T.frame.scratch := fun h => by
    rw [List.contains_iff_mem.mpr h] at hrd; cases hrd.1.2
  let stBody : SymState T.toIsa := { st1 with
      regs := (.var nv, .gpr rd) ::
        killRegs T.toIsa (rd :: T.frame.scratch) [] FlagMask.none st1.regs
      memDefs := .empty, zeroExt32 := killZeroExt (rd :: T.frame.scratch) st1.zeroExt32
      flags := none, scrConsts := [], scrAddr := none }
  let relOff := stackAlignUp spCur align; let spNext := relOff + size
  let ptrOff := if (hL hints).allocBytes == 0 then 0
    else 8 * (hL hints).slabBaseSlot + relOff
  obtain ⟨hcPre, hck⟩ := List.IsInfixAt.append hc
  obtain ⟨hc123, hcLab⟩ := List.IsInfixAt.append hcPre
  obtain ⟨hc12, hcb⟩ := List.IsInfixAt.append hc123
  obtain ⟨hmc, hspC⟩ := List.IsInfixAt.append hc12
  have hlabExit : (T.mach.prog host)[k + (mc ++ spOffFn rd ptrOff ++ cb).length]? =
      some (T.frame.label (lname fn nl)) := (List.IsInfixAt.cons hcLab).1
  obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hlb
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    T.frameSpec.spOff_spec hspOff hrdNscr' hrd.2 hspC fun s2 h2 hfr2 => ?_
  have hrd2 := h2.1; have hm2 := h2.2
  have hsp1 : T.mach.getGpr s1 T.frame.sp = base T (hL hints) s₀ := by
    simpa [hzl, baseZ, frameZ, base] using hI1.2.1
  let p : BitVec 64 := base T (hL hints) s₀ + BitVec.ofNat 64 ptrOff
  have hpEq : T.mach.getGpr s2 rd = p := by rw [hrd2, hsp1]
  have haligned : aligned p align := aligned_add_of_dvd16
    (T.frameSpec.spFrame_aligned (by simp [hspOff]) _ _ hy.spE) hsaOk.2.1 (by
      dsimp only [ptrOff]; by_cases hab : (hL hints).allocBytes = 0
      · simp [hab]
      · simp only [beq_iff_eq, hab, ↓reduceIte]
        have hev := hints_slabBaseSlot_even_of_pos (Nat.pos_of_ne_zero hab)
        rcases hsaOk.2.1 with ⟨q, hq⟩; have h1 : (8 * (hL hints).slabBaseSlot) % align = 0 := by
          have hmod := Nat.mod_mul_right_mod (8 * (hL hints).slabBaseSlot) align q
          have h16 : (8 * (hL hints).slabBaseSlot) % 16 = 0 := by
            have hd := Nat.div_add_mod (hL hints).slabBaseSlot 2
            rw [hev, Nat.add_zero] at hd; rw [← hd, ← Nat.mul_assoc]; exact Nat.mul_mod_right 16 _
          rw [← hq, h16] at hmod; exact hmod.symm
        rw [Nat.add_mod, h1, stackAlignUp_mod spCur align hsaOk.1]; simp)
  let pad : Mem 64 → Prop := if (hL hints).allocBytes = 0 then emp
    else region (slabBase T (hL hints) s₀ + BitVec.ofNat 64 spCur) (relOff - spCur)
  have habLe : (hL hints).allocBytes ≤ 2 ^ 64 := by
    have h1 := hy.frame_le; simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at h1
    have hfrEq : frame T (hL hints) = T.frame.frameSize hints.totalSlots := by
      simp [frame, Hints.toLocalHints_totalSlots]
    have hle1 : (hL hints).allocBytes ≤ 8 * (hL hints).totalSlots :=
      Nat.le_trans (hints_allocBytes_le_8_slabSlots (hL hints))
        (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
    have hle2 : 8 * (hL hints).totalSlots ≤ n :=
      Nat.le_trans (T.frameSpec.slots_le_frameSize _) (hfrEq.symm ▸ h1)
    exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound)))
  have hcarve : FreeSlab T (hL hints) s₀ spCur = (pad ⋆ (region p size ⋆ FreeSlab T
    (hL hints) s₀ spNext)) := by
    by_cases hab : (hL hints).allocBytes = 0
    · have hge := stackAlignUp_ge spCur align
      have hspN0 : spNext = 0 := Nat.eq_zero_of_le_zero (hab ▸ hbd)
      have hsize0 : size = 0 := Nat.eq_zero_of_le_zero (hspN0 ▸ Nat.le_add_left size relOff)
      have hcur0 : spCur = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_trans hge (hspN0 ▸ Nat.le_add_right relOff size))
      simp only [pad, hab, ↓reduceIte, hspN0, hsize0, hcur0, FreeSlab, region_zero, emp_sep,
        Nat.sub_zero]
    · simp only [pad, hab, ↓reduceIte]
      rw [show p = slabBase T (hL hints) s₀ + BitVec.ofNat 64 relOff by simp only [p,
        ptrOff, beq_iff_eq, hab, ↓reduceIte, slabBase, BitVec.ofNat_add, BitVec.add_assoc]]
      exact freeSlab_carve (stackAlignUp_ge spCur align) hbd habLe
  have hI2 : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfAt T (hL hints) s₀ false spCur
    Rest) m s2 σ1 false := (by simpa [hzl] using hI1 : Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfAt T
      (hL hints) s₀ false spCur Rest) m s1 σ1 false).keep hm2 fun r hr => hfr2.1 r fun hm => by
        rcases List.mem_cons.mp hm with rfl | hscr
        · rw [isMoveGpr_of_alloc hrd.1.1] at hr; cases hr
        · rw [isMoveGpr_scratch hscr] at hr; cases hr
  obtain ⟨⟨bs, hbs, hdisjRo, m_all, hm_all, hI_body0⟩, hrecomb0⟩ := stackalloc_carve_inv hcarve hI2
  have hABody : Agree T (⟨i64, p, nv⟩ :: G) (nv + 1) stBody s2 σ1 :=
    (((hA1.kill hfr2).clearVolatile).bindNonVec (t := i64) p id).pushRegFresh (rl := .gpr rd)
      (fun _ _ hm => mem_head_cases hA1.ctx_lt hm (fun t v => GprHolds (T.mach.getGpr s2 rd) t v)
        (by rw [hpEq]; exact ⟨Nat.le_refl _, BitVec.setWidth_eq _⟩))
      (Nat.lt_succ_self _) (fun y mw c1 hsf => (hA1.subZext_ok y mw c1 hsf).1)
  have hrecomb : ∀ m' m_out M, (Eq m' ⋆ region p size) m_out → (Eq m_out ⋆ RfAt T (hL hints)
    s₀ (isZeroLeafStack T.toIsa hints E tables k_in) spNext
    (pad ⋆ Rest)) M → (Eq m' ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables
      k_in) spCur Rest) M := hzl.symm ▸ hrecomb0
  let done : Cont ts := LabJ T host (hL hints) (effExtStack T.toIsa hints E tables k_in) []
    fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
    (Eq ro.mem ⋆ RfAt T (hL hints) s₀ (isZeroLeafStack T.toIsa hints E tables k_in) spNext
      (pad ⋆ Rest)) Q X G nl nl
  dsimp only [wpRo] at hwp; exact run_congr (by simp only [Nat.add_assoc, ptrOff, relOff])
    (ihb p nv done nl (nv + 1) (nl + 1) (ip + 1) stBody (some nl) .empty .empty spNext (pad ⋆ Rest)
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q_cur r m')
      (fun g cs xs m_out => (X_cur g cs xs ⋆ region p size) m_out) cb nv1 nl1 ip1
      (k + mc.length + (spOffFn rd ptrOff).length) s2 σ1 m_all hlb
      (by simpa [List.length_append, Nat.add_assoc, ptrOff, relOff] using hcb)
      (fun j hj => by cases hj; simpa [List.length_append, Nat.add_assoc] using hlabExit)
      ⟨fun _ _ h => (by rw [Trie.find?_empty] at h; cases h),
       fun _ h => (by rw [Trie.find?_empty] at h; cases h)⟩
      (fun _ _ _ hm => by cases List.mem_singleton.mp hm; exact Nat.lt_succ_self _)
      { reclaimQ := fun r m_out hq => by
          obtain ⟨m', hsp, hQ⟩ := hq; obtain ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ r m' hQ
          exact ⟨m_fn, hQfn, fun M hM => hmap M (by
            rw [isZeroLeaf_effExtStack] at hM ⊢; exact hrecomb m' m_out M hsp hM)⟩
        reclaimX := fun g cs xs m_out hX => by
          obtain ⟨m', hX', hsp⟩ := sep_extract_eq2 hX
          obtain ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX g cs xs m' hX'
          exact ⟨m_fn, hXfn, fun M hM => hmap M (by
            rw [isZeroLeaf_effExtStack] at hM ⊢; exact hrecomb m' m_out M hsp hM)⟩ }
      (fun _ _ _ hm => by cases List.mem_singleton.mp hm
                          exact ⟨⟨_, by simpa [tgtLab, Trie.getD] using hlabExit⟩, G,
                            fun _ hq => List.mem_cons_of_mem _ hq, rfl⟩)
      hABody
      (MemDefsOk.empty _ _ _)
      (hzl.symm ▸ hI_body0)
      (hwp.2 p bs haligned hbs hdisjRo m_all hm_all done fun res m_out hq => by
        obtain ⟨m', hsp, hwpK⟩ := hq
        exact ⟨k + (mc ++ spOffFn rd ptrOff ++ cb).length, en, hlabExit, hen,
          fun sE σE hlive hparams hliveZ hparamsZ hIE => T.frameSpec.label_spec hlabExit (by
            have hnvLe : nv ≤ nv1 := Nat.le_trans (Nat.le_succ _) hnv1
            have hnlLe : nl ≤ nl1 := Nat.le_trans (Nat.le_succ _) hnl1
            have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ (fun q hq => symArgScopeOk_mono
              (nv' := nv1) hnvLe ((by simpa [entryScopeOk, List.all_eq_true] using hsc :
                ∀ q ∈ en.live, symArgScopeOk nv q.1 = true) q hq)) hIE.1 (hA1.base hnvLe sE σE)
            have hmdK : initSt.memDefs = .empty :=
              (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
            rw [isZeroLeaf_effExtStack] at hIE
            have hkPos : k + (mc ++ spOffFn rd ptrOff ++ cb).length + 1 =
                k + (mc ++ spOffFn rd ptrOff ++ cb ++ [T.frame.label (lname fn nl)]).length := by
              simp only [List.length_append, List.length_singleton, Nat.add_assoc]
            exact run_congr hkPos.symm (ihk res (Tup.levels ts nv1) (nv1 + ts.length) nl1 ip1 initSt
              ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ sE σE m' hlk hck
              (FT_congr (by simp only [List.length_append, Nat.add_assoc, ptrOff, relOff]) hft)
              (hFb.mono hnlLe) (hSc.mono hnlLe) hRec
              (hD.weaken fun _ hq => List.mem_append_right _ hq)
              (bindBlockParamsZ_ok hbp hparams hparamsZ hIE.1 hA0) (hmdK ▸ MemDefsOk.empty _ _ _)
              (hIE.reframe (reframe_ro fun M hM => hrecomb m' m_out M hsp hM)) hwpK))⟩))
private theorem lowerExprStack_call_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D : Ctx Cont LNat} {f : Sym} {as bs : List Ty} {ihint : InlineHint} {args₁ : Tup
    (Arg Val) as} {args₂ : Tup (Arg VNat) as} {k₁ : Tup Val bs → Expr Val Cont rs} {k₂ : Tup VNat bs
    → Expr VNat LNat rs} (hargs : TRel (ArgRel G) args₁ args₂) (ih : ∀ xs₁ xs₂, MotiveStack T host
      hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂
    ++ G) D (k₁ xs₁) (k₂ xs₂)) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X
      usesYmm G D (.call f args₁ k₁ ihint) (.call f args₂ k₂ ihint) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  refine lowerExprStack_call_elim hl fun mc st1 argLocs retLocs tgts sc st2 st4 ck
    hp hgd hal hrl htg hsh hb hlk hceq => ?_; subst hceq
  simp only [Bool.and_eq_true, Nat.ble_eq] at hgd; obtain ⟨hcal, hkOut⟩ := hgd
  obtain ⟨hc1, hck⟩ := hc.append; simp only [List.append_assoc] at hc1
  obtain ⟨hmc, hc2⟩ := hc1.append; obtain ⟨hsc, hcc⟩ := hc2.append
  dsimp only [wpRo] at hwp; obtain ⟨P, X', hspec, hk, hX⟩ := hwp
  have hmemE := calleeAllowed_mem hcal
  have hzl : (isZeroLeafStack T.toIsa hints E tables k_in) = false := by
    cases hcE : E.callees with
    | nil => simp [hcE] at hmemE | cons _ _ => simp [isZeroLeafStack, isZeroLeaf, hcE]
  obtain ⟨hf, hbd⟩ := hy.callees f as bs hmemE
  simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  have hbd' : frame T (hL hints) + T.frame.raBytes + bound f ≤ n := by
    simpa [frame, Hints.toLocalHints_totalSlots] using hbd
  have hmd4 : st4.memDefs = .empty :=
    (bindAbiParams_memDefs hb).trans (afterCallStateStack_memDefs ..)
  refine filterRegCall_ok hal hargs htg fun as' locs' args₁' args₂' tgts' hal' hargs' htg' hsub
    hcanEq habIff hv128 => ?_
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  rw [hzl] at hI2; have hsw := callStack_hsw hal hargs htg hok hkOut hI2.1
  obtain ⟨hc1v, hcCall⟩ := (show (_ ++ _ ++ T.frame.call f).IsInfixAt _ _ by
    simpa only [List.append_assoc] using hcc).append
  obtain ⟨hcCan, hcVz⟩ := hc1v.append; simp only [List.length_append, ← Nat.add_assoc] at hcCall
  rw [hcanEq st2.regs st2.zeroExt32] at hcCan hcVz hcCall
  refine callStack_canon_ok hal' hargs' htg' (fun p hp => hok p (hsub p hp)) hA2 hI2 hcCan
    fun s10 hab0 _ hcs10 hI10 => vzero_abi_ok_s hv128 hcVz hab0 fun s3 hab hkg1 hm1' => ?_
  have hI3 := hI10.keep hm1' fun r _ => hkg1 r
  refine T.frameSpec.call_spec hcCall (call_prep_mem hI3 hbd' (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound))) fun s4 hsp4 hfr4 hra4 hm4 => ?_
  have hsp3' : T.mach.getGpr s3 T.frame.sp = base T (hL hints) s₀ := hI3.2.1
  rw [hsp3'] at hsp4; exact callStack_post_ok hy hal hrl hkOut hb hzl hf hbd' hA2
    (fun r hr => (hkg1 r).trans (hcs10 r hr)) hI3 hsp4
    (fun r hr => hfr4.1 r (cs_not_callClob hr))
    (habIff s4 (trel_keep abiHolds_keep (fun r hr =>
      hfr4.1 r (abi_not_callClob (.inl (abiGprs_sub hal' r hr))))
      (fun v => hfr4.2.1 v List.not_mem_nil) hab))
    hsw hra4 hm4 hspec
    (fun g cs xs m' hX' => by
      simpa [RfTop, isZeroLeaf_effExtStack, hzl] using hRec.reclaimX g cs xs m' (hX g cs xs m' hX'))
    fun rets m' s5 σ5 hP hA5 hI5 => run_congr
      (by rw [hcanEq]; simp only [List.length_append, Nat.add_assoc])
      (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts spCur Rest
        Q_cur X_cur ck nv' nl' ip' _ s5 σ5 m' hlk hck (FT_congr_app hft) hFb hSc
        hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA5
        (hmd4 ▸ MemDefsOk.empty _ _ _) (by simpa only [hzl] using hI5) (hk rets m' hP))
private theorem lowerExprStack_callTable_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound
    tables ro) {G : VCtx} {D : Ctx Cont LNat} {tbl : CallTable} {as bs : List Ty} {idx₁ : Arg Val
    i32} {idx₂ : Arg VNat i32} {args₁ : Tup (Arg Val) as} {args₂ : Tup (Arg VNat) as} {k₁ : Tup Val
    bs → Expr Val Cont rs} {k₂ : Tup VNat bs → Expr VNat LNat rs} (hidx : ArgRel G i32 idx₁ idx₂)
    (hargs : TRel (ArgRel G) args₁ args₂) (ih : ∀ xs₁ xs₂, MotiveStack T host hints E tables ro Γ fn
      s₀ ra n nX k_in Rf Q X usesYmm (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂
    xs₂)) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D
      (.callTable tbl idx₁ args₁ k₁) (.callTable tbl idx₂ args₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  refine lowerExprStack_callTable_elim hl fun mc st1 idxReg argLocs retLocs idxSa tgts sc st2 st4 ck
    hp hir htbl hal hrl hsa htg hsh hb hlk hceq => ?_; subst hceq
  simp only [Bool.and_eq_true, Nat.ble_eq] at htbl
  obtain ⟨⟨⟨hi32, hmemTB⟩, hallCal⟩, hkOut⟩ := htbl; have hmemT : tbl ∈ tables := by
    obtain ⟨_, ht', heq⟩ := List.any_eq_true.mp hmemTB; exact CallTable.beq_iff_eq.mp heq ▸ ht'
  obtain ⟨hc1, hck⟩ := hc.append; simp only [List.append_assoc] at hc1
  obtain ⟨hmc, hc2⟩ := hc1.append; obtain ⟨hsc, hcc⟩ := hc2.append
  dsimp only [wpRo] at hwp; obtain ⟨f, hget, P, X', hspec, hk, hX⟩ := hwp
  have hcal := List.all_eq_true.mp hallCal f (List.mem_of_getElem? hget)
  have hzl : (isZeroLeafStack T.toIsa hints E tables k_in) = false := by
    cases ht : tables with
    | nil => simp [ht] at hmemT | cons _ _ => simp [isZeroLeafStack, isZeroLeaf]
  obtain ⟨hf, hbd⟩ := hy.callees f as bs (calleeAllowed_mem hcal)
  simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  have hbd' : frame T (hL hints) + T.frame.raBytes + bound f ≤ n := by
    simpa [frame, Hints.toLocalHints_totalSlots] using hbd
  obtain ⟨hidx_alloc, hidx_narg, hidx_nscr, hidx_ncs, _, _⟩ := T.frameSpec.callIdxReg_disj hir
  have hmd4 : st4.memDefs = .empty :=
    (bindAbiParams_memDefs hb).trans (afterCallStateStack_memDefs ..)
  refine filterRegCall_ok hal hargs htg fun as' locs' args₁' args₂' tgts' hal' hargs' htg' hsub
    hcanEq habIff hv128 => ?_
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  rw [hzl] at hI2
  have hsw := callStack_hsw hal hargs htg (fun p hp => hok p (List.mem_cons_of_mem _ hp))
    hkOut hI2.1
  let canonArgs := canonAbiCode T.toIsa locs' (abiSkips T.toIsa st2.regs st2.zeroExt32 args₂' locs')
  let idxCanon := if abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa then []
    else (T.frame.canonAbi i32 idxReg).1
  let vzCode := T.frame.preCallVzero (usesYmm && abiVecs128Ok as)
  obtain ⟨hc12v, hcTbl⟩ := (show (canonArgs ++ idxCanon ++ vzCode ++
    T.frame.callTable tbl.name idxReg).IsInfixAt _ _ by
      dsimp only [canonArgs, idxCanon, vzCode]; rw [← hcanEq]
      simpa only [List.append_assoc] using hcc).append
  obtain ⟨hc12, hcVz⟩ := hc12v.append; obtain ⟨hcCan, hcIdx⟩ := hc12.append
  have stepCall : ∀ s10, TRel (T.mach.AbiHolds s10) locs' (vals args₁') →
      AbiGprHolds (T.mach.getGpr s10 idxReg) i32 idx₁.val →
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s10 r = T.mach.getGpr s2 r) →
      Inv T (hL hints) s₀ ra n (Eq ro.mem ⋆ RfAt T (hL hints) s₀ false spCur Rest) m
        s10 σ2 false →
      T.mach.Run host (k + mc.length + sc.length + (canonArgs ++ idxCanon).length) s10
        (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X) := fun s10 hab10 hidx10 hcs10 hI10 =>
    vzero_abi_ok_s hv128 (by simpa only [canonArgs, idxCanon] using hcVz) hab10
      fun s3 hab1 hkg1 hm1'' => by
      have hI3 := hI10.keep hm1'' fun r _ => hkg1 r
      refine T.frameSpec.callTable_spec hir (by simpa only [canonArgs, idxCanon, vzCode,
        List.length_append, ← Nat.add_assoc] using hcTbl) (by rw [hkg1 idxReg]; exact hidx10)
        (call_prep_mem hI3 hbd' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right
        _ _) hy.stack_bound))) fun s4 hsp4 hfr4 hra4 hm4 => ?_
      have hsp3' : T.mach.getGpr s3 T.frame.sp = base T (hL hints) s₀ := hI3.2.1; rw [hsp3']
        at hsp4
      refine eventually_trans _ _ _ _ (hy.tablesOk tbl hmemT idx₁.val.toNat f hget s4)
        fun stT hT => ?_
      obtain ⟨hpcT, hfrT, hmemT'⟩ := hT
      have hrun := callStack_post_ok hy hal hrl hkOut hb hzl hf hbd' hA2
        (fun r hr => (hkg1 r).trans (hcs10 r hr)) hI3 (by rw [hfrT.1 _ T.frameSpec.sp_disj.1, hsp4])
        (fun r hr => (hfrT.1 r (cs_not_scratch hr)).trans (hfr4.1 r (cs_not_callClob hr)))
        (habIff _ (trel_keep abiHolds_keep (fun r hr =>
          let ha : IsAbi T r := .inl (abiGprs_sub hal' r hr)
          (hfrT.1 r ha.not_scratch).trans (hfr4.1 r (abi_not_callClob ha)))
          (fun v => (hfrT.2.1 v List.not_mem_nil).trans (hfr4.2.1 v List.not_mem_nil)) hab1))
        hsw (T.frameSpec.raReg_of_raRegs _ _ _
          (fun r hr => hfrT.1 r (T.frameSpec.ra_disj r hr).2.1) hra4)
        (by rw [hmemT', hfrT.1 _ T.frameSpec.sp_disj.1]; exact hm4) hspec
        (fun g cs xs m' hX' => by
          simpa [RfTop, isZeroLeaf_effExtStack, hzl] using
            hRec.reclaimX g cs xs m' (hX g cs xs m' hX'))
        fun rets m' s5 σ5 hP hA5 hI5 => run_congr (by
            dsimp only [canonArgs, idxCanon]; rw [← hcanEq]
            simp only [List.length_append, Nat.add_assoc])
          (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts spCur Rest
            Q_cur X_cur ck nv' nl' ip' _ s5 σ5 m' hlk hck (FT_congr_app hft) hFb hSc
            hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA5
            (hmd4 ▸ MemDefsOk.empty _ _ _) (by simpa only [hzl] using hI5) (hk rets m' hP))
      rw [← T.mach.mk_eta stT, hpcT]; exact hrun
  refine callStack_canon_ok hal' hargs' htg' (fun p hp => hok p (List.mem_cons_of_mem _ (hsub p
    hp))) hA2 hI2 hcCan fun s3 hab3 hk3 hcs3 hI3 => ?_
  have hidxKeep : T.mach.getGpr s3 idxReg = T.mach.getGpr s2 idxReg :=
    hk3 idxReg (by simp [hidx_narg, hidx_nscr])
  by_cases hskip : abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa = true
  · simpa only [canonArgs, idxCanon, hskip, ↓reduceIte, List.append_nil] using
      stepCall s3 hab3 (by rw [hidxKeep]; exact abiHeld_ok hA2 hidx hsa hskip) hcs3 hI3
  · refine T.frameSpec.canonAbi_spec
      (.inr ⟨32, by simpa [Isa.isLegalTy, i32] using hi32, rfl⟩) hidx_nscr
      (by rw [hidxKeep]; exact locVal_of_locOk hidx hsa (hok _ List.mem_cons_self))
      (by simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte] using hcIdx)
      fun s3' hq3 hfr3 => ?_
    have hrun := stepCall s3'
      (trel_keep abiHolds_keep (fun r hr =>
        let hrA := abiGprs_sub hal' r hr
        hfr3.1 r (by simp [show r ≠ idxReg from fun e => hidx_narg (e ▸ hrA),
          IsAbi.not_scratch (.inl hrA)])) (fun v => hfr3.2.1 v List.not_mem_nil) hab3)
      hq3.1 (fun r hr => by rw [hfr3.1 r (by
        simp [show r ≠ idxReg from fun e => hidx_ncs (e ▸ hr), cs_not_scratch hr]), hcs3 r hr])
      (Inv.keep hI3 hq3.2 fun r hr => hfr3.1 r (by
        simp only [List.mem_cons, not_or]
        exact ⟨fun he => (by subst he; rw [show isMoveGpr T.toIsa (hL hints).saved r = true
            by simp [isMoveGpr, isAllocGpr, hidx_alloc]] at hr; cases hr),
          fun hsc => (by rw [isMoveGpr_scratch hsc] at hr; cases hr)⟩))
    simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte,
      List.length_append, Nat.add_assoc] using hrun
private theorem lowerExprStack_jnz_ok (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {c₁ : Arg Val .bool} {c₂ : Arg VNat .bool} {t₁ e₁ : Expr Val Cont
    rs} {t₂ e₂ : Expr VNat LNat rs} (hcr : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁
    e₂) (iht : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D t₁ t₂)
      (ihe : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D e₁ e₂) :
      MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D (.jnz c₁ t₁ e₁)
        (.jnz c₂ t₂ e₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  cases hcr with
  | imm b =>
    refine lowerExprStack_jnz_imm_elim hl fun mc st1 cb hp hlb hceq => ?_; subst hceq
    obtain ⟨hmc, hcb⟩ := List.IsInfixAt.append hc; dsimp only [wpRo, Arg.val] at hwp
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    have hft' : FT T host fn ft (k + mc.length + cb.length) :=
      FT_congr (by rw [List.length_append, Nat.add_assoc]) hft
    cases b <;> dsimp only [ite, dite] at hlb
    · exact ihe nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1 σ1 m
        hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.2 rfl)
    · exact iht nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1 σ1 m
        hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.1 rfl)
  | @var cv cx hmem =>
    refine lowerExprStack_jnz_var_elim hl fun mc st1 cond inv tgt br stBr ce nv1 nl1 ip1 ct nv2 nl2
      ip2 cf hp hfc hs hle hlt hfin hceq => ?_; subst hceq
    obtain ⟨hmc, hcf⟩ := List.IsInfixAt.append hc
    dsimp only [wpRo, Arg.val] at hwp; obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hle
    have hnlLe : nl ≤ nl1 := Nat.le_trans (Nat.le_succ _) hnl1
    have hFb1 := hFb.mono (Nat.le_succ _); have hSc1 := hSc.mono (Nat.le_succ _)
    have hFb2 := hFb.mono hnlLe; have hSc2 := hSc.mono hnlLe
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    have hMBr : MemDefsOk G (roLoadMem ro.mem m) nv stBr.memDefs :=
      ((jnzSetup_memDefs hs).trans (stepPre_memDefs hp)) ▸ hM
    have hMBr1 := hMBr.grow hnv1 (fun _ h => Or.inl h) (fun _ h => h)
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    let runE ftE kE s' hA' hI' hleE hceE hftE hwpE :=
      ihe nv (nl + 1) (ip + 1) stBr ftE fwd fwdTgts spCur Rest Q_cur X_cur ce nv1 nl1 ip1 kE s' σ1 m
        hleE hceE hftE hFb1 hSc1 hRec hD hA' hMBr (inv_ro_iff.mpr ⟨hdisj, hI'⟩) hwpE
    let runT ftT kT s' hA' hI' hltT hctT hftT hwpT :=
      iht nv1 nl1 ip1 stBr ftT fwd fwdTgts spCur Rest Q_cur X_cur ct nv2 nl2 ip2 kT s' σ1 m
        hltT hctT hftT hFb2 hSc2 hRec hD (Agree.mono_nv hA' hnv1) hMBr1
        (inv_ro_iff.mpr ⟨hdisj, hI'⟩) hwpT
    cases tgt with
    | none => cases inv with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hle hlt hfin
        obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin; rw [hcfe] at hcf hft
        obtain ⟨hbr, h2⟩ := hcf.append; obtain ⟨hce, h3⟩ := h2.append; obtain ⟨hlab, hct⟩ := h3.cons
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := none) hy.toBase hmem hA1 hI1' hM1
          hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => T.frameSpec.label_spec hlab
            (runT ft _ s' hA' hI' hlt hct (FT_congr_app (FT_congr_app (FT_congr_app (FT_congr_app
              hft)))) (hwp.1 (Bool.bne_false cv ▸ htk))),
           fun hnt => runE none _ s' hA' hI' hle hce (FT_none _) (hwp.2 (Bool.bne_false cv ▸ hnt))⟩
      | true =>
        simp only [ite_true] at hle hlt hfin
        obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin; rw [hcfe] at hcf hft
        obtain ⟨hbr, h2⟩ := hcf.append; obtain ⟨hct, h3⟩ := h2.append; obtain ⟨hlab, hce⟩ := h3.cons
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := none) hy.toBase hmem hA1 hI1' hM1
          hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => T.frameSpec.label_spec hlab
            (runE ft _ s' hA' hI' hle hce (FT_congr_app (FT_congr_app (FT_congr_app (FT_congr_app
              hft)))) (hwp.2 (Bool.not_eq_true' cv ▸ htk))),
           fun hnt => runT none _ s' hA' hI' hlt hct (FT_none _)
            (hwp.1 (Bool.not_eq_false' cv ▸ hnt))⟩
    | some j =>
      have hth := jnzSetup_thread hs
      cases inv with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hle hlt hfin
        obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin; obtain ⟨hbr, hce⟩ := hcf.append
        obtain ⟨_, hlab, hrun⟩ := thread_ok (Ψ := fun _ _ _ _ _ _ _ => False) (Q_cur := Q_cur)
          (X_cur := X_cur) hy.toBase ht hD (hth.1 rfl)
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := some j) hy.toBase hmem hA1 hI1'
          hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => hrun (wpRo_to_wpRoInd _ _ (hwp.1 (Bool.bne_false cv ▸ htk))) nv s' σ1 hA'
            (by rw [isZeroLeaf_effExtStack]; exact inv_ro_iff.mpr ⟨hdisj, hI'⟩),
           fun hnt => runE ft _ s' hA' hI' hle hce (FT_congr_app (FT_congr_app hft))
            (hwp.2 (Bool.bne_false cv ▸ hnt))⟩
      | true =>
        simp only [ite_true] at hle hlt hfin
        obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin; obtain ⟨hbr, hct⟩ := hcf.append
        obtain ⟨_, hlab, hrun⟩ := thread_ok (Ψ := fun _ _ _ _ _ _ _ => False) (Q_cur := Q_cur)
          (X_cur := X_cur) hy.toBase he hD (hth.2 rfl)
        exact branch_ok (fn := fn) (nl := nl) (fwd := fwd) (tgt := some j) hy.toBase hmem hA1 hI1'
          hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => hrun (wpRo_to_wpRoInd _ _ (hwp.2 (Bool.not_eq_true' cv ▸ htk))) nv s' σ1 hA'
            (by rw [isZeroLeaf_effExtStack]; exact inv_ro_iff.mpr ⟨hdisj, hI'⟩),
           fun hnt => runT ft _ s' hA' hI' hlt hct (FT_congr_app (FT_congr_app hft))
            (hwp.1 (Bool.not_eq_false' cv ▸ hnt))⟩
private theorem lowerExprStack_correct (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables
    ro) {G : VCtx} {D : Ctx Cont LNat} {e₁ : Expr Val Cont rs} {e₂ : Expr VNat LNat rs} (hwf : Wf G
    D e₁ e₂) : MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X usesYmm G D e₁ e₂ :=
      by
  refine Wf.induct (motive := fun G D e₁ e₂ _ => MotiveStack T host hints E tables ro Γ fn s₀ ra n
    nX k_in Rf Q X usesYmm G D e₁ e₂) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hwf
  · intro G D ts op₁ op₂ k₁ k₂ hop _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl'
      ip' k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_let_elim hl fun mc st1 co st2 ck hp hlop hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append; dsimp only [wpRo] at hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerOp_ok hy.spE hy.toBase.saved_cs hop hlop hco hA1 (stepPre_memDefs hp ▸ hM) hI1' hwp
      fun rvs s2 hP hA2 hM2 hI2 => run_congr_app (ih rvs (Tup.levels ts nv)
      (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1
      m hlk hck (FT_congr_app hft) hFb hSc hRec (hD.weaken fun _ hp =>
      List.mem_append_right _ hp) hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hP)
  · intro G D sym k₁ k₂ _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m
      hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_roAddr_elim hl fun mc st1 co st2 ck hp hlr hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append
    dsimp only [wpRo] at hwp; obtain ⟨p, hpAddr, hwk⟩ := hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerRoAddr_ok hy.toBase.saved_cs (hy.roAddrOk sym p hpAddr) hlr hco hA1 (stepPre_memDefs
      hp ▸ hM) hI1' fun s2 hA2 hM2 hI2 => run_congr_app (ih p nv (nv + 1) nl
      (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
      (FT_congr_app hft) hFb hSc hRec (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp)
      hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)
  · intro _ _ _ _ _ _ _; unfold MotiveStack; intros; rename_i hwp; exact hwp.elim
  · intro G D t a₁ a₂ k₁ k₂ ha _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip'
      k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_load_elim hl fun mc st1 co st2 ck hp hll hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append
    dsimp only [wpRo] at hwp; obtain ⟨v, hv, hwk⟩ := hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerLoad_ok hy.spE hy.toBase.saved_cs ha hll hco hA1 (stepPre_memDefs hp ▸ hM) hI1' hv
      fun s2 hA2 hM2 hI2 => run_congr_app (ih v nv (nv + 1) nl (ip + 1) st2 ft
        fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
        (FT_congr_app hft) hFb hSc hRec
        (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)
  · intro G D t v₁ v₂ a₁ a₂ k₁ k₂ hv ha _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c
      nv' nl' ip' k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    refine lowerExprStack_store_elim hl fun mc st1 co st2 ck hp hls hlk hceq => ?_; subst hceq
    obtain ⟨hc1, hck⟩ := hc.append; obtain ⟨hmc, hco⟩ := hc1.append; dsimp only [wpRo] at hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1; have hdisjM := Std.ExtHashMap.disjoint_symm hdisj
    have hdisj' : ro.mem.inter (storeMem m t a₁.val v₁.val) = ∅ :=
      Std.ExtHashMap.disjoint_symm (storeMem_inter_eq_empty_of_disjoint hdisjM hwp.1)
    have hsmEq : storeMem (roLoadMem ro.mem m) t a₁.val v₁.val =
        roLoadMem ro.mem (storeMem m t a₁.val v₁.val) := by
      rw [roLoadMem_comm_of_disjoint hdisjM, ← storeMem_union_of_disjoint hdisjM hwp.1,
        roLoadMem_comm_of_disjoint (Std.ExtHashMap.disjoint_symm hdisj')]
    refine lowerStore_ok hy.spE hv ha hls hco hA1 (stepPre_memDefs hp ▸ hM) hI1'
      (by rw [roLoadMem_comm_of_disjoint hdisjM]; exact storeOk_union_of_disjoint hdisjM hwp.1)
      fun s2 hA2 hM2 hI2 => ?_
    rw [hsmEq] at hM2 hI2
    exact run_congr_app (ih nv nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur
      X_cur ck nv' nl' ip' _ s2 σ1 _ hlk hck (FT_congr_app hft) hFb hSc hRec
      hD hA2 hM2 (inv_ro_iff.mpr ⟨hdisj', hI2⟩) hwp.2)
  · intro _ _ _ _ _ _ _ _ _ _ hargs _ ih; exact lowerExprStack_call_ok hy hargs ih
  · intro _ _ _ _ _ _ _ _ _ _ _ hidx hargs _ ih; exact lowerExprStack_callTable_ok hy hidx hargs ih
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; unfold MotiveStack; intros; rename_i hwp; exact hwp.elim
  · intro _ _ _ _ _ _ _ _ _ _ _ ihb ihk; exact lowerExprStack_stackalloc_ok hy ihb ihk
  · intro _ _ _ _ _ _ _ _ hcr ht he iht ihe; exact lowerExprStack_jnz_ok hy hcr ht he iht ihe
  · intro G D ts j₁ j₂ args₁ args₂ hj hargs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv'
      nl' ip' k s σ m hl hc hft _ _ _ hD hA _hM hI hwp
    refine lowerExprStack_jump_elim hl fun mc st1 en argTgts sc st2 hp hen hjt hlocs hsh hez hceq
      hnve hnle hipe => ?_; subst hceq hnve hnle hipe
    obtain ⟨⟨kℓ, hlabℓ⟩, G', hGs, rfl⟩ := hD ts j₁ j₂ hj
    dsimp only [wpRo] at hwp; simp only [List.append_assoc] at hc hft
    obtain ⟨hmc, hc2⟩ := hc.append; obtain ⟨hsc, hc3⟩ := hc2.append
    simp only [List.all_eq_true] at hlocs
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
      shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
    obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA2 hargs hjt hez
    by_cases hfj : (ft == some (tgtLab fwd j₂)) = true
    · simp only [hfj, ite_true, List.append_nil] at hft hc3
      exact enter_labJ hy.toBase hGs hargs hen hjt hok hlZ hpZ
        (by rw [isZeroLeaf_effExtStack]; exact hI2)
        (by simpa [Nat.add_assoc] using hft (tgtLab fwd j₂) (by simpa using hfj)) hwp
    · simp only [hfj, Bool.false_eq_true, ite_false] at hc3
      exact T.gprSpec.jmp_spec hc3 (labelAddr_of_unique hy.unique hlabℓ) fun s3 hfr hm => enter_labJ
        hy.toBase hGs hargs hen hjt (fun p hp => LocOk.frame hfr (hok p hp) (jumpLocOk_spec (hlocs p
        hp)).1 (fun _ _ => List.not_mem_nil) (fun _ _ => FlagMask.disjoint_none _)) (LiveZOk.frame
        hfr (fun _ => Or.inr trivial) (fun p hp r hr => (jumpLocOk_spec (hlocs p
        (List.mem_append_left _ hp))).1 r hr) hlZ) (paramsZOk_frame_jump hfr hjt (fun p hp r hr =>
        (jumpLocOk_spec (hlocs p (List.mem_append_right _ hp))).1 r hr) hpZ)
        (by rw [isZeroLeaf_effExtStack]; exact hI2.keep hm (keep_of_frame_scratch hfr)) hlabℓ hwp
  · intro G D vs₁ vs₂ hvs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m
      hl hc _ _ _ hRec _ hA _hM hI hwp
    refine lowerExprStack_ret_elim hl fun mc st1 retLocs hp hrl hl =>
      lowerTail_elim hl fun tgts sc st2 htg hsh hceq _ _ _ => ?_
    subst hceq; simp only [List.append_assoc] at hc; obtain ⟨hmc, hc2⟩ := hc.append
    obtain ⟨hsc, hc3⟩ := hc2.append; dsimp only [wpRo] at hwp
    obtain ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ _ m hwp
    exact stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => shuffle_ok hy.spE hsh hsc hA1 hI1 fun
      s2 σ2 hok hA2 hI2 => ret_ok hy.toBase hvs hrl htg
        (by simpa only [List.append_assoc] using hc3) hok hA2
        (by rw [← rfTop_ro_comm]; rw [← isZeroLeaf_effExtStack] at hI2
            exact hI2.reframe (reframe_ro hmap)) hQfn
  · intro G D f as args₁ args₂ hargs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl'
      ip' k s σ m hl hc _ _ _ hRec _ hA _hM hI hwp
    refine lowerExprStack_exit_elim hl fun mc st1 argLocs hp hal hex hl =>
      lowerTail_elim hl fun tgts sc st2 htg hsh hceq _ _ _ => ?_
    subst hceq; simp only [List.append_assoc] at hc; obtain ⟨hmc, hc2⟩ := hc.append
    obtain ⟨hsc, hc3⟩ := hc2.append; dsimp only [wpRo] at hwp
    obtain ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX f as _ m hwp
    exact stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => shuffle_ok hy.spE hsh hsc hA1 hI1 fun
      s2 σ2 hok hA2 hI2 => exit_ok hy.toBase hargs hex hal htg
        (by simpa only [List.append_assoc] using hc3) hok hA2
        (by rw [← rfTop_ro_comm]; rw [← isZeroLeaf_effExtStack] at hI2
            exact hI2.reframe (reframe_ro hmap)) hXfn
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwp; exact False.elim hwp
  · intro _ _ _ _ _ _ _ hb _ ihb ihk; exact lowerExprStack_group_ok hy hb ihb ihk
end StackCore
/-! ## 7. Main Function-Level Soundness Theorems -/
/-- **Main theorem (with stack arguments, call tables & SLRO `.rodata`):** a successfully lowered
well-formed function satisfies `Target.FnSpecRoStack`. -/
public theorem lowerFnStack_tables_ro_correct (T : Target) (host : T.mach.Host) (hints :
    T.toIsa.Hints) (E : Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (n nX :
    Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat} (hfs : FrameStackOk T) (hwf :
    f.Wf) (hl : lowerFnStack T.toIsa hints E f tables = .ok code) (hc : code.IsInfixAt (T.mach.prog
    host) k₀) (hu : T.LabelsUnique host) (hfr : effFrameStack T.toIsa hints E tables
    (T.toIsa.stackArgCount f.as) ≤ n) (hn : n + T.frame.raBytes + 8 * T.toIsa.stackArgCount f.as ≤ 2
    ^ 64) (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees → T.FnSpecRoStack host ro g (Γ g as bs) (bound
    g) nX ∧ effFrameStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as) + T.frame.raBytes +
    bound g ≤ n) (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) (htables : T.TablesOk host
    tables) (hro : T.RoAddrOk host ro) : T.FnSpecRoStack host ro f.name (Func.specRo ro Γ f.body) n
    nX := by
  refine lowerFnStack_elim hl fun argLocs _ unpackCode st0 c nv' nl' ip' hsv hal _ hucSpec hb hle
    hceq => ?_; subst hceq
  intro args m Q X hspec locs s ra R hargs hra hspE hmem
  have : locs = argLocs := Option.some.inj (hargs.1.symm.trans hal); subst locs
  have hy : StackHyps T host hints E Γ s n nX (T.toIsa.stackArgCount f.as) bound tables ro :=
    ⟨hfs, hu, hspE, hfr, hn, fun r hr => by simpa using hsv.2 r hr, listNodup_nodup hsv.1,
     hcal, hex, htables, hro⟩
  have hmd0 : st0.memDefs = .empty := bindAbiParamsStack_memDefs f.as argLocs 0 _ st0 hb
  obtain ⟨hlab, hrest⟩ := List.IsInfixAt.cons hc; rw [labelAddr_of_unique hu hlab]
  refine eventually_trans _ (FnPost T host s ra n nX (Eq ro.mem ⋆
    (region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
      (8 * T.toIsa.stackArgCount f.as) ⋆ R)) Q X) _ _ ?_ fun _ hp => .done _ (by
    rcases hp with ⟨hpc, rets, m', hQ, hrets, hrest', hmem'⟩ |
      ⟨sym', cs, xs, m', hX, hdef, hpc, hargs', hsp, ra', n', F, hnX, hb', hra', hmem'⟩
    · exact Or.inl ⟨hpc, rets, m', hQ, hrets, hrest', by
        rw [exitStack_split hn]; fperm hmem'⟩
    · exact Or.inr ⟨sym', cs, xs, m', hX, hdef, hpc, hargs', hsp, ra', n',
        F ⋆ region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
          (8 * T.toIsa.stackArgCount f.as), hnX, hb', hra', by fperm hmem'⟩)
  refine T.frameSpec.label_spec hlab ?_; obtain ⟨hpro, hbody⟩ := List.IsInfixAt.append hrest
  refine fn_entry_stack_ok hy hargs hra hmem hucSpec hb hpro fun s' σ hA hI => ?_
  let RfIn : Mem 64 → Prop := region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
      (8 * T.toIsa.stackArgCount f.as) ⋆ R
  let Rest0 : Mem 64 → Prop := if isZeroLeafStack T.toIsa hints E tables
    (T.toIsa.stackArgCount f.as) then RfIn else SlabPad T (hL hints) s ⋆ RfIn
  have hRfEq : RfAt T (hL hints) s
      (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as)) 0 Rest0 =
      RfTop T (hL hints) s
        (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as)) RfIn :=
    rfAt_zero_eq_rfTop fun hzl => by
      have h1 : 8 * (hL hints).totalSlots ≤ frame T (hL hints) := T.frameSpec.slots_le_frameSize _
      have hFn : frame T (hL hints) ≤ n := by
        have hfl := hy.frame_le
        simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hfl
        simpa [frame, Hints.toLocalHints_totalSlots] using hfl
      have h2 : (hL hints).frameLocalSlots ≤ (hL hints).totalSlots := Nat.le_add_right _ _
      exact Nat.le_trans (Nat.mul_le_mul_left 8 h2) (Nat.le_trans h1 (Nat.le_trans hFn (Nat.le_trans
        (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hy.stack_bound))))
  exact lowerExprStack_correct (usesYmm := fnUsesYmm (hL hints) f)
    (fn := f.name) (Q := Q) (X := X) (Rf := RfIn) (ra := ra) hy
    (hwf Val VNat Cont LNat args (Tup.levels f.as 0))
    f.as.length 0 0 st0 none .empty .empty 0 Rest0 Q X c nv' nl' ip' _ s' σ m hle hbody
    (FT_none _)
    ⟨fun _ _ h => (by rw [Trie.find?_empty] at h; cases h),
     fun _ h => (by rw [Trie.find?_empty] at h; cases h)⟩
    (fun _ _ _ h => by cases h)
    { reclaimQ := fun _ m_out hQ => ⟨m_out, hQ, fun _ hM => by
        rw [isZeroLeaf_effExtStack] at hM ⊢; exact hRfEq ▸ hM⟩
      reclaimX := fun _ _ _ m_out hX => ⟨m_out, hX, fun _ hM => by
        rw [isZeroLeaf_effExtStack] at hM ⊢; exact hRfEq ▸ hM⟩ }
    (fun _ _ _ h => by cases h) hA (hmd0 ▸ MemDefsOk.empty _ _ _)
    (by rwa [hRfEq, rfTop_ro_comm]) hspec
end Rega
end LeanQbe.T
