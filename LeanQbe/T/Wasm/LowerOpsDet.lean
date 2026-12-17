/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Wasm.LowerCore
public import LeanQbe.T.Det.OpDet
import LeanQbe.T.Wasm.WasmTactics
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# Operational Determinism (`opsDet`) Proofs for `LowerCore` (`LeanQbe.T.Wasm.LowerOpsDet`)

Proves `TFlat.opsDet` preservation for all `BulkLowerCore` and `LowerCore` Wasm-to-QBE lowering
emitters (no floating-point opcodes, no `Expr.stackalloc`), culminating in `lowerFuncBody_opsDet`
and `lowerModule_opsDet` (`<= std3`, zero kernel reduction of PHOAS bodies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.NvKit

private theorem tflat_let1_od {rs : List Ty} {a u : Ty} (code : OpCode [a] [u])
    (x : Arg K a) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : opCodeIsDet code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).opsDet = true) :
    (toTFlat (.let_ (.mk code (x, ())) k) nv nl).opsDet = true := by
  dsimp only [toTFlat, TFlat.opsDet, List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; exact ⟨hop, hk⟩

private theorem tflat_let2_od {rs : List Ty} {a b u : Ty} (code : OpCode [a, b] [u])
    (x : Arg K a) (y : Arg K b) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : opCodeIsDet code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).opsDet = true) :
    (toTFlat (.let_ (.mk code (x, y, ())) k) nv nl).opsDet = true := by
  dsimp only [toTFlat, TFlat.opsDet, List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; exact ⟨hop, hk⟩

private theorem tflat_let3_od {rs : List Ty} {a b c u : Ty} (code : OpCode [a, b, c] [u])
    (x : Arg K a) (y : Arg K b) (z : Arg K c) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : opCodeIsDet code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).opsDet = true) :
    (toTFlat (.let_ (.mk code (x, y, z, ())) k) nv nl).opsDet = true := by
  dsimp only [toTFlat, TFlat.opsDet, List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; exact ⟨hop, hk⟩

private theorem tflat_load_od {rs : List Ty} (t : Ty) (a : Arg K T.i64)
    {k : K t → Expr K KL rs} {nv nl : Nat}
    (hk : (toTFlat (k nv) (nv + 1) nl).opsDet = true) :
    (toTFlat (.load t a k) nv nl).opsDet = true := hk

private theorem tflat_store_od {rs : List Ty} {t : Ty} (v : Arg K t)
    (a : Arg K T.i64) {k : Expr K KL rs} {nv nl : Nat}
    (hk : (toTFlat k nv nl).opsDet = true) :
    (toTFlat (.store (t := t) v a k) nv nl).opsDet = true := hk

private theorem tflat_jnz_od {rs : List Ty} (c : Arg K .bool) {t e : Expr K KL rs}
    {nv nl : Nat} (ht : (toTFlat t nv nl).opsDet = true)
    (he : (toTFlat e nv nl).opsDet = true) :
    (toTFlat (.jnz c t e) nv nl).opsDet = true := by
  dsimp only [toTFlat, TFlat.opsDet]; simp only [Bool.and_eq_true]; exact ⟨ht, he⟩

private theorem tflat_jump_od {rs ts : List Ty} (j : KL ts) (args : Tup (Arg K) ts)
    {nv nl : Nat} : (toTFlat (rs := rs) (.jump j args) nv nl).opsDet = true := rfl

private theorem tflat_ret_od {rs : List Ty} (args : Tup (Arg K) rs) {nv nl : Nat} :
    (toTFlat (.ret args) nv nl).opsDet = true := rfl

private theorem tflat_call_od {rs as bs : List Ty} (f : Sym)
    (args : Tup (Arg K) as) {k : Tup K bs → Expr K KL rs} {nv nl : Nat}
    (hk : (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).opsDet = true) :
    (toTFlat (.call f args k) nv nl).opsDet = true := hk

private theorem tflat_group1_od {rs : List Ty} (ts : List Ty)
    (bodies : Tup KL [ts] → Blocks K KL rs [ts]) (k : Tup KL [ts] → Expr K KL rs) {nv nl : Nat}
    (hb : (match bodies (nl, ()) with
      | .cons b .nil =>
        (toTFlat (b (Tup.levels ts nv)) (nv + ts.length) (nl + 1)).opsDet) = true)
    (hk : (toTFlat (k (nl, ())) nv (nl + 1)).opsDet = true) :
    (toTFlat (.group (sig := [ts]) bodies k) nv nl).opsDet = true := by
  cases hEq : bodies (nl, ()) with | cons b bs =>
  cases bs; dsimp only [toTFlat, Tup.levels]; rw [hEq]
  dsimp only [toTBlocks, TFlat.opsDet, TBlocks.opsDet,
    List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; rw [hEq] at hb
  exact ⟨⟨hb, trivial⟩, hk⟩

private theorem mkTrapExpr_od (retTys : List WValTy) (code : BitVec 32) (f : Arg K T.i64)
    (nv nl : Nat) : (toTFlat (mkTrapExpr (L := KL) retTys code f) nv nl).opsDet = true := rfl

private theorem mkStatusTrapExpr_od (retTys : List WValTy) (st : Arg K T.i32) (f : Arg K T.i64)
    (nv nl : Nat) : (toTFlat (mkStatusTrapExpr (L := KL) retTys st f) nv nl).opsDet = true := rfl

local macro "tflat_step_od" : tactic =>
  `(tactic| first
    | assumption | (apply_assumption; done)
    | exact mkTrapExpr_od _ _ _ _ _ | exact mkStatusTrapExpr_od _ _ _ _ _
    | (refine tflat_let1_od _ _ ?_ ?_; focus first | assumption | rfl)
    | (refine tflat_let2_od _ _ _ ?_ ?_; focus first | assumption | rfl)
    | (refine tflat_let3_od _ _ _ _ ?_ ?_; focus first | assumption | rfl)
    | refine tflat_load_od _ _ ?_
    | refine tflat_store_od _ _ ?_
    | refine tflat_jnz_od _ ?_ ?_
    | exact tflat_ret_od _
    | refine tflat_call_od _ _ ?_
    | exact tflat_jump_od _ _)

local macro "tflat_builder_od!" : tactic =>
  `(tactic| repeat (any_goals tflat_step_od))

local macro "tflat_group_loop_od" : tactic =>
  `(tactic| (
    refine tflat_group1_od _ _ _ ?_ (by (try dsimp only); tflat_builder_od!)
    (try dsimp only); tflat_builder_od!))

local macro "wasm_pop_od" : tactic =>
  `(tactic| repeat (
    split <;> (try first | exact htrap _ _ | exact mkTrapExpr_od _ _ _ _ _ | exact rfl)))

/-! ## 1. `BulkLowerCore` Emitters -/

private theorem emitBulkFuelCheck_od (retTys : List WValTy) (f n : Arg K T.i64)
    {k : Expr K KL (wasmRetSig retTys)} {nv nl : Nat}
    (hk : (toTFlat k (nv + 4) nl).opsDet = true) :
    (toTFlat (emitBulkFuelCheck retTys f n k) nv nl).opsDet = true := by
  dsimp only [emitBulkFuelCheck]; tflat_builder_od!

private theorem emitLoadMemLen_od {rs : List Ty} (vmCtx : Arg K T.i64)
    (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ml nv' nl', (toTFlat (k ml) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitLoadMemLen vmCtx k) nv nl).opsDet = true :=
  fun _ _ => by tflat_builder_od!

private theorem emitLoadAuxBase_od {rs : List Ty} (vmCtx : Arg K T.i64)
    (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitLoadAuxBase vmCtx k) nv nl).opsDet = true :=
  fun _ _ => by tflat_builder_od!

private theorem withAuxBase_od {rs : List Ty} (ctx : WLowerCtx) (vmCtx : Arg K T.i64)
    (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (withAuxBase ctx vmCtx k) nv nl).opsDet = true := fun nv nl => by
  by_cases h0 : ctx.auxBytes == 0 <;> dsimp only [withAuxBase]
  · simp only [h0, ↓reduceIte]; exact hk _ nv nl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact emitLoadAuxBase_od vmCtx k hk nv nl

private theorem emitAuxBounds_od (retTys : List WValTy) (ab f : Arg K T.i64) (auxBytes : Nat)
    (idx : Arg K T.i32) (arg : WMemArg) (bytes : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitAuxBounds retTys ab f auxBytes idx arg bytes k) nv nl).opsDet = true :=
  fun _ _ => by dsimp only [emitAuxBounds]; tflat_builder_od!

private theorem emitMemAddrUnchecked_od {rs : List Ty} (mb : Arg K T.i64) (idx : Arg K T.i32)
    (arg : WMemArg) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemAddrUnchecked mb idx arg k) nv nl).opsDet = true :=
  fun _ _ => by dsimp only [emitMemAddrUnchecked]; tflat_builder_od!

private theorem emitMemBounds_od (retTys : List WValTy) (vmCtx mb ml0 f : Arg K T.i64)
    (idx : Arg K T.i32) (arg : WMemArg) (checkEnd : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemBounds retTys vmCtx mb ml0 f idx arg checkEnd k) nv nl).opsDet =
      true := fun _ _ => by
  dsimp only [emitMemBounds]; tflat_builder_od!; tflat_group_loop_od

private theorem emitMemSize_od {rs : List Ty} (vmCtx : Arg K T.i64)
    (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemSize vmCtx k) nv nl).opsDet = true :=
  fun _ _ => by tflat_builder_od!

private theorem emitMemZeroPage_od {rs : List Ty} (pagePtr : Arg K T.i64) (kDone : Expr K KL rs)
    (hk : ∀ nv' nl', (toTFlat kDone nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemZeroPage pagePtr kDone) nv nl).opsDet = true := fun _ _ => by
  dsimp only [emitMemZeroPage]
  refine tflat_group1_od _ _ _ (hk _ _) ?_
  tflat_group_loop_od

private theorem emitMemGrowLoop_od (retTys : List WValTy) (jDone : KL [T.i64, T.i32])
    (pLen newLen : Arg K T.i64) (oldPages32 : Arg K T.i32)
    (fuel delta64 startPtr : Arg K T.i64) :
    ∀ nv nl, (toTFlat (emitMemGrowLoop retTys jDone pLen newLen oldPages32 fuel delta64 startPtr)
      nv nl).opsDet = true := fun _ _ => rfl

private theorem emitMemGrow_od (retTys : List WValTy) (memMaxBytes : BitVec 64)
    (vmCtx mb f : Arg K T.i64) (delta32 : Arg K T.i32)
    (k : Arg K T.i64 → Arg K T.i32 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' r nv' nl', (toTFlat (k f' r) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemGrow retTys memMaxBytes vmCtx mb f delta32 k) nv nl).opsDet =
      true := fun _ _ => by
  dsimp only [emitMemGrow]; refine tflat_group1_od _ _ _ (hk _ _ _ _) ?_
  dsimp only; repeat (any_goals first
    | exact emitMemGrowLoop_od _ _ _ _ _ _ _ _ _ _ | tflat_step_od)

private theorem emitMemFillTail_od (retTys : List WValTy) (jAfter : KL [T.i64])
    (byteVal : Arg K T.i8) (f rem0 dstPtr0 : Arg K T.i64) :
    ∀ nv nl, (toTFlat (emitMemFillTail retTys jAfter byteVal f rem0 dstPtr0) nv nl).opsDet =
      true := fun _ _ => by dsimp only [emitMemFillTail]; tflat_group_loop_od

private theorem emitMemFillLoop_od (retTys : List WValTy) (jAfter : KL [T.i64])
    (byteVal : Arg K T.i8) (f n64 dstPtr0 : Arg K T.i64) :
    ∀ nv nl, (toTFlat (emitMemFillLoop retTys jAfter byteVal f n64 dstPtr0) nv nl).opsDet =
      true := fun _ _ => rfl

private theorem emitMemFill_od (retTys : List WValTy) (vmCtx mb f : Arg K T.i64)
    (dst32 val32 n32 : Arg K T.i32) (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemFill retTys vmCtx mb f dst32 val32 n32 k) nv nl).opsDet = true :=
  emitLoadMemLen_od vmCtx _ fun _ _ _ => by
    repeat (any_goals first | refine emitBulkFuelCheck_od _ _ _ ?_ | tflat_step_od)
    refine tflat_group1_od _ _ _ (hk _ _ _) ?_
    exact emitMemFillLoop_od _ _ _ _ _ _ _ _

private theorem emitMemCopyTail_od (fwd : Bool) (retTys : List WValTy) (jAfter : KL [T.i64])
    (f rem0 dp0 sp0 : Arg K T.i64) :
    ∀ nv nl, (toTFlat (emitMemCopyTail fwd retTys jAfter f rem0 dp0 sp0) nv nl).opsDet =
      true := fun _ _ => by
  dsimp only [emitMemCopyTail]; tflat_group_loop_od
  cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_builder_od!

private theorem emitMemCopyLoop_od (fwd : Bool) (retTys : List WValTy) (jAfter : KL [T.i64])
    (f n64 dp0 sp0 : Arg K T.i64) :
    ∀ nv nl, (toTFlat (emitMemCopyLoop fwd retTys jAfter f n64 dp0 sp0) nv nl).opsDet =
      true := fun _ _ => by
  dsimp only [emitMemCopyLoop]; tflat_group_loop_od
  · exact emitMemCopyTail_od _ _ _ _ _ _ _ _ _
  · cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_builder_od!

private theorem emitMemCopy_od (retTys : List WValTy) (vmCtx mb f : Arg K T.i64)
    (dst32 src32 n32 : Arg K T.i32) (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitMemCopy retTys vmCtx mb f dst32 src32 n32 k) nv nl).opsDet = true :=
  emitLoadMemLen_od vmCtx _ fun _ _ _ => by
    repeat (any_goals first | refine emitBulkFuelCheck_od _ _ _ ?_ | tflat_step_od)
    refine tflat_group1_od _ _ _ (hk _ _ _) ?_
    dsimp only; tflat_builder_od! <;> exact emitMemCopyLoop_od _ _ _ _ _ _ _ _ _

/-! ## 2. `LowerCore` Instruction and Sequence Lowering -/

private theorem emitPopcntCore_od {rs : List Ty} (n : Nat) (m1 m2 m4 mul sh : BitVec n)
    (x : Arg K (.bits n)) (k : Arg K (.bits n) → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitPopcntCore n m1 m2 m4 mul sh x k) nv nl).opsDet = true := by
  dsimp only [emitPopcntCore]; tflat_builder_od!

private theorem emitPopcnt_od {rs : List Ty} (w : WValTy) (x : Arg K w.toTy)
    (k : Arg K w.toTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) :
    ∀ nv nl, (toTFlat (emitPopcnt w x k) nv nl).opsDet = true := by
  cases w <;> exact emitPopcntCore_od _ _ _ _ _ _ x k hk

private theorem emitUnOp_od (retTys : List WValTy) (f : Arg K T.i64) (w : WValTy) (op : WUnOp)
    (x : Arg K w.toTy) (k : Arg K w.toTy → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitUnOp retTys f w op x k) nv nl).opsDet = true := by
  cases w <;> cases op <;> dsimp only [emitUnOp] <;>
    first | exact emitPopcnt_od _ x k hk nv nl | tflat_builder_od!

private theorem emitDivRemCore_od (retTys : List WValTy) (f : Arg K T.i64) (n : Nat)
    (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n]) (hop : opCodeIsDet code = true)
    (a b : Arg K (.bits n)) (k : Arg K (.bits n) → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitDivRemCore retTys f n minC neg1C signed trapOvf code a b k) nv nl).opsDet =
      true := by
  cases signed <;> cases trapOvf <;> dsimp only [emitDivRemCore] <;> tflat_builder_od!

private theorem emitBinOp_od (retTys : List WValTy) (f : Arg K T.i64) (w : WValTy) (op : WBinOp)
    (a b : Arg K w.toTy) (k : Arg K w.toTy → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitBinOp retTys f w op a b k) nv nl).opsDet = true := by
  cases op <;> cases w <;> dsimp only [emitBinOp] <;> first
  | exact emitDivRemCore_od retTys f _ _ _ _ _ _ rfl a b k hk nv nl
  | tflat_builder_od!

private theorem emitLoadCast_od {rs : List Ty} {trap : Expr K KL rs}
    (htrap : ∀ nv nl, (toTFlat trap nv nl).opsDet = true) (resTy : WValTy) (width : WMemWidth)
    (signed : Bool) (raw : K width.memTy) (k : Arg K resTy.toTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitLoadCast trap resTy width signed raw k) nv nl).opsDet = true := by
  cases resTy <;> cases width <;> cases signed <;>
    first | exact htrap nv nl | exact hk _ nv nl | tflat_builder_od!

private theorem emitStoreCast_od {rs : List Ty} {trap : Expr K KL rs}
    (htrap : ∀ nv nl, (toTFlat trap nv nl).opsDet = true) (srcTy : WValTy) (width : WMemWidth)
    (v : Arg K srcTy.toTy) (k : Arg K width.memTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitStoreCast trap srcTy width v k) nv nl).opsDet = true := by
  cases srcTy <;> cases width <;>
    first | exact htrap nv nl | exact hk _ nv nl | tflat_builder_od!

private theorem emitBrTable_od (locTys retTys : List WValTy)
    (labs : List (WLabel K KL locTys)) (locs : Tup (Arg K) (locTys.map WValTy.toTy))
    (f : Arg K T.i64) (idx : Arg K T.i32) (defLbl : WLabel K KL locTys)
    (ba : Tup (Arg K) (defLbl.argTys.map WValTy.toTy)) (i : Nat) (ts : List Nat) (nv nl : Nat) :
    (toTFlat (emitBrTable locTys retTys labs locs f idx defLbl ba i ts) nv nl).opsDet = true := by
  induction ts generalizing i nv nl with
  | nil => exact tflat_jump_od _ _
  | cons t _ ih =>
    dsimp only [emitBrTable]
    cases labs[t]? with | none => exact mkTrapExpr_od retTys 1#32 f nv nl | some l =>
    by_cases hlt : l.argTys = defLbl.argTys
    · simp only [hlt, ↓reduceDIte]
      tflat_builder_od! <;> exact ih (i + 1) _ _
    · simp only [hlt, ↓reduceDIte]; exact mkTrapExpr_od retTys 1#32 f nv nl

private theorem emitSelectFlag_od {rs : List Ty} {trap : Expr K KL rs}
    (htrap : ∀ nv nl, (toTFlat trap nv nl).opsDet = true) (c : Arg K .bool) (v1 v2 : SVal K)
    (k : SVal K → Expr K KL rs) (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true)
    (nv nl : Nat) : (toTFlat (emitSelectFlag trap c v1 v2 k) nv nl).opsDet = true := by
  cases v1 <;> cases v2 <;> dsimp only [emitSelectFlag] <;>
    first | exact htrap nv nl | tflat_builder_od!

private theorem emitSelect_od {rs : List Ty} {trap : Expr K KL rs}
    (htrap : ∀ nv nl, (toTFlat trap nv nl).opsDet = true) (c : Arg K T.i32) (v1 v2 : SVal K)
    (k : SVal K → Expr K KL rs) (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true)
    (nv nl : Nat) : (toTFlat (emitSelect trap c v1 v2 k) nv nl).opsDet = true := by
  cases v1 <;> cases v2 <;> dsimp only [emitSelect] <;>
    first | exact htrap nv nl | tflat_builder_od!

private theorem emitEqzFlag_od {rs : List Ty} (w : WValTy) (x : Arg K w.toTy)
    (k : Arg K .bool → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitEqzFlag w x k) nv nl).opsDet = true := by
  cases w <;> dsimp only [emitEqzFlag] <;> tflat_builder_od!

private theorem emitEqz_od {rs : List Ty} (w : WValTy) (x : Arg K w.toTy)
    (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitEqz w x k) nv nl).opsDet = true := by
  cases w <;> dsimp only [emitEqz] <;> tflat_builder_od!

private theorem emitRelOpFlag_od {rs : List Ty} (w : WValTy) (op : WRelOp) (a b : Arg K w.toTy)
    (k : Arg K .bool → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitRelOpFlag w op a b k) nv nl).opsDet = true := by
  cases w <;> dsimp only [emitRelOpFlag] <;> tflat_builder_od!

private theorem emitRelOp_od {rs : List Ty} (w : WValTy) (op : WRelOp) (a b : Arg K w.toTy)
    (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitRelOp w op a b k) nv nl).opsDet = true := by
  cases w <;> dsimp only [emitRelOp] <;> tflat_builder_od!

private theorem orCmpFlag_od {rs : List Ty} {trap : Expr K KL rs}
    (htrap : ∀ nv nl, (toTFlat trap nv nl).opsDet = true) (stk : List (SVal K)) (instr : WInstr)
    {k : Arg K .bool → List (SVal K) → Expr K KL rs}
    (hk : ∀ b s nv' nl', (toTFlat (k b s) nv' nl').opsDet = true)
    {fb : Unit → Expr K KL rs} (hfb : ∀ nv nl, (toTFlat (fb ()) nv nl).opsDet = true)
    (nv nl : Nat) : (toTFlat (orCmpFlag trap stk k fb instr) nv nl).opsDet = true := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => exact htrap nv nl | cons x s1 =>
    cases x <;> dsimp only [orCmpFlag] <;>
      first | exact htrap nv nl | exact emitEqzFlag_od _ _ _ (fun b => hk b s1) nv nl
  | relop w op =>
    dsimp only [orCmpFlag]
    cases popExpectS w stk with
    | none => exact htrap nv nl
    | some p1 =>
      dsimp only
      cases popExpectS w p1.2 with
      | none => exact htrap nv nl
      | some p2 => exact emitRelOpFlag_od w op p2.1 p1.1 _ (fun cb => hk cb p2.2) nv nl
  | _ => exact hfb nv nl

private theorem emitBrIfBranch_od (ctx : WLowerCtx) (f : Arg K T.i64)
    (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal K))
    (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd) (depth : Nat)
    {mc : (Arg K .bool → Expr K KL (wasmRetSig ctx.retTys)) → Expr K KL (wasmRetSig ctx.retTys)}
    (hmc : ∀ k : Arg K .bool → Expr K KL (wasmRetSig ctx.retTys),
      (∀ b nv' nl', (toTFlat (k b) nv' nl').opsDet = true) →
      ∀ nv nl, (toTFlat (mc k) nv nl).opsDet = true)
    {k : WCont K KL ctx.locTys ctx.retTys}
    (hk : ∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').opsDet = true)
    (nv nl : Nat) :
    (toTFlat (emitBrIfBranch ctx f locs stk1 labs checked depth mc k) nv nl).opsDet = true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').opsDet = true :=
    fun nv' nl' => mkTrapExpr_od ctx.retTys 1#32 f nv' nl'
  dsimp only [emitBrIfBranch]; wasm_pop_od
  refine hmc _ (fun _ nv' nl' => ?_) nv nl
  tflat_builder_od! <;> exact hk f locs stk1 checked _ _

private theorem emitMemAccess_od (ctx : WLowerCtx) (vc mb ml0 f : Arg K T.i64) (idx : Arg K T.i32)
    (orig : Option Nat) (stkAfter : List (SVal K)) (checked : CheckedBnd) (rest : List WInstr)
    (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    (k : Arg K T.i64 → CheckedBnd → Expr K KL (wasmRetSig ctx.retTys))
    (hk : ∀ p c' nv' nl', (toTFlat (k p c') nv' nl').opsDet = true) (nv nl : Nat) :
    (toTFlat (emitMemAccess ctx vc mb ml0 f idx orig stkAfter checked rest arg bytes isLoad k)
      nv nl).opsDet = true := by
  cases idx <;> (try cases orig) <;> dsimp only [emitMemAccess] <;> (try split)
  all_goals first
    | exact emitMemAddrUnchecked_od mb _ arg _ (fun p => hk p _) nv nl
    | exact emitMemBounds_od ctx.retTys vc mb ml0 f _ arg _ _ (fun p => hk p _) nv nl

private theorem lowerSimpleInstr_od (ctx : WLowerCtx) (vc mb ml0 ab f : Arg K T.i64)
    (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk : List (SVal K))
    (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd) (rest : List WInstr)
    (instr : WInstr) (k : WCont K KL ctx.locTys ctx.retTys)
    (hk : ∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').opsDet = true)
    (nv nl : Nat) :
    (toTFlat (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k) nv
      nl).opsDet = true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').opsDet = true :=
    fun nv' nl' => mkTrapExpr_od ctx.retTys 1#32 f nv' nl'
  cases instr <;> dsimp only [lowerSimpleInstr] <;> (try wasm_trap) <;>
    (try (wasm_pop_od; (first
      | exact hk _ _ _ _ nv nl
      | (with_reducible
          exact emitMemSize_od vc _ (fun r => hk f locs (.i32 r none :: _) checked) nv nl)
      | (with_reducible
          exact emitMemGrow_od ctx.retTys ctx.memMaxBytes vc mb f _ _
            (fun f' r => hk f' locs (.i32 r none :: _) checked) nv nl)
      | (with_reducible
          exact emitMemFill_od ctx.retTys vc mb f _ _ _ _ (fun f' => hk f' locs _ checked) nv nl)
      | (with_reducible
          exact emitMemCopy_od ctx.retTys vc mb f _ _ _ _ (fun f' => hk f' locs _ checked) nv nl)
      | (with_reducible
          exact emitUnOp_od ctx.retTys f _ _ _ _
            (fun r => hk f locs (SVal.ofArg _ r :: _) checked) nv nl)
      | (with_reducible
          exact emitBinOp_od ctx.retTys f _ _ _ _ _
            (fun r => hk f locs (SVal.ofArg _ r :: _) checked) nv nl)
      | (with_reducible
          exact emitRelOp_od _ _ _ _ _ (fun r => hk f locs (.i32 r none :: _) checked) nv nl)
      | (with_reducible
          exact emitSelect_od htrap _ _ _ _ (fun res => hk f locs (res :: _) checked) nv nl)
      | (with_reducible exact tflat_let1_od _ _ rfl (hk _ _ _ _ _ _))); done))
  case br_if depth =>
    wasm_pop_od
    exact emitBrIfBranch_od ctx f locs _ labs checked depth (fun k' h' nv' nl' => by
      tflat_builder_od!) hk nv nl
  case call fnIdx =>
    wasm_pop_od
    tflat_builder_od! <;> first | apply hk | exact mkStatusTrapExpr_od ctx.retTys _ _ _ _
  case load resTy width signed arg =>
    wasm_pop_od
    refine emitMemAccess_od ctx vc mb ml0 f _ _ _ checked rest arg width.bytes true _
      (fun _ c' _ _ =>
        tflat_load_od width.memTy _
          (emitLoadCast_od htrap resTy width signed _ _ (fun _ => hk f locs _ c') _ _)) nv nl
  case store srcTy width arg =>
    wasm_pop_od
    refine emitMemAccess_od ctx vc mb ml0 f _ _ _ checked rest arg width.bytes false _
      (fun _ c' nv' nl' =>
        emitStoreCast_od htrap srcTy width _ _ (fun _ _ _ =>
          tflat_store_od (t := width.memTy) _ _ (hk f locs _ c' _ _)) nv' nl') nv nl
  case aux_load resTy arg =>
    wasm_pop_od
    refine emitAuxBounds_od ctx.retTys ab f ctx.auxBytes _ arg resTy.bytes _
      (fun _ _ _ => tflat_load_od resTy.toTy _ (hk f locs _ checked _ _)) nv nl
  case aux_store srcTy arg =>
    wasm_pop_od
    refine emitAuxBounds_od ctx.retTys ab f ctx.auxBytes _ arg srcTy.bytes _
      (fun _ _ _ => tflat_store_od (t := srcTy.toTy) _ _ (hk f locs _ checked _ _)) nv nl
  case eqz w =>
    cases w <;> cases stk with
    | nil => exact htrap nv nl
    | cons v _ => cases v <;>
        first | exact htrap nv nl | exact emitEqz_od _ _ _ (fun _ => hk f locs _ checked) nv nl
  case global_get idx =>
    wasm_pop_od <;> exact hk _ _ _ _ nv nl

private theorem lowerGroupJoin_od (ctx : WLowerCtx) (ft : WFuncTy) (modMask : List Bool)
    (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (sa : List (SVal K)) (checked : CheckedBnd)
    (body : WLabel K KL ctx.locTys → WCont K KL ctx.locTys ctx.retTys →
      Expr K KL (wasmRetSig ctx.retTys))
    (after : WCont K KL ctx.locTys ctx.retTys) (hbody : ∀ lbl fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').opsDet = true) →
      ∀ nv' nl', (toTFlat (body lbl fall) nv' nl').opsDet = true)
    (hafter : ∀ f' l' s' c' nv' nl', (toTFlat (after f' l' s' c') nv' nl').opsDet = true)
    (nv nl : Nat) :
    (toTFlat (lowerGroupJoin ctx ft modMask locs sa checked body after) nv nl).opsDet = true := by
  refine tflat_group1_od _ _ _ (by dsimp only; exact hafter _ _ _ _ _ _) ?_
  refine hbody _ _ (fun _ _ s' _ _ _ => ?_) _ _
  wasm_pop_od

private theorem lowerResolvedIf_od (ctx : WLowerCtx) (f : Arg K T.i64)
    (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal K))
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc : (Arg K .bool → Expr K KL (wasmRetSig ctx.retTys)) → Expr K KL (wasmRetSig ctx.retTys)}
    (hmc : ∀ k : Arg K .bool → Expr K KL (wasmRetSig ctx.retTys),
      (∀ b nv' nl', (toTFlat (k b) nv' nl').opsDet = true) →
      ∀ nv nl, (toTFlat (mc k) nv nl).opsDet = true)
    {bt be : WLabel K KL ctx.locTys → List (SVal K) → WCont K KL ctx.locTys ctx.retTys →
      Expr K KL (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').opsDet = true) →
      ∀ nv nl, (toTFlat (bt lbl initStk fall) nv nl).opsDet = true)
    (hbe : ∀ lbl initStk fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').opsDet = true) →
      ∀ nv nl, (toTFlat (be lbl initStk fall) nv nl).opsDet = true)
    {after : WCont K KL ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c' nv' nl', (toTFlat (after f' l' s' c') nv' nl').opsDet = true)
    (nv nl : Nat) :
    (toTFlat (lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt be after) nv
      nl).opsDet = true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').opsDet = true :=
    fun nv' nl' => mkTrapExpr_od ctx.retTys 1#32 f nv' nl'
  dsimp only [lowerResolvedIf]; wasm_pop_od
  refine lowerGroupJoin_od ctx ft _ locs _ checked _ _ (fun _ _ hfall nv' nl' =>
    hmc _ (fun _ nv'' nl'' => by
      tflat_builder_od!
      · exact hbt _ _ _ hfall _ _
      · exact hbe _ _ _ hfall _ _) _ _) hafter nv nl

private theorem lowerSeq_od_aux (ctx : WLowerCtx) :
    ∀ (sz : Nat) (vc mb ml0 ab f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal K)) (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz) (k : WCont K KL ctx.locTys ctx.retTys),
      (∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').opsDet = true) →
      ∀ nv nl,
        (toTFlat (lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k) nv nl).opsDet =
          true := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro vc mb ml0 ab f locs stk labs checked instrs hsz k hk nv nl
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').opsDet = true :=
    fun nv' nl' => mkTrapExpr_od ctx.retTys 1#32 f nv' nl'
  cases instrs with
  | nil => rw [lowerSeq.eq_def]; dsimp only; exact hk f locs stk checked nv nl
  | cons i rest =>
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    have hsub {b : List WInstr} (hb : sizeOf b < sizeOf (i :: rest))
        (lbl : WLabel K KL ctx.locTys) (initStk : List (SVal K))
        (fall : WCont K KL ctx.locTys ctx.retTys)
        (hfall : ∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').opsDet = true)
        (nv' nl' : Nat) :
        (toTFlat (lowerSeq ctx vc mb ml0 ab f locs initStk (lbl :: labs) checked b fall) nv'
          nl').opsDet = true :=
      ih _ (hlt hb) vc mb ml0 ab f locs initStk (lbl :: labs) checked b (Nat.le_refl _) fall hfall
        nv' nl'
    let hafter := fun (f' : Arg K T.i64) l' s' c' nv' nl' =>
      ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest (Nat.le_refl _) k hk nv' nl'
    cases hc : isCtrlInstr i
    case false =>
      rw [lowerSeq_simple_step (hi := hc)]; dsimp only
      have hfb (j : WInstr) (nv' nl' : Nat) :
          (toTFlat (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest j
            fun f' l' s' c' => lowerSeq ctx vc mb ml0 ab f' l' s' labs c' rest k) nv'
            nl').opsDet = true :=
        lowerSimpleInstr_od ctx vc mb ml0 ab f locs stk labs checked rest j _
          (fun _ l' s' c' nv'' nl'' => hafter _ l' s' c' nv'' nl'') nv' nl'
      wasm_seq_fused! hfb, rest, rest', (
        let hafter' := fun (f' : Arg K T.i64) l' s' c' nv' nl' =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest' (Nat.le_refl _) k hk
            nv' nl'
        first
        | exact orCmpFlag_od htrap stk _ (fun b s1 nv' nl' =>
            emitBrIfBranch_od ctx f locs s1 labs checked _
              (fun k' h' nv'' nl'' => h' b nv'' nl'') hafter' nv' nl')
            (hfb _) nv nl
        | (refine orCmpFlag_od htrap stk _ ?_ (hfb _) nv nl
           intro b s1 nv' nl'; wasm_pop_od
           exact emitSelectFlag_od htrap b _ _ _
             (fun res => hafter' f locs (res :: _) checked) nv' nl')
        | (refine orCmpFlag_od htrap stk _ ?_ (hfb _) nv nl
           intro b s1 nv' nl'; wasm_pop_od
           refine lowerResolvedIf_od ctx f locs s1 checked ‹_› _ _ ?_ ?_ ?_ hafter' nv' nl'
           · exact fun _ h' nv'' nl'' => h' b nv'' nl''
           · exact hsub (by simp +arith)
           · exact hsub (by simp +arith)))
    cases i with
    | unreachable => rw [lowerSeq.eq_def]; dsimp only; exact htrap nv nl
    | br depth =>
      rw [lowerSeq.eq_def]; dsimp only; wasm_pop_od
    | br_table targets defTarget =>
      rw [lowerSeq.eq_def]; dsimp only; wasm_pop_od
      exact emitBrTable_od ctx.locTys ctx.retTys labs locs f _ _ _ 0 targets nv nl
    | return_ =>
      rw [lowerSeq.eq_def]; dsimp only; wasm_pop_od
    | block bt body =>
      rw [lowerSeq.eq_def]; dsimp only; wasm_pop_od
      exact lowerGroupJoin_od ctx ‹_› (writtenLocals ctx.locTys.length body) locs _ checked _ _
        (fun lbl fall => hsub (by simp +arith) lbl _ fall) hafter nv nl
    | loop bt body =>
      rw [lowerSeq.eq_def]; dsimp only; wasm_pop_od
      let modMask := writtenLocals ctx.locTys.length body
      refine lowerGroupJoin_od ctx ‹_› modMask locs _ checked _ _ (fun _ _ hfall _ _ => ?_)
        hafter nv nl
      refine tflat_group1_od _ _ _ ?_ (tflat_jump_od _ _)
      tflat_builder_od!
      exact ih _ (hlt (by simp +arith)) vc mb ml0 ab _ _ _ _ (checked.filterMask modMask) body
        (Nat.le_refl _) _ hfall _ _
    | if_ bt thenBody elseBody =>
      rw [lowerSeq.eq_def]; dsimp only; wasm_pop_od
      refine lowerResolvedIf_od ctx f locs _ checked ‹_› thenBody elseBody ?_ ?_ ?_ hafter nv nl
      · exact fun _ hk' nv' nl' => by tflat_builder_od!
      · exact hsub (by simp +arith)
      · exact hsub (by simp +arith)
    | _ => contradiction

private theorem lowerFuncBodyCore_od (ctx : WLowerCtx) (vc mb ml0 ab f : Arg K T.i64)
    (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (body : List WInstr) (nv nl : Nat) :
    (toTFlat (lowerFuncBodyCore (L := KL) ctx vc mb ml0 ab f locs body) nv nl).opsDet = true := by
  refine tflat_group1_od _ _ _ (tflat_ret_od _) ?_
  refine lowerSeq_od_aux ctx (sizeOf body) vc mb ml0 ab f locs [] _ CheckedBnd.empty body
    (Nat.le_refl _) _ (fun f' _ s' _ _ _ => ?_) _ _
  have htrap := mkTrapExpr_od ctx.retTys 1#32 f'
  wasm_pop_od

/-- Every lowered Wasm function body satisfies `Func.opsDet = true` (`<= std3`). -/
public theorem lowerFuncBody_opsDet (m : WModule) (f : WFunc) (ft : WFuncTy) :
    (lowerFuncBody m f ft).opsDet = true := by
  dsimp only [Func.opsDet, reifyFunc, lowerFuncBody]
  refine withAuxBase_od _ _ _ (fun _ _ _ => ?_) _ _
  split
  · exact tflat_load_od T.i64 _
      (emitLoadMemLen_od _ _ (fun _ => lowerFuncBodyCore_od _ _ _ _ _ _ _ f.body) _ _)
  · exact lowerFuncBodyCore_od _ _ _ _ _ _ _ f.body _ _

/-- Every lowered function in `lowerModule m` satisfies `Fn.opsDet = true` (`<= std3`). -/
public theorem lowerModule_opsDet_mem (m : WModule) :
    ∀ fn ∈ (lowerModule m).fns, fn.opsDet = true := fun _ hmem => by
  rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩
  exact lowerFuncBody_opsDet m f _

/-- Every lowered Wasm module satisfies `Module.opsDet = true` (`<= std3`). -/
public theorem lowerModule_opsDet (m : WModule) : (lowerModule m).opsDet = true :=
  List.all_eq_true.mpr (lowerModule_opsDet_mem m)

#assert_std3 lowerFuncBody_opsDet
#assert_std3 lowerModule_opsDet_mem
#assert_std3 lowerModule_opsDet

end LeanQbe.T.Wasm
