module

public import LeanQbe.T.Wasm.BulkLowerCore
public import LeanQbe.T.Legal
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.LegalWfBaseLemmas1
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# `supportsSource` Preservation for `BulkLowerCore` (`LeanQbe.T.Wasm.BulkLowerSupport`)

Proves `LegalTarget.supportsTy` / `TFlat.supportsSource` lemmas, reusable builder tactics
(`tflat_op_ss`, `tflat_step_ss`, `tflat_builder_ss!`), and `*_ss` preservation theorems for
all `BulkLowerCore` emitters.
-/

set_option autoImplicit false

namespace LeanQbe.T.Wasm

/-! ## Target-Independent `supportsSource` Preservation -/

public section

theorem supportsTy_le64 {lt : LegalTarget} (hv : lt.valid = true) {n : Nat} (hn : n ≤ 64) :
    lt.supportsTy (.bits n) = true := by
  dsimp only [LegalTarget.supportsTy]; simp only [Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq]; exact ⟨⟨64, valid_mem64 hv, hn⟩, hn⟩
theorem WValTy.toTy_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (w : WValTy) :
    lt.supportsTy w.toTy = true := by cases w <;> exact supportsTy_le64 hv (of_decide_eq_true rfl)
private theorem list_map_toTy_supportsTy {lt : LegalTarget} (hv : lt.valid = true) :
    ∀ ts : List WValTy, (ts.map WValTy.toTy).all lt.supportsTy = true
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, List.all_cons, Bool.and_eq_true]; exact
      ⟨t.toTy_supportsTy hv, list_map_toTy_supportsTy hv ts⟩
theorem wasmRetSig_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (rs : List WValTy) :
    (wasmRetSig rs).all lt.supportsTy = true := by
  dsimp only [wasmRetSig]; simp only [List.all_cons, Bool.and_eq_true]
  exact ⟨WValTy.toTy_supportsTy hv .i32, WValTy.toTy_supportsTy hv .i64,
    list_map_toTy_supportsTy hv rs⟩
theorem wasmAbiParams_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (ft : WFuncTy) :
    (wasmAbiParams ft).all lt.supportsTy = true := by
  dsimp only [wasmAbiParams]; simp only [List.cons_append, List.nil_append, List.all_cons,
    Bool.and_eq_true]
  exact ⟨WValTy.toTy_supportsTy hv .i64, WValTy.toTy_supportsTy hv .i64,
    list_map_toTy_supportsTy hv ft.params⟩
theorem labelSig_supportsTy {lt : LegalTarget} (hv : lt.valid = true)
    (locTys argTys : List WValTy) : (labelSig locTys argTys).all lt.supportsTy = true := by
  dsimp only [labelSig]; simp only [List.all_cons, List.all_append, Bool.and_eq_true]
  exact ⟨WValTy.toTy_supportsTy hv .i64,
    list_map_toTy_supportsTy hv locTys, list_map_toTy_supportsTy hv argTys⟩
theorem labelSig_supportsTy_pair {lt : LegalTarget} (hv : lt.valid = true)
    (locTys argTys : List WValTy) : lt.supportsTy T.i64 = true ∧
      (locTys.map WValTy.toTy ++ argTys.map WValTy.toTy).all lt.supportsTy = true := by
  have h := labelSig_supportsTy hv locTys argTys
  dsimp only [labelSig] at h; simp only [List.all_cons, Bool.and_eq_true] at h; exact h

theorem tflat_let1_ss (lt : LegalTarget) {rs : List Ty} {a u : Ty} (code : OpCode [a] [u])
    (x : Arg K a) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, ())) k) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource, List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; exact ⟨hop, hk⟩
theorem tflat_let2_ss (lt : LegalTarget) {rs : List Ty} {a b u : Ty} (code : OpCode [a, b] [u])
    (x : Arg K a) (y : Arg K b) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, y, ())) k) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource, List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; exact ⟨hop, hk⟩
theorem tflat_let3_ss (lt : LegalTarget) {rs : List Ty} {a b c u : Ty} (code : OpCode [a, b, c] [u])
    (x : Arg K a) (y : Arg K b) (z : Arg K c) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, y, z, ())) k) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource, List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; exact ⟨hop, hk⟩
theorem tflat_load_ss (lt : LegalTarget) {rs : List Ty} (t : Ty) (a : Arg K T.i64)
    {k : K t → Expr K KL rs} {nv nl : Nat} (ht : lt.supportsTy t = true) (hb : t.bytes ≤ 2 ^ 64)
    (hk : (toTFlat (k nv) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.load t a k) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨ht, hb⟩, hk⟩
theorem tflat_store_ss (lt : LegalTarget) {rs : List Ty} {t : Ty} (v : Arg K t)
    (a : Arg K T.i64) {k : Expr K KL rs} {nv nl : Nat} (ht : lt.supportsTy t = true)
    (hb : t.bytes ≤ 2 ^ 64) (hk : (toTFlat k nv nl).supportsSource lt = true) :
    (toTFlat (.store (t := t) v a k) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨ht, hb⟩, hk⟩
theorem tflat_jnz_ss (lt : LegalTarget) {rs : List Ty} (c : Arg K .bool) {t e : Expr K KL rs}
    {nv nl : Nat} (ht : (toTFlat t nv nl).supportsSource lt = true)
    (he : (toTFlat e nv nl).supportsSource lt = true) :
    (toTFlat (.jnz c t e) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource]; simp only [Bool.and_eq_true]; exact ⟨ht, he⟩
theorem tflat_jump_ss (lt : LegalTarget) {rs ts : List Ty} (j : KL ts) (args : Tup (Arg K) ts)
    {nv nl : Nat} (hts : ts.all lt.supportsTy = true) :
    (toTFlat (rs := rs) (.jump j args) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource]; exact hts
theorem tflat_group1_ss (lt : LegalTarget) {rs : List Ty} (ts : List Ty)
    (bodies : Tup KL [ts] → Blocks K KL rs [ts]) (k : Tup KL [ts] → Expr K KL rs) {nv nl : Nat}
    (hts : ts.all lt.supportsTy = true) (hb : (match bodies (nl, ()) with
      | .cons b .nil =>
        (toTFlat (b (Tup.levels ts nv)) (nv + ts.length) (nl + 1)).supportsSource lt) = true)
    (hk : (toTFlat (k (nl, ())) nv (nl + 1)).supportsSource lt = true) :
    (toTFlat (.group (sig := [ts]) bodies k) nv nl).supportsSource lt = true := by
  cases hEq : bodies (nl, ()) with | cons b bs =>
  cases bs; dsimp only [toTFlat, Tup.levels]; rw [hEq]
  dsimp only [toTBlocks, TFlat.supportsSource, TBlocks.supportsSource,
    List.length_cons, List.length_nil, Nat.zero_add]
  simp only [Bool.and_eq_true]; rw [hEq] at hb
  exact ⟨⟨by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hts,
    ⟨hts, hb⟩, trivial⟩, hk⟩
theorem mkTrapExpr_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (code : BitVec 32) (f : Arg K T.i64) (nv nl : Nat) :
    (toTFlat (mkTrapExpr (L := KL) retTys code f) nv nl).supportsSource lt = true := by
  dsimp only [mkTrapExpr, toTFlat, TFlat.supportsSource]; exact wasmRetSig_supportsTy hv retTys
theorem mkStatusTrapExpr_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (st : Arg K T.i32) (f : Arg K T.i64) (nv nl : Nat) :
    (toTFlat (mkStatusTrapExpr (L := KL) retTys st f) nv nl).supportsSource lt = true := by
  dsimp only [mkStatusTrapExpr, toTFlat, TFlat.supportsSource]
  exact wasmRetSig_supportsTy hv retTys
theorem tflat_ret_ss (lt : LegalTarget) {rs : List Ty} (args : Tup (Arg K) rs) {nv nl : Nat}
    (hrs : rs.all lt.supportsTy = true) : (toTFlat (.ret args) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource]; exact hrs
theorem tflat_call_ss (lt : LegalTarget) {rs as bs : List Ty} (f : Sym)
    (args : Tup (Arg K) as) {k : Tup K bs → Expr K KL rs} {nv nl : Nat}
    (has : as.all lt.supportsTy = true) (hbs : bs.all lt.supportsTy = true)
    (hk : (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).supportsSource lt = true) :
    (toTFlat (.call f args k) nv nl).supportsSource lt = true := by
  dsimp only [toTFlat, TFlat.supportsSource]; simp only [Bool.and_eq_true]; exact ⟨⟨has, hbs⟩, hk⟩
theorem supportsTy_bool {lt : LegalTarget} : lt.supportsTy .bool = true := rfl

fc_simp_set! tflatTysBaseSet := [List.all_cons, List.all_nil, Bool.and_eq_true, and_self]
fc_recipe! tflatTysSsR (hv) := "
  fsimp [tflatTysBaseSet,
    (supportsTy_le64 $hv (of_decide_eq_true rfl) : LegalTarget.supportsTy _ T.i8 = true),
    (WValTy.toTy_supportsTy $hv .i32 : LegalTarget.supportsTy _ T.i32 = true),
    (WValTy.toTy_supportsTy $hv .i64 : LegalTarget.supportsTy _ T.i64 = true)]"
fc_recipe! tflatOpSsR (hv) := "
  dsimp only [LegalTarget.supportsOpCode]; try simp only [Bool.and_eq_true]; repeat' constructor
  all_goals first | assumption | exact WValTy.toTy_supportsTy $hv .i32 |
    exact WValTy.toTy_supportsTy $hv .i64 | exact supportsTy_le64 $hv (by assumption) |
    exact supportsTy_le64 $hv (of_decide_eq_true rfl) | exact supportsTy_bool |
    exact of_decide_eq_true rfl | decide"
fc_recipe! tflatStepSsR (hv) := "first
  | assumption | (apply_assumption; done)
  | exact mkTrapExpr_ss $hv _ _ _ _ _ | exact mkStatusTrapExpr_ss $hv _ _ _ _ _
  | (refine tflat_let1_ss _ _ _ ?_ ?_; focus (frecipe LeanQbe.T.Wasm.tflatOpSsR $hv))
  | (refine tflat_let2_ss _ _ _ _ ?_ ?_; focus (frecipe LeanQbe.T.Wasm.tflatOpSsR $hv))
  | (refine tflat_let3_ss _ _ _ _ _ ?_ ?_; focus (frecipe LeanQbe.T.Wasm.tflatOpSsR $hv))
  | refine tflat_load_ss _ _ _ (supportsTy_le64 $hv (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) ?_
  | refine tflat_store_ss _ _ _ (supportsTy_le64 $hv (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) ?_
  | refine tflat_jnz_ss _ _ ?_ ?_ | exact tflat_ret_ss _ _ (wasmRetSig_supportsTy $hv _)
  | refine tflat_call_ss _ _ _ (wasmAbiParams_supportsTy $hv _) (wasmRetSig_supportsTy $hv _) ?_
  | exact tflat_jump_ss _ _ _ (labelSig_supportsTy $hv _ _)
  | (refine tflat_jump_ss _ _ _ ?_; frecipe LeanQbe.T.Wasm.tflatTysSsR $hv; done)
  | exact labelSig_supportsTy $hv _ _ | exact labelSig_supportsTy_pair $hv _ _"
fc_recipe! tflatBuilderSsR (hv) := "repeat (any_goals frecipe LeanQbe.T.Wasm.tflatStepSsR $hv)"
macro "tflat_tys_ss" hv:fcRecipeArg : tactic => `(tactic| frecipe LeanQbe.T.Wasm.tflatTysSsR $hv)
macro "tflat_op_ss" hv:fcRecipeArg : tactic => `(tactic| frecipe LeanQbe.T.Wasm.tflatOpSsR $hv)
macro "tflat_step_ss" hv:fcRecipeArg : tactic => `(tactic| frecipe LeanQbe.T.Wasm.tflatStepSsR $hv)
macro "tflat_builder_ss!" hv:fcRecipeArg : tactic =>
  `(tactic| frecipe LeanQbe.T.Wasm.tflatBuilderSsR $hv)

end

local fc_recipe! tflatGroupLoopSsR (hv) := "
  refine tflat_group1_ss _ _ _ _ ?_ ?_
    (by (try dsimp only); frecipe LeanQbe.T.Wasm.tflatBuilderSsR $hv)
  focus (frecipe LeanQbe.T.Wasm.tflatTysSsR $hv)
  (try dsimp only); frecipe LeanQbe.T.Wasm.tflatBuilderSsR $hv"

private theorem emitBulkFuelCheck_ss {lt : LegalTarget} (hv : lt.valid = true)
    (retTys : List WValTy) (f n : Arg K T.i64) {k : Expr K KL (wasmRetSig retTys)} {nv nl : Nat}
    (hk : (toTFlat k (nv + 4) nl).supportsSource lt = true) :
    (toTFlat (emitBulkFuelCheck retTys f n k) nv nl).supportsSource lt = true := by
  dsimp only [emitBulkFuelCheck]; tflat_builder_ss! hv

public theorem emitLoadMemLen_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ml nv' nl', (toTFlat (k ml) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitLoadMemLen vmCtx k) nv nl).supportsSource lt = true :=
  fun _ _ => by tflat_builder_ss! hv
private theorem emitLoadAuxBase_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitLoadAuxBase vmCtx k) nv nl).supportsSource lt = true :=
  fun _ _ => by tflat_builder_ss! hv
public theorem withAuxBase_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (ctx : WLowerCtx) (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (withAuxBase ctx vmCtx k) nv nl).supportsSource lt = true := fun nv nl => by
  by_cases h0 : ctx.auxBytes == 0 <;> dsimp only [withAuxBase]
  · simp only [h0, ↓reduceIte]; exact hk _ nv nl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact emitLoadAuxBase_ss hv vmCtx k hk nv nl
public theorem emitAuxBounds_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (ab f : Arg K T.i64) (auxBytes : Nat) (idx : Arg K T.i32) (arg : WMemArg) (bytes : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitAuxBounds retTys ab f auxBytes idx arg bytes k) nv nl).supportsSource lt = true :=
  fun _ _ => by dsimp only [emitAuxBounds]; tflat_builder_ss! hv
public theorem emitMemAddrUnchecked_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (mb : Arg K T.i64) (idx : Arg K T.i32) (arg : WMemArg) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemAddrUnchecked mb idx arg k) nv nl).supportsSource lt = true :=
  fun _ _ => by dsimp only [emitMemAddrUnchecked]; tflat_builder_ss! hv
public theorem emitMemBounds_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb ml0 f : Arg K T.i64) (idx : Arg K T.i32) (arg : WMemArg) (checkEnd : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemBounds retTys vmCtx mb ml0 f idx arg checkEnd k) nv nl).supportsSource lt =
      true := fun _ _ => by
  dsimp only [emitMemBounds]; tflat_builder_ss! hv; frecipe tflatGroupLoopSsR hv
public theorem emitMemSize_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemSize vmCtx k) nv nl).supportsSource lt = true :=
  fun _ _ => by tflat_builder_ss! hv
private theorem emitMemZeroPage_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (pagePtr : Arg K T.i64) (kDone : Expr K KL rs)
    (hk : ∀ nv' nl', (toTFlat kDone nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemZeroPage pagePtr kDone) nv nl).supportsSource lt = true := fun _ _ => by
  dsimp only [emitMemZeroPage]
  refine tflat_group1_ss _ _ _ _ ?_ (hk _ _) ?_; · tflat_tys_ss hv
  frecipe tflatGroupLoopSsR hv
private theorem emitMemGrowLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jDone : KL [T.i64, T.i32]) (pLen newLen : Arg K T.i64) (oldPages32 : Arg K T.i32)
    (fuel delta64 startPtr : Arg K T.i64) : ∀ nv nl, (toTFlat (emitMemGrowLoop retTys jDone pLen
      newLen oldPages32 fuel delta64 startPtr) nv nl).supportsSource lt = true := fun _ _ => by
  dsimp only [emitMemGrowLoop]; tflat_builder_ss! hv; frecipe tflatGroupLoopSsR hv
  exact emitMemZeroPage_ss hv _ _ (fun _ _ => by tflat_builder_ss! hv) _ _
public theorem emitMemGrow_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (memMaxBytes : BitVec 64) (vmCtx mb f : Arg K T.i64) (delta32 : Arg K T.i32)
    (k : Arg K T.i64 → Arg K T.i32 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' r nv' nl', (toTFlat (k f' r) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemGrow retTys memMaxBytes vmCtx mb f delta32 k) nv nl).supportsSource lt =
      true := fun _ _ => by
  dsimp only [emitMemGrow]; refine tflat_group1_ss _ _ _ _ ?_ (hk _ _ _ _) ?_; · tflat_tys_ss hv
  dsimp only; repeat (any_goals first
    | exact emitMemGrowLoop_ss hv _ _ _ _ _ _ _ _ _ _ | tflat_step_ss hv)
private theorem emitMemFillTail_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jAfter : KL [T.i64]) (byteVal : Arg K T.i8) (f rem0 dstPtr0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemFillTail retTys jAfter byteVal f rem0 dstPtr0) nv nl).supportsSource lt =
      true := fun _ _ => by dsimp only [emitMemFillTail]; frecipe tflatGroupLoopSsR hv
private theorem emitMemFillLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jAfter : KL [T.i64]) (byteVal : Arg K T.i8) (f n64 dstPtr0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemFillLoop retTys jAfter byteVal f n64 dstPtr0) nv nl).supportsSource lt =
      true := fun _ _ => by
  dsimp only [emitMemFillLoop]; tflat_builder_ss! hv; frecipe tflatGroupLoopSsR hv
  exact emitMemFillTail_ss hv _ _ _ _ _ _ _ _
public theorem emitMemFill_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb f : Arg K T.i64) (dst32 val32 n32 : Arg K T.i32)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemFill retTys vmCtx mb f dst32 val32 n32 k) nv nl).supportsSource lt = true :=
  emitLoadMemLen_ss hv vmCtx _ fun _ _ _ => by
    repeat (any_goals first | refine emitBulkFuelCheck_ss hv _ _ _ ?_ | tflat_step_ss hv)
    refine tflat_group1_ss _ _ _ _ ?_ (hk _ _ _) ?_; · tflat_tys_ss hv
    exact emitMemFillLoop_ss hv _ _ _ _ _ _ _ _
private theorem emitMemCopyTail_ss {lt : LegalTarget} (hv : lt.valid = true) (fwd : Bool)
    (retTys : List WValTy) (jAfter : KL [T.i64]) (f rem0 dp0 sp0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemCopyTail fwd retTys jAfter f rem0 dp0 sp0) nv nl).supportsSource lt =
      true := fun _ _ => by
  dsimp only [emitMemCopyTail]; frecipe tflatGroupLoopSsR hv
  cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_builder_ss! hv
private theorem emitMemCopyLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (fwd : Bool)
    (retTys : List WValTy) (jAfter : KL [T.i64]) (f n64 dp0 sp0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemCopyLoop fwd retTys jAfter f n64 dp0 sp0) nv nl).supportsSource lt =
      true := fun _ _ => by
  dsimp only [emitMemCopyLoop]; frecipe tflatGroupLoopSsR hv
  · exact emitMemCopyTail_ss hv _ _ _ _ _ _ _ _ _
  · cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_builder_ss! hv
public theorem emitMemCopy_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb f : Arg K T.i64) (dst32 src32 n32 : Arg K T.i32)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemCopy retTys vmCtx mb f dst32 src32 n32 k) nv nl).supportsSource lt = true :=
  emitLoadMemLen_ss hv vmCtx _ fun _ _ _ => by
    repeat (any_goals first | refine emitBulkFuelCheck_ss hv _ _ _ ?_ | tflat_step_ss hv)
    refine tflat_group1_ss _ _ _ _ ?_ (hk _ _ _) ?_; · tflat_tys_ss hv
    dsimp only; tflat_builder_ss! hv <;> exact emitMemCopyLoop_ss hv _ _ _ _ _ _ _ _ _

end LeanQbe.T.Wasm
