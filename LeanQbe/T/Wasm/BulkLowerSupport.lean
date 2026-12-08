module

public import LeanQbe.T.Wasm.BulkLowerCore
public import LeanQbe.T.Legal
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.LegalWfBaseLemmas1

/-!
# `supportsSource` Preservation for `BulkLowerCore` (`LeanQbe.T.Wasm.BulkLowerSupport`)

Proves `LegalTarget.supportsTy` / `TFlat.supportsSource` lemmas, reusable builder tactics
(`tflat_op_ss`, `tflat_step_ss`, `tflat_builder_ss!`), and `*_ss` preservation theorems for
all `BulkLowerCore` emitters.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

/-! ## Target-Independent `supportsSource` Preservation -/

section SupportsSourceHelpers

theorem supportsTy_le64 {lt : LegalTarget} (hv : lt.valid = true) {n : Nat} (hn : n ≤ 64) :
    lt.supportsTy (.bits n) = true := by
  have h64 : 64 ∈ lt.bitWidths := by
    simp only [LegalTarget.valid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.2
  simp only [LegalTarget.supportsTy, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  exact ⟨⟨64, h64, hn⟩, hn⟩

theorem WValTy.toTy_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (w : WValTy) :
    lt.supportsTy w.toTy = true := by cases w <;> exact supportsTy_le64 hv (by omega)

theorem list_map_toTy_supportsTy {lt : LegalTarget} (hv : lt.valid = true) :
    ∀ ts : List WValTy, (ts.map WValTy.toTy).all lt.supportsTy = true
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨t.toTy_supportsTy hv, list_map_toTy_supportsTy hv ts⟩

theorem wasmRetSig_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (rs : List WValTy) :
    (wasmRetSig rs).all lt.supportsTy = true := by
  simp only [wasmRetSig, List.all_cons, Bool.and_eq_true]
  exact ⟨supportsTy_le64 hv (by omega), supportsTy_le64 hv (by omega),
    list_map_toTy_supportsTy hv rs⟩

theorem wasmAbiParams_supportsTy {lt : LegalTarget} (hv : lt.valid = true) (ft : WFuncTy) :
    (wasmAbiParams ft).all lt.supportsTy = true := by
  simp only [wasmAbiParams, List.cons_append, List.nil_append, List.all_cons, Bool.and_eq_true]
  exact ⟨supportsTy_le64 hv (by omega), supportsTy_le64 hv (by omega),
    list_map_toTy_supportsTy hv ft.params⟩

theorem labelSig_supportsTy {lt : LegalTarget} (hv : lt.valid = true)
    (locTys argTys : List WValTy) : (labelSig locTys argTys).all lt.supportsTy = true := by
  simp only [labelSig, List.all_cons, List.all_append, Bool.and_eq_true]
  exact ⟨supportsTy_le64 hv (by omega),
    list_map_toTy_supportsTy hv locTys, list_map_toTy_supportsTy hv argTys⟩

theorem labelSig_supportsTy_pair {lt : LegalTarget} (hv : lt.valid = true)
    (locTys argTys : List WValTy) :
    lt.supportsTy T.i64 = true ∧
      (locTys.map WValTy.toTy ++ argTys.map WValTy.toTy).all lt.supportsTy = true := by
  have h := labelSig_supportsTy hv locTys argTys
  simp only [labelSig, List.all_cons, Bool.and_eq_true] at h; exact h

local macro "tflat_let_ss_proof" : tactic => `(tactic| (
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true, List.length_cons, List.length_nil,
    Nat.zero_add]; exact ⟨by assumption, by assumption⟩))

theorem tflat_let1_ss (lt : LegalTarget) {rs : List Ty} {a u : Ty} (code : OpCode [a] [u])
    (x : Arg K a) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, ())) k) nv nl).supportsSource lt = true := by tflat_let_ss_proof

theorem tflat_let2_ss (lt : LegalTarget) {rs : List Ty} {a b u : Ty} (code : OpCode [a, b] [u])
    (x : Arg K a) (y : Arg K b) {k : Tup K [u] → Expr K KL rs} {nv nl : Nat}
    (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, y, ())) k) nv nl).supportsSource lt = true := by
  tflat_let_ss_proof

theorem tflat_let3_ss (lt : LegalTarget) {rs : List Ty} {a b c u : Ty}
    (code : OpCode [a, b, c] [u]) (x : Arg K a) (y : Arg K b) (z : Arg K c)
    {k : Tup K [u] → Expr K KL rs} {nv nl : Nat} (hop : lt.supportsOpCode code = true)
    (hk : (toTFlat (k (Tup.levels [u] nv)) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.let_ (.mk code (x, y, z, ())) k) nv nl).supportsSource lt = true := by
  tflat_let_ss_proof

theorem tflat_load_ss (lt : LegalTarget) {rs : List Ty} (t : Ty) (a : Arg K T.i64)
    {k : K t → Expr K KL rs} {nv nl : Nat} (ht : lt.supportsTy t = true) (hb : t.bytes ≤ 2 ^ 64)
    (hk : (toTFlat (k nv) (nv + 1) nl).supportsSource lt = true) :
    (toTFlat (.load t a k) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ht, hb⟩, hk⟩

theorem tflat_store_ss (lt : LegalTarget) {rs : List Ty} {t : Ty} (v : Arg K t) (a : Arg K T.i64)
    {k : Expr K KL rs} {nv nl : Nat} (ht : lt.supportsTy t = true) (hb : t.bytes ≤ 2 ^ 64)
    (hk : (toTFlat k nv nl).supportsSource lt = true) :
    (toTFlat (.store (t := t) v a k) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨ht, hb⟩, hk⟩

theorem tflat_jnz_ss (lt : LegalTarget) {rs : List Ty} (c : Arg K .bool)
    {t e : Expr K KL rs} {nv nl : Nat} (ht : (toTFlat t nv nl).supportsSource lt = true)
    (he : (toTFlat e nv nl).supportsSource lt = true) :
    (toTFlat (.jnz c t e) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true]; exact ⟨ht, he⟩

theorem tflat_jump_ss (lt : LegalTarget) {rs ts : List Ty} (j : KL ts) (args : Tup (Arg K) ts)
    {nv nl : Nat} (hts : ts.all lt.supportsTy = true) :
    (toTFlat (rs := rs) (.jump j args) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource]; exact hts

theorem tflat_group1_ss (lt : LegalTarget) {rs : List Ty} (ts : List Ty)
    (bodies : Tup KL [ts] → Blocks K KL rs [ts]) (k : Tup KL [ts] → Expr K KL rs) {nv nl : Nat}
    (hts : ts.all lt.supportsTy = true)
    (hb : (match bodies (nl, ()) with
      | .cons b .nil =>
        (toTFlat (b (Tup.levels ts nv)) (nv + ts.length) (nl + 1)).supportsSource lt) = true)
    (hk : (toTFlat (k (nl, ())) nv (nl + 1)).supportsSource lt = true) :
    (toTFlat (.group (sig := [ts]) bodies k) nv nl).supportsSource lt = true := by
  cases hEq : bodies (nl, ()) with | cons b bs =>
  cases bs; simp only [toTFlat, hEq, toTBlocks, TFlat.supportsSource, TBlocks.supportsSource,
    List.length_cons, List.length_nil, Nat.zero_add, Bool.and_eq_true, Tup.levels]
  exact ⟨⟨by simpa [List.all_cons, List.all_nil] using hts,
    ⟨hts, by simpa [hEq] using hb⟩, trivial⟩, hk⟩

theorem mkTrapExpr_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (code : BitVec 32) (f : Arg K T.i64) (nv nl : Nat) :
    (toTFlat (mkTrapExpr (L := KL) retTys code f) nv nl).supportsSource lt = true := by
  simpa [mkTrapExpr, toTFlat, TFlat.supportsSource] using wasmRetSig_supportsTy hv retTys

theorem mkStatusTrapExpr_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (st : Arg K T.i32) (f : Arg K T.i64) (nv nl : Nat) :
    (toTFlat (mkStatusTrapExpr (L := KL) retTys st f) nv nl).supportsSource lt = true := by
  simpa [mkStatusTrapExpr, toTFlat, TFlat.supportsSource] using wasmRetSig_supportsTy hv retTys

theorem tflat_ret_ss (lt : LegalTarget) {rs : List Ty} (args : Tup (Arg K) rs)
    {nv nl : Nat} (hrs : rs.all lt.supportsTy = true) :
    (toTFlat (.ret args) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource]; exact hrs

theorem tflat_call_ss (lt : LegalTarget) {rs as bs : List Ty} (f : Sym)
    (args : Tup (Arg K) as) {k : Tup K bs → Expr K KL rs} {nv nl : Nat}
    (has : as.all lt.supportsTy = true) (hbs : bs.all lt.supportsTy = true)
    (hk : (toTFlat (k (Tup.levels bs nv)) (nv + bs.length) nl).supportsSource lt = true) :
    (toTFlat (.call f args k) nv nl).supportsSource lt = true := by
  simp only [toTFlat, TFlat.supportsSource, Bool.and_eq_true]; exact ⟨⟨has, hbs⟩, hk⟩

theorem supportsTy_bool {lt : LegalTarget} : lt.supportsTy .bool = true := by
  simp [LegalTarget.supportsTy]

macro "tflat_op_ss" hv:ident : tactic => `(tactic| (
  dsimp only [LegalTarget.supportsOpCode]; try simp only [Bool.and_eq_true]
  repeat' constructor
  all_goals first
    | assumption | exact supportsTy_le64 $hv (by omega) | exact supportsTy_bool | decide))

macro "tflat_step_ss" hv:ident : tactic => `(tactic| first
  | assumption | (apply_assumption; done)
  | exact mkTrapExpr_ss $hv _ _ _ _ _ | exact mkStatusTrapExpr_ss $hv _ _ _ _ _
  | (refine tflat_let1_ss _ _ _ ?_ ?_; focus (tflat_op_ss $hv))
  | (refine tflat_let2_ss _ _ _ _ ?_ ?_; focus (tflat_op_ss $hv))
  | (refine tflat_let3_ss _ _ _ _ _ ?_ ?_; focus (tflat_op_ss $hv))
  | refine tflat_load_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_store_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_jnz_ss _ _ ?_ ?_
  | refine tflat_call_ss _ _ _ (wasmAbiParams_supportsTy $hv _) (wasmRetSig_supportsTy $hv _) ?_
  | exact tflat_ret_ss _ _ (wasmRetSig_supportsTy $hv _)
  | exact tflat_jump_ss _ _ _ (labelSig_supportsTy $hv _ _)
  | exact labelSig_supportsTy_pair $hv _ _)

macro "tflat_builder_ss!" hv:ident : tactic => `(tactic| repeat tflat_step_ss $hv)

local macro "tflat_tys_ss" hv:ident : tactic =>
  `(tactic| simp only [List.all_cons, List.all_nil, Bool.and_eq_true,
    (supportsTy_le64 $hv (by omega) : LegalTarget.supportsTy _ T.i8 = true),
    (supportsTy_le64 $hv (by omega) : LegalTarget.supportsTy _ T.i32 = true),
    (supportsTy_le64 $hv (by omega) : LegalTarget.supportsTy _ T.i64 = true), and_self])

local macro "tflat_bulk_op_ss" hv:ident : tactic => `(tactic| first
  | exact (Bool.and_eq_true _ _).mpr
      ⟨supportsTy_le64 $hv (by omega), supportsTy_le64 $hv (by omega)⟩
  | exact supportsTy_le64 $hv (by omega)
  | (dsimp only [LegalTarget.supportsOpCode]; exact supportsTy_bool)
  | exact supportsTy_bool)

local macro "tflat_bulk_step_ss" hv:ident : tactic => `(tactic| first
  | assumption | (apply_assumption; done)
  | exact mkTrapExpr_ss $hv _ _ _ _ _ | exact mkStatusTrapExpr_ss $hv _ _ _ _ _
  | (refine tflat_let1_ss _ _ _ ?_ ?_; focus (tflat_bulk_op_ss $hv))
  | (refine tflat_let2_ss _ _ _ _ ?_ ?_; focus (tflat_bulk_op_ss $hv))
  | (refine tflat_let3_ss _ _ _ _ _ ?_ ?_; focus (tflat_bulk_op_ss $hv))
  | refine tflat_load_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_store_ss _ _ _ (supportsTy_le64 $hv (by omega)) (by decide) ?_
  | refine tflat_jnz_ss _ _ ?_ ?_
  | refine tflat_call_ss _ _ _ (wasmAbiParams_supportsTy $hv _) (wasmRetSig_supportsTy $hv _) ?_
  | exact tflat_ret_ss _ _ (wasmRetSig_supportsTy $hv _)
  | (refine tflat_jump_ss _ _ _ ?_; tflat_tys_ss $hv)
  | exact labelSig_supportsTy $hv _ _
  | exact labelSig_supportsTy_pair $hv _ _)

local macro "tflat_bulk_ss!" hv:ident : tactic =>
  `(tactic| repeat (any_goals tflat_bulk_step_ss $hv))

local macro "tflat_group_bulk_ss!" hv:ident : tactic =>
  `(tactic| (refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_; · tflat_tys_ss $hv
             all_goals (try dsimp only)
             tflat_bulk_ss! $hv))

theorem emitLoadMemLen_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ml nv' nl', (toTFlat (k ml) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitLoadMemLen vmCtx k) nv nl).supportsSource lt = true := fun _ _ => by
  tflat_bulk_ss! hv

theorem emitLoadAuxBase_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitLoadAuxBase vmCtx k) nv nl).supportsSource lt = true := fun _ _ => by
  tflat_bulk_ss! hv

theorem withAuxBase_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (ctx : WLowerCtx) (vmCtx : Arg K T.i64) (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ ab nv' nl', (toTFlat (k ab) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (withAuxBase ctx vmCtx k) nv nl).supportsSource lt = true := fun nv nl => by
  by_cases h0 : ctx.auxBytes == 0
  · simp only [withAuxBase, h0, ↓reduceIte]; exact hk _ nv nl
  · simp only [withAuxBase, h0, Bool.false_eq_true, ↓reduceIte]
    exact emitLoadAuxBase_ss hv vmCtx k hk nv nl

theorem emitAuxBounds_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (ab f : Arg K T.i64) (auxBytes : Nat) (idx : Arg K T.i32) (arg : WMemArg) (bytes : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitAuxBounds retTys ab f auxBytes idx arg bytes k) nv nl).supportsSource lt = true :=
  fun _ _ => by simp only [emitAuxBounds]; tflat_bulk_ss! hv

theorem emitMemAddrUnchecked_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (mb : Arg K T.i64) (idx : Arg K T.i32) (arg : WMemArg)
    (k : Arg K T.i64 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemAddrUnchecked mb idx arg k) nv nl).supportsSource lt = true := fun _ _ => by
  simp only [emitMemAddrUnchecked]; tflat_bulk_ss! hv

theorem emitMemBounds_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb ml0 f : Arg K T.i64) (idx : Arg K T.i32) (arg : WMemArg) (checkEnd : Nat)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemBounds retTys vmCtx mb ml0 f idx arg checkEnd k) nv nl).supportsSource lt =
      true := fun _ _ => by
  simp only [emitMemBounds]; tflat_bulk_ss! hv
  refine tflat_group1_ss _ _ _ _ (by tflat_tys_ss hv) (by tflat_bulk_ss! hv) (by tflat_bulk_ss! hv)

theorem emitMemSize_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (vmCtx : Arg K T.i64) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ p nv' nl', (toTFlat (k p) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitMemSize vmCtx k) nv nl).supportsSource lt = true := fun _ _ => by
  tflat_bulk_ss! hv

theorem emitMemZeroPage_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    (pagePtr : Arg K T.i64) (kDone : Expr K KL rs)
    (hk : ∀ nv' nl', (toTFlat kDone nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitMemZeroPage pagePtr kDone) nv nl).supportsSource lt = true :=
  fun _ _ => by simp only [emitMemZeroPage]; tflat_group_bulk_ss! hv; tflat_group_bulk_ss! hv

theorem emitMemGrowLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jDone : KL [T.i64, T.i32]) (pLen newLen : Arg K T.i64) (oldPages32 : Arg K T.i32)
    (fuel delta64 startPtr : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemGrowLoop retTys jDone pLen newLen oldPages32 fuel delta64 startPtr) nv
      nl).supportsSource lt = true := fun _ _ => by
  simp only [emitMemGrowLoop]; tflat_bulk_ss! hv; tflat_group_bulk_ss! hv
  exact emitMemZeroPage_ss hv _ _ (fun _ _ => by tflat_bulk_ss! hv) _ _

theorem emitMemGrow_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (memMaxBytes : BitVec 64) (vmCtx mb f : Arg K T.i64) (delta32 : Arg K T.i32)
    (k : Arg K T.i64 → Arg K T.i32 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' r nv' nl', (toTFlat (k f' r) nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemGrow retTys memMaxBytes vmCtx mb f delta32 k) nv nl).supportsSource lt =
      true := fun _ _ => by
  simp only [emitMemGrow, emitMemGrowLoop]; tflat_group_bulk_ss! hv; tflat_group_bulk_ss! hv
  exact emitMemZeroPage_ss hv _ _ (fun _ _ => by tflat_bulk_ss! hv) _ _

theorem emitMemFillTail_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jAfter : KL [T.i64]) (byteVal : Arg K T.i8) (f rem0 dstPtr0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemFillTail retTys jAfter byteVal f rem0 dstPtr0) nv nl).supportsSource lt =
      true := fun _ _ => by simp only [emitMemFillTail]; tflat_group_bulk_ss! hv

theorem emitMemFillLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (jAfter : KL [T.i64]) (byteVal : Arg K T.i8) (f n64 dstPtr0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemFillLoop retTys jAfter byteVal f n64 dstPtr0) nv nl).supportsSource lt =
      true := fun _ _ => by
  simp only [emitMemFillLoop]; tflat_bulk_ss! hv
  refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_
  · tflat_tys_ss hv
  · tflat_bulk_ss! hv
    exact emitMemFillTail_ss hv _ _ _ _ _ _ _ _
  · tflat_bulk_ss! hv

theorem emitMemFill_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb f : Arg K T.i64) (dst32 val32 n32 : Arg K T.i32)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemFill retTys vmCtx mb f dst32 val32 n32 k) nv nl).supportsSource lt = true :=
  emitLoadMemLen_ss hv vmCtx _ fun _ _ _ => by
    tflat_bulk_ss! hv
    refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_
    · tflat_tys_ss hv
    · exact hk _ _ _
    · exact emitMemFillLoop_ss hv _ _ _ _ _ _ _ _

theorem emitMemCopyTail_ss {lt : LegalTarget} (hv : lt.valid = true) (fwd : Bool)
    (retTys : List WValTy) (jAfter : KL [T.i64]) (f rem0 dp0 sp0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemCopyTail fwd retTys jAfter f rem0 dp0 sp0) nv nl).supportsSource lt = true :=
  fun _ _ => by
    simp only [emitMemCopyTail]; tflat_group_bulk_ss! hv
    cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_bulk_ss! hv

theorem emitMemCopyLoop_ss {lt : LegalTarget} (hv : lt.valid = true) (fwd : Bool)
    (retTys : List WValTy) (jAfter : KL [T.i64]) (f n64 dp0 sp0 : Arg K T.i64) : ∀ nv nl,
    (toTFlat (emitMemCopyLoop fwd retTys jAfter f n64 dp0 sp0) nv nl).supportsSource lt = true :=
  fun _ _ => by
    simp only [emitMemCopyLoop]
    refine tflat_group1_ss _ _ _ _ ?_ ?_ ?_
    · tflat_tys_ss hv
    · tflat_bulk_ss! hv
      · exact emitMemCopyTail_ss hv _ _ _ _ _ _ _ _ _
      · dsimp only; cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tflat_bulk_ss! hv
    · tflat_bulk_ss! hv

theorem emitMemCopy_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (vmCtx mb f : Arg K T.i64) (dst32 src32 n32 : Arg K T.i32)
    (k : Arg K T.i64 → Expr K KL (wasmRetSig retTys))
    (hk : ∀ f' nv' nl', (toTFlat (k f') nv' nl').supportsSource lt = true) : ∀ nv nl,
    (toTFlat (emitMemCopy retTys vmCtx mb f dst32 src32 n32 k) nv nl).supportsSource lt = true :=
  emitLoadMemLen_ss hv vmCtx _ fun _ _ _ => by
    tflat_bulk_ss! hv; tflat_group_bulk_ss! hv <;> tflat_bulk_ss! hv <;>
      exact emitMemCopyLoop_ss hv _ _ _ _ _ _ _ _ _

end SupportsSourceHelpers

end LeanQbe.T.Wasm
