module

public import LeanQbe.T.Wasm.LowerCore
public import LeanQbe.T.Wasm.BulkLowerSupport
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Supportability & Legal-Signature Proofs for `LowerCore` (`LeanQbe.T.Wasm.LowerSupport`)

Proves `TFlat.supportsSource` and `LegalTarget.legalSig` preservation for `LowerCore`,
culminating in `lowerFuncBody_supportsSource`, `lowerModule_supportsSource`, and
`lowerModule_legalSig`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

/-! ## Target-Independent Supportability (`supportsSource`) & Signature Legality -/

section SupportsSourceProofs

theorem emitPopcntCore_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (n : Nat)
    (hn : n ≤ 64) (m1 m2 m4 mul sh : BitVec n) (x : Arg K (.bits n))
    (k : Arg K (.bits n) → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitPopcntCore n m1 m2 m4 mul sh x k) nv nl).supportsSource lt = true := by
  simp only [emitPopcntCore]; tflat_builder_ss! hv

theorem emitPopcnt_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (x : Arg K w.toTy) (k : Arg K w.toTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) :
    ∀ nv nl, (toTFlat (emitPopcnt w x k) nv nl).supportsSource lt = true := by
  cases w <;> exact emitPopcntCore_ss hv _ (by omega) _ _ _ _ _ x k hk

theorem emitUnOp_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (f : Arg K T.i64) (w : WValTy) (op : WUnOp) (x : Arg K w.toTy)
    (k : Arg K w.toTy → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitUnOp retTys f w op x k) nv nl).supportsSource lt = true := by
  cases w <;> cases op <;> simp only [emitUnOp] <;>
    first | exact emitPopcnt_ss hv _ x k hk nv nl | tflat_builder_ss! hv

theorem emitDivRemCore_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (f : Arg K T.i64) (n : Nat) (hn : n ≤ 64) (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n]) (hop : lt.supportsOpCode code = true)
    (a b : Arg K (.bits n)) (k : Arg K (.bits n) → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitDivRemCore retTys f n minC neg1C signed trapOvf code a b k)
      nv nl).supportsSource lt = true := by
  cases signed <;> cases trapOvf <;> simp only [emitDivRemCore, ↓reduceIte, Bool.false_eq_true] <;>
    repeat (first
      | exact hk _ _ _ | exact mkTrapExpr_ss hv retTys 1#32 f _ _
      | refine tflat_let2_ss lt _ _ _ (by first | exact hop | tflat_op_ss hv) ?_
      | refine tflat_jnz_ss lt _ ?_ ?_)

theorem emitBinOp_ss {lt : LegalTarget} (hv : lt.valid = true) (retTys : List WValTy)
    (f : Arg K T.i64) (w : WValTy) (op : WBinOp) (a b : Arg K w.toTy)
    (k : Arg K w.toTy → Expr K KL (wasmRetSig retTys))
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitBinOp retTys f w op a b k) nv nl).supportsSource lt = true := by
  cases op <;> cases w <;> simp only [emitBinOp] <;> first
  | (refine emitDivRemCore_ss hv retTys f _ (by omega) _ _ _ _ _ ?_ a b k hk nv nl; tflat_op_ss hv)
  | tflat_builder_ss! hv

theorem emitLoadCast_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (resTy : WValTy) (width : WMemWidth) (signed : Bool) (raw : K width.memTy)
    (k : Arg K resTy.toTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitLoadCast trap resTy width signed raw k) nv nl).supportsSource lt = true := by
  cases resTy <;> cases width <;> cases signed <;>
    first | exact htrap nv nl | exact hk _ nv nl | tflat_builder_ss! hv

theorem emitStoreCast_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (srcTy : WValTy) (width : WMemWidth) (v : Arg K srcTy.toTy)
    (k : Arg K width.memTy → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitStoreCast trap srcTy width v k) nv nl).supportsSource lt = true := by
  cases srcTy <;> cases width <;>
    first | exact htrap nv nl | exact hk _ nv nl | tflat_builder_ss! hv

theorem emitBrTable_ss {lt : LegalTarget} (hv : lt.valid = true) (locTys retTys : List WValTy)
    (labs : List (WLabel K KL locTys)) (locs : Tup (Arg K) (locTys.map WValTy.toTy))
    (f : Arg K T.i64) (idx : Arg K T.i32) (defLbl : WLabel K KL locTys)
    (ba : Tup (Arg K) (defLbl.argTys.map WValTy.toTy)) (i : Nat) (ts : List Nat) (nv nl : Nat) :
    (toTFlat (emitBrTable locTys retTys labs locs f idx defLbl ba i ts) nv nl).supportsSource lt =
      true := by
  induction ts generalizing i nv nl with
  | nil =>
    simpa [emitBrTable, toTFlat, TFlat.supportsSource] using
      labelSig_supportsTy hv (maskedLocTys defLbl.modMask locTys) defLbl.argTys
  | cons t _ ih =>
    simp only [emitBrTable]
    cases labs[t]? with | none => exact mkTrapExpr_ss hv retTys 1#32 f nv nl | some l =>
    by_cases hlt : l.argTys = defLbl.argTys
    · simp only [hlt, ↓reduceDIte]
      tflat_builder_ss! hv <;>
        first
          | simpa [hlt] using
              labelSig_supportsTy hv (maskedLocTys l.modMask locTys) defLbl.argTys
          | exact ih (i + 1) _ _
    · simp only [hlt, ↓reduceDIte]; exact mkTrapExpr_ss hv retTys 1#32 f nv nl

theorem emitSelectFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (c : Arg K .bool) (v1 v2 : SVal K) (k : SVal K → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitSelectFlag trap c v1 v2 k) nv nl).supportsSource lt = true := by
  cases v1 <;> cases v2 <;> simp only [emitSelectFlag] <;>
    first | exact htrap nv nl | tflat_builder_ss! hv

theorem emitSelect_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (c : Arg K T.i32) (v1 v2 : SVal K) (k : SVal K → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitSelect trap c v1 v2 k) nv nl).supportsSource lt = true := by
  cases v1 <;> cases v2 <;> simp only [emitSelect] <;>
    first | exact htrap nv nl | tflat_builder_ss! hv

theorem emitEqzFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (x : Arg K w.toTy) (k : Arg K .bool → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitEqzFlag w x k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitEqzFlag] <;> tflat_builder_ss! hv

theorem emitEqz_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (x : Arg K w.toTy) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitEqz w x k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitEqz] <;> tflat_builder_ss! hv

theorem emitRelOpFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (op : WRelOp) (a b : Arg K w.toTy) (k : Arg K .bool → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitRelOpFlag w op a b k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitRelOpFlag] <;> tflat_builder_ss! hv

theorem emitRelOp_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty} (w : WValTy)
    (op : WRelOp) (a b : Arg K w.toTy) (k : Arg K T.i32 → Expr K KL rs)
    (hk : ∀ y nv' nl', (toTFlat (k y) nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitRelOp w op a b k) nv nl).supportsSource lt = true := by
  cases w <;> simp only [emitRelOp] <;> tflat_builder_ss! hv

theorem orCmpFlag_ss {lt : LegalTarget} (hv : lt.valid = true) {rs : List Ty}
    {trap : Expr K KL rs} (htrap : ∀ nv nl, (toTFlat trap nv nl).supportsSource lt = true)
    (stk : List (SVal K)) (instr : WInstr)
    {k : Arg K .bool → List (SVal K) → Expr K KL rs}
    (hk : ∀ b s nv' nl', (toTFlat (k b s) nv' nl').supportsSource lt = true)
    {fb : Unit → Expr K KL rs} (hfb : ∀ nv nl, (toTFlat (fb ()) nv nl).supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (orCmpFlag trap stk k fb instr) nv nl).supportsSource lt = true := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => exact htrap nv nl | cons x s1 =>
    cases x <;> simp only [orCmpFlag] <;>
      first | exact htrap nv nl | exact emitEqzFlag_ss hv _ _ _ (fun b => hk b s1) nv nl
  | relop w op =>
    simp only [orCmpFlag]
    cases popExpectS w stk with
    | none => exact htrap nv nl
    | some p1 =>
      dsimp only
      cases popExpectS w p1.2 with
      | none => exact htrap nv nl
      | some p2 => exact emitRelOpFlag_ss hv w op p2.1 p1.1 _ (fun cb => hk cb p2.2) nv nl
  | _ => exact hfb nv nl

theorem emitBrIfBranch_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal K))
    (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd) (depth : Nat)
    {mc : (Arg K .bool → Expr K KL (wasmRetSig ctx.retTys)) → Expr K KL (wasmRetSig ctx.retTys)}
    (hmc : ∀ k : Arg K .bool → Expr K KL (wasmRetSig ctx.retTys),
      (∀ b nv' nl', (toTFlat (k b) nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (mc k) nv nl).supportsSource lt = true)
    {k : WCont K KL ctx.locTys ctx.retTys}
    (hk : ∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (emitBrIfBranch ctx f locs stk1 labs checked depth mc k) nv nl).supportsSource lt =
      true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  simp only [emitBrIfBranch]; wasm_pop_all
  refine hmc _ (fun _ nv' nl' => ?_) nv nl
  tflat_builder_ss! hv <;> exact hk f locs stk1 checked _ _

theorem emitMemAccess_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (vc mb ml0 f : Arg K T.i64) (idx : Arg K T.i32) (orig : Option Nat) (stkAfter : List (SVal K))
    (checked : CheckedBnd) (rest : List WInstr) (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    (k : Arg K T.i64 → CheckedBnd → Expr K KL (wasmRetSig ctx.retTys))
    (hk : ∀ p c' nv' nl', (toTFlat (k p c') nv' nl').supportsSource lt = true) (nv nl : Nat) :
    (toTFlat (emitMemAccess ctx vc mb ml0 f idx orig stkAfter checked rest arg bytes isLoad k)
      nv nl).supportsSource lt = true := by
  cases idx with
  | imm c =>
    simp only [emitMemAccess]
    split
    · exact emitMemAddrUnchecked_ss hv mb (.imm c) arg _ (fun p => hk p _) nv nl
    · exact emitMemBounds_ss hv ctx.retTys vc mb ml0 f (.imm c) arg _ _ (fun p => hk p _) nv nl
  | var v =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      exact emitMemBounds_ss hv ctx.retTys vc mb ml0 f (.var v) arg _ _ (fun p => hk p _) nv nl
    | some idx =>
      simp only [emitMemAccess]
      split
      · exact emitMemAddrUnchecked_ss hv mb (.var v) arg _ (fun p => hk p _) nv nl
      · exact emitMemBounds_ss hv ctx.retTys vc mb ml0 f (.var v) arg _ _ (fun p => hk p _) nv nl

theorem lowerSimpleInstr_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (vc mb ml0 ab f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal K)) (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr) (k : WCont K KL ctx.locTys ctx.retTys)
    (hk : ∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k) nv
      nl).supportsSource lt = true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  wasm_dispatch! instr, (first
    | exact hk _ _ _ _ nv nl
    | (with_reducible
        exact emitMemSize_ss hv vc _
          (fun r => hk f locs (.i32 r none :: _) checked) nv nl)
    | (with_reducible
        exact emitMemGrow_ss hv ctx.retTys ctx.memMaxBytes vc mb f _ _
          (fun f' r => hk f' locs (.i32 r none :: _) checked) nv nl)
    | (with_reducible
        exact emitMemFill_ss hv ctx.retTys vc mb f _ _ _ _
          (fun f' => hk f' locs _ checked) nv nl)
    | (with_reducible
        exact emitMemCopy_ss hv ctx.retTys vc mb f _ _ _ _
          (fun f' => hk f' locs _ checked) nv nl)
    | (with_reducible
        exact emitUnOp_ss hv ctx.retTys f _ _ _ _
          (fun r => hk f locs (SVal.ofArg _ r :: _) checked) nv nl)
    | (with_reducible
        exact emitBinOp_ss hv ctx.retTys f _ _ _ _ _
          (fun r => hk f locs (SVal.ofArg _ r :: _) checked) nv nl)
    | (with_reducible
        exact emitRelOp_ss hv _ _ _ _ _
          (fun r => hk f locs (.i32 r none :: _) checked) nv nl)
    | (with_reducible
        exact emitSelect_ss hv htrap _ _ _ _
          (fun res => hk f locs (res :: _) checked) nv nl)
    | (with_reducible refine tflat_let1_ss lt _ _ ?_ (hk _ _ _ _ _ _); tflat_op_ss hv))
  case br_if depth =>
    wasm_pop_all
    exact emitBrIfBranch_ss hv ctx f locs _ labs checked depth (fun k' h' nv' nl' => by
      tflat_builder_ss! hv) hk nv nl
  case call fnIdx =>
    wasm_pop_all
    tflat_builder_ss! hv <;> first
    | apply hk
    | simpa [mkStatusTrapExpr, toTFlat, TFlat.supportsSource] using
        wasmRetSig_supportsTy hv ctx.retTys
  case load resTy width signed arg =>
    wasm_pop_all
    refine emitMemAccess_ss hv ctx vc mb ml0 f _ _ _ checked rest arg width.bytes true _
      (fun _ c' _ _ =>
        tflat_load_ss lt width.memTy _ (by cases width <;> exact supportsTy_le64 hv (by omega))
          (by cases width <;> decide)
          (emitLoadCast_ss hv htrap resTy width signed _ _ (fun _ => hk f locs _ c') _ _)) nv nl
  case store srcTy width arg =>
    wasm_pop_all
    refine emitMemAccess_ss hv ctx vc mb ml0 f _ _ _ checked rest arg width.bytes false _
      (fun _ c' nv' nl' =>
        emitStoreCast_ss hv htrap srcTy width _ _ (fun _ _ _ =>
          tflat_store_ss lt (t := width.memTy) _ _
            (by cases width <;> exact supportsTy_le64 hv (by omega))
            (by cases width <;> decide) (hk f locs _ c' _ _)) nv' nl') nv nl
  case aux_load resTy arg =>
    wasm_pop_all
    refine emitAuxBounds_ss hv ctx.retTys ab f ctx.auxBytes _ arg resTy.bytes _
      (fun _ _ _ =>
        tflat_load_ss lt resTy.toTy _ (by cases resTy <;> exact supportsTy_le64 hv (by omega))
          (by cases resTy <;> decide) (hk f locs _ checked _ _)) nv nl
  case aux_store srcTy arg =>
    wasm_pop_all
    refine emitAuxBounds_ss hv ctx.retTys ab f ctx.auxBytes _ arg srcTy.bytes _
      (fun _ _ _ =>
        tflat_store_ss lt (t := srcTy.toTy) _ _
          (by cases srcTy <;> exact supportsTy_le64 hv (by omega))
          (by cases srcTy <;> decide) (hk f locs _ checked _ _)) nv nl
  case eqz w =>
    cases w <;> cases stk with
    | nil => exact htrap nv nl
    | cons v _ => cases v <;>
        first | exact htrap nv nl | exact emitEqz_ss hv _ _ _ (fun _ => hk f locs _ checked) nv nl

theorem lowerGroupJoin_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (ft : WFuncTy) (modMask : List Bool) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
    (sa : List (SVal K)) (checked : CheckedBnd) (body : WLabel K KL ctx.locTys →
      WCont K KL ctx.locTys ctx.retTys → Expr K KL (wasmRetSig ctx.retTys))
    (after : WCont K KL ctx.locTys ctx.retTys) (hbody : ∀ lbl fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv' nl', (toTFlat (body lbl fall) nv' nl').supportsSource lt = true)
    (hafter : ∀ f' l' s' c' nv' nl', (toTFlat (after f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (lowerGroupJoin ctx ft modMask locs sa checked body after) nv nl).supportsSource lt =
      true := by
  let modLocTys := maskedLocTys modMask ctx.locTys
  refine tflat_group1_ss lt (labelSig modLocTys ft.results) _ _
    (labelSig_supportsTy hv modLocTys ft.results) (by dsimp only; exact hafter _ _ _ _ _ _) ?_
  refine hbody _ _ (fun _ _ s' _ _ _ => ?_) _ _
  wasm_pop_all
  exact tflat_jump_ss lt _ _ (labelSig_supportsTy hv modLocTys ft.results)

theorem lowerResolvedIf_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal K))
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc : (Arg K .bool → Expr K KL (wasmRetSig ctx.retTys)) → Expr K KL (wasmRetSig ctx.retTys)}
    (hmc : ∀ k : Arg K .bool → Expr K KL (wasmRetSig ctx.retTys),
      (∀ b nv' nl', (toTFlat (k b) nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (mc k) nv nl).supportsSource lt = true)
    {bt be : WLabel K KL ctx.locTys → List (SVal K) → WCont K KL ctx.locTys ctx.retTys →
      Expr K KL (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (bt lbl initStk fall) nv nl).supportsSource lt = true)
    (hbe : ∀ lbl initStk fall,
      (∀ f' l' s' c' nv' nl', (toTFlat (fall f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv nl, (toTFlat (be lbl initStk fall) nv nl).supportsSource lt = true)
    {after : WCont K KL ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c' nv' nl', (toTFlat (after f' l' s' c') nv' nl').supportsSource lt = true)
    (nv nl : Nat) :
    (toTFlat (lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt be after) nv
      nl).supportsSource lt = true := by
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  simp only [lowerResolvedIf]; wasm_pop_all
  refine lowerGroupJoin_ss hv ctx ft _ locs _ checked _ _ (fun _ _ hfall nv' nl' =>
    hmc _ (fun _ nv'' nl'' => by
      tflat_builder_ss! hv
      · exact hbt _ _ _ hfall _ _
      · exact hbe _ _ _ hfall _ _) _ _) hafter nv nl

theorem lowerSeq_ss_aux {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx) :
    ∀ (sz : Nat) (vc mb ml0 ab f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal K)) (labs : List (WLabel K KL ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz) (k : WCont K KL ctx.locTys ctx.retTys),
      (∀ f' l' s' c' nv' nl', (toTFlat (k f' l' s' c') nv' nl').supportsSource lt = true) →
      ∀ nv nl,
        (toTFlat (lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k)
          nv nl).supportsSource lt =
          true := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro vc mb ml0 ab f locs stk labs checked instrs hsz k hk nv nl
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f) nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f nv' nl'
  cases instrs with
  | nil => simp only [lowerSeq]; exact hk f locs stk checked nv nl
  | cons i rest =>
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    let hafter := fun (f' : Arg K T.i64) l' s' c' nv' nl' =>
      ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest (Nat.le_refl _) k hk nv' nl'
    cases hc : isCtrlInstr i
    case false =>
      rw [lowerSeq_simple_step (hi := hc)]; dsimp only
      have hfb (j : WInstr) (nv' nl' : Nat) :
          (toTFlat (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest j
            fun f' l' s' c' => lowerSeq ctx vc mb ml0 ab f' l' s' labs c' rest k) nv'
            nl').supportsSource lt = true :=
        lowerSimpleInstr_ss hv ctx vc mb ml0 ab f locs stk labs checked rest j _
          (fun _ l' s' c' nv'' nl'' => hafter _ l' s' c' nv'' nl'') nv' nl'
      wasm_seq_fused! hfb, rest, rest', (
        let hafter' := fun (f' : Arg K T.i64) l' s' c' nv' nl' =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest' (Nat.le_refl _) k hk
            nv' nl'
        first
        | exact orCmpFlag_ss hv htrap stk _ (fun b s1 nv' nl' =>
            emitBrIfBranch_ss hv ctx f locs s1 labs checked _
              (fun k' h' nv'' nl'' => h' b nv'' nl'') hafter' nv' nl')
            (hfb _) nv nl
        | (refine orCmpFlag_ss hv htrap stk _ ?_ (hfb _) nv nl
           intro b s1 nv' nl'
           wasm_pop_all
           refine emitSelectFlag_ss hv htrap b _ _ _ ?_ nv' nl'
           exact fun res => hafter' f locs (res :: _) checked)
        | (refine orCmpFlag_ss hv htrap stk _ ?_ (hfb _) nv nl
           intro b s1 nv' nl'
           wasm_pop_all
           refine lowerResolvedIf_ss hv ctx f locs s1 checked ‹_› _ _ ?_ ?_ ?_
             hafter' nv' nl'
           · exact fun k' h' nv'' nl'' => h' b nv'' nl''
           · exact fun _ _ _ hfall =>
               ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked _ (Nat.le_refl _) _
                 hfall
           · exact fun _ _ _ hfall =>
               ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked _ (Nat.le_refl _) _
                 hfall))
    cases i with
    | unreachable => simp only [lowerSeq]; exact htrap nv nl
    | br depth =>
      simp only [lowerSeq]; wasm_pop_all
      simpa [toTFlat, TFlat.supportsSource, labelSig, List.all_cons] using
        labelSig_supportsTy_pair hv (maskedLocTys _ ctx.locTys) _
    | br_table targets defTarget =>
      simp only [lowerSeq]; wasm_pop_all
      exact emitBrTable_ss hv ctx.locTys ctx.retTys labs locs f _ _ _ 0 targets nv nl
    | return_ =>
      simp only [lowerSeq]; wasm_pop_all
      simpa [toTFlat, TFlat.supportsSource] using wasmRetSig_supportsTy hv ctx.retTys
    | block bt body =>
      simp only [lowerSeq]; wasm_pop_all
      exact lowerGroupJoin_ss hv ctx ‹_› (writtenLocals ctx.locTys.length body) locs _ checked _ _
        (fun _ _ hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked body (Nat.le_refl _) _ hfall)
        hafter nv nl
    | loop bt body =>
      simp only [lowerSeq]; wasm_pop_all
      let modMask := writtenLocals ctx.locTys.length body
      let modLocTys := maskedLocTys modMask ctx.locTys
      refine lowerGroupJoin_ss hv ctx ‹_› modMask locs _ checked _ _ (fun _ _ hfall _ _ => ?_)
        hafter nv nl
      refine tflat_group1_ss lt (labelSig modLocTys _) _ _
        (labelSig_supportsTy hv modLocTys _) ?_
        (tflat_jump_ss lt _ _ (labelSig_supportsTy hv modLocTys _))
      tflat_builder_ss! hv
      exact ih _ (hlt (by simp +arith)) vc mb ml0 ab _ _ _ _ (checked.filterMask modMask) body
        (Nat.le_refl _) _ hfall _ _
    | if_ bt thenBody elseBody =>
      simp only [lowerSeq]; wasm_pop_all
      refine lowerResolvedIf_ss hv ctx f locs _ checked ‹_› thenBody elseBody ?_ ?_ ?_
        hafter nv nl
      · exact fun _ hk' nv' nl' => by tflat_builder_ss! hv
      · exact fun _ _ _ hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked thenBody
            (Nat.le_refl _) _ hfall
      · exact fun _ _ _ hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked elseBody
            (Nat.le_refl _) _ hfall
    | _ => contradiction

private theorem lowerFuncBodyCore_ss {lt : LegalTarget} (hv : lt.valid = true) (ctx : WLowerCtx)
    (vc mb ml0 ab f : Arg K T.i64) (locs : Tup (Arg K) (ctx.locTys.map WValTy.toTy))
    (body : List WInstr) (nv nl : Nat) :
    (toTFlat (lowerFuncBodyCore (L := KL) ctx vc mb ml0 ab f locs body) nv nl).supportsSource lt =
      true := by
  have hsig := labelSig_supportsTy_pair hv [] ctx.retTys
  have hret := wasmRetSig_supportsTy hv ctx.retTys
  simp only [toTFlat, toTBlocks, TFlat.supportsSource, TBlocks.supportsSource,
    labelSig, List.map_nil, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hsig ⊢
  refine ⟨⟨hsig, hsig, by simpa [toTFlat, TFlat.supportsSource] using hret⟩, ?_⟩
  refine lowerSeq_ss_aux hv ctx (sizeOf body) vc mb ml0 ab f locs [] _ CheckedBnd.empty body
    (Nat.le_refl _) _ (fun f' _ s' _ _ _ => ?_) _ _
  have htrap : ∀ nv' nl',
      (toTFlat (mkTrapExpr (L := KL) ctx.retTys 1#32 f') nv' nl').supportsSource lt = true :=
    fun nv' nl' => mkTrapExpr_ss hv ctx.retTys 1#32 f' nv' nl'
  wasm_pop_all; simpa [toTFlat, TFlat.supportsSource] using hret

theorem lowerFuncBody_supportsSource (m : WModule) (f : WFunc) (ft : WFuncTy)
    {lt : LegalTarget} (hv : lt.valid = true) :
    (lowerFuncBody m f ft).supportsSource lt = true := by
  simp only [Func.supportsSource, Bool.and_eq_true, lowerFuncBody]
  refine ⟨⟨⟨hv, wasmAbiParams_supportsTy hv ft⟩, wasmRetSig_supportsTy hv ft.results⟩, ?_⟩
  refine withAuxBase_ss hv _ _ _ (fun _ _ _ => ?_) _ _
  split
  · exact tflat_load_ss lt T.i64 _ (supportsTy_le64 hv (by omega)) (by decide)
      (emitLoadMemLen_ss hv _ _ (fun _ => lowerFuncBodyCore_ss hv _ _ _ _ _ _ _ f.body) _ _)
  · exact lowerFuncBodyCore_ss hv _ _ _ _ _ _ _ f.body _ _

/-- Universal supportability: every lowered function in `lowerModule m` satisfies
`fn.body.supportsSource lt` for every valid `LegalTarget` (including both `x64LegalTarget`
and `armLegalTarget`). -/
theorem lowerModule_supportsSource (m : WModule) {lt : LegalTarget} (hv : lt.valid = true) :
    ∀ fn ∈ (lowerModule m).fns, fn.body.supportsSource lt = true := fun _ hmem => by
  rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩; exact lowerFuncBody_supportsSource m f _ hv

theorem legalSig_map_toTy {lt : LegalTarget}
    (h32 : lt.legalTys T.i32 = [T.i32]) (h64 : lt.legalTys T.i64 = [T.i64]) :
    ∀ ts : List WValTy, lt.legalSig (ts.map WValTy.toTy) = ts.map WValTy.toTy
  | [] => rfl
  | .i32 :: ts => by
    simp only [List.map_cons, WValTy.toTy, LegalTarget.legalSig, h32, List.singleton_append]
    exact congrArg (T.i32 :: ·) (legalSig_map_toTy h32 h64 ts)
  | .i64 :: ts => by
    simp only [List.map_cons, WValTy.toTy, LegalTarget.legalSig, h64, List.singleton_append]
    exact congrArg (T.i64 :: ·) (legalSig_map_toTy h32 h64 ts)

/-- Every lowered function's parameter and result signatures are already legal on any target whose
`legalTys` preserves scalar `i32` and `i64` (including both `x64LegalTarget` and
`armLegalTarget`). -/
theorem lowerModule_legalSig (m : WModule) {lt : LegalTarget}
    (h32 : lt.legalTys T.i32 = [T.i32]) (h64 : lt.legalTys T.i64 = [T.i64]) :
    ∀ fn ∈ (lowerModule m).fns, lt.legalSig fn.as = fn.as ∧ lt.legalSig fn.rs = fn.rs :=
  fun _ hmem => by
    rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩
    simp only [lowerFn, wasmAbiResults, wasmRetSig, LegalTarget.legalSig, h32, h64,
      List.cons_append, List.nil_append]
    exact ⟨congrArg (T.i64 :: T.i64 :: ·) (legalSig_map_toTy h32 h64 _),
      congrArg (T.i32 :: T.i64 :: ·) (legalSig_map_toTy h32 h64 _)⟩

end SupportsSourceProofs

end LeanQbe.T.Wasm
