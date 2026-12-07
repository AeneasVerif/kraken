module

public import LeanQbe.T.Wasm.SafetyCore
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Sequence & Function-Body `wp` Proofs (`LeanQbe.T.Wasm.SafetySeq`)

Proves `wp` soundness for structured control (`lowerGroupJoin_wp`, `lowerResolvedIf_wp`,
`emitBrTable_wp`), `lowerSimpleInstr_wp`, `lowerSeq_wp_aux`, `lowerFuncBody_state_wp`, and
`lowerFuncBody_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc

private theorem emitBrIfBranch_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx)
    {hasMem : Bool} {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64}
    {R : Mem 64 → Prop} {f : Arg Val T.i64} (hf0 : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal Val))
    (labs : List (WLabel Val Cont ctx.locTys)) (checked : CheckedBnd)
    (hlabs : LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val R labs)
    (depth : Nat)
    {mc : (Arg Val .bool → Expr Val Cont (wasmRetSig ctx.retTys)) →
      Expr Val Cont (wasmRetSig ctx.retTys)}
    {mem : Mem 64}
    (hmc : ∀ k : Arg Val .bool → Expr Val Cont (wasmRetSig ctx.retTys),
      (∀ b, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X (k b) mem) →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X (mc k) mem)
    {k : WCont Val Cont ctx.locTys ctx.retTys}
    (hk : wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
      (k f locs stk1 checked) mem)
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
      (emitBrIfBranch ctx f locs stk1 labs checked depth mc k) mem := by
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) (vmCtx := vmCtx) (memBase := memBase)
    (memLen0 := memLen0) (memCap := memCap) (fuel0 := fuel0) ctx.retTys 1#32
    (Or.inr (Or.inl rfl)) hf0 hlen0 hm
  simp only [emitBrIfBranch]; wasm_pop_all
  refine hmc _ fun _ => ?_; rw [wp_jnz_]
  refine ⟨fun _ => ?_, fun _ => hk⟩; rw [wp_jump_]
  exact hlabs _ (List.mem_of_getElem? (by with_reducible assumption)) curLen _ mem
    (Nat.le_refl _) (Nat.le_refl _) hm

private theorem eqRec_cont_wp {modLocTys : List WValTy} {ts₁ ts₂ : List WValTy}
    {hasMem : Bool} {vmCtx memBase curLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    (h : ts₁ = ts₂) (J : Cont (labelSig modLocTys ts₁))
    (args : Tup Val (labelSig modLocTys ts₂))
    (m : Mem 64) (hJ : ∀ curLen' (xs : Tup Val (labelSig modLocTys ts₁)) m',
      curLen.toNat ≤ curLen'.toNat → xs.1.toNat ≤ fuel.toNat →
      WasmMemInv hasMem vmCtx memBase curLen' memCap R m' → J xs m')
    (hf : args.1.toNat ≤ fuel.toNat) (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R m) :
    (h ▸ J) args m := by subst h; exact hJ curLen args m (Nat.le_refl _) hf hm

private theorem emitBrTable_wp {Γ : Env} {X : XPost} {locTys retTys : List WValTy}
    {hasMem : Bool} {vmCtx memBase memLen0 curLen memCap fuel0 curFuel : BitVec 64}
    {R : Mem 64 → Prop} (labs : List (WLabel Val Cont locTys))
    (hlabs : LabsSafe locTys hasMem vmCtx memBase curLen memCap curFuel R labs)
    (locs : Tup (Arg Val) (locTys.map WValTy.toTy)) (f : Arg Val T.i64)
    (hf0 : f.val.toNat ≤ fuel0.toNat) (hf : f.val.toNat ≤ curFuel.toNat) (idx : Arg Val T.i32)
    (defLbl : WLabel Val Cont locTys) (hdef : defLbl ∈ labs)
    (ba : Tup (Arg Val) (defLbl.argTys.map WValTy.toTy))
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem) (i : Nat) (ts : List Nat) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitBrTable locTys retTys labs locs f idx defLbl ba i ts) mem := by
  induction ts generalizing i with
  | nil =>
    simp only [emitBrTable]; rw [wp_jump_]
    exact hlabs defLbl hdef curLen _ mem (Nat.le_refl _) hf hm
  | cons t rest ih =>
    simp only [emitBrTable]
    cases hget : labs[t]? with
    | none => exact wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf0 hlen0 hm
    | some lbl =>
      by_cases hty : lbl.argTys = defLbl.argTys
      · simp only [hty, ↓reduceDIte]; wasm_wp_let; rw [wp_jnz_]
        refine ⟨fun _ => ?_, fun _ => ih (i + 1)⟩; rw [wp_jump_]
        exact eqRec_cont_wp hty lbl.lbl
          (vals (f, tupAppend (tupMaskProject lbl.modMask locTys locs) ba)) mem
          (hlabs lbl (List.mem_of_getElem? hget)) hf hm
      · simp only [hty, ↓reduceDIte]
        exact wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf0 hlen0 hm

private theorem lowerSimpleInstr_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx)
    {hasMem hasAux : Bool} (hmem : ctx.hasMem = hasMem)
    (haux : decide (0 < ctx.auxBytes) = hasAux) (hauxLe : ctx.auxBytes ≤ 2 ^ 32)
    {vmCtx memBase memLen0 curLen memCap auxBase fuel0 : BitVec 64} {R : Mem 64 → Prop}
    (vc mb ml0 ab f : Arg Val T.i64) (hvc : vc.val = vmCtx)
    (hmb : hasMem = true → mb.val = memBase)
    (hml0 : hasMem = true → ml0.val.toNat ≤ memLen0.toNat)
    (hab : hasAux = true → ab.val = auxBase)
    (hf0 : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hcal : WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f.val
      (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R))
    (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy)) (stk : List (SVal Val))
    (labs : List (WLabel Val Cont ctx.locTys)) (checked : CheckedBnd) (rest : List WInstr)
    (hstkOrig : StkOriginOk ctx.locTys locs stk)
    (hchk : hasMem = true → CheckedInv ctx.locTys locs curLen checked)
    (hlabs : LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val
      (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) labs)
    (instr : WInstr) (k : WCont Val Cont ctx.locTys ctx.retTys)
    (hk : ∀ f' curLen' locs' stk' cb' mem', f'.val.toNat ≤ f.val.toNat →
      curLen.toNat ≤ curLen'.toNat →
      WasmStateMemInv hasMem hasAux vmCtx memBase curLen' memCap auxBase ctx.auxBytes R mem' →
      StkOriginOk ctx.locTys locs' stk' →
      (hasMem = true → CheckedInv ctx.locTys locs' curLen' cb') →
      LabsSafe ctx.locTys hasMem vmCtx memBase curLen' memCap f'.val
        (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) labs →
      WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f'.val
        (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) →
      wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen0 memCap auxBase fuel0 ctx.auxBytes
        ctx.retTys R) X (k f' locs' stk' cb') mem')
    {mem : Mem 64}
    (hm : WasmStateMemInv hasMem hasAux vmCtx memBase curLen memCap auxBase ctx.auxBytes R mem) :
    wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen0 memCap auxBase fuel0 ctx.auxBytes
      ctx.retTys R) X (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k)
      mem := by
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) (vmCtx := vmCtx) (memBase := memBase)
    (memLen0 := memLen0) (memCap := memCap) (fuel0 := fuel0) ctx.retTys 1#32
    (Or.inr (Or.inl rfl)) hf0 hlen0 hm
  have hks : ∀ {f' curLen' locs' stk' cb' m'}, f'.val.toNat ≤ f.val.toNat →
      curLen.toNat ≤ curLen'.toNat →
      WasmStateMemInv hasMem hasAux vmCtx memBase curLen' memCap auxBase ctx.auxBytes R m' →
      StkOriginOk ctx.locTys locs' stk' →
      (hasMem = true → CheckedInv ctx.locTys locs' curLen' cb') →
      wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen0 memCap auxBase fuel0 ctx.auxBytes
        ctx.retTys R) X (k f' locs' stk' cb') m' :=
    fun hf' hcur' hm' hso' hcb' => hk _ _ _ _ _ _ hf' hcur' hm' hso' hcb'
      (LabsSafe.mono hcur' hf' hlabs) (WasmCalleeEnvOk.mono_fuel hf' hcal)
  have hk0 : ∀ {locs' : Tup (Arg Val) (ctx.locTys.map WValTy.toTy)} {stk' cb'},
      StkOriginOk ctx.locTys locs' stk' → (hasMem = true → CheckedInv ctx.locTys locs' curLen cb') →
      wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen0 memCap auxBase fuel0 ctx.auxBytes
        ctx.retTys R) X (k f locs' stk' cb') mem :=
    fun hso' hcb' => hks (Nat.le_refl _) (Nat.le_refl _) hm hso' hcb'
  wasm_dispatch! instr, (first
    | (with_reducible apply emitBrIfBranch_wp <;> first
        | exact hf0 | exact hlen0 | exact hlabs
        | exact fun _ hk' => by wasm_wp_let; exact hk' _
        | exact hk0 (hstkOrig.of_pop32 (by with_reducible assumption)) hchk | exact hm)
    | (with_reducible apply emitMemSize_wp <;> first
        | exact hvc | exact hm | exact hk0 hstkOrig.cons_none hchk)
    | (with_reducible apply emitMemGrow_wp <;> first
        | exact hvc | exact hmb rfl | exact hf0 | exact hlen0 | exact hm
        | exact fun _ _ _ _ hf' hle hm' =>
            hks hf' hle hm' (hstkOrig.of_pop32 (by with_reducible assumption)).cons_none
              fun hh => (hchk hh).mono hle)
    | (with_reducible apply emitMemFill_wp <;> first
        | exact hvc | exact hmb rfl | exact hf0 | exact hlen0 | exact hm
        | exact fun _ _ hf' hm' =>
            hks hf' (Nat.le_refl _) hm'
              (StkOriginOk.of_pop32 (by with_reducible assumption)
                (StkOriginOk.of_pop32 (by with_reducible assumption)
                  (hstkOrig.of_pop32 (by with_reducible assumption)))) hchk)
    | (with_reducible apply emitMemCopy_wp <;> first
        | exact hvc | exact hmb rfl | exact hf0 | exact hlen0 | exact hm
        | exact fun _ _ hf' hm' =>
            hks hf' (Nat.le_refl _) hm'
              (StkOriginOk.of_pop32 (by with_reducible assumption)
                (StkOriginOk.of_pop32 (by with_reducible assumption)
                  (hstkOrig.of_pop32 (by with_reducible assumption)))) hchk)
    | (with_reducible apply emitMemAccess_wp <;> first
        | exact hvc | exact hmb rfl | exact Nat.le_trans (hml0 rfl) hlen0
        | exact hf0 | exact hlen0 | exact hm | exact hchk rfl
        | exact (hstkOrig.of_pop32WithOrigin (by with_reducible assumption)).1
        | exact ((hstkOrig.of_popExpectS (by with_reducible assumption)).of_pop32WithOrigin
            (by with_reducible assumption)).1
        | (intro _ cb' hba hcb'; first
            | exact wp_wasm_load_w hm _ hba fun raw => emitLoadCast_wp hf0 hlen0 hm _ _ _ raw _
                fun _ => hk0
                  ((hstkOrig.of_pop32WithOrigin (by with_reducible assumption)).2.cons_ofArg _)
                  (fun _ => hcb')
            | exact emitStoreCast_wp hf0 hlen0 hm _ _ _ _ fun memVal =>
                wp_wasm_store_w hm _ hba memVal fun _ hm' =>
                  hks (Nat.le_refl _) (Nat.le_refl _) hm'
                    ((hstkOrig.of_popExpectS (by with_reducible assumption)).of_pop32WithOrigin
                      (by with_reducible assumption)).2 (fun _ => hcb')))
    | (with_reducible apply emitUnOp_wp <;> first
        | exact hf0 | exact hlen0 | exact hm
        | exact fun _ => hk0 ((hstkOrig.of_popExpectS (by with_reducible assumption)).cons_ofArg _)
            hchk)
    | (with_reducible apply emitBinOp_wp <;> first
        | exact hf0 | exact hlen0 | exact hm
        | exact fun _ => hk0 (StkOriginOk.cons_ofArg _
            (StkOriginOk.of_popExpectS (by with_reducible assumption)
              (hstkOrig.of_popExpectS (by with_reducible assumption)))) hchk)
    | (with_reducible apply emitRelOp_wp <;>
        exact fun _ => hk0 (StkOriginOk.cons_none
          (StkOriginOk.of_popExpectS (by with_reducible assumption)
            (hstkOrig.of_popExpectS (by with_reducible assumption)))) hchk)
    | (with_reducible exact hk0 hstkOrig hchk)
    | (with_reducible exact hk0 hstkOrig.cons_none hchk)
    | (with_reducible exact hk0 hstkOrig.cons_i64 hchk)
    | (with_reducible exact hk0 (hstkOrig.sub fun _ hx => List.mem_cons_of_mem _ hx) hchk))
  case aux_load resTy arg =>
    by_cases hpos : 0 < ctx.auxBytes
    · simp only [hpos, ↓reduceIte]
      have hauxT : hasAux = true := haux.symm.trans (decide_eq_true hpos)
      subst hauxT
      wasm_pop_all
      refine emitAuxBounds_wp hauxLe ab f (hab rfl) hf0 hlen0 hm _ arg resTy.bytes
        (by cases resTy <;> decide) _ fun hbnd =>
        wp_wasm_aux_load hauxLe hm resTy hbnd fun _ =>
          hk0 ((hstkOrig.of_pop32 (by with_reducible assumption)).cons_ofArg resTy) hchk
    · simp only [hpos, ↓reduceIte]; exact htrap
  case aux_store srcTy arg =>
    by_cases hpos : 0 < ctx.auxBytes
    · simp only [hpos, ↓reduceIte]
      have hauxT : hasAux = true := haux.symm.trans (decide_eq_true hpos)
      subst hauxT
      wasm_pop_all
      have hs1 := hstkOrig.of_popExpectS (by with_reducible assumption)
      refine emitAuxBounds_wp hauxLe ab f (hab rfl) hf0 hlen0 hm _ arg srcTy.bytes
        (by cases srcTy <;> decide) _ fun hbnd =>
        wp_wasm_aux_store hauxLe hm srcTy hbnd _ fun _ hm' =>
          hks (Nat.le_refl _) (Nat.le_refl _) hm' (hs1.of_pop32 (by with_reducible assumption)) hchk
    · simp only [hpos, ↓reduceIte]; exact htrap
  case global_get idx =>
    wasm_pop_all
    cases ‹WGlobalDecl›; cases ‹WValTy› <;>
      first | exact hk0 hstkOrig.cons_none hchk | exact hk0 hstkOrig.cons_i64 hchk
  case wrap_i64 =>
    wasm_pop_all; wasm_wp_let
    exact hk0 (hstkOrig.of_pop64 (by with_reducible assumption)).cons_none hchk
  case extend_i32_s | extend_i32_u =>
    wasm_pop_all; wasm_wp_let
    exact hk0 (hstkOrig.of_pop32 (by with_reducible assumption)).cons_i64 hchk
  case call fnIdx =>
    wasm_pop_all
    have hs1 := hstkOrig.of_popArgsAux _ (by with_reducible assumption)
    wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => wp_mkTrapExpr ctx.retTys 2#32 (Or.inr (Or.inr rfl)) hf0 hlen0 hm,
      fun hz => ?_⟩
    have hlt := bv64_sub_one_lt (decide_eq_false_iff_not.mp hz); wasm_wp_let; rw [wp_call_]
    refine ⟨WasmStatePost hasMem hasAux vmCtx memBase curLen memCap auxBase (f.val - 1#64)
        ctx.auxBytes _ R,
      fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ h => False.elim h⟩
    · rw [vals_wasmAbi, hvc]
      exact hcal _ _ _ (by with_reducible assumption) (by with_reducible assumption)
        curLen _ (vals _) mem hlt hm
    · intro r m' ⟨hst, hrf, curLen', hcurLe, hm'⟩; wasm_wp_let; rw [wp_jnz_]
      have hle := Nat.le_trans hrf (Nat.le_of_lt hlt)
      exact ⟨fun _ => hks hle hcurLe hm' (hs1.pushArgsAux _ _) (fun hh => (hchk hh).mono hcurLe),
        fun _ => wp_mkStatusTrapExpr ctx.retTys (status := .var r.1) hst
          (Nat.le_trans hle hf0) (Nat.le_trans hlen0 hcurLe) hm'⟩
  case select =>
    wasm_pop_all
    have hr := hstkOrig.of_pop32 (by with_reducible assumption)
    have hr3 := hr.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    cases ‹SVal Val› <;> cases ‹SVal Val› <;> simp only [emitSelect, emitSelectFlag] <;> first
      | exact htrap
      | ((repeat' wasm_wp_let); exact hk0 hr3.cons_none hchk)
      | ((repeat' wasm_wp_let); exact hk0 hr3.cons_i64 hchk)
  case local_get idx =>
    wasm_pop_all
    have hvOk := getLocalWithOrigin_val_ok ctx.locTys locs idx idx (by with_reducible assumption)
    refine hk0 (fun w hw => ?_) hchk
    rcases List.mem_cons.mp hw with rfl | hw
    · cases w with
      | i32 a o =>
        cases o with | none => exact trivial | some j => rcases hvOk with ⟨rfl, hval⟩; exact hval
      | i64 _ => exact trivial
    · exact hstkOrig w hw
  case local_set idx =>
    wasm_pop_all
    have hr := hstkOrig.sub fun _ hx => List.mem_cons_of_mem _ hx
    exact hk0 (hr.clearStkOrigin (by with_reducible assumption))
      (fun hh => CheckedInv.copyOnSet (by with_reducible assumption)
        (fun a p (hp : ‹SVal Val› = SVal.i32 a (some p)) => by
          have hv := hstkOrig ‹SVal Val› List.mem_cons_self
          rw [hp] at hv; exact hv)
        (hchk hh))
  case local_tee idx =>
    wasm_pop_all
    have hr := (hstkOrig.sub fun _ hx => List.mem_cons_of_mem _ hx).clearStkOrigin
      (by with_reducible assumption)
    refine hk0 (fun w hw => ?_) (fun hh => CheckedInv.copyOnSet (by with_reducible assumption)
      (fun a p (hp : ‹SVal Val› = SVal.i32 a (some p)) => by
        have hv := hstkOrig ‹SVal Val› List.mem_cons_self
        rw [hp] at hv; exact hv)
      (hchk hh))
    rcases List.mem_cons.mp hw with rfl | hw
    · cases ‹SVal Val› with
      | i32 a orig =>
        exact setLocal_getLocalVal32_self ctx.locTys locs _ idx a orig
          (by with_reducible assumption)
      | i64 _ => exact trivial
    · exact hr w hw
  case eqz w =>
    cases w <;> cases stk with | nil => exact htrap | cons x r =>
    have hr := hstkOrig.sub fun _ hx => List.mem_cons_of_mem _ hx
    cases x <;> first | exact htrap | exact emitEqz_wp _ _ _ fun _ => hk0 hr.cons_none hchk

private theorem lowerGroupJoin_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx) (ft : WFuncTy)
    (modMask : List Bool) (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy))
    {hasMem : Bool} {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop}
    {f : Arg Val T.i64} (hf0 : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (labs : List (WLabel Val Cont ctx.locTys)) (sa : List (SVal Val)) (checked : CheckedBnd)
    (hsaOrig : StkOriginOk ctx.locTys locs sa)
    (hchk : hasMem = true → CheckedInv ctx.locTys locs curLen checked)
    (hlabs : LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val R labs)
    (hcal : WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f.val R)
    (body : WLabel Val Cont ctx.locTys → WCont Val Cont ctx.locTys ctx.retTys →
      Expr Val Cont (wasmRetSig ctx.retTys))
    (after : WCont Val Cont ctx.locTys ctx.retTys) {mem : Mem 64}
    (hafter : ∀ curLen' (f' : Arg Val T.i64) locs' stk' cb' m', curLen.toNat ≤ curLen'.toNat →
      f'.val.toNat ≤ f.val.toNat → WasmMemInv hasMem vmCtx memBase curLen' memCap R m' →
      StkOriginOk ctx.locTys locs' stk' →
      (hasMem = true → CheckedInv ctx.locTys locs' curLen' cb') →
      LabsSafe ctx.locTys hasMem vmCtx memBase curLen' memCap f'.val R labs →
      WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f'.val R →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
        (after f' locs' stk' cb') m')
    (hbody : ∀ lbl' fall,
      LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val R (lbl' :: labs) →
      (∀ f' curLen' locs' stk' cb' m', f'.val.toNat ≤ f.val.toNat → curLen.toNat ≤ curLen'.toNat →
        WasmMemInv hasMem vmCtx memBase curLen' memCap R m' →
        wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
          (fall f' locs' stk' cb') m') →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
        (body lbl' fall) mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
      (lowerGroupJoin ctx ft modMask locs sa checked body after) mem := by
  simp only [lowerGroupJoin]; rw [wp_group_]; intro Js hcl; rw [closed_cons_] at hcl
  have hJoin : ∀ curLen' (xs : Tup Val (labelSig (maskedLocTys modMask ctx.locTys) ft.results)) m',
      curLen.toNat ≤ curLen'.toNat → xs.1.toNat ≤ f.val.toNat →
      WasmMemInv hasMem vmCtx memBase curLen' memCap R m' → Js.1 xs m' :=
    fun _ xs _ hcur hxs hm' => hcl.1 _ _ (hafter _ (.var _) _ _ _ _ hcur hxs hm'
      ((hsaOrig.clearStkOriginMask modMask _).pushArgsAux ft.results _)
      (fun hh => ((hchk hh).mono hcur).filterMask modMask _)
      (LabsSafe.mono hcur hxs hlabs) (WasmCalleeEnvOk.mono_fuel hxs hcal))
  refine hbody ⟨ft.results, modMask, Js.1⟩ _ (fun _ hl _ _ _ hcur hxs hm' => by
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hJoin _ _ _ hcur hxs hm'
    · exact hlabs _ hl _ _ _ hcur hxs hm') ?_
  intro _ _ _ _ _ _ hf' hcur' hm'
  cases popArgsAux ft.results _ with
  | none =>
    dsimp only; exact wp_mkTrapExpr ctx.retTys 1#32 (Or.inr (Or.inl rfl)) (Nat.le_trans hf' hf0)
      (Nat.le_trans hlen0 hcur') hm'
  | some p' => rcases p' with ⟨ra, _⟩; dsimp only; rw [wp_jump_]; exact hJoin _ _ _ hcur' hf' hm'

private theorem lowerResolvedIf_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx)
    {hasMem : Bool} {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64}
    {R : Mem 64 → Prop} {f : Arg Val T.i64} (hf0 : f.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal Val))
    (labs : List (WLabel Val Cont ctx.locTys)) (checked : CheckedBnd)
    (hstk1Orig : StkOriginOk ctx.locTys locs stk1)
    (hchk : hasMem = true → CheckedInv ctx.locTys locs curLen checked)
    (hlabs : LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val R labs)
    (hcal : WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f.val R)
    (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc : (Arg Val .bool → Expr Val Cont (wasmRetSig ctx.retTys)) →
      Expr Val Cont (wasmRetSig ctx.retTys)}
    {mem : Mem 64}
    (hmc : ∀ k : Arg Val .bool → Expr Val Cont (wasmRetSig ctx.retTys),
      (∀ b, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X (k b) mem) →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X (mc k) mem)
    {bt be : WLabel Val Cont ctx.locTys → List (SVal Val) →
      WCont Val Cont ctx.locTys ctx.retTys → Expr Val Cont (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl' initStk fall,
      StkOriginOk ctx.locTys locs initStk →
      LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val R (lbl' :: labs) →
      (∀ f' curLen' locs' stk' cb' m', f'.val.toNat ≤ f.val.toNat → curLen.toNat ≤ curLen'.toNat →
        WasmMemInv hasMem vmCtx memBase curLen' memCap R m' →
        wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
          (fall f' locs' stk' cb') m') →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
        (bt lbl' initStk fall) mem)
    (hbe : ∀ lbl' initStk fall,
      StkOriginOk ctx.locTys locs initStk →
      LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val R (lbl' :: labs) →
      (∀ f' curLen' locs' stk' cb' m', f'.val.toNat ≤ f.val.toNat → curLen.toNat ≤ curLen'.toNat →
        WasmMemInv hasMem vmCtx memBase curLen' memCap R m' →
        wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
          (fall f' locs' stk' cb') m') →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
        (be lbl' initStk fall) mem)
    {after : WCont Val Cont ctx.locTys ctx.retTys}
    (hafter : ∀ curLen' (f' : Arg Val T.i64) locs' stk' cb' m', curLen.toNat ≤ curLen'.toNat →
      f'.val.toNat ≤ f.val.toNat → WasmMemInv hasMem vmCtx memBase curLen' memCap R m' →
      StkOriginOk ctx.locTys locs' stk' →
      (hasMem = true → CheckedInv ctx.locTys locs' curLen' cb') →
      LabsSafe ctx.locTys hasMem vmCtx memBase curLen' memCap f'.val R labs →
      WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f'.val R →
      wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
        (after f' locs' stk' cb') m')
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
      (lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt be after) mem := by
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) (vmCtx := vmCtx) (memBase := memBase)
    (memLen0 := memLen0) (memCap := memCap) (fuel0 := fuel0) ctx.retTys 1#32
    (Or.inr (Or.inl rfl)) hf0 hlen0 hm
  simp only [lowerResolvedIf]
  cases hp : popArgsAux ft.params stk1 with | none => exact htrap | some p =>
  rcases p with ⟨ia, sa⟩; dsimp only
  refine lowerGroupJoin_wp ctx ft _ locs hf0 hlen0 labs sa checked
    (hstk1Orig.of_popArgsAux ft.params hp) hchk hlabs hcal _ _ hafter
    fun lbl' fall hlabs' hfall => hmc _ fun _ => by
      rw [wp_jnz_]
      have hinit : StkOriginOk ctx.locTys locs (pushArgsAux ft.params ia []) :=
        StkOriginOk.pushArgsAux ft.params ia StkOriginOk.nil
      exact ⟨fun _ => hbt lbl' _ fall hinit hlabs' hfall,
        fun _ => hbe lbl' _ fall hinit hlabs' hfall⟩

/-- Universal WP theorem for `lowerSeq`: arbitrary instruction sequences preserve host frame `R`,
respect fuel bounds, grow memory monotonically (`curLen ≤ curLen'`), and never trap outside
`{1#32, 2#32}`. -/
theorem lowerSeq_wp_aux {Γ : Env} {X : XPost} (ctx : WLowerCtx) {hasMem hasAux : Bool}
    (hmem : ctx.hasMem = hasMem) (haux : decide (0 < ctx.auxBytes) = hasAux)
    (hauxLe : ctx.auxBytes ≤ 2 ^ 32) {vmCtx memBase memLen0 memCap auxBase fuel0 : BitVec 64}
    {R : Mem 64 → Prop} (vc mb ml0 ab : Arg Val T.i64) (hvc : vc.val = vmCtx)
    (hmb : hasMem = true → mb.val = memBase)
    (hml0 : hasMem = true → ml0.val.toNat ≤ memLen0.toNat)
    (hab : hasAux = true → ab.val = auxBase) :
    ∀ (sz : Nat) (curLen : BitVec 64) (f : Arg Val T.i64),
      f.val.toNat ≤ fuel0.toNat → memLen0.toNat ≤ curLen.toNat →
      WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f.val
        (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) →
      ∀ (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy)) (stk : List (SVal Val))
        (labs : List (WLabel Val Cont ctx.locTys)) (checked : CheckedBnd),
        StkOriginOk ctx.locTys locs stk →
        (hasMem = true → CheckedInv ctx.locTys locs curLen checked) →
        LabsSafe ctx.locTys hasMem vmCtx memBase curLen memCap f.val
          (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) labs →
        ∀ (instrs : List WInstr), sizeOf instrs ≤ sz →
          ∀ (k : WCont Val Cont ctx.locTys ctx.retTys),
            (∀ f' curLen' locs' stk' cb' mem', f'.val.toNat ≤ f.val.toNat →
              curLen.toNat ≤ curLen'.toNat →
              WasmStateMemInv hasMem hasAux vmCtx memBase curLen' memCap auxBase ctx.auxBytes R
                mem' →
              StkOriginOk ctx.locTys locs' stk' →
              (hasMem = true → CheckedInv ctx.locTys locs' curLen' cb') →
              LabsSafe ctx.locTys hasMem vmCtx memBase curLen' memCap f'.val
                (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) labs →
              WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap f'.val
                (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) →
              wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen0 memCap auxBase fuel0
                ctx.auxBytes ctx.retTys R) X (k f' locs' stk' cb') mem') →
            ∀ {mem : Mem 64},
              WasmStateMemInv hasMem hasAux vmCtx memBase curLen memCap auxBase ctx.auxBytes R
                mem →
              wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen0 memCap auxBase fuel0
                ctx.auxBytes ctx.retTys R) X
                (lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k) mem := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro curLen f hf0 hlen0 hcal locs stk labs checked hstkOrig hchk hlabs instrs hsz k hk mem hm
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) (vmCtx := vmCtx) (memBase := memBase)
    (memLen0 := memLen0) (memCap := memCap) (fuel0 := fuel0) ctx.retTys 1#32
    (Or.inr (Or.inl rfl)) hf0 hlen0 hm
  cases instrs with
  | nil =>
    simp only [lowerSeq]
    exact hk f curLen locs stk checked mem (Nat.le_refl _) (Nat.le_refl _) hm hstkOrig hchk
      hlabs hcal
  | cons i rest =>
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    let hafter := fun curLen' (f' : Arg Val T.i64) l' s' cb' (m' : Mem 64) hcur hf'
        (hm' : WasmStateMemInv hasMem hasAux vmCtx memBase curLen' memCap auxBase ctx.auxBytes R
          m') hso' hcb' hl' hc' =>
      ih _ (hlt (by simp +arith)) curLen' f' (Nat.le_trans hf' hf0) (Nat.le_trans hlen0 hcur) hc'
        l' s' labs cb' hso' hcb' hl' rest (Nat.le_refl _) k
        (fun _ _ _ _ _ _ hf'' hcur'' hm'' hso'' hcb'' hl'' hc'' =>
          hk _ _ _ _ _ _ (Nat.le_trans hf'' hf') (Nat.le_trans hcur hcur'') hm'' hso'' hcb''
            hl'' hc'')
        (mem := m') hm'
    cases hc : isCtrlInstr i
    case false =>
      rw [lowerSeq_simple_step (hi := hc)]; dsimp only
      have hfb (j : WInstr) :=
        lowerSimpleInstr_wp ctx hmem haux hauxLe vc mb ml0 ab f hvc hmb hml0 hab hf0 hlen0 hcal
          locs stk labs checked rest hstkOrig hchk hlabs j _
          (fun f' curLen' locs' stk' cb' m' hf' hcur' hm' hso' hcb' hl' hc' =>
            hafter curLen' f' locs' stk' cb' m' hcur' hf' hm' hso' hcb' hl' hc') hm
      wasm_seq_fused! hfb, rest, rest', (
        let hafter' := fun curLen' (f' : Arg Val T.i64) l' s' cb' (m' : Mem 64) hcur hf'
            (hm' : WasmStateMemInv hasMem hasAux vmCtx memBase curLen' memCap auxBase
              ctx.auxBytes R m') hso' hcb' hl' hc' =>
          ih _ (hlt (by simp +arith)) curLen' f' (Nat.le_trans hf' hf0) (Nat.le_trans hlen0 hcur)
            hc' l' s' labs cb' hso' hcb' hl' rest' (Nat.le_refl _) k
            (fun _ _ _ _ _ _ hf'' hcur'' hm'' hso'' hcb'' hl'' hc'' =>
              hk _ _ _ _ _ _ (Nat.le_trans hf'' hf') (Nat.le_trans hcur hcur'') hm'' hso''
                hcb'' hl'' hc'')
            (mem := m') hm'
        refine orCmpFlag_wp htrap stk _ ?_ (hfb _)
        intro b s1 hsub
        first
        | (with_reducible apply emitBrIfBranch_wp <;> first
            | exact hf0 | exact hlen0 | exact hlabs | exact fun _ hk' => hk' b
            | exact hafter' curLen f locs s1 checked mem (Nat.le_refl _) (Nat.le_refl _) hm
                (hstkOrig.sub hsub) hchk hlabs hcal
            | exact hm)
        | (have hs1 := hstkOrig.sub hsub
           wasm_pop_all
           have hr3 := hs1.sub fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
           cases ‹SVal Val› <;> cases ‹SVal Val› <;> simp only [emitSelectFlag] <;> first
             | exact htrap
             | ((repeat' wasm_wp_let)
                exact hafter' curLen f locs _ checked mem (Nat.le_refl _) (Nat.le_refl _) hm
                  hr3.cons_none hchk hlabs hcal)
             | ((repeat' wasm_wp_let)
                exact hafter' curLen f locs _ checked mem (Nat.le_refl _) (Nat.le_refl _) hm
                  hr3.cons_i64 hchk hlabs hcal))
        | (wasm_pop_all
           refine lowerResolvedIf_wp ctx hf0 hlen0 locs s1 labs checked (hstkOrig.sub hsub) hchk
             hlabs hcal ‹_› _ _ (fun _ hk' => hk' b) ?_ ?_ hafter' hm
           · exact fun lbl' _ fall hinit hlabs' hfall =>
               ih _ (hlt (by simp +arith)) curLen f hf0 hlen0 hcal locs _
                 (lbl' :: labs) checked hinit hchk hlabs' _ (Nat.le_refl _) fall
                 (fun _ _ _ _ _ _ hf' hcur' hm' _ _ _ _ => hfall _ _ _ _ _ _ hf' hcur' hm') hm
           · exact fun lbl' _ fall hinit hlabs' hfall =>
               ih _ (hlt (by simp +arith)) curLen f hf0 hlen0 hcal locs _
                 (lbl' :: labs) checked hinit hchk hlabs' _ (Nat.le_refl _) fall
                 (fun _ _ _ _ _ _ hf' hcur' hm' _ _ _ _ => hfall _ _ _ _ _ _ hf' hcur' hm') hm))
    cases i with
    | unreachable => simp only [lowerSeq]; exact htrap
    | br depth =>
      simp only [lowerSeq]; wasm_pop_all; rw [wp_jump_]
      exact hlabs _ (List.mem_of_getElem? (by with_reducible assumption)) curLen _ mem
        (Nat.le_refl _) (Nat.le_refl _) hm
    | br_table targets defTarget =>
      simp only [lowerSeq]; wasm_pop_all
      exact emitBrTable_wp labs hlabs locs f hf0 (Nat.le_refl _) _ _
        (List.mem_of_getElem? (by with_reducible assumption)) _ hlen0 hm 0 targets
    | return_ =>
      simp only [lowerSeq]; wasm_pop_all; rw [wp_ret_]
      exact ⟨Or.inl rfl, hf0, curLen, hlen0, hm⟩
    | block bt body =>
      simp only [lowerSeq]; wasm_pop_all
      exact lowerGroupJoin_wp ctx ‹_› (writtenLocals ctx.locTys.length body) locs hf0 hlen0 labs _
        checked (hstkOrig.of_popArgsAux _ (by with_reducible assumption)) hchk hlabs hcal _ _
        hafter fun lbl' fall hlabs' hfall => ih _ (hlt (by simp +arith)) curLen f hf0 hlen0 hcal
          locs _ (lbl' :: labs) checked (StkOriginOk.pushArgsAux _ _ StkOriginOk.nil) hchk
          hlabs' body (Nat.le_refl _) fall
          (fun _ _ _ _ _ _ hf' hcur' hm' _ _ _ _ => hfall _ _ _ _ _ _ hf' hcur' hm') hm
    | loop bt body =>
      simp only [lowerSeq]; wasm_pop_all
      let modMask := writtenLocals ctx.locTys.length body
      let modLocTys := maskedLocTys modMask ctx.locTys
      refine lowerGroupJoin_wp ctx ‹_› modMask locs hf0 hlen0 labs _ checked
        (hstkOrig.of_popArgsAux _ (by with_reducible assumption)) hchk hlabs hcal _ _ hafter
        fun _ fall _ hfall => ?_
      rw [wp_group_]; intro JsHdr hclHdr; rw [closed_cons_] at hclHdr
      have hHdr : ∀ (n : Nat) curLen' (xs : Tup Val (labelSig modLocTys _)) m',
          curLen.toNat ≤ curLen'.toNat → xs.1.toNat = n → n ≤ f.val.toNat →
          WasmStateMemInv hasMem hasAux vmCtx memBase curLen' memCap auxBase ctx.auxBytes R m' →
          JsHdr.1 xs m' := by
        intro n; induction n using Nat.strongRecOn with | _ n ihn =>
        intro curLen' xs m' hcur' hxn hnf hm'
        apply hclHdr.1 xs m'; wasm_wp_let; rw [wp_jnz_]
        refine ⟨fun _ => wp_mkTrapExpr ctx.retTys 2#32 (Or.inr (Or.inr rfl))
          (Nat.le_trans (hxn.symm ▸ hnf) hf0) (Nat.le_trans hlen0 hcur') hm', fun hz => ?_⟩
        have hSubLt := bv64_sub_one_lt (decide_eq_false_iff_not.mp hz)
        have hnextLe : (xs.1 - 1#64).toNat ≤ f.val.toNat := by omega
        wasm_wp_let; let fNext : Arg Val T.i64 := .var (xs.1 - 1#64)
        let lbl' : WLabel Val Cont ctx.locTys := ⟨_, modMask, JsHdr.1⟩
        have hlabs' : LabsSafe ctx.locTys hasMem vmCtx memBase curLen' memCap fNext.val
            (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R) (lbl' :: labs) :=
          fun _ hl _ _ _ hcur'' hys hm'' => by
          rcases List.mem_cons.mp hl with rfl | hl
          · have hlt' : _ < n := Nat.lt_of_le_of_lt hys (hxn ▸ hSubLt)
            exact ihn _ hlt' _ _ _ (Nat.le_trans hcur' hcur'') rfl
              (Nat.le_trans (Nat.le_of_lt hlt') hnf) hm''
          · exact hlabs _ hl _ _ _ (Nat.le_trans hcur' hcur'') (Nat.le_trans hys hnextLe) hm''
        exact ih _ (hlt (by simp +arith)) curLen' fNext (Nat.le_trans hnextLe hf0)
          (Nat.le_trans hlen0 hcur') (WasmCalleeEnvOk.mono_fuel hnextLe hcal) _ _
          (lbl' :: labs) (checked.filterMask modMask)
          (StkOriginOk.pushArgsAux _ _ StkOriginOk.nil)
          (fun hh => ((hchk hh).mono hcur').filterMask modMask _)
          hlabs' body (Nat.le_refl _) fall
          (fun _ _ _ _ _ _ hf' hcur'' hm'' _ _ _ _ =>
            hfall _ _ _ _ _ _ (Nat.le_trans hf' hnextLe) (Nat.le_trans hcur' hcur'') hm'') hm'
      rw [wp_jump_]
      exact hHdr f.val.toNat curLen (vals (f, tupAppend (tupMaskProject modMask ctx.locTys locs) _))
        mem (Nat.le_refl _) rfl (Nat.le_refl _) hm
    | if_ bt thenBody elseBody =>
      simp only [lowerSeq]; wasm_pop_all
      refine lowerResolvedIf_wp ctx hf0 hlen0 locs _ labs checked
        (hstkOrig.of_pop32 (by with_reducible assumption)) hchk hlabs hcal ‹_› thenBody elseBody
        ?_ ?_ ?_ hafter hm
      · exact fun _ hk' => by wasm_wp_let; exact hk' _
      · exact fun lbl' _ fall hinit hlabs' hfall =>
          ih _ (hlt (by simp +arith)) curLen f hf0 hlen0 hcal locs _
            (lbl' :: labs) checked hinit hchk hlabs' thenBody (Nat.le_refl _) fall
            (fun _ _ _ _ _ _ hf' hcur' hm' _ _ _ _ => hfall _ _ _ _ _ _ hf' hcur' hm') hm
      · exact fun lbl' _ fall hinit hlabs' hfall =>
          ih _ (hlt (by simp +arith)) curLen f hf0 hlen0 hcal locs _
            (lbl' :: labs) checked hinit hchk hlabs' elseBody (Nat.le_refl _) fall
            (fun _ _ _ _ _ _ hf' hcur' hm' _ _ _ _ => hfall _ _ _ _ _ _ hf' hcur' hm') hm
    | _ => contradiction

/-! ## Function & Module Soundness (`Func.wp`, `ModuleSccOk`, `Env.semScc`, `ModuleOk`) -/

private theorem lowerFuncBodyCore_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx)
    {hasMem hasAux : Bool} (hmem : ctx.hasMem = hasMem)
    (haux : decide (0 < ctx.auxBytes) = hasAux) (hauxLe : ctx.auxBytes ≤ 2 ^ 32)
    {vmCtx memBase memLen memCap auxBase fuel : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (mb ml0 ab : Arg Val T.i64) (hmb : hasMem = true → mb.val = memBase)
    (hml0 : hasMem = true → ml0.val.toNat ≤ memLen.toNat)
    (hab : hasAux = true → ab.val = auxBase)
    (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy)) (body : List WInstr)
    (hm : WasmStateMemInv hasMem hasAux vmCtx memBase memLen memCap auxBase ctx.auxBytes R mem)
    (hcal : WasmCalleeEnvOk Γ ctx.funcs ctx.types hasMem vmCtx memBase memCap fuel
      (wasmStateFrame hasAux vmCtx auxBase ctx.auxBytes R)) :
    wp Γ (WasmStatePost hasMem hasAux vmCtx memBase memLen memCap auxBase fuel ctx.auxBytes
      ctx.retTys R) X (lowerFuncBodyCore ctx (.var vmCtx) mb ml0 ab (.var fuel) locs body)
      mem := by
  simp only [lowerFuncBodyCore]; rw [wp_group_]; intro Js hcl; rw [closed_cons_] at hcl
  refine lowerSeq_wp_aux ctx hmem haux hauxLe (.var vmCtx) mb ml0 ab rfl hmb hml0 hab
    (sizeOf body) memLen (.var fuel) (Nat.le_refl _) (Nat.le_refl _) hcal locs []
    [⟨ctx.retTys, [], Js.1⟩] CheckedBnd.empty StkOriginOk.nil (fun _ => CheckedInv.empty)
    (fun _ hl _ _ _ hlen' hr hm' => by
      rcases List.mem_singleton.mp hl with rfl
      exact hcl.1 _ _ (by rw [wp_ret_]; exact ⟨Or.inl rfl, hr, _, hlen', hm'⟩))
    body (Nat.le_refl _) _ (fun _ _ _ stk' _ m' hf' hcur' hm' _ _ _ _ => by
      cases popArgsAux ctx.retTys stk' with
      | none => exact wp_mkTrapExpr ctx.retTys 1#32 (Or.inr (Or.inl rfl)) hf' hcur' hm'
      | some p =>
        rcases p with ⟨ra, _⟩; dsimp only; rw [wp_ret_]; exact ⟨Or.inl rfl, hf', _, hcur', hm'⟩)
    hm

/-- Universal state-general function-level safety theorem: ANY lowered Wasm function body
satisfies `WasmStatePost` and preserves arbitrary host memory `R` (plus isolated auxiliary buffer
when `m.auxBytes > 0`) under `WasmCalleeEnvOk`. -/
theorem lowerFuncBody_state_wp {Γ : Env} {X : XPost} (m : WModule) (f : WFunc) (ft : WFuncTy)
    (hauxLe : m.auxBytes ≤ 2 ^ 32) {xs : Tup Val (wasmAbiParams ft)}
    {memBase memLen memCap auxBase : BitVec 64} {mem : Mem 64} {R : Mem 64 → Prop}
    (hm : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) xs.1 memBase memLen memCap
      auxBase m.auxBytes R mem)
    (hcal : WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1
      (wasmStateFrame (decide (0 < m.auxBytes)) xs.1 auxBase m.auxBytes R)) :
    Func.wp Γ (lowerFuncBody m f ft) xs mem
      (WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) xs.1 memBase memLen memCap auxBase
        xs.2.1 m.auxBytes ft.results R) X := by
  simp only [Func.wp, lowerFuncBody]
  refine withAuxBase_wp (WLowerCtx.mk m.types m.funcs m.memory.isSome _ m.globals
      (ft.params ++ f.locals) ft.results m.auxBytes)
    (.var xs.1) rfl hm _ fun ab hab => ?_
  have hab' : decide (0 < m.auxBytes) = true → ab.val = auxBase :=
    fun h => hab (of_decide_eq_true h)
  split
  · rename_i hmem
    have hm' : WasmStateMemInv true (decide (0 < m.auxBytes)) xs.1 memBase memLen memCap auxBase
        m.auxBytes R mem := hmem ▸ hm
    rw [wp_load_]
    refine ⟨memBase, loadVal_cell64 hm'.focus_base, ?_⟩
    exact emitLoadMemLen_wp (.var xs.1) rfl hm' _
      (lowerFuncBodyCore_wp _ rfl rfl hauxLe (.var memBase) (.var memLen) ab (fun _ => rfl)
        (fun _ => Nat.le_refl _) hab' _ f.body hm hcal)
  · rename_i hmem
    exact lowerFuncBodyCore_wp _ rfl rfl hauxLe (.imm 0#64) (.imm 0#64) ab (fun h => absurd h hmem)
      (fun h => absurd h hmem) hab' _ f.body hm hcal

/-- Universal function-level safety theorem (`auxBytes = 0`): ANY lowered Wasm function body
without auxiliary runtime buffer satisfies `WasmPost` and preserves arbitrary host memory `R` under
`WasmCalleeEnvOk`. -/
theorem lowerFuncBody_wp {Γ : Env} {X : XPost} (m : WModule) (f : WFunc) (ft : WFuncTy)
    (haux : m.auxBytes = 0) {xs : Tup Val (wasmAbiParams ft)}
    {memBase memLen memCap : BitVec 64} {mem : Mem 64} {R : Mem 64 → Prop}
    (hm : WasmMemInv m.memory.isSome xs.1 memBase memLen memCap R mem)
    (hcal : WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1 R) :
    Func.wp Γ (lowerFuncBody m f ft) xs mem
      (WasmPost m.memory.isSome xs.1 memBase memLen memCap xs.2.1 ft.results R) X := by
  have hdec : decide (0 < m.auxBytes) = false := by simp [haux]
  have hle : m.auxBytes ≤ 2 ^ 32 := by rw [haux]; decide
  have hm' : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) xs.1 memBase memLen memCap
      0#64 m.auxBytes R mem := by simpa [hdec, WasmStateMemInv, wasmStateFrame] using hm
  have hcal' : WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1
      (wasmStateFrame (decide (0 < m.auxBytes)) xs.1 0#64 m.auxBytes R) := by
    simpa [hdec, wasmStateFrame] using hcal
  simpa [hdec, WasmStatePost, wasmStateFrame] using lowerFuncBody_state_wp m f ft hle hm' hcal'

end LeanQbe.T.Wasm
