module

public import LeanQbe.T.Wasm.BulkSafety
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Universal WebAssembly Sandbox Memory Safety (`WasmSandboxInv`)

Proves universal total-correctness memory safety and host-frame preservation for ANY WebAssembly
module lowered via `LeanQbe.T.Wasm.lowerModule`:

* `WasmMemInv` & `WasmPost` (exported from `LeanQbe.T.Wasm.Contract`): separates guest VM context
  `vmCtx ↦ [memBase, memLen, memCap]` and pre-allocated guest backing `region memBase memCap.toNat`
  from arbitrary host memory frame `R : Mem 64 → Prop`, while guaranteeing monotone growth
  (`memLen ≤ memLen'`), monotone fuel (`remFuel ≤ fuel`), and status `{0#32, 1#32, 2#32}`.
* `lowerFuncBody_wp`: universal `Func.wp` theorem covering every instruction (SFI bounds-checked
  8/16/32/64-bit loads/stores, `memory.size`, `memory.grow`, `memory.fill`, `memory.copy`,
  division/remainder trap guards, SWAR popcnt, structured control, and fuel-bounded `call`).
* `lowerModule_moduleSccOk` & `lowerModule_semScc`: universal `ModuleSccOk` and `Env.semScc`
  soundness for arbitrary validated Wasm modules (`validateModule m = true`), including recursive
  and mutually recursive Wasm guests.
* `lowerModule_moduleOk` & `wasm_preserves_host_mem`: acyclic `ModuleOk` wrapper and host-memory
  preservation corollary.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc

/-! ## Instruction & Structured Control WP Lemmas -/


private theorem emitPopcntCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (n : Nat) (m1 m2 m4 mul sh : BitVec n) (x : Arg Val (.bits n))
    (k : Arg Val (.bits n) → Expr Val Cont rs) (hk : ∀ y, wp Γ Q X (k y) m) :
    wp Γ Q X (emitPopcntCore n m1 m2 m4 mul sh x k) m := by
  simp only [emitPopcntCore]
  repeat' (rw [wp_let_]; simp only [Op.wp, OpCode.wp, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte])
  exact hk _

private theorem emitPopcnt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (x : Arg Val w.toTy) (k : Arg Val w.toTy → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitPopcnt w x k) m := by
  cases w <;> exact emitPopcntCore_wp _ _ _ _ _ _ x k hk

private theorem emitUnOp_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    {fuel : Arg Val T.i64} (hf : fuel.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem)
    (w : WValTy) (op : WUnOp) (x : Arg Val w.toTy)
    (k : Arg Val w.toTy → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ y, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X (k y) mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitUnOp retTys fuel w op x k) mem := by
  cases w <;> cases op <;> simp only [emitUnOp] <;> first
  | exact emitPopcnt_wp _ x k hk
  | exact wp_mkTrapExpr retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm
  | ((repeat' wasm_wp_let); exact hk _)

private theorem sdivDefined_of_guards {n : Nat} {a b minConst neg1Const : BitVec n}
    (hiMin : BitVec.intMin n = minConst) (hiAll : BitVec.allOnes n = neg1Const)
    (hz : decide (b = 0#n) = false)
    (hov : (decide (a = minConst) && decide (b = neg1Const)) = false) :
    sdivDefined a b = true := by
  simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  simp only [decide_eq_false_iff_not, Bool.and_eq_false_iff] at hz hov
  rw [hiMin, hiAll]; exact ⟨by simpa using hz, hov⟩

private theorem emitDivRemCore_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    {fuel : Arg Val T.i64} (hf : fuel.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem)
    (n : Nat) (minC neg1C : BitVec n) (signed trapOvf : Bool)
    (code : OpCode [.bits n, .bits n] [.bits n])
    (hcode : ∀ (x y : BitVec n) (Q' : Tup Val [.bits n] → Prop), decide (y = 0#n) = false →
      (signed = true → (decide (x = minC) && decide (y = neg1C)) = false) →
      (∀ r, Q' (r, ())) → OpCode.wp code (x, y, ()) Q')
    (a b : Arg Val (.bits n)) (k : Arg Val (.bits n) → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ y, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X (k y) mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitDivRemCore retTys fuel n minC neg1C signed trapOvf code a b k) mem := by
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm
  simp only [emitDivRemCore]; wasm_wp_let; rw [wp_jnz_]
  refine ⟨fun _ => htrap, fun hz => ?_⟩; rw [arg_var_val] at hz
  cases signed <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [wp_let_]; exact hcode a.val b.val _ hz (fun h => by cases h) (fun r => hk (.var r))
  · repeat' wasm_wp_let; rw [wp_jnz_]
    refine ⟨fun _ => by cases trapOvf <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        first | exact htrap | exact hk _,
      fun hov => by
        rw [arg_var_val] at hov; rw [wp_let_]
        exact hcode a.val b.val _ hz (fun _ => hov) (fun r => hk (.var r))⟩

private theorem emitBinOp_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    {fuel : Arg Val T.i64} (hf : fuel.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem)
    (w : WValTy) (op : WBinOp) (a b : Arg Val w.toTy)
    (k : Arg Val w.toTy → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ y, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X (k y) mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitBinOp retTys fuel w op a b k) mem := by
  cases op <;> cases w <;> simp only [emitBinOp] <;> first
  | (wasm_wp_let; exact hk _)
  | exact emitDivRemCore_wp hf hlen0 hm _ _ _ false false _ (fun x y _ hz _ hQ => by
      simp only [OpCode.wp]; exact ⟨by simpa [BitVec.toNat_eq] using of_decide_eq_false hz, hQ _⟩)
      a b k hk
  | exact emitDivRemCore_wp hf hlen0 hm _ _ _ true _ _ (fun x y _ hz hs hQ => by
      simp only [OpCode.wp]; exact ⟨sdivDefined_of_guards rfl rfl hz (hs rfl), hQ _⟩) a b k hk

private theorem emitLoadCast_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    {fuel : Arg Val T.i64} (hf : fuel.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem)
    (resTy : WValTy) (width : WMemWidth) (signed : Bool) (raw : Val width.memTy)
    (k : Arg Val resTy.toTy → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ y, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X (k y) mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitLoadCast (mkTrapExpr retTys 1#32 fuel) resTy width signed raw k) mem := by
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm
  cases resTy <;> cases width <;> cases signed <;> simp only [emitLoadCast] <;>
    first | exact htrap | exact hk _ | (wasm_wp_let; exact hk _)

private theorem emitStoreCast_wp {Γ : Env} {X : XPost} {hasMem : Bool}
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {retTys : List WValTy}
    {fuel : Arg Val T.i64} (hf : fuel.val.toNat ≤ fuel0.toNat)
    (hlen0 : memLen0.toNat ≤ curLen.toNat) {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : WasmMemInv hasMem vmCtx memBase curLen memCap R mem)
    (srcTy : WValTy) (width : WMemWidth) (v : Arg Val srcTy.toTy)
    (k : Arg Val width.memTy → Expr Val Cont (wasmRetSig retTys))
    (hk : ∀ y, wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X (k y) mem) :
    wp Γ (WasmPost hasMem vmCtx memBase memLen0 memCap fuel0 retTys R) X
      (emitStoreCast (mkTrapExpr retTys 1#32 fuel) srcTy width v k) mem := by
  have htrap := wp_mkTrapExpr (Γ := Γ) (X := X) retTys 1#32 (Or.inr (Or.inl rfl)) hf hlen0 hm
  cases srcTy <;> cases width <;> simp only [emitStoreCast] <;>
    first | exact htrap | exact hk _ | (wasm_wp_let; exact hk _)

private theorem emitEqzFlag_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (x : Arg Val w.toTy) (k : Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitEqzFlag w x k) m := by
  cases w <;> simp only [emitEqzFlag] <;> (repeat' wasm_wp_let) <;> exact hk _

private theorem emitEqz_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (x : Arg Val w.toTy) (k : Arg Val T.i32 → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitEqz w x k) m := by
  cases w <;> simp only [emitEqz] <;> (repeat' wasm_wp_let) <;> exact hk _

private theorem emitRelOpFlag_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (op : WRelOp) (a b : Arg Val w.toTy) (k : Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitRelOpFlag w op a b k) m := by
  cases w <;> simp only [emitRelOpFlag] <;> (repeat' wasm_wp_let) <;> exact hk _

private theorem emitRelOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (op : WRelOp) (a b : Arg Val w.toTy) (k : Arg Val T.i32 → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitRelOp w op a b k) m := by
  cases w <;> simp only [emitRelOp] <;> (repeat' wasm_wp_let) <;> exact hk _

private theorem orCmpFlag_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {trap : Expr Val Cont rs} (htrap : wp Γ Q X trap m) (stk : List (SVal Val))
    (instr : WInstr) {k : Arg Val .bool → List (SVal Val) → Expr Val Cont rs}
    (hk : ∀ b s, (∀ x ∈ s, x ∈ stk) → wp Γ Q X (k b s) m) {fb : Unit → Expr Val Cont rs}
    (hfb : wp Γ Q X (fb ()) m) :
    wp Γ Q X (orCmpFlag trap stk k fb instr) m := by
  have hpopSub : ∀ (w : WValTy) (s : List (SVal Val)) (a : Arg Val w.toTy) (r : List (SVal Val)),
      popExpectS w s = some (a, r) → ∀ x ∈ r, x ∈ s := by
    intro w s a r hp x hx
    cases s with
    | nil => cases w <;> cases hp
    | cons v tl =>
      cases w <;> cases v <;> simp only [popExpectS] at hp
      · injection hp with hp'; cases hp'; exact List.mem_cons_of_mem _ hx
      · cases hp
      · cases hp
      · injection hp with hp'; cases hp'; exact List.mem_cons_of_mem _ hx
  cases instr with
  | eqz w =>
    cases stk with
    | nil => cases w <;> exact htrap
    | cons x r =>
      cases w <;> cases x <;> simp only [orCmpFlag]
      · exact emitEqzFlag_wp _ _ _ fun b => hk b r (fun _ h => List.mem_cons_of_mem _ h)
      · exact htrap
      · exact htrap
      · exact emitEqzFlag_wp _ _ _ fun b => hk b r (fun _ h => List.mem_cons_of_mem _ h)
  | relop w op =>
    simp only [orCmpFlag]
    cases hp1 : popExpectS w stk with
    | none => exact htrap
    | some p1 =>
      dsimp only
      cases hp2 : popExpectS w p1.2 with
      | none => exact htrap
      | some p2 =>
        exact emitRelOpFlag_wp w op p2.1 p1.1 _ fun cb =>
          hk cb p2.2 (fun x hx => hpopSub w stk p1.1 p1.2 hp1 x (hpopSub w p1.2 p2.1 p2.2 hp2 x hx))
  | _ => exact hfb

/-! ### Checked-Bounds & Local-Origin Invariants (V3) -/

/-- Extract the `BitVec 32` value of Wasm local `idx` when it has type `.i32`. -/
@[expose] def getLocalVal32 :
    (ts : List WValTy) → Tup (Arg Val) (ts.map WValTy.toTy) → Nat → Option (BitVec 32)
  | [], (), _ => none
  | t :: _, (a, _), 0 => match t, a with | .i32, a => some a.val | .i64, _ => none
  | _ :: ts, (_, as), idx + 1 => getLocalVal32 ts as idx

/-- Stack origin invariant: every `SVal.i32 a (some i)` on `stk` matches `locs[i]`. -/
@[expose] def StkOriginOk (locTys : List WValTy)
    (locs : Tup (Arg Val) (locTys.map WValTy.toTy)) (stk : List (SVal Val)) : Prop :=
  ∀ v ∈ stk, match v with
    | .i32 a (some i) => getLocalVal32 locTys locs i = some a.val
    | _ => True

/-- Checked-bounds invariant: every `(i, e) ∈ cb.locals` satisfies `locs[i] + e ≤ curLen`,
and `cb.constMax ≤ curLen`. -/
@[expose] def CheckedInv (locTys : List WValTy)
    (locs : Tup (Arg Val) (locTys.map WValTy.toTy)) (curLen : BitVec 64) (cb : CheckedBnd) : Prop :=
  (∀ p ∈ cb.locals, ∃ v : BitVec 32,
    getLocalVal32 locTys locs p.1 = some v ∧ v.toNat + p.2 ≤ curLen.toNat) ∧
  cb.constMax ≤ curLen.toNat

private theorem StkOriginOk.nil {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} : StkOriginOk locTys locs [] :=
  fun _ h => by cases h

private theorem StkOriginOk.sub {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s₁ s₂ : List (SVal Val)}
    (h : StkOriginOk locTys locs s₂) (hsub : ∀ x ∈ s₁, x ∈ s₂) : StkOriginOk locTys locs s₁ :=
  fun v hv => h v (hsub v hv)

private theorem StkOriginOk.cons_none {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {a : Arg Val T.i32} {s : List (SVal Val)}
    (h : StkOriginOk locTys locs s) : StkOriginOk locTys locs (.i32 a none :: s) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact trivial
  · exact h v hv

private theorem StkOriginOk.cons_i64 {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {a : Arg Val T.i64} {s : List (SVal Val)}
    (h : StkOriginOk locTys locs s) : StkOriginOk locTys locs (.i64 a :: s) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact trivial
  · exact h v hv

private theorem StkOriginOk.cons_ofArg {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} (t : WValTy) {a : Arg Val t.toTy}
    {s : List (SVal Val)} (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs (SVal.ofArg t a :: s) := by
  cases t
  · exact h.cons_none
  · exact h.cons_i64

private theorem StkOriginOk.pushArgsAux {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} :
    ∀ (ts : List WValTy) (args : Tup (Arg Val) (ts.map WValTy.toTy)) {s : List (SVal Val)},
      StkOriginOk locTys locs s → StkOriginOk locTys locs (pushArgsAux ts args s)
  | [], (), _, h => h
  | t :: ts, (_, as), _, h => StkOriginOk.pushArgsAux ts as (h.cons_ofArg t)

private theorem StkOriginOk.of_popExpectS {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {t : WValTy} {s r : List (SVal Val)}
    {_a : Arg Val t.toTy} (hp : popExpectS t s = some (_a, r)) (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs r := by
  cases s with
  | nil => cases t <;> cases hp
  | cons v tl =>
    cases t <;> cases v <;> simp only [popExpectS] at hp
    · injection hp with hp'; cases hp'; exact h.sub fun _ hx => List.mem_cons_of_mem _ hx
    · cases hp
    · cases hp
    · injection hp with hp'; cases hp'; exact h.sub fun _ hx => List.mem_cons_of_mem _ hx

private theorem StkOriginOk.of_pop32 {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s r : List (SVal Val)}
    {a : Arg Val T.i32} (hp : pop32 s = some (a, r)) (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs r := by
  cases s with | nil => cases hp | cons v tl =>
  cases v <;> simp only [pop32] at hp
  · cases hp; exact h.sub fun _ hx => List.mem_cons_of_mem _ hx
  · cases hp

private theorem StkOriginOk.of_pop64 {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s r : List (SVal Val)}
    {a : Arg Val T.i64} (hp : pop64 s = some (a, r)) (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs r := by
  cases s with | nil => cases hp | cons v tl =>
  cases v <;> simp only [pop64] at hp
  · cases hp
  · cases hp; exact h.sub fun _ hx => List.mem_cons_of_mem _ hx

private theorem StkOriginOk.of_pop32WithOrigin {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s r : List (SVal Val)}
    {a : Arg Val T.i32} {orig : Option Nat} (hp : pop32WithOrigin s = some (a, orig, r))
    (h : StkOriginOk locTys locs s) :
    (∀ i, orig = some i → getLocalVal32 locTys locs i = some a.val) ∧
      StkOriginOk locTys locs r := by
  cases s with | nil => cases hp | cons v tl =>
  cases v with
  | i32 x o =>
    simp only [pop32WithOrigin, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    refine ⟨fun i hi => ?_, h.sub fun _ hx => List.mem_cons_of_mem _ hx⟩
    subst hi; exact h _ List.mem_cons_self
  | i64 _ => cases hp

private theorem StkOriginOk.of_popArgsAux {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} :
    ∀ (ts : List WValTy) {s r : List (SVal Val)} {args : Tup (Arg Val) (ts.map WValTy.toTy)},
      popArgsAux ts s = some (args, r) → StkOriginOk locTys locs s → StkOriginOk locTys locs r
  | [], _, _, _, hp, h => by cases hp; exact h
  | t :: ts, s, r, args, hp, h => by
    simp only [popArgsAux, Bind.bind, Option.bind] at hp
    cases hp1 : popArgsAux ts s with
    | none => simp [hp1] at hp
    | some p1 =>
      rw [hp1] at hp; dsimp only at hp
      cases hp2 : popExpectS t p1.2 with
      | none => simp [hp2] at hp
      | some p2 =>
        rw [hp2] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩
        exact StkOriginOk.of_popExpectS hp2 (StkOriginOk.of_popArgsAux ts hp1 h)

private theorem getLocalWithOrigin_val_ok :
    ∀ (ts : List WValTy) (locs : Tup (Arg Val) (ts.map WValTy.toTy)) (orig idx : Nat)
      {v : SVal Val}, getLocalWithOrigin orig ts locs idx = some v →
      match v with
      | .i32 a (some j) => j = orig ∧ getLocalVal32 ts locs idx = some a.val
      | _ => True
  | [], (), _, _, _, h => by cases h
  | t :: ts, (a, as), orig, 0, v, h => by
    cases t <;> simp only [getLocalWithOrigin, Option.some.injEq] at h <;> subst h
    · exact ⟨rfl, rfl⟩
    · exact trivial
  | _ :: ts, (_, as), orig, idx + 1, v, h =>
    getLocalWithOrigin_val_ok ts as orig idx h

private theorem setLocal_getLocalVal32_ne :
    ∀ (ts : List WValTy) (locs locs' : Tup (Arg Val) (ts.map WValTy.toTy))
      (idx j : Nat) (v : SVal Val),
      setLocal ts locs idx v = some locs' → j ≠ idx →
      getLocalVal32 ts locs' j = getLocalVal32 ts locs j
  | [], (), _, _, _, _, h, _ => by cases h
  | t :: ts, (a, as), locs', 0, 0, _, _, hne => absurd rfl hne
  | t :: ts, (a, as), locs', 0, j + 1, v, h, _ => by
    cases t <;> cases v <;> simp only [setLocal] at h
    · cases h; rfl
    · cases h
    · cases h
    · cases h; rfl
  | t :: ts, (a, as), locs', idx + 1, 0, v, h, _ => by
    simp only [setLocal, Bind.bind, Option.bind] at h
    cases hs : setLocal ts as idx v with
    | none => simp [hs] at h
    | some as' => rw [hs] at h; cases h; cases t <;> rfl
  | t :: ts, (a, as), locs', idx + 1, j + 1, v, h, hne => by
    simp only [setLocal, Bind.bind, Option.bind] at h
    cases hs : setLocal ts as idx v with
    | none => simp [hs] at h
    | some as' =>
      rw [hs] at h; cases h
      exact setLocal_getLocalVal32_ne ts as as' idx j v hs (by omega)

private theorem setLocal_getLocalVal32_self :
    ∀ (ts : List WValTy) (locs locs' : Tup (Arg Val) (ts.map WValTy.toTy))
      (idx : Nat) (a : Arg Val T.i32) (orig : Option Nat),
      setLocal ts locs idx (.i32 a orig) = some locs' →
      getLocalVal32 ts locs' idx = some a.val
  | [], (), _, _, _, _, h => by cases h
  | .i32 :: _, (_, _), _, 0, _, _, h => by cases h; rfl
  | .i64 :: _, (_, _), _, 0, _, _, h => by cases h
  | _ :: ts, (_, as), _, idx + 1, a, orig, h => by
    simp only [setLocal, Bind.bind, Option.bind] at h
    cases hs : setLocal ts as idx (.i32 a orig) with
    | none => simp [hs] at h
    | some as' => rw [hs] at h; cases h; exact setLocal_getLocalVal32_self ts as as' idx a orig hs

private theorem StkOriginOk.clearStkOrigin {locTys : List WValTy}
    {locs locs' : Tup (Arg Val) (locTys.map WValTy.toTy)} {idx : Nat} {v : SVal Val}
    (hset : setLocal locTys locs idx v = some locs') {stk : List (SVal Val)}
    (h : StkOriginOk locTys locs stk) :
    StkOriginOk locTys locs' (clearStkOrigin idx stk) := by
  induction stk with
  | nil => exact StkOriginOk.nil
  | cons u rest ih =>
    have hrest := ih (h.sub fun _ hx => List.mem_cons_of_mem _ hx)
    cases u with
    | i32 a o =>
      cases o with
      | none => exact hrest.cons_none
      | some j =>
        change StkOriginOk locTys locs'
          ((if j == idx then .i32 a none else .i32 a (some j)) :: Wasm.clearStkOrigin idx rest)
        by_cases hjeq : j == idx
        · simp only [hjeq, ↓reduceIte]; exact hrest.cons_none
        · have hne : (j == idx) = false := Bool.eq_false_iff.mpr hjeq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          intro w hw; rcases List.mem_cons.mp hw with rfl | hw
          · dsimp only
            rw [setLocal_getLocalVal32_ne locTys locs locs' idx j v hset
              (by simpa [beq_iff_eq] using hjeq)]
            exact h _ List.mem_cons_self
          · exact hrest w hw
    | i64 a => exact hrest.cons_i64

private theorem getLocalVal32_tupMaskMerge_of_false :
    ∀ (mask : List Bool) (ts : List WValTy) (locs : Tup (Arg Val) (ts.map WValTy.toTy))
      (upd : Tup (Arg Val) ((maskedLocTys mask ts).map WValTy.toTy)) (i : Nat),
      maskGet mask i = false →
      getLocalVal32 ts (tupMaskMerge mask ts locs upd) i = getLocalVal32 ts locs i
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], (), (), _, _ => rfl
  | true :: _, _ :: _, _, _, 0, h => by cases h
  | false :: _, .i32 :: _, _, _, 0, _ => rfl
  | false :: _, .i64 :: _, _, _, 0, _ => rfl
  | true :: ms, _ :: ts, (_, as), (_, bs), i + 1, h =>
    getLocalVal32_tupMaskMerge_of_false ms ts as bs i h
  | false :: ms, _ :: ts, (_, as), bs, i + 1, h =>
    getLocalVal32_tupMaskMerge_of_false ms ts as bs i h

private theorem StkOriginOk.clearStkOriginMask {locTys : List WValTy} (mask : List Bool)
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)}
    (upd : Tup (Arg Val) ((maskedLocTys mask locTys).map WValTy.toTy)) {stk : List (SVal Val)}
    (h : StkOriginOk locTys locs stk) :
    StkOriginOk locTys (tupMaskMerge mask locTys locs upd) (clearStkOriginMask mask stk) := by
  induction stk with
  | nil => exact StkOriginOk.nil
  | cons u rest ih =>
    have hrest := ih (h.sub fun _ hx => List.mem_cons_of_mem _ hx)
    cases u with
    | i32 a o =>
      cases o with
      | none => exact hrest.cons_none
      | some j =>
        change StkOriginOk locTys (tupMaskMerge mask locTys locs upd)
          ((if maskGet mask j then .i32 a none else .i32 a (some j)) ::
            Wasm.clearStkOriginMask mask rest)
        cases hm : maskGet mask j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro w hw; rcases List.mem_cons.mp hw with rfl | hw
          · dsimp only
            rw [getLocalVal32_tupMaskMerge_of_false mask locTys locs upd j hm]
            exact h _ List.mem_cons_self
          · exact hrest w hw
        · simp only [↓reduceIte]; exact hrest.cons_none
    | i64 a => exact hrest.cons_i64

private theorem CheckedInv.empty {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} :
    CheckedInv locTys locs curLen CheckedBnd.empty :=
  ⟨(fun _ h => by cases h), Nat.zero_le _⟩

private theorem CheckedInv.mono {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {l₁ l₂ : BitVec 64}
    (hle : l₁.toNat ≤ l₂.toNat) {cb : CheckedBnd} (h : CheckedInv locTys locs l₁ cb) :
    CheckedInv locTys locs l₂ cb :=
  ⟨fun p hp => let ⟨v, hv, hb⟩ := h.1 p hp; ⟨v, hv, Nat.le_trans hb hle⟩,
   Nat.le_trans h.2 hle⟩

private theorem lookupLocalAux_mem_of_pos :
    ∀ (xs : List (Nat × Nat)) (i : Nat), 0 < lookupLocalAux xs i → (i, lookupLocalAux xs i) ∈ xs
  | [], _, h => by simp [lookupLocalAux] at h
  | (j, e) :: rest, i, h => by
    simp only [lookupLocalAux] at h ⊢
    by_cases hjeq : j == i
    · have hij : j = i := beq_iff_eq.mp hjeq
      subst hij; simp only [beq_self_eq_true, ↓reduceIte]; exact List.mem_cons_self
    · simp only [hjeq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (lookupLocalAux_mem_of_pos rest i h)

private theorem CheckedInv.lookup {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} {cb : CheckedBnd}
    (h : CheckedInv locTys locs curLen cb) {i : Nat} {v : BitVec 32}
    (hv : getLocalVal32 locTys locs i = some v) (hpos : 0 < cb.lookupLocal i) :
    v.toNat + cb.lookupLocal i ≤ curLen.toNat := by
  rcases h.1 (i, cb.lookupLocal i) (lookupLocalAux_mem_of_pos cb.locals i hpos) with ⟨v', hv', hb⟩
  rw [hv] at hv'; cases hv'; exact hb

private theorem recordLocalAux_mem {xs : List (Nat × Nat)} {i e : Nat} {p : Nat × Nat}
    (hp : p ∈ recordLocalAux xs i e) :
    p ∈ xs ∨ (p.1 = i ∧ (p.2 = e ∨ ∃ old, (i, old) ∈ xs ∧ p.2 = max old e)) := by
  induction xs with
  | nil =>
    simp only [recordLocalAux, List.mem_singleton] at hp; subst hp
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨j, old⟩; simp only [recordLocalAux] at hp
    by_cases hjeq : j == i
    · have hij : j = i := beq_iff_eq.mp hjeq; subst hij
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact Or.inr ⟨rfl, Or.inr ⟨old, List.mem_cons_self, rfl⟩⟩
      · exact Or.inl (List.mem_cons_of_mem _ htl)
    · simp only [hjeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact Or.inl List.mem_cons_self
      · rcases ih htl with hm | ⟨h1, h2 | ⟨old', hm', hmax⟩⟩
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr ⟨h1, Or.inl h2⟩
        · exact Or.inr ⟨h1, Or.inr ⟨old', List.mem_cons_of_mem _ hm', hmax⟩⟩

private theorem CheckedInv.recordLocal {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} {cb : CheckedBnd}
    (h : CheckedInv locTys locs curLen cb) {i e : Nat} {v : BitVec 32}
    (hv : getLocalVal32 locTys locs i = some v) (hb : v.toNat + e ≤ curLen.toNat) :
    CheckedInv locTys locs curLen (cb.recordLocal i e) := by
  refine ⟨fun p hp => ?_, h.2⟩
  rcases recordLocalAux_mem hp with hm | ⟨h1, h2 | ⟨old, hm', hmax⟩⟩
  · exact h.1 p hm
  · exact ⟨v, h1 ▸ hv, h2 ▸ hb⟩
  · rcases h.1 (i, old) hm' with ⟨v', hv', hbold⟩
    rw [hv] at hv'; cases hv'
    exact ⟨v, h1 ▸ hv, by rw [hmax]; omega⟩

private theorem CheckedInv.recordConst {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} {cb : CheckedBnd}
    (h : CheckedInv locTys locs curLen cb) {e : Nat} (hb : e ≤ curLen.toNat) :
    CheckedInv locTys locs curLen (cb.recordConst e) :=
  ⟨h.1, Nat.max_le.mpr ⟨h.2, hb⟩⟩

private theorem invalidateLocalAux_mem {idx : Nat} {xs : List (Nat × Nat)} {p : Nat × Nat}
    (hp : p ∈ invalidateLocalAux idx xs) : p ∈ xs ∧ p.1 ≠ idx := by
  induction xs with
  | nil => simp [invalidateLocalAux] at hp
  | cons hd tl ih =>
    rcases hd with ⟨j, e⟩; simp only [invalidateLocalAux] at hp
    by_cases hjeq : j == idx
    · simp only [hjeq, ↓reduceIte] at hp
      have ⟨hm, hne⟩ := ih hp; exact ⟨List.mem_cons_of_mem _ hm, hne⟩
    · simp only [hjeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact ⟨List.mem_cons_self, by simpa [beq_iff_eq] using hjeq⟩
      · have ⟨hm, hne⟩ := ih htl; exact ⟨List.mem_cons_of_mem _ hm, hne⟩

private theorem CheckedInv.invalidate {locTys : List WValTy}
    {locs locs' : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} {cb : CheckedBnd}
    {idx : Nat} {v : SVal Val} (hset : setLocal locTys locs idx v = some locs')
    (h : CheckedInv locTys locs curLen cb) :
    CheckedInv locTys locs' curLen (cb.invalidate idx) := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨hm, hne⟩ := invalidateLocalAux_mem hp
  rcases h.1 p hm with ⟨w, hw, hb⟩
  exact ⟨w, by rw [setLocal_getLocalVal32_ne locTys locs locs' idx p.1 v hset hne]; exact hw, hb⟩

private theorem CheckedInv.copyOnSet {locTys : List WValTy}
    {locs locs' : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} {cb : CheckedBnd}
    {idx : Nat} {v : SVal Val} (hset : setLocal locTys locs idx v = some locs')
    (hv : ∀ a p, v = .i32 a (some p) → getLocalVal32 locTys locs p = some a.val)
    (h : CheckedInv locTys locs curLen cb) :
    CheckedInv locTys locs' curLen (cb.copyOnSet idx v.i32Origin) := by
  have hinv : CheckedInv locTys locs' curLen (cb.invalidate idx) := h.invalidate hset
  cases v with
  | i64 _ => simpa [CheckedBnd.copyOnSet, SVal.i32Origin] using hinv
  | i32 a orig =>
    cases orig with
    | none => simpa [CheckedBnd.copyOnSet, SVal.i32Origin] using hinv
    | some p =>
      simp only [CheckedBnd.copyOnSet]
      by_cases hpeq : p == idx
      · simp only [hpeq, ↓reduceIte, Nat.lt_irrefl]; exact hinv
      · simp only [hpeq, Bool.false_eq_true, ↓reduceIte]
        by_cases hpos : 0 < cb.lookupLocal p
        · simp only [hpos, ↓reduceIte]
          have hgetp : getLocalVal32 locTys locs p = some a.val := hv a p rfl
          have hbound := h.lookup hgetp hpos
          have hgetq : getLocalVal32 locTys locs' idx = some a.val :=
            setLocal_getLocalVal32_self locTys locs locs' idx a (some p) hset
          exact hinv.recordLocal hgetq hbound
        · simp only [hpos, ↓reduceIte]; exact hinv

private theorem filterMaskLocals_mem {mask : List Bool} {xs : List (Nat × Nat)} {p : Nat × Nat}
    (hp : p ∈ filterMaskLocals mask xs) : p ∈ xs ∧ maskGet mask p.1 = false := by
  induction xs with
  | nil => simp [filterMaskLocals] at hp
  | cons hd tl ih =>
    rcases hd with ⟨j, e⟩; simp only [filterMaskLocals] at hp
    cases hm : maskGet mask j
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | htl
      · exact ⟨List.mem_cons_self, hm⟩
      · have ⟨h1, h2⟩ := ih htl; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    · simp only [hm, ↓reduceIte] at hp
      have ⟨h1, h2⟩ := ih hp; exact ⟨List.mem_cons_of_mem _ h1, h2⟩

private theorem CheckedInv.filterMask {locTys : List WValTy} (mask : List Bool)
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)}
    (upd : Tup (Arg Val) ((maskedLocTys mask locTys).map WValTy.toTy))
    {curLen : BitVec 64} {cb : CheckedBnd} (h : CheckedInv locTys locs curLen cb) :
    CheckedInv locTys (tupMaskMerge mask locTys locs upd) curLen (cb.filterMask mask) := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨hm, hf⟩ := filterMaskLocals_mem hp
  rcases h.1 p hm with ⟨w, hw, hb⟩
  exact ⟨w, by rw [getLocalVal32_tupMaskMerge_of_false mask locTys locs upd p.1 hf]; exact hw, hb⟩

private theorem bndUpdate_bounds (target : BndTarget) (addr : Option BndTarget) (w : WMemWidth)
    (arg : WMemArg) (curMax : Nat) (hle : curMax ≤ 2 ^ 32 + 8) :
    let cm' := match target, addr with
      | .local_ i, some (.local_ j) =>
        if i == j then max curMax (arg.offset.toNat + w.bytes) else curMax
      | .const c0, some (.const c) =>
        let tot := c.toNat + arg.offset.toNat + w.bytes
        if c0.toNat ≤ tot && tot - c0.toNat ≤ 2 ^ 32 + 8 then
          max curMax (tot - c0.toNat)
        else curMax
      | _, _ => curMax
    curMax ≤ cm' ∧ cm' ≤ 2 ^ 32 + 8 := by
  have : arg.offset.toNat < 2 ^ 32 := arg.offset.toBitVec.isLt
  have : w.bytes ≤ 8 := by cases w <;> decide
  cases target <;> cases addr <;> try exact ⟨Nat.le_refl _, hle⟩
  rename_i t; cases t <;> dsimp only <;> try exact ⟨Nat.le_refl _, hle⟩
  all_goals split <;> grind

private theorem scanFutureMaxEnd_bounds (locTys : List WValTy) (target : BndTarget) :
    ∀ (budget : Nat) (astk : List (Option BndTarget)) (rest : List WInstr) (curMax : Nat),
      curMax ≤ 2 ^ 32 + 8 →
      curMax ≤ scanFutureMaxEnd locTys target budget astk rest curMax ∧
      scanFutureMaxEnd locTys target budget astk rest curMax ≤ 2 ^ 32 + 8
  | 0, _, _, curMax, hle => ⟨Nat.le_refl _, hle⟩
  | _ + 1, _, [], curMax, hle => ⟨Nat.le_refl _, hle⟩
  | budget + 1, astk, instr :: rest, curMax, hle => by
    have hstep {astk' cm'} (h1 : curMax ≤ cm') (h2 : cm' ≤ 2 ^ 32 + 8) :
        curMax ≤ scanFutureMaxEnd locTys target budget astk' rest cm' ∧
        scanFutureMaxEnd locTys target budget astk' rest cm' ≤ 2 ^ 32 + 8 :=
      let ⟨ha, hb⟩ := scanFutureMaxEnd_bounds locTys target budget astk' rest cm' h2
      ⟨Nat.le_trans h1 ha, hb⟩
    cases instr <;> simp only [scanFutureMaxEnd] <;>
      repeat' first
      | exact ⟨Nat.le_refl _, hle⟩
      | exact hstep (Nat.le_refl _) hle
      | (split; exact ⟨Nat.le_refl _, hle⟩)
      | (cases astk; exact ⟨Nat.le_refl _, hle⟩)
      | (cases ‹List (Option BndTarget)›; exact ⟨Nat.le_refl _, hle⟩)
      | (cases target <;> dsimp only)
      | (cases ‹WBinOp›)
      | exact bndUpdate_bounds _ _ _ _ _ hle
      | exact (let h := bndUpdate_bounds _ _ _ _ _ hle; hstep h.1 h.2)

private theorem emitMemAccess_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx)
    {vmCtx memBase memLen0 curLen memCap fuel0 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (vc mb ml0 f : Arg Val T.i64) (hvc : vc.val = vmCtx) (hmb : mb.val = memBase)
    (hml0 : ml0.val.toNat ≤ curLen.toNat)
    (hf : f.val.toNat ≤ fuel0.toNat) (hlen0 : memLen0.toNat ≤ curLen.toNat)
    (hm : WasmMemInv true vmCtx memBase curLen memCap R mem)
    (locs : Tup (Arg Val) (ctx.locTys.map WValTy.toTy))
    (idx : Arg Val T.i32) (orig : Option Nat) (horig : ∀ i, orig = some i →
      getLocalVal32 ctx.locTys locs i = some idx.val)
    (stkAfter : List (SVal Val)) (checked : CheckedBnd)
    (hchk : CheckedInv ctx.locTys locs curLen checked)
    (rest : List WInstr) (arg : WMemArg) (w : WMemWidth) (isLoad : Bool)
    (k : Arg Val T.i64 → CheckedBnd → Expr Val Cont (wasmRetSig ctx.retTys))
    (hk : ∀ (ea : Nat) (cb' : CheckedBnd), ea + w.bytes ≤ memCap.toNat →
      CheckedInv ctx.locTys locs curLen cb' →
      wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
        (k (.var (memBase + BitVec.ofNat 64 ea)) cb') mem) :
    wp Γ (WasmPost true vmCtx memBase memLen0 memCap fuel0 ctx.retTys R) X
      (emitMemAccess ctx vc mb ml0 f idx orig stkAfter checked rest arg w.bytes isLoad k) mem := by
  have hcap : curLen.toNat ≤ memCap.toNat := hm.1
  have hwbPos : 0 < w.bytes := by cases w <;> decide
  have hbaseLe : arg.offset.toNat + w.bytes ≤ 2 ^ 32 + 8 := by
    have hoff : arg.offset.toNat < 2 ^ 32 := arg.offset.toBitVec.isLt
    have hwb : w.bytes ≤ 8 := by cases w <;> decide
    omega
  cases idx with
  | imm c =>
    simp only [emitMemAccess]
    split
    · rename_i hcov
      refine emitMemAddrUnchecked_wp mb hmb (.imm c) arg _ ?_
      exact hk (c.toNat + arg.offset.toNat) checked (by have := hchk.2; omega) hchk
    · have hce : arg.offset.toNat + w.bytes ≤
          (if isLoad then scanFutureMaxEnd ctx.locTys (.const c) 32
            (none :: stkAfter.map SVal.bndTarget) rest (arg.offset.toNat + w.bytes)
          else arg.offset.toNat + w.bytes) ∧
          (if isLoad then scanFutureMaxEnd ctx.locTys (.const c) 32
            (none :: stkAfter.map SVal.bndTarget) rest (arg.offset.toNat + w.bytes)
          else arg.offset.toNat + w.bytes) ≤ 2 ^ 32 + 8 := by
        cases isLoad
        · exact ⟨Nat.le_refl _, hbaseLe⟩
        · exact scanFutureMaxEnd_bounds ctx.locTys (.const c) 32 _ rest _ hbaseLe
      refine emitMemBounds_wp vc mb ml0 f hvc hmb hml0 hf hlen0 hm (.imm c) arg _ hce.2 _ fun hb =>
        by
          simp only [arg_imm_val] at hb ⊢
          exact hk (c.toNat + arg.offset.toNat) _ (by omega) (hchk.recordConst hb)
  | var v =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      refine emitMemBounds_wp vc mb ml0 f hvc hmb hml0 hf hlen0 hm (.var v) arg _ hbaseLe _
        fun hb => hk (v.toNat + arg.offset.toNat) checked (by simp only [arg_var_val] at hb; omega)
          hchk
    | some i =>
      have hv : getLocalVal32 ctx.locTys locs i = some v := horig i rfl
      simp only [emitMemAccess]
      split
      · rename_i hcov
        refine emitMemAddrUnchecked_wp mb hmb (.var v) arg _ ?_
        have hlk := hchk.lookup hv (by omega)
        exact hk (v.toNat + arg.offset.toNat) checked (by omega) hchk
      · have hce : arg.offset.toNat + w.bytes ≤
            (if isLoad then scanFutureMaxEnd ctx.locTys (.local_ i) 32
              (none :: stkAfter.map SVal.bndTarget) rest (arg.offset.toNat + w.bytes)
            else arg.offset.toNat + w.bytes) ∧
            (if isLoad then scanFutureMaxEnd ctx.locTys (.local_ i) 32
              (none :: stkAfter.map SVal.bndTarget) rest (arg.offset.toNat + w.bytes)
            else arg.offset.toNat + w.bytes) ≤ 2 ^ 32 + 8 := by
          cases isLoad
          · exact ⟨Nat.le_refl _, hbaseLe⟩
          · exact scanFutureMaxEnd_bounds ctx.locTys (.local_ i) 32 _ rest _ hbaseLe
        refine emitMemBounds_wp vc mb ml0 f hvc hmb hml0 hf hlen0 hm (.var v) arg _ hce.2 _
          fun hb => hk (v.toNat + arg.offset.toNat) _ (by simp only [arg_var_val] at hb; omega)
            (hchk.recordLocal hv (by simpa [arg_var_val] using hb))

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

/-- `callsOk` preservation for lowered Wasm instruction helpers and sequences. -/
private theorem emitBrTable_callsOk (allowed : List SigEntry) (exits : List Sym)
    (locTys retTys : List WValTy) (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) locTys))
    (locs : Tup (Arg (fun _ => Unit)) (locTys.map WValTy.toTy)) (f : Arg (fun _ => Unit) T.i64)
    (idx : Arg (fun _ => Unit) T.i32) (defLbl : WLabel (fun _ => Unit) (fun _ => Unit) locTys)
    (ba : Tup (Arg (fun _ => Unit)) (defLbl.argTys.map WValTy.toTy)) (i : Nat) (ts : List Nat) :
    (emitBrTable locTys retTys labs locs f idx defLbl ba i ts).callsOk allowed exits := by
  induction ts generalizing i with
  | nil => simp only [emitBrTable, Expr.callsOk]
  | cons t _ ih =>
    simp only [emitBrTable]; cases labs[t]? with | none => exact trivial | some l =>
    by_cases hlt : l.argTys = defLbl.argTys
    · simp only [hlt, ↓reduceDIte, Expr.callsOk]; exact ⟨trivial, ih (i + 1)⟩
    · simp only [hlt, ↓reduceDIte]; exact trivial

private theorem emitMemAccess_callsOk (allowed : List SigEntry) (exits : List Sym)
    (ctx : WLowerCtx) (vc mb ml0 f : Arg (fun _ => Unit) T.i64) (idx : Arg (fun _ => Unit) T.i32)
    (orig : Option Nat) (stkAfter : List (SVal (fun _ => Unit))) (checked : CheckedBnd)
    (rest : List WInstr) (arg : WMemArg) (bytes : Nat) (isLoad : Bool)
    (k : Arg (fun _ => Unit) T.i64 → CheckedBnd →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys))
    (hk : ∀ p cb, (k p cb).callsOk allowed exits) :
    (emitMemAccess ctx vc mb ml0 f idx orig stkAfter checked rest arg bytes isLoad k).callsOk
      allowed exits := by
  cases idx with
  | imm c =>
    simp only [emitMemAccess]; split
    · exact emitMemAddrUnchecked_callsOk allowed exits mb (.imm c) arg _ fun p => hk p _
    · exact emitMemBounds_callsOk allowed exits ctx.retTys vc mb ml0 f (.imm c) arg _ _
        fun p => hk p _
  | var v =>
    cases orig with
    | none =>
      simp only [emitMemAccess]
      exact emitMemBounds_callsOk allowed exits ctx.retTys vc mb ml0 f (.var v) arg _ _
        fun p => hk p _
    | some _ =>
      simp only [emitMemAccess]; split
      · exact emitMemAddrUnchecked_callsOk allowed exits mb (.var v) arg _ fun p => hk p _
      · exact emitMemBounds_callsOk allowed exits ctx.retTys vc mb ml0 f (.var v) arg _ _
          fun p => hk p _

mutual
/-- Check that all `.call` targets inside `i` satisfy predicate `p`. -/
@[expose] def wasmInstrCallsPred (p : Nat → Bool) : WInstr → Bool
  | .block _ body => wasmSeqCallsPred p body
  | .loop _ body => wasmSeqCallsPred p body
  | .if_ _ t e => wasmSeqCallsPred p t && wasmSeqCallsPred p e
  | .call fnIdx => p fnIdx
  | _ => true

/-- Check that all `.call` targets in an instruction sequence satisfy predicate `p`. -/
@[expose] def wasmSeqCallsPred (p : Nat → Bool) : List WInstr → Bool
  | [] => true
  | i :: rest => wasmInstrCallsPred p i && wasmSeqCallsPred p rest
end

mutual
private theorem wasmInstrCallsPred_true (i : WInstr) :
    wasmInstrCallsPred (fun _ => true) i = true := by
  cases i with
  | block _ body => exact wasmSeqCallsPred_true body
  | loop _ body => exact wasmSeqCallsPred_true body
  | if_ _ t e => simp [wasmInstrCallsPred, wasmSeqCallsPred_true t, wasmSeqCallsPred_true e]
  | _ => rfl

private theorem wasmSeqCallsPred_true :
    ∀ is : List WInstr, wasmSeqCallsPred (fun _ => true) is = true
  | [] => rfl
  | i :: rest => by simp [wasmSeqCallsPred, wasmInstrCallsPred_true i, wasmSeqCallsPred_true rest]
end

private theorem lowerSimpleInstr_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (p : Nat → Bool)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      ctx.funcs[fnIdx]? = some callee → ctx.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed)
    (vc mb ml0 ab f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal (fun _ => Unit)))
    (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr) (hp : wasmInstrCallsPred p instr = true)
    (k : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys)
    (hk : ∀ f' l' s' c', (k f' l' s' c').callsOk allowed exits) :
    (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k).callsOk
      allowed exits := by
  wasm_dispatch! instr, (first
    | (with_reducible apply emitMemSize_callsOk; exact fun _ => hk f locs _ _)
    | (with_reducible apply emitMemGrow_callsOk; exact fun f' r => hk f' locs (.i32 r none :: _) _)
    | (with_reducible apply emitMemFill_callsOk; exact fun f' => hk f' locs _ _)
    | (with_reducible apply emitMemCopy_callsOk; exact fun f' => hk f' locs _ _)
    | (with_reducible apply emitMemAccess_callsOk; intro _ cb; first
        | (cases ‹WValTy› <;> cases ‹WMemWidth› <;> cases ‹Bool› <;>
            simp only [emitLoadCast, Expr.callsOk] <;> first | exact trivial | exact hk _ _ _ _)
        | (cases ‹WValTy› <;> cases ‹WMemWidth› <;>
            simp only [emitStoreCast, Expr.callsOk] <;> first | exact trivial | exact hk _ _ _ _))
    | exact trivial
    | exact hk f locs _ _
    | exact hk f _ _ _)
  case aux_load resTy arg =>
    by_cases hpos : 0 < ctx.auxBytes
    · simp only [hpos, ↓reduceIte]; wasm_pop_all
      exact emitAuxBounds_callsOk _ _ _ _ _ _ _ _ _ _ fun _ => hk f locs _ _
    · simp only [hpos, ↓reduceIte]; exact trivial
  case aux_store srcTy arg =>
    by_cases hpos : 0 < ctx.auxBytes
    · simp only [hpos, ↓reduceIte]; wasm_pop_all
      exact emitAuxBounds_callsOk _ _ _ _ _ _ _ _ _ _ fun _ => hk f locs _ _
    · simp only [hpos, ↓reduceIte]; exact trivial
  case br_if depth =>
    simp only [emitBrIfBranch]; wasm_pop_all; exact ⟨trivial, hk f locs _ _⟩
  case call fnIdx =>
    wasm_pop_all
    exact ⟨trivial, hcal _ _ _ hp (by with_reducible assumption) (by with_reducible assumption),
      hk _ locs _ _, trivial⟩
  case select =>
    wasm_pop_all
    cases ‹SVal (fun _ => Unit)› <;> cases ‹SVal (fun _ => Unit)› <;> simp only [Expr.callsOk] <;>
      first | exact trivial | exact hk f locs _ _
  case eqz w =>
    cases w <;> cases stk with | nil => exact trivial | cons x _ =>
    cases x <;> first | exact trivial | exact hk f locs _ _
  case unop w op =>
    wasm_pop_all
    cases w <;> cases op <;> simp only [emitUnOp, emitPopcnt, emitPopcntCore, Expr.callsOk] <;>
      first | exact trivial | exact hk f locs _ _
  case binop w op =>
    wasm_pop_all
    cases op <;> cases w <;> simp only [emitBinOp, emitDivRemCore, Expr.callsOk] <;>
      repeat first | exact trivial | apply And.intro | exact hk f locs _ _
  case relop w op =>
    wasm_pop_all
    cases w <;> simp only [Expr.callsOk] <;> exact hk f locs _ _

private theorem lowerGroupJoin_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (ft : WFuncTy) (modMask : List Bool)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (sa : List (SVal (fun _ => Unit))) (checked : CheckedBnd)
    (body : WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys →
      WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys))
    (after : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys)
    (hbody : ∀ lbl fall, (∀ f' l' s' c', (fall f' l' s' c').callsOk allowed exits) →
      (body lbl fall).callsOk allowed exits)
    (hafter : ∀ f' l' s' c', (after f' l' s' c').callsOk allowed exits) :
    (lowerGroupJoin ctx ft modMask locs sa checked body after).callsOk allowed exits :=
  ⟨⟨hafter _ _ _ _, trivial⟩,
    hbody _ _ fun _ _ s' _ => by wasm_pop_all; exact trivial⟩

private theorem orCmpFlag_callsOk (allowed : List SigEntry) (exits : List Sym)
    {rs : List Ty} {trap : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (stk : List (SVal (fun _ => Unit))) (instr : WInstr)
    {k : Arg (fun _ => Unit) .bool → List (SVal (fun _ => Unit)) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hk : ∀ b s, (k b s).callsOk allowed exits)
    {fb : Unit → Expr (fun _ => Unit) (fun _ => Unit) rs} (hfb : (fb ()).callsOk allowed exits)
    (htrap : trap.callsOk allowed exits) :
    (orCmpFlag trap stk k fb instr).callsOk allowed exits := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => exact htrap | cons x r =>
    cases x <;> simp only [orCmpFlag, Expr.callsOk] <;>
      first | exact htrap | exact hk _ _
  | relop w op =>
    simp only [orCmpFlag]
    cases popExpectS w stk with | none => exact htrap | some p1 =>
    dsimp only; cases popExpectS w p1.2 with | none => exact htrap | some p2 =>
    cases w <;> simp only [Expr.callsOk] <;> exact hk _ _
  | _ => exact hfb

private theorem emitBrIfBranch_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (stk1 : List (SVal (fun _ => Unit)))
    (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys)) (checked : CheckedBnd)
    (depth : Nat)
    {mc : (Arg (fun _ => Unit) .bool →
        Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)) →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)}
    (hmc : ∀ k, (∀ b, (k b).callsOk allowed exits) → (mc k).callsOk allowed exits)
    {k : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys}
    (hk : (k f locs stk1 checked).callsOk allowed exits) :
    (emitBrIfBranch ctx f locs stk1 labs checked depth mc k).callsOk allowed exits := by
  simp only [emitBrIfBranch]; wasm_pop_all
  exact hmc _ fun _ => ⟨trivial, hk⟩

private theorem lowerResolvedIf_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
    (stk1 : List (SVal (fun _ => Unit))) (checked : CheckedBnd) (ft : WFuncTy)
    (thenBody elseBody : List WInstr)
    {mc : (Arg (fun _ => Unit) .bool →
        Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)) →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)}
    (hmc : ∀ k, (∀ b, (k b).callsOk allowed exits) → (mc k).callsOk allowed exits)
    {bt be : WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys → List (SVal (fun _ => Unit)) →
      WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys →
      Expr (fun _ => Unit) (fun _ => Unit) (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall, (∀ f' l' s' c', (fall f' l' s' c').callsOk allowed exits) →
      (bt lbl initStk fall).callsOk allowed exits)
    (hbe : ∀ lbl initStk fall, (∀ f' l' s' c', (fall f' l' s' c').callsOk allowed exits) →
      (be lbl initStk fall).callsOk allowed exits)
    {after : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c', (after f' l' s' c').callsOk allowed exits) :
    (lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt be after).callsOk allowed
      exits := by
  simp only [lowerResolvedIf]; wasm_pop_all
  refine lowerGroupJoin_callsOk ctx allowed exits ft _ locs _ checked _ _ (fun _ fall hfall =>
    hmc _ fun _ => ⟨hbt _ _ fall hfall, hbe _ _ fall hfall⟩) hafter

private theorem lowerSeq_callsOk_aux (ctx : WLowerCtx) (allowed : List SigEntry) (exits : List Sym)
    (p : Nat → Bool)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      ctx.funcs[fnIdx]? = some callee → ctx.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed) :
    ∀ (sz : Nat) (vc mb ml0 ab f : Arg (fun _ => Unit) T.i64)
      (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal (fun _ => Unit)))
      (labs : List (WLabel (fun _ => Unit) (fun _ => Unit) ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr) (_hsz : sizeOf instrs ≤ sz)
      (_hp : wasmSeqCallsPred p instrs = true)
      (k : WCont (fun _ => Unit) (fun _ => Unit) ctx.locTys ctx.retTys),
      (∀ f' l' s' c', (k f' l' s' c').callsOk allowed exits) →
      (lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k).callsOk allowed exits := by
  intro sz; induction sz using Nat.strongRecOn with | _ sz ih =>
  intro vc mb ml0 ab f locs stk labs checked instrs hsz hp k hk
  cases instrs with
  | nil => simp only [lowerSeq]; exact hk f locs stk checked
  | cons i rest =>
    simp only [wasmSeqCallsPred, Bool.and_eq_true] at hp
    rcases hp with ⟨hi, hrest⟩
    have hlt {b : List WInstr} (h : sizeOf b < sizeOf (i :: rest)) : sizeOf b < sz :=
      Nat.lt_of_lt_of_le h hsz
    let hafter := fun (f' : Arg (fun _ => Unit) T.i64) l' s' c' =>
      ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest (Nat.le_refl _) hrest k hk
    cases hc : isCtrlInstr i
    case false =>
      rw [lowerSeq_simple_step (hi := hc)]; dsimp only
      have hfb (f0 : Arg (fun _ => Unit) T.i64) :=
        lowerSimpleInstr_callsOk ctx allowed exits p hcal vc mb ml0 ab f0 locs stk labs checked
          rest i hi _ hafter
      wasm_seq_fused! hfb, rest, rest', (
        simp only [wasmSeqCallsPred, Bool.and_eq_true] at hrest
        rcases hrest with ⟨hnext, hrest'⟩
        let hafter' := fun (f' : Arg (fun _ => Unit) T.i64) l' s' c' =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f' l' s' labs c' rest' (Nat.le_refl _) hrest'
            k hk
        refine orCmpFlag_callsOk allowed exits stk _ ?_ (hfb _) trivial
        intro b s1
        first
        | exact emitBrIfBranch_callsOk ctx allowed exits f locs s1 labs checked _
            (fun _ hk' => hk' b) (hafter' f locs s1 checked)
        | (wasm_pop_all
           cases ‹SVal (fun _ => Unit)› <;> cases ‹SVal (fun _ => Unit)› <;>
             simp only [Expr.callsOk] <;> first | exact trivial | exact hafter' f locs _ checked)
        | (wasm_pop_all
           simp only [wasmInstrCallsPred, Bool.and_eq_true] at hnext
           refine lowerResolvedIf_callsOk ctx allowed exits f locs s1 checked ‹_› _ _
             (fun _ hk' => hk' b) ?_ ?_ hafter'
           · exact fun _ _ fall hfall =>
               ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked _ (Nat.le_refl _)
                 hnext.1 fall hfall
           · exact fun _ _ fall hfall =>
               ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked _ (Nat.le_refl _)
                 hnext.2 fall hfall))
    cases i with
    | unreachable => simp only [lowerSeq]; exact trivial
    | br depth => simp only [lowerSeq]; wasm_pop_all; exact trivial
    | br_table targets defTarget =>
      simp only [lowerSeq]; wasm_pop_all
      exact emitBrTable_callsOk allowed exits ctx.locTys ctx.retTys labs locs f _ _ _ 0 targets
    | return_ => simp only [lowerSeq]; wasm_pop_all; exact trivial
    | block bt body =>
      simp only [lowerSeq]; wasm_pop_all
      exact lowerGroupJoin_callsOk ctx allowed exits ‹_› (writtenLocals ctx.locTys.length body)
        locs _ checked _ _
        (fun _ fall hfall => ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked body
          (Nat.le_refl _) hi fall hfall)
        hafter
    | loop bt body =>
      simp only [lowerSeq]; wasm_pop_all
      refine lowerGroupJoin_callsOk ctx allowed exits ‹_› (writtenLocals ctx.locTys.length body)
        locs _ checked _ _ (fun _ fall hfall => ?_) hafter
      exact ⟨⟨⟨trivial, ih _ (hlt (by simp +arith)) vc mb ml0 ab _ _ _ _ _ body (Nat.le_refl _)
        hi fall hfall⟩, trivial⟩, trivial⟩
    | if_ bt thenBody elseBody =>
      simp only [wasmInstrCallsPred, Bool.and_eq_true] at hi
      simp only [lowerSeq]; wasm_pop_all
      refine lowerResolvedIf_callsOk ctx allowed exits f locs _ checked ‹_› thenBody elseBody
        ?_ ?_ ?_ hafter
      · exact fun _ hk' => by simp only [Expr.callsOk]; exact hk' _
      · exact fun _ _ fall hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked thenBody (Nat.le_refl _)
            hi.1 fall hfall
      · exact fun _ _ fall hfall =>
          ih _ (hlt (by simp +arith)) vc mb ml0 ab f locs _ _ checked elseBody (Nat.le_refl _)
            hi.2 fall hfall
    | _ => contradiction

private theorem lowerFuncBodyCore_callsOk (ctx : WLowerCtx) (allowed : List SigEntry)
    (exits : List Sym) (p : Nat → Bool)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      ctx.funcs[fnIdx]? = some callee → ctx.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed)
    (vc mb ml0 ab f : Arg (fun _ => Unit) T.i64)
    (locs : Tup (Arg (fun _ => Unit)) (ctx.locTys.map WValTy.toTy)) (body : List WInstr)
    (hp : wasmSeqCallsPred p body = true) :
    (lowerFuncBodyCore (L := fun _ => Unit) ctx vc mb ml0 ab f locs body).callsOk allowed
      exits := by
  simp only [Expr.callsOk, Blocks.callsOk]; refine ⟨⟨trivial, trivial⟩, ?_⟩
  refine lowerSeq_callsOk_aux ctx allowed exits p hcal (sizeOf body) vc mb ml0 ab f locs [] _
    CheckedBnd.empty body (Nat.le_refl _) hp _ fun _ _ s' _ => by
      cases popArgsAux ctx.retTys s' with | none => exact trivial | some _ => exact trivial

/-- Every lowered function whose syntactic `.call` targets satisfy `p` only invokes callees
matching `p` at their lowered ABI signatures. -/
theorem lowerFn_callsOk_pred (m : WModule) (f : WFunc) (p : Nat → Bool)
    (allowed : List SigEntry) (exits : List Sym) (hp : wasmSeqCallsPred p f.body = true)
    (hcal : ∀ (fnIdx : Nat) (callee : WFunc) (ft : WFuncTy), p fnIdx = true →
      m.funcs[fnIdx]? = some callee → m.types[callee.typeIdx]? = some ft →
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ allowed) :
    (lowerFn m f).callsOk allowed exits := by
  simp only [Fn.callsOk, lowerFn, lowerFuncBody]
  let ft := (m.types[f.typeIdx]?).getD {}
  let ctx : WLowerCtx :=
    { types := m.types, funcs := m.funcs, hasMem := m.memory.isSome,
      memMaxBytes := (m.memory.map WMemSpec.maxBytes).getD 0#64,
      globals := m.globals, locTys := ft.params ++ f.locals, retTys := ft.results,
      auxBytes := m.auxBytes }
  refine withAuxBase_callsOk _ _ _ _ _ fun ab => ?_
  split
  · exact emitLoadMemLen_callsOk _ _ (.var ()) _ fun _ =>
      lowerFuncBodyCore_callsOk ctx _ _ p hcal _ _ _ ab _ _ f.body hp
  · exact lowerFuncBodyCore_callsOk ctx _ _ p hcal _ _ _ ab _ _ f.body hp

/-- Every lowered function only invokes intra-module functions at their lowered ABI signatures. -/
theorem lowerFn_callsOk (m : WModule) (f : WFunc) :
    (lowerFn m f).callsOk (lowerModule m).sigs (lowerModule m).exits := by
  refine lowerFn_callsOk_pred m f (fun _ => true) _ _ (wasmSeqCallsPred_true f.body) ?_
  intro _ callee cft _ hc hft
  have hsig : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_of_getElem? hc, rfl⟩, rfl⟩
  have hceq : (m.types[callee.typeIdx]?).getD {} = cft := by simp [hft]
  simp only [Fn.sig, lowerFn] at hsig; rw [hceq] at hsig; exact List.mem_append_left _ hsig

/-- Helper: when `m.funcs.map WFunc.name` is `Nodup`, any two functions with the same name are
identical. -/
private theorem func_eq_of_namesNodup {fs : List WFunc} (hnd : (fs.map WFunc.name).Nodup)
    {f₁ f₂ : WFunc} (h1 : f₁ ∈ fs) (h2 : f₂ ∈ fs) (heq : f₁.name = f₂.name) : f₁ = f₂ := by
  induction fs with
  | nil => cases h1
  | cons _ _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd heq.symm (hnd.1 f₂ h2')
    · exact absurd heq (hnd.1 f₁ h1')
    · exact ih hnd.2 h1' h2'

private theorem wasmSandboxStateEnv_callee (m : WModule) (callee : WFunc) (hmem : callee ∈ m.funcs)
    (ft : WFuncTy) (hft : m.types[callee.typeIdx]? = some ft)
    {vmCtx memBase curLen memCap auxBase f' : BitVec 64}
    {args : Tup Val (ft.params.map WValTy.toTy)} {mem' : Mem 64} {R : Mem 64 → Prop}
    (hm' : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase curLen memCap
      auxBase m.auxBytes R mem') :
    WasmSandboxStateEnv m f'.toNat callee.name (wasmAbiParams ft) (wasmAbiResults ft)
      (vmCtx, f', args) mem'
      (WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase curLen memCap auxBase
        f' m.auxBytes ft.results R)
      (fun _ _ _ _ => False) := by
  have hftEq : ft = (m.types[callee.typeIdx]?).getD {} := by simp [hft]
  subst hftEq
  exact ⟨callee, hmem, rfl, rfl, rfl, Nat.le_refl _, memBase, curLen, memCap, auxBase, R, hm',
    fun _ _ h => h⟩

private theorem wasmSandboxEnv_callee (m : WModule) (callee : WFunc) (hmem : callee ∈ m.funcs)
    (ft : WFuncTy) (hft : m.types[callee.typeIdx]? = some ft)
    {vmCtx memBase curLen memCap f' : BitVec 64} {args : Tup Val (ft.params.map WValTy.toTy)}
    {mem' : Mem 64} {R : Mem 64 → Prop}
    (hm' : WasmMemInv m.memory.isSome vmCtx memBase curLen memCap R mem') :
    WasmSandboxEnv m f'.toNat callee.name (wasmAbiParams ft) (wasmAbiResults ft)
      (vmCtx, f', args) mem' (WasmPost m.memory.isSome vmCtx memBase curLen memCap f' ft.results R)
      (fun _ _ _ _ => False) := by
  have hftEq : ft = (m.types[callee.typeIdx]?).getD {} := by simp [hft]
  subst hftEq; exact ⟨callee, hmem, rfl, rfl, rfl, Nat.le_refl _, memBase, curLen, memCap, R, hm',
    fun _ _ h => h⟩

private theorem wasmSandboxStateEnv_wp {m : WModule} (hnd : (m.funcs.map WFunc.name).Nodup)
    (hauxLe : m.auxBytes ≤ 2 ^ 32) {Γ : Env} {i : Nat} {f : WFunc} (hf : f ∈ m.funcs)
    {xs : Tup Val (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))} {mem : Mem 64}
    {Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))} {X : XPost}
    (hspec : WasmSandboxStateEnv m i f.name (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) xs mem Q X)
    (hcal : ∀ memBase curLen memCap auxBase R, xs.2.1.toNat ≤ i →
      WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) xs.1 memBase curLen memCap auxBase
        m.auxBytes R mem →
      WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1
        (wasmStateFrame (decide (0 < m.auxBytes)) xs.1 auxBase m.auxBytes R)) :
    Func.wp Γ (lowerFn m f).body xs mem Q X := by
  rcases hspec with ⟨f', hf', ha, hb, heq, hfuel, memBase, curLen, memCap, auxBase, R, hm, hpost⟩
  cases func_eq_of_namesNodup hnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hfuel hm hpost
  exact wp_mono hpost (fun _ _ _ _ h => h) _ mem
    (lowerFuncBody_state_wp m f _ hauxLe hm (hcal memBase curLen memCap auxBase R hfuel hm)
      (X := X))

private theorem wasmSandboxEnv_wp {m : WModule} (hnd : (m.funcs.map WFunc.name).Nodup)
    (haux : m.auxBytes = 0) {Γ : Env} {i : Nat} {f : WFunc} (hf : f ∈ m.funcs)
    {xs : Tup Val (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))} {mem : Mem 64}
    {Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))} {X : XPost}
    (hspec : WasmSandboxEnv m i f.name (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) xs mem Q X)
    (hcal : ∀ memBase curLen memCap R, xs.2.1.toNat ≤ i →
      WasmMemInv m.memory.isSome xs.1 memBase curLen memCap R mem →
      WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1 R) :
    Func.wp Γ (lowerFn m f).body xs mem Q X := by
  rcases hspec with ⟨f', hf', ha, hb, heq, hfuel, memBase, curLen, memCap, R, hm, hpost⟩
  cases func_eq_of_namesNodup hnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hfuel hm hpost
  exact wp_mono hpost (fun _ _ _ _ h => h) _ mem
    (lowerFuncBody_wp m f _ haux hm (hcal memBase curLen memCap R hfuel hm) (X := X))

/-- Universal state-general `ModuleSccOk` theorem under depth-decoupled `wasmLexRecIdx`: works
for ALL validated Wasm modules (both `auxBytes = 0` and isolated auxiliary buffer `auxBytes > 0`).
-/
theorem lowerModule_state_moduleSccOk {m : WModule} (hv : validateModule m = true) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmSandboxStateLexEnv m) Γext false (lowerModule m) := by
  have hnd := lowerModule_namesNodup hv
  have hauxLe := (validateModule_elim hv).2.2.2.2.1
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using hnd
  refine ⟨hnd, fun fn hfn => ?_⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  refine ⟨lowerFuncBody_wf m f _, lowerFn_callsOk m f, fun i xs mem Q X hspec =>
    wasmSandboxStateEnv_wp hfnd hauxLe hf hspec
      fun _ _ _ _ _ hfuel _ _ callee ft hc hft _ f' _ m' hlt hm' => ?_⟩
  have hcmem := List.mem_of_getElem? hc
  have hsig :
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ (lowerModule m).fns.map Fn.sig := by
    have hm2 : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hcmem, rfl⟩, rfl⟩
    simp only [Fn.sig, lowerFn, hft, Option.getD_some] at hm2; exact hm2
  exact Or.inl ⟨hsig, (i.1, f'.toNat), Prod.Lex.right _ (Nat.lt_of_lt_of_le hlt hfuel), Or.inl rfl,
    wasmSandboxStateEnv_callee m callee hcmem ft hft hm'⟩

/-- Universal state-general `Env.semScc` soundness theorem. -/
theorem lowerModule_state_semScc {m : WModule} (hv : validateModule m = true) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxStateEnv m i) ((lowerModule m).fns.map Fn.sig))
      (Env.semScc (lowerModule m) Γext) :=
  fun i => moduleSccOk_le_semScc (lowerModule_state_moduleSccOk hv Γext) (0, i)

/-- Universal state-general acyclic `ModuleOk` theorem. -/
theorem lowerModule_state_moduleOk {m : WModule} (hv : validateModule m = true)
    (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxStateEnvAny m) (lowerModule m) := by
  have hfnd := (validateModule_elim hv).1
  have hauxLe := (validateModule_elim hv).2.2.2.2.1
  refine Module.moduleOk_of_checkAcyclic hacyc (lowerModule_wf m) fun fn hfn xs mem Q X hspec => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn; rcases hspec with ⟨i, hi⟩
  exact wasmSandboxStateEnv_wp hfnd hauxLe hf hi
    fun _ _ _ _ _ _ _ _ callee ft hc hft _ f' _ m' _ hm' =>
      ⟨f'.toNat, wasmSandboxStateEnv_callee m callee (List.mem_of_getElem? hc) ft hft hm'⟩

/-- Universal `wasm_preserves_host_mem_state`: preserves arbitrary host frame `R` (outside
`vmCtx`, linear memory `[memBase, memBase + memCap)`, and isolated auxiliary buffer
`[auxBase, auxBase + auxBytes)` when `0 < m.auxBytes`) for EVERY validated Wasm module. -/
theorem wasm_preserves_host_mem_state {m : WModule} (hv : validateModule m = true)
    (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap auxBase fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase memLen memCap
      auxBase m.auxBytes R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase memLen
      memCap auxBase fuel m.auxBytes ((m.types[f.typeIdx]?).getD {}).results R ys mem' →
      Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  lowerModule_state_semScc hv Γext fuel.toNat _ _ _ _ _ _ _
    ⟨List.mem_map.mpr ⟨lowerFn m f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩,
     ⟨f, hf, rfl, rfl, rfl, Nat.le_refl _, memBase, memLen, memCap, auxBase, R, hmem, hpost⟩⟩

/-- Universal `ModuleSccOk` theorem (`auxBytes = 0`): EVERY validated Wasm module with
`m.auxBytes = 0` satisfies `ModuleSccOk` under depth-decoupled `wasmLexRecIdx` and
`WasmSandboxLexEnv m`. -/
theorem lowerModule_moduleSccOk {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmSandboxLexEnv m) Γext false (lowerModule m) := by
  have hnd := lowerModule_namesNodup hv
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using hnd
  refine ⟨hnd, fun fn hfn => ?_⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  refine ⟨lowerFuncBody_wf m f _, lowerFn_callsOk m f, fun i xs mem Q X hspec =>
    wasmSandboxEnv_wp hfnd haux hf hspec
      fun _ _ _ _ hfuel _ _ callee ft hc hft _ f' _ m' hlt hm' => ?_⟩
  have hcmem := List.mem_of_getElem? hc
  have hsig :
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ (lowerModule m).fns.map Fn.sig := by
    have hm2 : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hcmem, rfl⟩, rfl⟩
    simp only [Fn.sig, lowerFn, hft, Option.getD_some] at hm2; exact hm2
  exact Or.inl ⟨hsig, (i.1, f'.toNat), Prod.Lex.right _ (Nat.lt_of_lt_of_le hlt hfuel), Or.inl rfl,
    wasmSandboxEnv_callee m callee hcmem ft hft hm'⟩

/-- Universal `Env.semScc` soundness theorem (`auxBytes = 0`): ANY validated Wasm module `m`
with `m.auxBytes = 0` embeds `WasmSandboxEnv m` into `Env.semScc (lowerModule m) Γext`. -/
theorem lowerModule_semScc {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv m i) ((lowerModule m).fns.map Fn.sig))
      (Env.semScc (lowerModule m) Γext) :=
  fun i => moduleSccOk_le_semScc (lowerModule_moduleSccOk hv haux Γext) (0, i)

/-- Acyclic `ModuleOk` theorem (`auxBytes = 0`). -/
theorem lowerModule_moduleOk {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny m) (lowerModule m) := by
  have hfnd := (validateModule_elim hv).1
  refine Module.moduleOk_of_checkAcyclic hacyc (lowerModule_wf m) fun fn hfn xs mem Q X hspec => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn; rcases hspec with ⟨i, hi⟩
  exact wasmSandboxEnv_wp hfnd haux hf hi fun _ _ _ _ _ _ _ callee ft hc hft _ f' _ m' _ hm' =>
    ⟨f'.toNat, wasmSandboxEnv_callee m callee (List.mem_of_getElem? hc) ft hft hm'⟩

/-- Primary user-facing theorem (`auxBytes = 0`): ANY validated Wasm module with `m.auxBytes = 0`
preserves arbitrary host memory `R` outside the 24-byte `vmCtx` + backing guest region. -/
theorem wasm_preserves_host_mem {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv m.memory.isSome vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost m.memory.isSome vmCtx memBase memLen memCap fuel
      ((m.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  lowerModule_semScc hv haux Γext fuel.toNat _ _ _ _ _ _ _
    ⟨List.mem_map.mpr ⟨lowerFn m f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩,
     ⟨f, hf, rfl, rfl, rfl, Nat.le_refl _, memBase, memLen, memCap, R, hmem, hpost⟩⟩

mutual
/-- Check that all `.call` targets inside `i` have function index `< bound`. -/
@[expose] def wasmInstrCallsBelow (bound : Nat) : WInstr → Bool
  | .block _ body => wasmSeqCallsBelow bound body
  | .loop _ body => wasmSeqCallsBelow bound body
  | .if_ _ t e => wasmSeqCallsBelow bound t && wasmSeqCallsBelow bound e
  | .call fnIdx => decide (fnIdx < bound)
  | _ => true

/-- Check that all `.call` targets in an instruction sequence have function index `< bound`. -/
@[expose] def wasmSeqCallsBelow (bound : Nat) : List WInstr → Bool
  | [] => true
  | i :: rest => wasmInstrCallsBelow bound i && wasmSeqCallsBelow bound rest
end

/-- Check that every function in `fs` (starting at index `idx`) only calls earlier functions. -/
@[expose] def wasmAcyclicAux (idx : Nat) : List WFunc → Bool
  | [] => true
  | f :: fs => wasmSeqCallsBelow idx f.body && wasmAcyclicAux (idx + 1) fs

/-- Decidable syntactic callee-first acyclicity check on a `WModule`. -/
@[expose] def wasmAcyclic (m : WModule) : Bool := wasmAcyclicAux 0 m.funcs

private theorem lowerSimpleInstr_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (fs : List WFunc) (bound : Nat) (hfs : ctx.funcs = fs)
    (vc mb ml0 ab f : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
    (rest : List WInstr) (instr : WInstr)
    (hb : wasmInstrCallsBelow bound instr = true) (k : WCont V L ctx.locTys ctx.retTys) :
    lowerSimpleInstr { ctx with funcs := fs.take bound } vc mb ml0 ab f locs stk labs checked
        rest instr k =
      lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest instr k := by
  subst hfs; cases instr with
  | call fnIdx =>
    simp only [wasmInstrCallsBelow, decide_eq_true_eq] at hb
    simp only [lowerSimpleInstr, List.getElem?_take_of_lt hb]
  | br_if depth =>
    simp only [lowerSimpleInstr, emitBrIfBranch]; cases pop32 stk <;> cases labs[depth]? <;>
    first | rfl | (dsimp only; cases popArgsAux _ _ <;> rfl)
  | local_set idx | local_tee idx =>
    simp only [lowerSimpleInstr]; cases stk <;>
    first | rfl | (dsimp only; cases setLocal ctx.locTys locs idx _ <;> rfl)
  | load _ _ _ _ =>
    simp only [lowerSimpleInstr]; split
    · cases pop32WithOrigin stk with | none => rfl | some p =>
      rcases p with ⟨idx32, orig, _⟩; dsimp only
      cases idx32 <;> cases orig <;> simp only [emitMemAccess] <;> try (split <;> rfl)
    · rfl
  | store _ _ _ =>
    simp only [lowerSimpleInstr]; split
    · cases popExpectS _ stk with | none => rfl | some p1 =>
      dsimp only; cases pop32WithOrigin p1.2 with | none => rfl | some p2 =>
      rcases p2 with ⟨idx32, orig, _⟩; dsimp only
      cases idx32 <;> cases orig <;> simp only [emitMemAccess] <;> try (split <;> rfl)
    · rfl
  | aux_load _ _ | aux_store _ _ => simp only [lowerSimpleInstr] <;> try rfl
  | _ => simp only [lowerSimpleInstr] <;> try rfl

private theorem lowerGroupJoin_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (funcs' : List WFunc) (ft : WFuncTy) (modMask : List Bool)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy)) (sa : List (SVal V)) (checked : CheckedBnd)
    (body₁ body₂ : WLabel V L ctx.locTys → WCont V L ctx.locTys ctx.retTys →
      Expr V L (wasmRetSig ctx.retTys))
    (after₁ after₂ : WCont V L ctx.locTys ctx.retTys)
    (hbody : ∀ lbl fall, body₁ lbl fall = body₂ lbl fall)
    (hafter : ∀ f' l' s' c', after₁ f' l' s' c' = after₂ f' l' s' c') :
    lowerGroupJoin { ctx with funcs := funcs' } ft modMask locs sa checked body₁ after₁ =
      lowerGroupJoin ctx ft modMask locs sa checked body₂ after₂ := by
  simp only [lowerGroupJoin]
  exact congr (congrArg Expr.group (funext fun ⟨_, ()⟩ =>
    congrArg (Blocks.cons · Blocks.nil) (funext fun ⟨_, _⟩ => hafter _ _ _ _)))
    (funext fun ⟨_, ()⟩ => hbody _ _)

private theorem orCmpFlag_congr {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (trap : Expr V L rs) (stk : List (SVal V)) (instr : WInstr)
    {k₁ k₂ : Arg V .bool → List (SVal V) → Expr V L rs} (hk : ∀ b s, k₁ b s = k₂ b s)
    {fb₁ fb₂ : Unit → Expr V L rs} (hfb : fb₁ () = fb₂ ()) :
    orCmpFlag trap stk k₁ fb₁ instr = orCmpFlag trap stk k₂ fb₂ instr := by
  cases instr with
  | eqz w =>
    cases w <;> cases stk with | nil => rfl | cons x r =>
    cases x <;> simp only [orCmpFlag, emitEqzFlag] <;>
      first | rfl | exact congrArg (Expr.let_ _) (funext fun b => hk (.var b.1) r)
  | relop w op =>
    simp only [orCmpFlag]
    cases popExpectS w stk with | none => rfl | some p1 =>
    dsimp only; cases popExpectS w p1.2 with | none => rfl | some p2 =>
    cases w <;> simp only [emitRelOpFlag] <;>
      exact congrArg (Expr.let_ _) (funext fun cb => hk (.var cb.1) p2.2)
  | _ => exact hfb

private theorem emitBrIfBranch_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (funcs' : List WFunc) (f : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal V))
    (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd) (depth : Nat)
    {mc : (Arg V .bool → Expr V L (wasmRetSig ctx.retTys)) →
      Expr V L (wasmRetSig ctx.retTys)}
    (hmc : ∀ k₁ k₂ : Arg V .bool → Expr V L (wasmRetSig ctx.retTys),
      (∀ b, k₁ b = k₂ b) → mc k₁ = mc k₂)
    {k₁ k₂ : WCont V L ctx.locTys ctx.retTys}
    (hk : ∀ f' l' s' c', k₁ f' l' s' c' = k₂ f' l' s' c') :
    emitBrIfBranch { ctx with funcs := funcs' } f locs stk1 labs checked depth mc k₁ =
      emitBrIfBranch ctx f locs stk1 labs checked depth mc k₂ := by
  simp only [emitBrIfBranch]; cases labs[depth]? with | none => rfl | some lbl =>
  dsimp only; cases popArgsAux lbl.argTys stk1 with | none => rfl | some _ =>
  exact hmc _ _ fun taken => congrArg (Expr.jnz taken _) (hk f locs stk1 checked)

private theorem lowerResolvedIf_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (funcs' : List WFunc) (f : Arg V T.i64)
    (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy)) (stk1 : List (SVal V))
    (checked : CheckedBnd) (ft : WFuncTy) (thenBody elseBody : List WInstr)
    {mc : (Arg V .bool → Expr V L (wasmRetSig ctx.retTys)) →
      Expr V L (wasmRetSig ctx.retTys)}
    (hmc : ∀ k₁ k₂ : Arg V .bool → Expr V L (wasmRetSig ctx.retTys),
      (∀ b, k₁ b = k₂ b) → mc k₁ = mc k₂)
    {bt₁ bt₂ be₁ be₂ : WLabel V L ctx.locTys → List (SVal V) →
      WCont V L ctx.locTys ctx.retTys → Expr V L (wasmRetSig ctx.retTys)}
    (hbt : ∀ lbl initStk fall, bt₁ lbl initStk fall = bt₂ lbl initStk fall)
    (hbe : ∀ lbl initStk fall, be₁ lbl initStk fall = be₂ lbl initStk fall)
    {after₁ after₂ : WCont V L ctx.locTys ctx.retTys}
    (hafter : ∀ f' l' s' c', after₁ f' l' s' c' = after₂ f' l' s' c') :
    lowerResolvedIf { ctx with funcs := funcs' } f locs stk1 checked ft thenBody elseBody
        mc bt₁ be₁ after₁ =
      lowerResolvedIf ctx f locs stk1 checked ft thenBody elseBody mc bt₂ be₂ after₂ := by
  simp only [lowerResolvedIf]; cases popArgsAux ft.params stk1 with | none => rfl | some _ =>
  exact lowerGroupJoin_take_eq ctx funcs' ft _ locs _ checked _ _ _ _
    (fun _ _ => hmc _ _ fun isTrue =>
      congr (congrArg (Expr.jnz isTrue) (hbt _ _ _)) (hbe _ _ _))
    hafter

private theorem lowerSeq_take_eq_aux {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (fs : List WFunc) (bound : Nat) (hfs : ctx.funcs = fs) (sz : Nat) :
    ∀ (vc mb ml0 ab f : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
      (stk : List (SVal V)) (labs : List (WLabel V L ctx.locTys)) (checked : CheckedBnd)
      (instrs : List WInstr), sizeOf instrs ≤ sz → wasmSeqCallsBelow bound instrs = true →
      ∀ (k₁ k₂ : WCont V L ctx.locTys ctx.retTys),
        (∀ f' l' s' c', k₁ f' l' s' c' = k₂ f' l' s' c') →
        lowerSeq { ctx with funcs := fs.take bound } vc mb ml0 ab f locs stk labs checked instrs
            k₁ =
          lowerSeq ctx vc mb ml0 ab f locs stk labs checked instrs k₂ := by
  induction sz with
  | zero => intro _ _ _ _ _ _ _ _ _ instrs hsz _ _ _ hk; cases instrs with
    | nil => simp only [lowerSeq]; exact hk _ _ _ _
    | cons _ _ => simp +arith at hsz
  | succ sz ih =>
    intro vc mb ml0 ab f locs stk labs checked instrs hsz hb k₁ k₂ hk
    cases instrs with
    | nil => simp only [lowerSeq]; exact hk f locs stk checked
    | cons instr rest =>
      have hsle {b : List WInstr} (h : sizeOf b < sizeOf (instr :: rest)) : sizeOf b ≤ sz :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h hsz)
      simp only [wasmSeqCallsBelow, Bool.and_eq_true] at hb; rcases hb with ⟨hi, hrest⟩
      have hsr : sizeOf rest ≤ sz := hsle (by simp +arith)
      cases hc : isCtrlInstr instr
      case false =>
        rw [lowerSeq_simple_step (hi := hc), lowerSeq_simple_step (hi := hc)]; dsimp only
        have hfb (j : WInstr) (hj : wasmInstrCallsBelow bound j = true) :
            lowerSimpleInstr { ctx with funcs := fs.take bound } vc mb ml0 ab f locs stk labs
                checked rest j
              (fun f' l' s' c' =>
                lowerSeq { ctx with funcs := fs.take bound } vc mb ml0 ab f' l' s' labs c' rest
                  k₁) =
            lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest j
              (fun f' l' s' c' => lowerSeq ctx vc mb ml0 ab f' l' s' labs c' rest k₂) := by
          rw [lowerSimpleInstr_take_eq ctx fs bound hfs vc mb ml0 ab f locs stk labs checked rest j
            hj]
          exact congrArg (lowerSimpleInstr ctx vc mb ml0 ab f locs stk labs checked rest j)
            (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
              ih _ _ _ _ _ _ _ _ _ rest hsr hrest k₁ k₂ hk)
        split
        · cases rest with
          | nil => exact hfb _ hi
          | cons next rest' =>
            simp only [wasmSeqCallsBelow, Bool.and_eq_true] at hrest
            rcases hrest with ⟨hnext, hrest'⟩
            have hsr' : sizeOf rest' ≤ sz := hsle (by simp +arith)
            cases next with
            | br_if depth =>
              dsimp only
              exact orCmpFlag_congr _ stk _ (fun b s1 =>
                emitBrIfBranch_take_eq ctx (fs.take bound) f locs s1 labs checked depth
                  (fun _ _ hk' => hk' b) fun _ _ _ _ =>
                    ih _ _ _ _ _ _ _ _ _ rest' hsr' hrest' k₁ k₂ hk) (hfb _ hi)
            | select =>
              dsimp only
              refine orCmpFlag_congr _ stk _ (fun b s1 => ?_) (hfb _ hi)
              cases s1 with | nil => rfl | cons v₂ r2 =>
              cases r2 with | nil => rfl | cons v₁ r3 =>
              cases v₁ <;> cases v₂ <;> simp only [emitSelectFlag] <;>
                first | rfl | exact congrArg (Expr.let_ _) (funext fun res =>
                  ih _ _ _ _ _ _ _ _ _ rest' hsr' hrest' k₁ k₂ hk)
            | if_ bt thenBody elseBody =>
              dsimp only
              simp only [wasmInstrCallsBelow, Bool.and_eq_true] at hnext
              refine orCmpFlag_congr _ stk _ (fun b s1 => ?_) (hfb _ hi)
              cases bt.resolve ctx.types with | none => rfl | some ft =>
              exact lowerResolvedIf_take_eq ctx (fs.take bound) f locs s1 checked ft thenBody
                elseBody (fun _ _ hk' => hk' b)
                (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ thenBody (hsle (by simp +arith)) hnext.1 _ _
                  fun _ _ _ _ => rfl)
                (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ elseBody (hsle (by simp +arith)) hnext.2 _ _
                  fun _ _ _ _ => rfl)
                fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest' hsr' hrest' k₁ k₂ hk
            | _ => exact hfb _ hi
        · exact hfb _ hi
      cases instr with
      | block bt body =>
        simp only [wasmInstrCallsBelow] at hi; simp only [lowerSeq]
        cases bt.resolve ctx.types with | none => rfl | some ft =>
        dsimp only; cases popArgsAux ft.params stk with | none => rfl | some _ =>
        exact lowerGroupJoin_take_eq ctx (fs.take bound) ft
          (writtenLocals ctx.locTys.length body) locs _ checked _ _ _ _
          (fun _ _ => ih _ _ _ _ _ _ _ _ _ body (hsle (by simp +arith)) hi _ _
            fun _ _ _ _ => rfl)
          (fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest hsr hrest _ _ hk)
      | loop bt body =>
        simp only [wasmInstrCallsBelow] at hi; simp only [lowerSeq]
        cases bt.resolve ctx.types with | none => rfl | some ft =>
        dsimp only; cases popArgsAux ft.params stk with | none => rfl | some _ =>
        refine lowerGroupJoin_take_eq ctx (fs.take bound) ft
          (writtenLocals ctx.locTys.length body) locs _ checked _ _ _ _
          (fun _ _ => congrArg (Expr.group · _) (funext fun _ =>
            congrArg (Blocks.cons · Blocks.nil) (funext fun _ =>
              congrArg (Expr.let_ _) (funext fun _ => congrArg (Expr.jnz _ _)
                (congrArg (Expr.let_ _) (funext fun _ =>
                  ih _ _ _ _ _ _ _ _ _ body (hsle (by simp +arith)) hi _ _
                    fun _ _ _ _ => rfl))))))
          (fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest hsr hrest _ _ hk)
      | if_ bt thenBody elseBody =>
        simp only [wasmInstrCallsBelow, Bool.and_eq_true] at hi; simp only [lowerSeq]
        cases bt.resolve ctx.types with | none => rfl | some ft =>
        dsimp only; cases pop32 stk with | none => rfl | some _ =>
        exact lowerResolvedIf_take_eq ctx (fs.take bound) f locs _ checked ft thenBody elseBody
          (fun _ _ hk' => congrArg (Expr.let_ _)
            (funext fun isTrue : Tup V [.bool] => hk' (.var isTrue.1)))
          (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ thenBody (hsle (by simp +arith)) hi.1 _ _
            fun _ _ _ _ => rfl)
          (fun _ _ _ => ih _ _ _ _ _ _ _ _ _ elseBody (hsle (by simp +arith)) hi.2 _ _
            fun _ _ _ _ => rfl)
          fun _ _ _ _ => ih _ _ _ _ _ _ _ _ _ rest hsr hrest _ _ hk
      | unreachable => simp only [lowerSeq]
      | br depth =>
        simp only [lowerSeq]; cases labs[depth]? <;>
        first | rfl | (dsimp only; cases popArgsAux _ _ <;> rfl)
      | br_table _ defT =>
        simp only [lowerSeq]; cases pop32 stk <;> cases labs[defT]? <;>
        first | rfl | (dsimp only; cases popArgsAux _ _ <;> rfl)
      | return_ => simp only [lowerSeq]; cases popArgsAux ctx.retTys stk <;> rfl
      | _ => contradiction

private theorem lowerFuncBodyCore_take_eq {V : Ty → Type} {L : List Ty → Type}
    (ctx : WLowerCtx) (fs : List WFunc) (bound : Nat) (hfs : ctx.funcs = fs)
    (vc mb ml0 ab f : Arg V T.i64) (locs : Tup (Arg V) (ctx.locTys.map WValTy.toTy))
    (body : List WInstr) (hb : wasmSeqCallsBelow bound body = true) :
    lowerFuncBodyCore (L := L) { ctx with funcs := fs.take bound } vc mb ml0 ab f locs body =
      lowerFuncBodyCore (L := L) ctx vc mb ml0 ab f locs body :=
  congrArg (Expr.group _) (funext fun _ =>
    lowerSeq_take_eq_aux ctx fs bound hfs (sizeOf body) vc mb ml0 ab f locs [] _ CheckedBnd.empty
      body (Nat.le_refl _) hb _ _
      (fun _ _ s _ => by dsimp only; cases popArgsAux ctx.retTys s <;> rfl))

private theorem lowerFuncBody_take_eq (m : WModule) (bound : Nat) (f : WFunc) (ft : WFuncTy)
    (hb : wasmSeqCallsBelow bound f.body = true) :
    lowerFuncBody { m with funcs := m.funcs.take bound } f ft = lowerFuncBody m f ft := by
  funext V L xs
  simp only [lowerFuncBody]
  let ctx : WLowerCtx :=
    { types := m.types, funcs := m.funcs, hasMem := m.memory.isSome,
      memMaxBytes := (m.memory.map WMemSpec.maxBytes).getD 0#64, globals := m.globals,
      locTys := ft.params ++ f.locals, retTys := ft.results, auxBytes := m.auxBytes }
  by_cases h0 : m.auxBytes == 0
  · simp only [withAuxBase, h0, ↓reduceIte]
    split
    · exact congrArg (Expr.load T.i64 _) (funext fun _ =>
        congrArg (Expr.let_ _) (funext fun _ => congrArg (Expr.load T.i64 _) (funext fun _ =>
          lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb)))
    · exact lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb
  · simp only [withAuxBase, h0, Bool.false_eq_true, ↓reduceIte, emitLoadAuxBase]
    refine congrArg (Expr.let_ _)
      (funext fun _ => congrArg (Expr.load T.i64 _) (funext fun _ => ?_))
    split
    · exact congrArg (Expr.load T.i64 _) (funext fun _ =>
        congrArg (Expr.let_ _) (funext fun _ => congrArg (Expr.load T.i64 _) (funext fun _ =>
          lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb)))
    · exact lowerFuncBodyCore_take_eq ctx m.funcs bound rfl _ _ _ _ _ _ f.body hb

private theorem lowerFn_callsOk_take (m : WModule) (bound : Nat) (f : WFunc)
    (hb : wasmSeqCallsBelow bound f.body = true) :
    (lowerFn m f).callsOk ((m.funcs.take bound).map (fun c => (lowerFn m c).sig)) [] := by
  have h1 := lowerFn_callsOk { m with funcs := m.funcs.take bound } f
  have hmodEq : (lowerModule { m with funcs := m.funcs.take bound }).sigs =
      (m.funcs.take bound).map (fun c => (lowerFn m c).sig) := by
    simp only [Module.sigs, lowerModule, List.map_map, List.map_nil, List.append_nil]; try rfl
  have hbodyEq :
      ((lowerFn { m with funcs := m.funcs.take bound } f).body (fun _ => Unit) (fun _ => Unit)
        (Tup.units (lowerFn { m with funcs := m.funcs.take bound } f).as)) =
      ((lowerFn m f).body (fun _ => Unit) (fun _ => Unit) (Tup.units (lowerFn m f).as)) := by
    simp only [lowerFn, lowerFuncBody_take_eq m bound f _ hb]
  rw [hmodEq] at h1
  change Expr.callsOk ((m.funcs.take bound).map (fun c => (lowerFn m c).sig)) []
      ((lowerFn { m with funcs := m.funcs.take bound } f).body (fun _ => Unit) (fun _ => Unit)
        (Tup.units (lowerFn { m with funcs := m.funcs.take bound } f).as)) at h1
  rwa [hbodyEq] at h1

private theorem wasmAcyclicAux_drop :
    ∀ (fs : List WFunc) (idx : Nat), wasmAcyclicAux idx fs = true →
      ∀ (k : Nat) (f : WFunc), fs[k]? = some f → wasmSeqCallsBelow (idx + k) f.body = true
  | [], _, _, _, _, hk => by cases hk
  | _ :: _, idx, ha, 0, _, hk => by
    cases hk; simp only [wasmAcyclicAux, Bool.and_eq_true] at ha; simpa using ha.1
  | _ :: rest, idx, ha, k + 1, f, hk => by
    simp only [wasmAcyclicAux, Bool.and_eq_true] at ha
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      wasmAcyclicAux_drop rest (idx + 1) ha.2 k f hk

/-- Universal acyclicity theorem: ANY validated callee-first Wasm module (`validateModule m = true`
and `wasmAcyclic m = true`) lowers to a QBE module satisfying `(lowerModule m).checkAcyclic = true`
without requiring kernel reduction of `lowerSeq`. -/
theorem lowerModule_checkAcyclic {m : WModule} (hv : validateModule m = true)
    (hacyc : wasmAcyclic m = true) : (lowerModule m).checkAcyclic = true := by
  have hnd : (lowerModule m).checkNamesNodup = true := by
    rw [Module.checkNamesNodup, listNodup_iff]; exact lowerModule_namesNodup hv
  have hcalls : Module.checkFnsCallsOk [] [] [] (m.funcs.map (lowerFn m)) = true := by
    refine checkFnsCallsOk_of_forall [] [] [] (m.funcs.map (lowerFn m)) fun pre fn post hsp => ?_
    have hfnEq : (m.funcs.map (lowerFn m))[pre.length]? = some fn := by
      rw [hsp, List.getElem?_append_right (Nat.le_refl _)]; simp
    rw [List.getElem?_map] at hfnEq
    cases hw : m.funcs[pre.length]? with
    | none => simp [hw] at hfnEq
    | some f =>
      simp only [hw, Option.map_some, Option.some.injEq] at hfnEq; subst hfnEq
      have htake : pre = (m.funcs.take pre.length).map (lowerFn m) := by
        have h1 : (m.funcs.map (lowerFn m)).take pre.length = pre := by rw [hsp, List.take_left]
        rw [← List.map_take] at h1; exact h1.symm
      have hsig :
          pre.map Fn.sig = (m.funcs.take pre.length).map (fun c => (lowerFn m c).sig) := by
        conv => lhs; rw [htake]
        rw [List.map_map]; rfl
      simpa [List.append_nil, hsig] using lowerFn_callsOk_take m pre.length f
        (by simpa using wasmAcyclicAux_drop m.funcs 0 hacyc pre.length f hw)
  simp only [Module.checkAcyclic, Bool.and_eq_true, lowerModule] at hnd ⊢; exact ⟨hnd, hcalls⟩

/-- Positional index of function `nm` in `fs` (0-based; `0` if absent). -/
@[expose] def wasmFnIdxAux (nm : Sym) : List WFunc → Nat
  | [] => 0
  | f :: rest => if f.name == nm then 0 else 1 + wasmFnIdxAux nm rest

/-- Positional index of function `nm` in `m.funcs` (0-based; `0` if absent). -/
@[expose] def wasmFnIdx (m : WModule) (nm : Sym) : Nat :=
  wasmFnIdxAux nm m.funcs

private theorem wasmFnIdxAux_getElem? :
    ∀ (fs : List WFunc) (_hnd : (fs.map WFunc.name).Nodup) {k : Nat} {f : WFunc},
      fs[k]? = some f → wasmFnIdxAux f.name fs = k
  | [], _, _, _, hk => by cases hk
  | g :: _, _, 0, f, hk => by
    cases hk; simp [wasmFnIdxAux]
  | g :: gs, hnd, k + 1, f, hk => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    have hne : (g.name == f.name) = false :=
      beq_false_of_ne fun heq => hnd.1 f (List.mem_of_getElem? hk) heq.symm
    simp only [wasmFnIdxAux, hne, Bool.false_eq_true, ↓reduceIte,
      wasmFnIdxAux_getElem? gs hnd.2 hk]
    omega

/-- Depth-decoupled `strict = true` `ModuleSccOk` theorem for callee-first acyclic modules
(`wasmAcyclic m = true`): stacks `idx.depth (k, fuel) = k` are bounded by `#funcs` rather than
execution `fuel` (`Prod.snd`). Works for arbitrary `m.auxBytes ≤ 2^32`. -/
theorem lowerModule_state_acyclic_moduleSccOk_strict {m : WModule}
    (hv : validateModule m = true) (hacyc : wasmAcyclic m = true) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmStateDepthLexEnv (wasmFnIdx m) m) Γext true
      (lowerModule m) := by
  have hnd := lowerModule_namesNodup hv
  have hauxLe := (validateModule_elim hv).2.2.2.2.1
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using hnd
  refine ⟨hnd, fun fn hfn => ?_⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  refine ⟨lowerFuncBody_wf m f _, lowerFn_callsOk m f, fun i xs mem Q X hspec => ?_⟩
  rcases hspec with ⟨hrank, f', hf', ha, hb, heq, hfuel, memBase, curLen, memCap, auxBase, R,
    hm, hpost⟩
  cases func_eq_of_namesNodup hfnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hrank hfuel hm hpost
  obtain ⟨k, hkf⟩ := List.mem_iff_getElem?.mp hf
  have hidx : wasmFnIdx m f.name = k := wasmFnIdxAux_getElem? m.funcs hfnd hkf
  have hkRank : k ≤ i.1 := hidx ▸ hrank
  have hbnd : wasmSeqCallsBelow k f.body = true := by
    simpa using wasmAcyclicAux_drop m.funcs 0 hacyc k f hkf
  have hbodyTake :
      lowerFuncBody m f ((m.types[f.typeIdx]?).getD {}) =
        lowerFuncBody { m with funcs := m.funcs.take k } f ((m.types[f.typeIdx]?).getD {}) :=
    (lowerFuncBody_take_eq m k f ((m.types[f.typeIdx]?).getD {}) hbnd).symm
  dsimp only [lowerFn]; rw [hbodyTake]
  refine wp_mono hpost (fun _ _ _ _ h => h) _ mem
    (lowerFuncBody_state_wp { m with funcs := m.funcs.take k } f _ hauxLe hm
      (fun j callee ft hj hft curLen' f' args' m' hlt hm' => ?_) (X := X))
  by_cases hjlt : j < k
  · have hmGet : m.funcs[j]? = some callee := by
      simpa [List.getElem?_take_of_lt hjlt] using hj
    have hcmem := List.mem_of_getElem? hmGet
    have hcmIdx : wasmFnIdx m callee.name = j := wasmFnIdxAux_getElem? m.funcs hfnd hmGet
    have hsig :
        (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ (lowerModule m).fns.map Fn.sig := by
      have hm2 : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hcmem, rfl⟩, rfl⟩
      simp only [Fn.sig, lowerFn, hft, Option.getD_some] at hm2; exact hm2
    have hdepLt : j < i.1 := Nat.lt_of_lt_of_le hjlt hkRank
    exact Or.inl ⟨hsig, (j, f'.toNat), Prod.Lex.left _ _ hdepLt,
      Or.inr (hcmIdx.symm ▸ hdepLt), hcmIdx ▸ Nat.le_refl _,
      wasmSandboxStateEnv_callee m callee hcmem ft hft hm'⟩
  · have hj' := hj; dsimp only at hj'
    rw [List.getElem?_take] at hj'; simp [hjlt] at hj'

/-- Depth-decoupled `strict = true` `ModuleSccOk` theorem (`auxBytes = 0`) for callee-first acyclic
modules (`wasmAcyclic m = true`), plugging directly into `LinkLfp.link_scc_static_of_scc`. -/
theorem lowerModule_acyclic_moduleSccOk_strict {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (hacyc : wasmAcyclic m = true) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmDepthLexEnv (wasmFnIdx m) m) Γext true
      (lowerModule m) := by
  have hst := lowerModule_state_acyclic_moduleSccOk_strict hv hacyc Γext
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using
      hst.nodup
  have hdec : decide (0 < m.auxBytes) = false := by simp [haux]
  refine ⟨hst.nodup, fun fn hfn => ?_⟩
  have hfnOk := hst.fnsOk fn hfn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  dsimp only [lowerFn] at hfnOk ⊢
  refine ⟨hfnOk.1, hfnOk.2.1, fun i xs mem Q X ⟨hrk, f', hf', ha, hb, heq, hfl, mb, ml, mc, R,
      hm, hpost⟩ => ?_⟩
  cases func_eq_of_namesNodup hfnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hfl hm hpost
  have hm' : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) xs.1 mb ml mc 0#64
      m.auxBytes R mem := by simpa [hdec, WasmStateMemInv, wasmStateFrame] using hm
  have hpost' : ∀ ys mem', WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) xs.1 mb ml mc
      0#64 xs.2.1 m.auxBytes ((m.types[f.typeIdx]?).getD {}).results R ys mem' →
      Q ys mem' := by simpa [hdec, WasmStatePost, wasmStateFrame] using hpost
  have hwp := hfnOk.2.2 i xs mem Q X
    ⟨hrk, f, hf, rfl, rfl, rfl, hfl, mb, ml, mc, 0#64, R, hm', hpost'⟩
  refine wp_env_mono (fun g as bs xs' m' Q' X' hg => ?_) _ mem hwp
  rcases hg with ⟨hsig, i', hlt, hdep, hri', f2, hf2, ha2, hb2, heq2, hfl2, mb2, ml2, mc2, ab2,
      R2, hm2, hpost2⟩ | hgext
  · have hm2' : WasmMemInv m.memory.isSome (ha2 ▸ xs').1 mb2 ml2 mc2
        (wasmStateFrame (decide (0 < m.auxBytes)) (ha2 ▸ xs').1 ab2 m.auxBytes R2) m' := hm2
    exact Or.inl ⟨hsig, i', hlt, hdep, hri', f2, hf2, ha2, hb2, heq2, hfl2, mb2, ml2, mc2,
      wasmStateFrame (decide (0 < m.auxBytes)) (ha2 ▸ xs').1 ab2 m.auxBytes R2, hm2', hpost2⟩
  · exact Or.inr hgext

end LeanQbe.T.Wasm
