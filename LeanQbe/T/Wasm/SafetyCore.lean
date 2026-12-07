module

public import LeanQbe.T.Wasm.BulkSafety
import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Wasm.WasmTactics

/-!
# Core Instruction WP & V3 Checked-Bounds Invariants (`LeanQbe.T.Wasm.SafetyCore`)

Proves `wp` lemmas for scalar/cast/comparison emitters, defines and proves `StkOriginOk` and
`CheckedInv` preservation invariants, bounds `scanFutureMaxEnd_bounds`, and proves
`emitMemAccess_wp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc

private theorem wp_let_bits2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    (hc : ∀ x y (P : Tup Val [.bits n] → Prop), (∀ r, P (r, ())) → OpCode.wp code (x, y, ()) P)
    {a b : Arg Val (.bits n)} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : ∀ r : Val (.bits n), wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (.mk code (a, b, ())) k) m := by
  rw [wp_let_]; exact hc a.val b.val _ hk

private theorem emitPopcntCore_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (n : Nat) (m1 m2 m4 mul sh : BitVec n) (x : Arg Val (.bits n))
    (k : Arg Val (.bits n) → Expr Val Cont rs) (hk : ∀ y, wp Γ Q X (k y) m) :
    wp Γ Q X (emitPopcntCore n m1 m2 m4 mul sh x k) m := by
  have hcLshr : ∀ x y (P : Tup Val [.bits n] → Prop), (∀ r, P (r, ())) →
      OpCode.wp (.lshr (.bits n)) (x, y, ()) P := fun _ _ _ h => h _
  have hcAnd : ∀ x y (P : Tup Val [.bits n] → Prop), (∀ r, P (r, ())) →
      OpCode.wp (.and (.bits n)) (x, y, ()) P := fun _ _ _ h => h _
  have hcSub : ∀ x y (P : Tup Val [.bits n] → Prop), (∀ r, P (r, ())) →
      OpCode.wp (.sub (.bits n)) (x, y, ()) P := fun _ _ _ h => h _
  have hcAdd : ∀ x y (P : Tup Val [.bits n] → Prop), (∀ r, P (r, ())) →
      OpCode.wp (.add (.bits n)) (x, y, ()) P := fun _ _ _ h => h _
  have hcMul : ∀ x y (P : Tup Val [.bits n] → Prop), (∀ r, P (r, ())) →
      OpCode.wp (.mul (.bits n)) (x, y, ()) P := fun _ _ _ h => h _
  simp only [emitPopcntCore]
  refine wp_let_bits2 hcLshr fun _ => wp_let_bits2 hcAnd fun _ =>
    wp_let_bits2 hcSub fun _ => wp_let_bits2 hcAnd fun _ =>
    wp_let_bits2 hcLshr fun _ => wp_let_bits2 hcAnd fun _ =>
    wp_let_bits2 hcAdd fun _ => wp_let_bits2 hcLshr fun _ =>
    wp_let_bits2 hcAdd fun _ => wp_let_bits2 hcAnd fun _ =>
    wp_let_bits2 hcMul fun _ => wp_let_bits2 hcLshr fun _ => hk _

private theorem emitPopcnt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (x : Arg Val w.toTy) (k : Arg Val w.toTy → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitPopcnt w x k) m := by
  cases w <;> exact emitPopcntCore_wp _ _ _ _ _ _ x k hk

theorem emitUnOp_wp {Γ : Env} {X : XPost} {hasMem : Bool}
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

theorem emitBinOp_wp {Γ : Env} {X : XPost} {hasMem : Bool}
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

theorem emitLoadCast_wp {Γ : Env} {X : XPost} {hasMem : Bool}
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

theorem emitStoreCast_wp {Γ : Env} {X : XPost} {hasMem : Bool}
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

theorem emitEqz_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (x : Arg Val w.toTy) (k : Arg Val T.i32 → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitEqz w x k) m := by
  cases w <;> simp only [emitEqz] <;> (repeat' wasm_wp_let) <;> exact hk _

private theorem emitRelOpFlag_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (op : WRelOp) (a b : Arg Val w.toTy) (k : Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitRelOpFlag w op a b k) m := by
  cases w <;> simp only [emitRelOpFlag] <;> (repeat' wasm_wp_let) <;> exact hk _

theorem emitRelOp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w : WValTy) (op : WRelOp) (a b : Arg Val w.toTy) (k : Arg Val T.i32 → Expr Val Cont rs)
    (hk : ∀ y, wp Γ Q X (k y) m) : wp Γ Q X (emitRelOp w op a b k) m := by
  cases w <;> simp only [emitRelOp] <;> (repeat' wasm_wp_let) <;> exact hk _

theorem orCmpFlag_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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

theorem StkOriginOk.nil {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} : StkOriginOk locTys locs [] :=
  fun _ h => by cases h

theorem StkOriginOk.sub {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s₁ s₂ : List (SVal Val)}
    (h : StkOriginOk locTys locs s₂) (hsub : ∀ x ∈ s₁, x ∈ s₂) : StkOriginOk locTys locs s₁ :=
  fun v hv => h v (hsub v hv)

theorem StkOriginOk.cons_none {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {a : Arg Val T.i32} {s : List (SVal Val)}
    (h : StkOriginOk locTys locs s) : StkOriginOk locTys locs (.i32 a none :: s) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact trivial
  · exact h v hv

theorem StkOriginOk.cons_i64 {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {a : Arg Val T.i64} {s : List (SVal Val)}
    (h : StkOriginOk locTys locs s) : StkOriginOk locTys locs (.i64 a :: s) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact trivial
  · exact h v hv

theorem StkOriginOk.cons_ofArg {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} (t : WValTy) {a : Arg Val t.toTy}
    {s : List (SVal Val)} (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs (SVal.ofArg t a :: s) := by
  cases t
  · exact h.cons_none
  · exact h.cons_i64

theorem StkOriginOk.pushArgsAux {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} :
    ∀ (ts : List WValTy) (args : Tup (Arg Val) (ts.map WValTy.toTy)) {s : List (SVal Val)},
      StkOriginOk locTys locs s → StkOriginOk locTys locs (pushArgsAux ts args s)
  | [], (), _, h => h
  | t :: ts, (_, as), _, h => StkOriginOk.pushArgsAux ts as (h.cons_ofArg t)

theorem StkOriginOk.of_popExpectS {locTys : List WValTy}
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

theorem StkOriginOk.of_pop32 {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s r : List (SVal Val)}
    {a : Arg Val T.i32} (hp : pop32 s = some (a, r)) (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs r := by
  cases s with | nil => cases hp | cons v tl =>
  cases v <;> simp only [pop32] at hp
  · cases hp; exact h.sub fun _ hx => List.mem_cons_of_mem _ hx
  · cases hp

theorem StkOriginOk.of_pop64 {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {s r : List (SVal Val)}
    {a : Arg Val T.i64} (hp : pop64 s = some (a, r)) (h : StkOriginOk locTys locs s) :
    StkOriginOk locTys locs r := by
  cases s with | nil => cases hp | cons v tl =>
  cases v <;> simp only [pop64] at hp
  · cases hp
  · cases hp; exact h.sub fun _ hx => List.mem_cons_of_mem _ hx

theorem StkOriginOk.of_pop32WithOrigin {locTys : List WValTy}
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

theorem StkOriginOk.of_popArgsAux {locTys : List WValTy}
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

theorem getLocalWithOrigin_val_ok :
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

theorem setLocal_getLocalVal32_self :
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

theorem StkOriginOk.clearStkOrigin {locTys : List WValTy}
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

theorem StkOriginOk.clearStkOriginMask {locTys : List WValTy} (mask : List Bool)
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

theorem CheckedInv.empty {locTys : List WValTy}
    {locs : Tup (Arg Val) (locTys.map WValTy.toTy)} {curLen : BitVec 64} :
    CheckedInv locTys locs curLen CheckedBnd.empty :=
  ⟨(fun _ h => by cases h), Nat.zero_le _⟩

theorem CheckedInv.mono {locTys : List WValTy}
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

theorem CheckedInv.copyOnSet {locTys : List WValTy}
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

theorem CheckedInv.filterMask {locTys : List WValTy} (mask : List Bool)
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

theorem emitMemAccess_wp {Γ : Env} {X : XPost} (ctx : WLowerCtx)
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

end LeanQbe.T.Wasm
