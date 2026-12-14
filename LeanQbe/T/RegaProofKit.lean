/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RegaLemmas1
public import LeanQbe.T.Logic.PeelTactics
public import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

/-!
# Shared Proof Automation Kit for `LeanQbe.T.Rega*` (`RegaProofKit`)

Consolidates monadic/conditional peeling, `@[scoped grind =]` `Trie` lookup/insert rules,
compositional 17-field `Agree` single-field update & frame-preservation lemmas, and shared
75-constructor `OpCode` shape eliminators across `LeanQbe/T/Rega*.lean`:

* Re-exports `LeanQbe.T.Logic.PeelTactics` (`peel1`, `peel_det`).
* Provides zero-`congrArg`, zero-`split` CPS eliminators and `peelO*` / `peelOpt*` / `peelIf*`
  tactics for `Option` and `Except` (`Res I`) chains (preventing quadratic `rw` proof duplication
  and avoiding `.splitter` / `.match_N.eq_*` public `.olean` realizations).
* Provides `@[scoped grind =]` `Trie` / `symArgScopeOk` lemmas and `Trie.find?_insert_elim`.
* Provides $O(1)$ compositional `Agree` update lemmas (`withMemDefs`, `withScr`, `withFlags`,
  `clearVolatile`, `bindNonVec`, `bindOptVec`, `insertDef`, `insertOptDef`, `pushRegFresh`,
  `pushRegZFresh`, `killWithScr`).
* Provides shared `OpCode.cases_*` shape eliminators factoring 75-constructor `OpCode.casesOn`
  dispatch out of heavy `FallsTo` / `Agree` / `TRel` motives.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

/-! ## 1. Scoped `grind` Rules & `Trie` Lookup/Insert Eliminators -/

namespace ProofKit

@[scoped grind =] public theorem trie_find?_empty {α : Type} (i : Nat) :
    (Trie.empty : Trie α).find? i = none := rfl

@[scoped grind =] public theorem trie_find?_insert {α : Type} (t : Trie α) (i j : Nat) (v : α) :
    (t.insert i v).find? j = if j = i then some v else t.find? j :=
  Trie.find?_insert t i j v

@[scoped grind =] public theorem trie_find?_insert_self {α : Type} (t : Trie α) (i : Nat) (v : α) :
    (t.insert i v).find? i = some v :=
  Trie.find?_insert_self t i v

@[scoped grind =] public theorem trie_getD_insert {α : Type} (t : Trie α) (i j : Nat) (v d : α) :
    (t.insert i v).getD j d = if j = i then v else t.getD j d :=
  Trie.getD_insert t i j v d

@[scoped grind =] public theorem symArgScopeOk_var (nv x : Nat) :
    symArgScopeOk nv (.var x) = Nat.ble (x + 1) nv := rfl

@[scoped grind =] public theorem symArgScopeOk_nv (nv : Nat) :
    symArgScopeOk (nv + 1) (.var nv) = true := scope_nv nv

end ProofKit

public theorem Trie.find?_insert_elim {α : Type} {t : Trie α} {k x : Nat} {v d : α} {P : Prop}
    (h : (t.insert k v).find? x = some d)
    (hself : x = k → v = d → P)
    (hne : x ≠ k → t.find? x = some d → P) : P := by
  by_cases hxk : x = k
  · subst hxk; rw [Trie.find?_insert_self] at h; exact hself rfl (Option.some.inj h)
  · rw [Trie.find?_insert_ne _ _ hxk] at h; exact hne hxk h

public theorem Trie.find?_optInsert_elim {α : Type} {t : Trie α} {k x : Nat}
    {v? : Option α} {d : α} {P : Prop}
    (h : (match v? with | some v => t.insert k v | none => t).find? x = some d)
    (hins : ∀ v, v? = some v → x = k → v = d → P)
    (hold : (∀ v, v? = some v → x ≠ k) → t.find? x = some d → P) : P := by
  cases v? with
  | none => exact hold (fun _ hs => by cases hs) h
  | some v =>
    exact Trie.find?_insert_elim h (hins v rfl) fun hne ht =>
      hold (fun _ _ => hne) ht

/-! ## 2. Zero-`congrArg` `Option` & `Except` CPS Peeling Eliminators -/

public theorem bind_some {α β : Type} {o : Option α} {f : α → Option β} {r : β} {P : Prop}
    (h : o.bind f = some r) (hk : ∀ a, o = some a → f a = some r → P) : P :=
  let ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.mp h; hk a h1 h2

public theorem bind_some2 {α₁ α₂ β : Type} {o : Option (α₁ × α₂)}
    {f : α₁ × α₂ → Option β} {r : β} {P : Prop}
    (h : o.bind f = some r) (hk : ∀ a₁ a₂, o = some (a₁, a₂) → f (a₁, a₂) = some r → P) : P :=
  bind_some h fun ⟨a₁, a₂⟩ => hk a₁ a₂

public theorem bind_some3 {α₁ α₂ α₃ β : Type} {o : Option (α₁ × α₂ × α₃)}
    {f : α₁ × α₂ × α₃ → Option β} {r : β} {P : Prop} (h : o.bind f = some r)
    (hk : ∀ a₁ a₂ a₃, o = some (a₁, a₂, a₃) → f (a₁, a₂, a₃) = some r → P) : P :=
  bind_some h fun ⟨a₁, a₂, a₃⟩ => hk a₁ a₂ a₃

public theorem bind_some4 {α₁ α₂ α₃ α₄ β : Type} {o : Option (α₁ × α₂ × α₃ × α₄)}
    {f : α₁ × α₂ × α₃ × α₄ → Option β} {r : β} {P : Prop} (h : o.bind f = some r)
    (hk : ∀ a₁ a₂ a₃ a₄, o = some (a₁, a₂, a₃, a₄) → f (a₁, a₂, a₃, a₄) = some r → P) : P :=
  bind_some h fun ⟨a₁, a₂, a₃, a₄⟩ => hk a₁ a₂ a₃ a₄

public theorem map_some {α β : Type} {o : Option α} {f : α → β} {r : β} {P : Prop}
    (h : o.map f = some r) (hk : ∀ a, o = some a → f a = r → P) : P :=
  let ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp h; hk a h1 h2

public theorem or_some {α : Type} {a b : Option α} {r : α} {P : Prop}
    (h : (a <|> b) = some r) (ha : a = some r → P) (hb : b = some r → P) : P :=
  (orElse_eq_some h).elim ha hb

public theorem ite_none_some {α : Type} {c : Bool} {x : Option α} {r : α} {P : Prop}
    (h : (if c then none else x) = some r) (hk : c = false → x = some r → P) : P := by
  cases c with | true => cases h | false => exact hk rfl h

public theorem ite_else_none_some {α : Type} {c : Bool} {x : Option α} {r : α} {P : Prop}
    (h : (if c then x else none) = some r) (hk : c = true → x = some r → P) : P := by
  cases c with | false => cases h | true => exact hk rfl h

public theorem ite_not_none_some {α : Type} {c : Bool} {x : Option α} {r : α} {P : Prop}
    (h : (if !c then none else x) = some r) (hk : c = true → x = some r → P) : P := by
  cases c with | false => cases h | true => exact hk rfl h

public theorem ite_none_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with | true => cases h | false => exact ⟨rfl, h⟩

public theorem ite_opt_eq_some {α : Type} {c : Bool} {x : Option α} {y : α}
    (h : (if c then x else none) = some y) : c = true ∧ x = some y := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

public theorem ite_some_none_eq_some {α : Type} {c : Bool} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩

public theorem match_opt_some {α β : Type} {o : Option α} {f : α → Option β} {r : β} {P : Prop}
    (h : (match o with | none => none | some a => f a) = some r)
    (hk : ∀ a, o = some a → f a = some r → P) : P := by
  cases o with | none => cases h | some a => exact hk a rfl h

public theorem ite_err_ok {α ε : Type} {b : Bool} {e : ε} {x : Except ε α} {r : α} {P : Prop}
    (h : (if b then .error e else x) = .ok r) (hk : b = false → x = .ok r → P) : P := by
  cases b with | true => cases h | false => exact hk rfl h

public theorem ite_not_err_ok {α ε : Type} {b : Bool} {e : ε} {x : Except ε α} {r : α} {P : Prop}
    (h : (if !b then .error e else x) = .ok r) (hk : b = true → x = .ok r → P) : P := by
  cases b with | false => cases h | true => exact hk rfl h

public theorem ite_else_err_ok_true {α ε : Type} {b : Bool} {e : ε} {x : Except ε α} {r : α}
    {P : Prop} (h : (if b then x else .error e) = .ok r) (hk : b = true → x = .ok r → P) : P := by
  cases b with | false => cases h | true => exact hk rfl h

public theorem ite_err_ok_val {α ε : Type} {b : Bool} {e : ε} {x : Except ε α} {r : α}
    (h : (if b then .error e else x) = .ok r) : x = .ok r := by
  cases b with | true => cases h | false => exact h

public section

/-- Discharges an absurd constructor equality (`none = some _`, `.error _ = .ok _`,
`false = true`, etc.) without generating an equation-compiler `.match_N` auxiliary constant or
embedding an unreduced LHS expression into the proof term. -/
fc_recipe! regaAbsurdR (t) := "
  try dsimp only at $t
  first
  | (change none = some _ at $t; exact Option.noConfusion $t)
  | (change some _ = none at $t; exact Option.noConfusion $t)
  | (change Except.error _ = Except.ok _ at $t; exact Except.noConfusion $t)
  | (change Except.ok _ = Except.error _ at $t; exact Except.noConfusion $t)
  | (change false = true at $t; exact Bool.noConfusion $t)
  | (change true = false at $t; exact Bool.noConfusion $t)
  | cases $t
  | exact nomatch $t"
macro "rega_absurd " t:fcRecipeArg : tactic => `(tactic| frecipe regaAbsurdR $t)

/-- Peeling `match o with | none => .error _ | some x => ...` at `t` without `.splitter`. -/
fc_recipe! regaPeelOR (h e x t) := "
  rcases $h : $e with _ | $x
  · rw [$h] at $t; frecipe regaAbsurdR $t
  rw [$h] at $t; try dsimp only at $t"
macro "rega_peelO " h:fcRecipeArg " : " e:term " => " x:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelOR $h ($e) $x $t)

/-- Peeling `match o with | none => .error _ | some (a, b) => ...` at `t` without `.splitter`. -/
fc_recipe! regaPeelO2R (h e a b t) := "
  rcases $h : $e with _ | ⟨$a, $b⟩
  · rw [$h] at $t; frecipe regaAbsurdR $t
  rw [$h] at $t; try dsimp only at $t"
macro "rega_peelO2 " h:fcRecipeArg " : " e:term " => " a:fcRecipeArg b:fcRecipeArg
    " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelO2R $h ($e) $a $b $t)

/-- Peeling `match r with | .error err => .error err | .ok (a,b,c,d) => ...` without `.splitter`. -/
fc_recipe! regaPeelOk4R (h e a b c d t) := "
  rcases $h : $e with _ | ⟨$a, $b, $c, $d⟩
  · rw [$h] at $t; frecipe regaAbsurdR $t
  rw [$h] at $t; try dsimp only at $t"
macro "rega_peelOk4 " h:fcRecipeArg " : " e:term " => " a:fcRecipeArg b:fcRecipeArg
    c:fcRecipeArg d:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelOk4R $h ($e) $a $b $c $d $t)

fc_recipe! regaPeelOk4AnonR (e a b c d t) :=
  "frecipe regaPeelOk4R _rega_h_tmp_ $e $a $b $c $d $t; clear _rega_h_tmp_"
macro "rega_peelOk4 " "_" " : " e:term " => " a:fcRecipeArg b:fcRecipeArg
    c:fcRecipeArg d:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelOk4AnonR ($e) $a $b $c $d $t)

/-- Zero-`split` peeling of `if (!)cond then (.error _ | none) else ...` at `t`. -/
fc_recipe! regaPeelFR (h t) := "
  have _rega_h_peel_ := $t; try clear $t
  first
  | (refine ite_not_err_ok _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)
  | (refine ite_not_none_some _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)
  | (refine ite_err_ok _rega_h_peel_ fun $h $t => ?_
     try clear _rega_h_peel_; try simp only [Bool.not_eq_true', Bool.not_eq_false] at $h)
  | (refine ite_none_some _rega_h_peel_ fun $h $t => ?_
     try clear _rega_h_peel_; try simp only [Bool.not_eq_true', Bool.not_eq_false] at $h)
  | (refine ite_else_err_ok_true _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)
  | (refine ite_else_none_some _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)"
macro "rega_peelF " h:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelFR $h $t)

fc_recipe! regaPeelFAnonR (t) := "frecipe regaPeelFR _rega_h_tmp_ $t; clear _rega_h_tmp_"
macro "rega_peelF " "_" " at " t:fcRecipeArg : tactic => `(tactic| frecipe regaPeelFAnonR $t)

/-- Zero-`split` peeling of `if (!)cond then .error _ else ...` at `t`. -/
fc_recipe! regaPeelErrR (h t) := "
  have _rega_h_peel_ := $t; try clear $t
  first
  | (refine ite_not_err_ok _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)
  | (refine ite_err_ok _rega_h_peel_ fun $h $t => ?_
     try clear _rega_h_peel_; try simp only [Bool.not_eq_true', Bool.not_eq_false] at $h)"
macro "rega_peelErr " h:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelErrR $h $t)

fc_recipe! regaPeelErrAnonR (t) := "frecipe regaPeelErrR _rega_h_tmp_ $t; clear _rega_h_tmp_"
macro "rega_peelErr " "_" " at " t:fcRecipeArg : tactic => `(tactic| frecipe regaPeelErrAnonR $t)

/-- Zero-`congrArg` peeling of `match o with | none => none | some x => ...` or `o.bind ...`. -/
fc_recipe! regaPeelOptR (h x t) := "
  have _rega_h_peel_ := $t; try clear $t
  first
  | (refine bind_some _rega_h_peel_ fun $x $h $t => ?_; try clear _rega_h_peel_)
  | (refine match_opt_some _rega_h_peel_ fun $x $h $t => ?_; try clear _rega_h_peel_)"
macro "rega_peelOpt " h:fcRecipeArg " => " x:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelOptR $h $x $t)

/-- Zero-`split` peeling of `if !cond then none else ...` / `if cond then ... else none`. -/
fc_recipe! regaPeelIfR (h t) := "
  have _rega_h_peel_ := $t; try clear $t
  first
  | (refine ite_not_none_some _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)
  | (refine ite_else_none_some _rega_h_peel_ fun $h $t => ?_; try clear _rega_h_peel_)
  | (refine ite_none_some _rega_h_peel_ fun $h $t => ?_
     try clear _rega_h_peel_; try simp only [Bool.not_eq_true', Bool.not_eq_false] at $h)"
macro "rega_peelIf " h:fcRecipeArg " at " t:fcRecipeArg : tactic =>
  `(tactic| frecipe regaPeelIfR $h $t)

fc_recipe! regaPeelIfAnonR (t) := "frecipe regaPeelIfR _rega_h_tmp_ $t; clear _rega_h_tmp_"
macro "rega_peelIf " "_" " at " t:fcRecipeArg : tactic => `(tactic| frecipe regaPeelIfAnonR $t)

end

/-! ## 3. Compositional 17-Field `Agree` Single-Field Update & Frame-Preservation Lemmas -/

section AgreeKit
variable {T : Target} {G : VCtx} {nv : Nat} {st : SymState T.toIsa}
  {s s' : T.mach.MData} {σ : List (BitVec 64)}

/-- Updating `st.memDefs` alone preserves `Agree` identically in $O(1)$. -/
public theorem Agree.withMemDefs (hA : Agree T G nv st s σ)
    (md' : Trie (Ty × Arg VNat i64)) :
    Agree T G nv { st with memDefs := md' } s σ :=
  { hA with }

/-- Updating `st.scrConsts` and `st.scrAddr` preserves `Agree` in $O(1)$. -/
public theorem Agree.withScr (hA : Agree T G nv st s σ)
    (scr' : List (T.Reg × BitVec 64)) (sa' : Option (ScrAddr T.Reg))
    (hscr : ScrOk T.mach T.frame.scratch scr' s)
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa' s) :
    Agree T G nv { st with scrConsts := scr', scrAddr := sa' } s σ :=
  { hA with scrConsts_ok := hscr, scrAddr_ok := hsa }

/-- Updating `st.flags` preserves `Agree` in $O(1)$. -/
public theorem Agree.withFlags (hA : Agree T G nv st s σ)
    (fl' : Option FlagFact) (hok : FlagFactOk T G s fl') (hlt : FlagFactScope nv fl') :
    Agree T G nv { st with flags := fl' } s σ :=
  { hA with flags_ok := hok, flags_lt := hlt }

/-- Clearing volatile straight-line state (`memDefs`, `flags`, `scrConsts`, `scrAddr`) in $O(1)$. -/
public theorem Agree.clearVolatile (hA : Agree T G nv st s σ) :
    Agree T G nv
      { st with memDefs := .empty, flags := none, scrConsts := [], scrAddr := none } s σ :=
  { hA with
    flags_ok := trivial, flags_lt := trivial,
    scrConsts_ok := scrOk_nil _ _ _, scrAddr_ok := trivial }

/-- Binding a non-vector variable `⟨t, x, nv⟩` without modifying `st` (no record eta needed). -/
public theorem Agree.bindNonVec (hA : Agree T G nv st s σ) {t : Ty} (x : Val t)
    (hty : ¬IsVecBankTy t) :
    Agree T (⟨t, x, nv⟩ :: G) (nv + 1) st s σ :=
  hA.bindSame x hty

/-- Binding `⟨t, x, nv⟩` with optional vector width `vecWidth? T.toIsa t`. -/
public theorem Agree.bindOptVec (hA : Agree T G nv st s σ) {t : Ty} (x : Val t)
    (hok : ¬IsVecBankTy t ∨ (vecWidth? T.toIsa t).isSome = true) :
    Agree T (⟨t, x, nv⟩ :: G) (nv + 1)
      { st with vecWidths := match vecWidth? T.toIsa t with
        | some w => st.vecWidths.insert nv w | none => st.vecWidths } s σ := by
  cases hw : vecWidth? T.toIsa t with
  | some w => exact hA.bindIns x hw
  | none =>
    rcases hok with hnv | his
    · exact hA.bindSame x hnv
    · rw [hw] at his; cases his

/-- Inserting a definition `df` at `k` into `st.defs` while discharging `SubZextOk` in $O(1)$. -/
public theorem Agree.insertDef (hA : Agree T G nv st s σ) {k : Nat} {df : DefFact}
    (hdef : DefOk G k df) (hlt : k < nv)
    (hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → y ≠ k) :
    Agree T G nv { st with defs := st.defs.insert k df } s σ where
  ctx_lt := hA.ctx_lt
  ctx_uniq := hA.ctx_uniq
  regs := hA.regs
  slots := hA.slots
  defs x d hx := Trie.find?_insert_elim hx (fun h1 h2 => h1 ▸ h2 ▸ hdef) fun _ h => hA.defs x d h
  vw := hA.vw
  regs_lt := hA.regs_lt
  slots_lt := hA.slots_lt
  defs_lt x d hx :=
    Trie.find?_insert_elim hx (fun h1 _ => h1 ▸ hlt) fun _ h => hA.defs_lt x d h
  vw_lt := hA.vw_lt
  vt := hA.vt
  zeroExt32_ok := hA.zeroExt32_ok
  flags_ok := hA.flags_ok
  flags_lt := hA.flags_lt
  scrConsts_ok := hA.scrConsts_ok
  scrAddr_ok := hA.scrAddr_ok
  subZext_ok y m c1 hsf := by
    obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
    refine ⟨hy, hm, fun b d => ?_, vx, hG, hR, hSg, hSz⟩
    dsimp only; rw [Trie.find?_insert_ne _ _ (hnsz y m c1 hsf)]; exact hnd b d

/-- Optional `st.defs` insertion (`match df? with | some df => ... | none => ...`). -/
public theorem Agree.insertOptDef (hA : Agree T G nv st s σ) {k : Nat} {df? : Option DefFact}
    (hdef : ∀ df, df? = some df → DefOk G k df ∧ k < nv)
    (hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → y ≠ k) :
    Agree T G nv
      { st with
        defs := match df? with | some df => st.defs.insert k df | none => st.defs } s σ := by
  cases df? with
  | none => exact hA
  | some df => exact hA.insertDef (hdef df rfl).1 (hdef df rfl).2 hnsz

/-- Pushing `(.var k, rl)` when `st.subZext` keys are strictly below `k`. -/
public theorem Agree.pushRegFresh (hA : Agree T G nv st s σ) {k : Nat}
    {rl : RegLoc T.Reg T.VReg T.Cond}
    (h : RegLocOk T.mach G s (.var k) rl) (hk : k < nv)
    (hszLt : ∀ y m c1, st.subZext.find? y = some (m, c1) → y < k) :
    Agree T G nv { st with regs := (.var k, rl) :: st.regs } s σ :=
  hA.pushReg h (Nat.ble_eq.mpr hk) fun _ m c1 hsf he => by
    cases he; exact Nat.lt_irrefl _ (hszLt _ m c1 hsf)

/-- Pushing `(.var k, rl)` and updating `zeroExt32` when `st.subZext` keys are `< k`. -/
public theorem Agree.pushRegZFresh (hA : Agree T G nv st s σ) {k : Nat}
    {rl : RegLoc T.Reg T.VReg T.Cond} (zExt : List T.Reg)
    (h : RegLocOk T.mach G s (.var k) rl) (hk : k < nv)
    (hz : ∀ r ∈ zExt, T.mach.getGpr s r = ((T.mach.getGpr s r).setWidth 32).setWidth 64)
    (hszLt : ∀ y m c1, st.subZext.find? y = some (m, c1) → y < k) :
    Agree T G nv { st with regs := (.var k, rl) :: st.regs, zeroExt32 := zExt } s σ :=
  hA.pushRegZ h (Nat.ble_eq.mpr hk) zExt hz fun _ m c1 hsf he => by
    cases he; exact Nat.lt_irrefl _ (hszLt _ m c1 hsf)

/-- Combined `Agree.kill` + `ScrOk` + `ScrAddrOk` frame step in $O(1)$. -/
public theorem Agree.killWithScr (hA : Agree T G nv st s σ)
    {gClob : List T.Reg} {vClob : List T.VReg} {fClob : FlagMask}
    (hfr : T.mach.Frame T.gpr.condReads s s' gClob vClob fClob)
    (scr' : List (T.Reg × BitVec 64)) (sa' : Option (ScrAddr T.Reg))
    (hscr : ScrOk T.mach T.frame.scratch scr' s')
    (hsa : ScrAddrOk T.mach T.frame.scratch T.gpr.scrAddrReg? sa' s') :
    Agree T G nv { st with
      regs := killRegs T.toIsa gClob vClob fClob st.regs
      zeroExt32 := killZeroExt gClob st.zeroExt32
      flags := killFlags T.toIsa fClob st.flags
      scrConsts := scr'
      scrAddr := sa' } s' σ :=
  (hA.kill hfr).withScr scr' sa' hscr hsa

/-- Preserves `Agree` across `afterCallState` whenever callee-saved `saved` GPRs agree. -/
public theorem Agree.afterCall (hA : Agree T G nv st s σ) {saved : List T.Reg}
    (hk : ∀ r ∈ saved, T.mach.getGpr s' r = T.mach.getGpr s r) :
    Agree T G nv (afterCallState T.toIsa saved st) s' σ :=
  { hA with
    regs := fun ⟨sa, rl⟩ hp => by
      obtain ⟨hp, hs⟩ := List.mem_filter.mp hp; have h := hA.regs (sa, rl) hp
      cases rl with
      | gpr r => show GprSym G _ sa; rwa [hk r (by simpa using hs)]
      | gprZ r =>
        have e := hk r (by simpa using hs)
        exact ⟨by show GprSym G _ sa; rw [e]; exact h.1, by show SymZ G _ sa; rw [e]; exact h.2⟩
      | vec _ | flag _ => rega_absurd hs
    regs_lt := fun p hp => hA.regs_lt p (List.mem_filter.mp hp).1
    zeroExt32_ok := fun r hr => by
      obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
      rw [hk r (List.contains_iff_mem.mp hr2)]; exact hA.zeroExt32_ok r hr1
    flags_ok := trivial, flags_lt := trivial
    scrConsts_ok := scrOk_nil _ _ _, scrAddr_ok := trivial
    subZext_ok := fun y m c1 hsf => by
      obtain ⟨hy, hm, hnd, vx, hG, hR, hSg, hSz⟩ := hA.subZext_ok y m c1 hsf
      refine ⟨hy, hm, hnd, vx, hG, fun ⟨sa, rl⟩ hp heq => ?_, hSg, hSz⟩
      obtain ⟨hp0, hs⟩ := List.mem_filter.mp hp; dsimp only at heq; subst heq
      cases rl with
      | gpr r' =>
        refine ⟨fun r hrr => ?_, fun _ hc => nomatch hc⟩
        rcases hrr with h | h <;> cases h
        rw [hk r' (by simpa using hs)]; exact (hR _ hp0 rfl).1 r' (.inl rfl)
      | gprZ r' =>
        refine ⟨fun r hrr => ?_, fun _ hc => nomatch hc⟩
        rcases hrr with h | h <;> cases h
        rw [hk r' (by simpa using hs)]; exact (hR _ hp0 rfl).1 r' (.inr rfl)
      | vec _ | flag _ => rega_absurd hs }

end AgreeKit

/-! ## 4. Shared 75-Constructor `OpCode` Shape Eliminators (1 `casesOn`, `Nat`-Tagged) -/

@[expose] public def opTag {sig ts : List Ty} : OpCode sig ts → Nat
  | .copy _ => 1 | .add _ => 2 | .sub _ => 3 | .mul _ => 4 | .neg _ => 5
  | .and _ => 6 | .or _ => 7 | .xor _ => 8
  | .shl _ => 9 | .lshr _ => 10 | .ashr _ => 11
  | .cmp _ _ _ _ => 12 | .select _ => 13
  | .zext _ _ => 14 | .sext _ _ => 15 | .trunc _ _ => 16 | .ofBool _ => 17
  | .addc _ => 18 | .subb _ => 19 | .umulw _ => 20 | .smulw _ => 21
  | .bitcast _ _ _ => 22 | .ffma _ => 23 | .vfcvt _ _ => 24 | .fcmp _ _ _ _ => 25
  | _ => 0

private theorem OpCode.cases_tag {sig ts : List Ty} (code : OpCode sig ts)
    {P : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (hcopy : ∀ t, P (.copy t)) (hadd : ∀ t, P (.add t)) (hsub : ∀ t, P (.sub t))
    (hmul : ∀ t, P (.mul t)) (hneg : ∀ t, P (.neg t))
    (hand : ∀ t, P (.and t)) (hor : ∀ t, P (.or t)) (hxor : ∀ t, P (.xor t))
    (hshl : ∀ t, P (.shl t)) (hlshr : ∀ t, P (.lshr t)) (hashr : ∀ t, P (.ashr t))
    (hcmp : ∀ co t m h, P (.cmp co t m h)) (hsel : ∀ t, P (.select t))
    (hzext : ∀ m n, P (.zext m n)) (hsext : ∀ m n, P (.sext m n))
    (htrunc : ∀ m n, P (.trunc m n)) (hofb : ∀ n, P (.ofBool n))
    (haddc : ∀ n, P (.addc n)) (hsubb : ∀ n, P (.subb n))
    (humw : ∀ n, P (.umulw n)) (hsmw : ∀ n, P (.smulw n))
    (hbc : ∀ t u h, P (.bitcast t u h)) (hfma : ∀ t, P (.ffma t))
    (hvfcvt : ∀ s d, P (.vfcvt s d)) (hfcmp : ∀ o t m h, P (.fcmp o t m h))
    (hother : opTag code = 0 → P code) : P code := by
  cases code <;> first
    | exact hcopy _ | exact hadd _ | exact hsub _ | exact hmul _ | exact hneg _
    | exact hand _ | exact hor _ | exact hxor _
    | exact hshl _ | exact hlshr _ | exact hashr _
    | exact hcmp _ _ _ _ | exact hsel _
    | exact hzext _ _ | exact hsext _ _ | exact htrunc _ _ | exact hofb _
    | exact haddc _ | exact hsubb _ | exact humw _ | exact hsmw _
    | exact hbc _ _ _ | exact hfma _ | exact hvfcvt _ _ | exact hfcmp _ _ _ _
    | exact hother rfl

private theorem OpCode.cases_tag_k {pred : Nat → Bool} {sig ts : List Ty} (code : OpCode sig ts)
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (other : ∀ {sig ts} (c : OpCode sig ts), pred (opTag c) = false → motive c)
    (h0 : pred 0 = false := by rfl)
    (copy : ∀ t, (pred 1 = false → motive (.copy t)) → motive (.copy t) :=
      by intro _ k; exact k rfl)
    (add : ∀ t, (pred 2 = false → motive (.add t)) → motive (.add t) :=
      by intro _ k; exact k rfl)
    (sub : ∀ t, (pred 3 = false → motive (.sub t)) → motive (.sub t) :=
      by intro _ k; exact k rfl)
    (mul : ∀ t, (pred 4 = false → motive (.mul t)) → motive (.mul t) :=
      by intro _ k; exact k rfl)
    (neg : ∀ t, (pred 5 = false → motive (.neg t)) → motive (.neg t) :=
      by intro _ k; exact k rfl)
    (and : ∀ t, (pred 6 = false → motive (.and t)) → motive (.and t) :=
      by intro _ k; exact k rfl)
    (or : ∀ t, (pred 7 = false → motive (.or t)) → motive (.or t) :=
      by intro _ k; exact k rfl)
    (xor : ∀ t, (pred 8 = false → motive (.xor t)) → motive (.xor t) :=
      by intro _ k; exact k rfl)
    (shl : ∀ t, (pred 9 = false → motive (.shl t)) → motive (.shl t) :=
      by intro _ k; exact k rfl)
    (lshr : ∀ t, (pred 10 = false → motive (.lshr t)) → motive (.lshr t) :=
      by intro _ k; exact k rfl)
    (ashr : ∀ t, (pred 11 = false → motive (.ashr t)) → motive (.ashr t) :=
      by intro _ k; exact k rfl)
    (cmp : ∀ co t m h, (pred 12 = false → motive (.cmp co t m h)) → motive (.cmp co t m h) :=
      by intro _ _ _ _ k; exact k rfl)
    (sel : ∀ t, (pred 13 = false → motive (.select t)) → motive (.select t) :=
      by intro _ k; exact k rfl)
    (zext : ∀ m n, (pred 14 = false → motive (.zext m n)) → motive (.zext m n) :=
      by intro _ _ k; exact k rfl)
    (sext : ∀ m n, (pred 15 = false → motive (.sext m n)) → motive (.sext m n) :=
      by intro _ _ k; exact k rfl)
    (trunc : ∀ m n, (pred 16 = false → motive (.trunc m n)) → motive (.trunc m n) :=
      by intro _ _ k; exact k rfl)
    (ofb : ∀ n, (pred 17 = false → motive (.ofBool n)) → motive (.ofBool n) :=
      by intro _ k; exact k rfl)
    (addc : ∀ n, (pred 18 = false → motive (.addc n)) → motive (.addc n) :=
      by intro _ k; exact k rfl)
    (subb : ∀ n, (pred 19 = false → motive (.subb n)) → motive (.subb n) :=
      by intro _ k; exact k rfl)
    (umw : ∀ n, (pred 20 = false → motive (.umulw n)) → motive (.umulw n) :=
      by intro _ k; exact k rfl)
    (smw : ∀ n, (pred 21 = false → motive (.smulw n)) → motive (.smulw n) :=
      by intro _ k; exact k rfl)
    (bc : ∀ t u h, (pred 22 = false → motive (.bitcast t u h)) → motive (.bitcast t u h) :=
      by intro _ _ _ k; exact k rfl)
    (fma : ∀ t, (pred 23 = false → motive (.ffma t)) → motive (.ffma t) :=
      by intro _ k; exact k rfl)
    (vfcvt : ∀ s d, (pred 24 = false → motive (.vfcvt s d)) → motive (.vfcvt s d) :=
      by intro _ _ k; exact k rfl)
    (fcmp : ∀ o t m h, (pred 25 = false → motive (.fcmp o t m h)) → motive (.fcmp o t m h) :=
      by intro _ _ _ _ k; exact k rfl) :
    motive code :=
  OpCode.cases_tag (P := fun c => (pred (opTag c) = false → motive c) → motive c) code
    copy add sub mul neg and or xor shl lshr ashr cmp sel zext sext trunc ofb
    addc subb umw smw bc fma vfcvt fcmp (fun h k => k (h.symm ▸ h0)) (other code)

/-- List-backed membership test on `opTag` that reduces by `rfl` on every concrete `OpCode`. -/
@[expose] public def opTagIn (mask : List Nat) (t : Nat) : Bool :=
  mask.any (Nat.beq · t)

public abbrev maskVecMem : List Nat := [23, 24]
public abbrev maskCmpFcmp : List Nat := [12, 25]

public abbrev maskAddSub : List Nat := [2, 3]
public abbrev maskMulw : List Nat := [20, 21]
public abbrev maskCarry : List Nat := [18, 19]
public abbrev maskElide : List Nat := [1, 14, 16, 17, 22]
public abbrev maskRmw : List Nat := [2, 3, 6, 7, 8]
public abbrev maskAluMem : List Nat := [2, 3, 4, 6, 7, 8]
public abbrev maskSlotOp : List Nat := [2, 3, 4, 6, 7, 8, 12]
public abbrev maskAddSubShl : List Nat := [2, 3, 9]
public abbrev maskBitfield : List Nat := [6, 9, 11, 15]

public theorem lowerExpr_let_eq {I : Isa} {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {spCur : Nat} {fn : Sym} {rs ts : List Ty}
    (op : Op VNat ts) (k : Tup VNat ts → Expr VNat LNat rs) (nv nl ip : Nat)
    (st : SymState I) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    lowerExpr I h E fn (.let_ op k) nv nl ip st ft fwd fwdTgts tables usesYmm spCur =
      (match stepPre I h ip st with
       | none => Except.error "let: pre"
       | some (mc, st1) =>
         let k' := k (Tup.levels ts nv)
         let df := deferJnzNext I h fn nv nl ip st1 op k' || deferLeaNext I h nv ip st1 op k' ||
           deferExtraNext I h fn nv nl ip st1 op k'
         match lowerOp I h nv ip st1 op df (h.mulHiIps.getD ip false) with
         | none => Except.error "let: op"
         | some (c1, st2) => prepend (mc ++ c1)
             (lowerExpr I h E fn k' (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts
               tables usesYmm spCur)) := by
  delta lowerExpr lowerExpr._f; rfl

public theorem lowerExpr_stackalloc_eq {I : Isa} {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {spCur : Nat} {fn : Sym} {rs ts : List Ty}
    (size align : Nat) (body : VNat i64 → LNat ts → Expr VNat LNat rs)
    (k : Tup VNat ts → Expr VNat LNat rs) (nv nl ip : Nat)
    (st : SymState I) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool) :
    lowerExpr I h E fn (.stackalloc size align body k) nv nl ip st ft fwd fwdTgts
        tables usesYmm spCur =
      (match stepPre I h ip st with
       | none => Except.error "stackalloc: pre"
       | some (mc, st1) =>
         match I.frame.spOff? with
         | none => Except.error "stackalloc: target"
         | some spOffFn =>
           if !(E.hasStackAlloc && checkStackAllocOk size align && I.isLegalTy i64) then
             Except.error "stackalloc: ok"
           else
             let relOff := stackAlignUp spCur align
             let spNext := relOff + size
             if !Nat.ble spNext h.allocBytes then Except.error "stackalloc: bounds"
             else match h.dest.find? nv with
               | some (.gpr rd) =>
                 if !(isAllocGpr I h.saved rd && !(I.frame.scratch.contains rd) &&
                     rd != I.frame.sp) then Except.error "stackalloc: dst"
                 else
                   match h.entry.find? nl with
                   | none => Except.error "stackalloc: entry"
                   | some en =>
                     if !entryScopeOk nv en then Except.error "stackalloc: scope"
                     else
                       let stBody : SymState I :=
                         { st1 with
                           regs := (.var nv, .gpr rd) ::
                             killRegs I (rd :: I.frame.scratch) [] FlagMask.none st1.regs
                           memDefs := .empty
                           zeroExt32 := killZeroExt (rd :: I.frame.scratch) st1.zeroExt32
                           flags := none, scrConsts := [], scrAddr := none }
                       match lowerExpr I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1)
                           stBody (some nl) .empty .empty tables usesYmm spNext with
                       | Except.error err => Except.error err
                       | Except.ok (cb, nv1, nl1, ip1) =>
                         match buildEntryBaseZ I h.nslots st1.vecWidths en.live en.liveZ
                             { regs := [], slots := .empty, defs := st1.defs,
                               vecWidths := st1.vecWidths } with
                         | none => Except.error "stackalloc: live"
                         | some baseSt =>
                           match bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv1 baseSt with
                           | none => Except.error "stackalloc: plocs"
                           | some initSt =>
                             let ptrOff :=
                               if h.allocBytes == 0 then 0 else 8 * h.slabBaseSlot + relOff
                             prepend (mc ++ spOffFn rd ptrOff ++ cb ++
                                 [I.frame.label (lname fn nl)])
                               (lowerExpr I h E fn (k (Tup.levels ts nv1)) (nv1 + ts.length)
                                 nl1 ip1 initSt ft fwd fwdTgts tables usesYmm spCur)
               | _ => Except.error "stackalloc: dst") := by
  delta lowerExpr lowerExpr._f; rfl

public section

/-- Zero-`eq_def` single-step structural unfolding of `lowerExpr` on a concrete constructor. -/
fc_recipe! stepLowerExprR (h) := "
  first
  | (rw [lowerExpr_let_eq] at $h; try dsimp only at $h)
  | (rw [lowerExpr_stackalloc_eq] at $h; try dsimp only at $h)
  | dsimp only [lowerExpr] at $h"
macro "step_lowerExpr " h:fcRecipeArg : tactic => `(tactic| frecipe stepLowerExprR $h)

/-- Zero-`eq_def` single-step structural unfolding of `lowerBlocks` on a concrete constructor. -/
fc_recipe! stepLowerBlocksR (h) := "dsimp only [lowerBlocks] at $h"
macro "step_lowerBlocks " h:fcRecipeArg : tactic => `(tactic| frecipe stepLowerBlocksR $h)

end

public theorem OpCode.cases_select
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (select : ∀ t, motive (.select t))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 13 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 13)) code other (sel := fun t _ => select t)

public theorem OpCode.cases_cmp
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (cmp : ∀ co t m h, motive (.cmp co t m h))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 12 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 12)) code other
    (cmp := fun co t m h _ => cmp co t m h)

public theorem OpCode.cases_cmp_fcmp
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (cmp : ∀ co t m h, motive (.cmp co t m h))
    (fcmp : ∀ o t m h, motive (.fcmp o t m h))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskCmpFcmp (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskCmpFcmp) code other
    (cmp := fun co t m h _ => cmp co t m h) (fcmp := fun o t m h _ => fcmp o t m h)

public theorem OpCode.cases_cmp_bool
    {motive : ∀ {sig : List Ty}, OpCode sig [.bool] → Prop}
    (cmp : ∀ co t h, motive (.cmp co t .bool h))
    (other : ∀ {sig} (c : OpCode sig [.bool]), Nat.beq (opTag c) 12 = false → motive c)
    {sig : List Ty} (code : OpCode sig [.bool]) : motive code :=
  OpCode.cases_cmp
    (motive := fun {_ ts} c => ∀ hts : ts = [.bool],
      (Nat.beq (opTag c) 12 = false → motive (hts ▸ c)) → motive (hts ▸ c))
    (fun co t _ h hts _ => by cases hts; exact cmp co t h)
    (fun _ htag _ k => k htag) code rfl (other code)

public theorem OpCode.cases_sext
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (sext : ∀ m n, motive (.sext m n))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 15 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 15)) code other (sext := fun m n _ => sext m n)

public theorem OpCode.cases_trunc
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (trunc : ∀ m n, motive (.trunc m n))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 16 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 16)) code other (trunc := fun m n _ => trunc m n)

public theorem OpCode.cases_sub
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (sub : ∀ t, motive (.sub t))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 3 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 3)) code other (sub := fun t _ => sub t)

public theorem OpCode.cases_add
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (add : ∀ t, motive (.add t))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 2 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 2)) code other (add := fun t _ => add t)

public theorem OpCode.cases_ffma
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (ffma : ∀ t, motive (.ffma t))
    (other : ∀ {sig ts} (c : OpCode sig ts), Nat.beq (opTag c) 23 = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := (Nat.beq · 23)) code other (fma := fun t _ => ffma t)

public theorem OpCode.cases_vecMem
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (ffma : ∀ t, motive (.ffma t))
    (vfcvt : ∀ s d, motive (.vfcvt s d))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskVecMem (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskVecMem) code other
    (fma := fun t _ => ffma t) (vfcvt := fun s d _ => vfcvt s d)

public theorem OpCode.cases_addSub
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (add : ∀ t, motive (.add t)) (sub : ∀ t, motive (.sub t))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskAddSub (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskAddSub) code other
    (add := fun t _ => add t) (sub := fun t _ => sub t)

public theorem OpCode.cases_mulw
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (umulw : ∀ n, motive (.umulw n)) (smulw : ∀ n, motive (.smulw n))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskMulw (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskMulw) code other
    (umw := fun n _ => umulw n) (smw := fun n _ => smulw n)

public theorem OpCode.cases_carry
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (addc : ∀ n, motive (.addc n)) (subb : ∀ n, motive (.subb n))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskCarry (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskCarry) code other
    (addc := fun n _ => addc n) (subb := fun n _ => subb n)

public theorem OpCode.cases_elide
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (copy : ∀ t, motive (.copy t)) (zext : ∀ m n, motive (.zext m n))
    (trunc : ∀ m n, motive (.trunc m n)) (ofBool : ∀ n, motive (.ofBool n))
    (bitcast : ∀ t u h, motive (.bitcast t u h))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskElide (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskElide) code other
    (copy := fun t _ => copy t) (zext := fun m n _ => zext m n)
    (trunc := fun m n _ => trunc m n) (ofb := fun n _ => ofBool n)
    (bc := fun t u h _ => bitcast t u h)

public theorem OpCode.cases_rmw
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (add : ∀ t, motive (.add t)) (sub : ∀ t, motive (.sub t))
    (and : ∀ t, motive (.and t)) (or : ∀ t, motive (.or t)) (xor : ∀ t, motive (.xor t))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskRmw (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskRmw) code other
    (add := fun t _ => add t) (sub := fun t _ => sub t)
    (and := fun t _ => and t) (or := fun t _ => or t) (xor := fun t _ => xor t)

public theorem OpCode.cases_rmw_bits {w : Nat}
    {motive : ∀ {sig : List Ty}, OpCode sig [.bits w] → Prop}
    (add : motive (.add (.bits w))) (sub : motive (.sub (.bits w)))
    (and : motive (.and (.bits w))) (or : motive (.or (.bits w)))
    (xor : motive (.xor (.bits w)))
    (other : ∀ {sig} (c : OpCode sig [.bits w]), opTagIn maskRmw (opTag c) = false → motive c)
    {sig : List Ty} (code : OpCode sig [.bits w]) : motive code :=
  OpCode.cases_rmw
    (motive := fun {_ ts} c => ∀ hts : ts = [.bits w],
      (opTagIn maskRmw (opTag c) = false → motive (hts ▸ c)) → motive (hts ▸ c))
    (fun _ h _ => by cases h; exact add) (fun _ h _ => by cases h; exact sub)
    (fun _ h _ => by cases h; exact and) (fun _ h _ => by cases h; exact or)
    (fun _ h _ => by cases h; exact xor) (fun _ htag _ k => k htag)
    code rfl (other code)

public theorem OpCode.cases_aluMem
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (add : ∀ t, motive (.add t)) (sub : ∀ t, motive (.sub t)) (mul : ∀ t, motive (.mul t))
    (and : ∀ t, motive (.and t)) (or : ∀ t, motive (.or t)) (xor : ∀ t, motive (.xor t))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskAluMem (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskAluMem) code other
    (add := fun t _ => add t) (sub := fun t _ => sub t) (mul := fun t _ => mul t)
    (and := fun t _ => and t) (or := fun t _ => or t) (xor := fun t _ => xor t)

public theorem OpCode.cases_slotOp
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (cmp : ∀ co t m h, motive (.cmp co t m h))
    (add : ∀ t, motive (.add t)) (sub : ∀ t, motive (.sub t)) (mul : ∀ t, motive (.mul t))
    (and : ∀ t, motive (.and t)) (or : ∀ t, motive (.or t)) (xor : ∀ t, motive (.xor t))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskSlotOp (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskSlotOp) code other
    (add := fun t _ => add t) (sub := fun t _ => sub t) (mul := fun t _ => mul t)
    (and := fun t _ => and t) (or := fun t _ => or t) (xor := fun t _ => xor t)
    (cmp := fun co t m h _ => cmp co t m h)

public theorem OpCode.cases_bitfield
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (and : ∀ t, motive (.and t)) (shl : ∀ t, motive (.shl t))
    (ashr : ∀ t, motive (.ashr t)) (sext : ∀ m n, motive (.sext m n))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskBitfield (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskBitfield) code other
    (and := fun t _ => and t) (shl := fun t _ => shl t)
    (ashr := fun t _ => ashr t) (sext := fun m n _ => sext m n)

public theorem OpCode.cases_bitfield_bits {w : Nat}
    {motive : ∀ {sig : List Ty}, OpCode sig [.bits w] → Prop}
    (and : motive (.and (.bits w))) (shl : motive (.shl (.bits w)))
    (ashr : motive (.ashr (.bits w))) (sext : ∀ srcW, motive (.sext srcW w))
    (other : ∀ {sig} (c : OpCode sig [.bits w]), opTagIn maskBitfield (opTag c) = false → motive c)
    {sig : List Ty} (code : OpCode sig [.bits w]) : motive code :=
  OpCode.cases_bitfield
    (motive := fun {_ ts} c => ∀ hts : ts = [.bits w],
      (opTagIn maskBitfield (opTag c) = false → motive (hts ▸ c)) → motive (hts ▸ c))
    (fun _ h _ => by cases h; exact and) (fun _ h _ => by cases h; exact shl)
    (fun _ h _ => by cases h; exact ashr) (fun m _ h _ => by cases h; exact sext m)
    (fun _ htag _ k => k htag) code rfl (other code)

public theorem OpCode.cases_addSubShl
    {motive : ∀ {sig ts : List Ty}, OpCode sig ts → Prop}
    (add : ∀ t, motive (.add t)) (sub : ∀ t, motive (.sub t)) (shl : ∀ t, motive (.shl t))
    (other : ∀ {sig ts} (c : OpCode sig ts), opTagIn maskAddSubShl (opTag c) = false → motive c)
    {sig ts : List Ty} (code : OpCode sig ts) : motive code :=
  OpCode.cases_tag_k (pred := opTagIn maskAddSubShl) code other
    (add := fun t _ => add t) (sub := fun t _ => sub t) (shl := fun t _ => shl t)

public theorem OpCode.cases_addSubShl_bits {w : Nat}
    {motive : ∀ {sig : List Ty}, OpCode sig [.bits w] → Prop}
    (add : motive (.add (.bits w))) (sub : motive (.sub (.bits w)))
    (shl : motive (.shl (.bits w)))
    (other : ∀ {sig} (c : OpCode sig [.bits w]),
      opTagIn maskAddSubShl (opTag c) = false → motive c)
    {sig : List Ty} (code : OpCode sig [.bits w]) : motive code :=
  OpCode.cases_addSubShl
    (motive := fun {_ ts} c => ∀ hts : ts = [.bits w],
      (opTagIn maskAddSubShl (opTag c) = false → motive (hts ▸ c)) → motive (hts ▸ c))
    (fun _ h _ => by cases h; exact add) (fun _ h _ => by cases h; exact sub)
    (fun _ h _ => by cases h; exact shl) (fun _ htag _ k => k htag)
    code rfl (other code)

end Rega
end LeanQbe.T
