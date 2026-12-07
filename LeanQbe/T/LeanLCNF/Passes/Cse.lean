module

public import LeanQbe.T.LeanLCNF.Passes.ElimDead

/-!
# Verified Dominator-Scoped Common Subexpression Elimination for Impure `LeanLCNF` (`Cse`)

Eliminates redundant dominator-scoped pure `LcVal` bindings:
- Literals (`.lit (.nat n)`, `.lit (.str s)`, `.lit (.scalar n)`)
- Erased values (`.erased`)
- Scalar constructors (`.ctor ci _` with `ci.isScalar`)
- Projections (`.oproj`, `.uproj`, `.sproj`)
- Boxing/unboxing (`.box`, `.unbox`)
- Pure built-in primitives (`.fap f args` with `pIsPrimName f && f != "outOfBounds._redArg"`)

Mutations (`oset`, `uset`, `sset`, `setTag`), `let_` rebindings, and `jp` parameter bindings
invalidate affected table entries; variable capture/mutation is prevented via `NoShadow` and
`NoMutKey`. Proved unconditionally sound against `LeanQbe.T.LeanLCNF.Sem.PWp` (`cse_sound`,
`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Pure CSE Keys & Evaluation -/

@[expose] section
/-- Canonical key for pure, deterministic `LcVal` expressions eligible for CSE. -/
inductive CseKey where
  | litNat (n : Nat)
  | litStr (s : String)
  | litScalar (w n : Nat)
  | erased
  | ctorScalar (isScal : Bool) (w cidx : Nat)
  | oproj (i x : Nat)
  | uproj (i x : Nat)
  | sproj (n off x : Nat) (ty : LcTy)
  | box (t : LcTy) (x : Nat)
  | unbox (ty : LcTy) (x : Nat)
  | prim (f : String) (args : List LcArg)
  deriving Repr, BEq, DecidableEq
end

/-- Extract a pure CSE key from a `(ty, LcVal)` binding, if eligible. -/
@[expose] def CseKey.ofVal (ty : LcTy) : LcVal → Option CseKey
  | .lit (.nat n) => some (.litNat n)
  | .lit (.str s) => some (.litStr s)
  | .lit (.scalar n) => some (.litScalar ty.width n)
  | .erased => some .erased
  | .ctor ci _ =>
    if ci.isScalar then
      some (.ctorScalar ty.isScalar (if ty.isScalar then ty.width else 0) ci.cidx)
    else none
  | .oproj i x => some (.oproj i x)
  | .uproj i x => some (.uproj i x)
  | .sproj n off x => some (.sproj n off x ty)
  | .box t x => some (.box t x)
  | .unbox x => some (.unbox ty x)
  | .fap f args =>
    if pIsPrimName f && f != "outOfBounds._redArg" then some (.prim f args) else none
  | _ => none

/-- Pure Tier-P evaluation of a `CseKey`. -/
@[expose] def CseKey.eval (ρ : PValEnv) : CseKey → Option PVal
  | .litNat n => some (.nat n)
  | .litStr s => some (.str s)
  | .litScalar w n => some (.bits w (BitVec.ofNat w n))
  | .erased => some .erased
  | .ctorScalar isScal w cidx =>
    some (if isScal then .bits w (BitVec.ofNat w cidx) else .ctor cidx [] [])
  | .oproj i x => (ρ x).bind (·.getObj? i)
  | .uproj i x => (ρ x).bind (·.getUsize? i)
  | .sproj n off x ty => (ρ x).bind (·.getScalar? n off ty)
  | .box t x => (ρ x).bind (PVal.box t)
  | .unbox ty x => (ρ x).bind (PVal.unbox ty)
  | .prim f args => (ρ.evalArgs args).bind (primP f)

/-- Whether variable `x` is read by `CseKey`. -/
@[expose] def CseKey.usesVar (x : Nat) : CseKey → Bool
  | .litNat _ | .litStr _ | .litScalar _ _ | .erased | .ctorScalar _ _ _ => false
  | .oproj _ y | .uproj _ y | .sproj _ _ y _ | .box _ y | .unbox _ y => y == x
  | .prim _ args => argsUseVar x args

/-- Whether any parameter id in `ps` is read by `CseKey`. -/
@[expose] def CseKey.usesAnyParam (key : CseKey) : List LcParam → Bool
  | [] => false
  | p :: ps => key.usesVar p.id || key.usesAnyParam ps

theorem CseKey.usesVar_false_of_not_usesAnyParam {key : CseKey} :
    ∀ {ps : List LcParam}, key.usesAnyParam ps = false →
      ∀ {y : Nat}, key.usesVar y = true → paramsHasId y ps = false
  | [], _, _, _ => rfl
  | p :: ps, h, y, hy => by
    simp only [CseKey.usesAnyParam, Bool.or_eq_false_iff] at h
    have hne : p.id ≠ y := fun heq => by rw [heq, hy] at h; cases h.1
    simp only [paramsHasId, beq_false_of_ne hne, Bool.false_or]
    exact CseKey.usesVar_false_of_not_usesAnyParam h.2 hy

theorem CseKey.eval_agree {key : CseKey} {ρ₁ ρ₂ : PValEnv}
    (h : ∀ y, key.usesVar y = true → ρ₁ y = ρ₂ y) :
    key.eval ρ₁ = key.eval ρ₂ := by
  cases key with
  | litNat _ | litStr _ | litScalar _ _ | erased | ctorScalar _ _ _ => rfl
  | oproj _ x => dsimp only [CseKey.eval]; rw [h x (by simp [CseKey.usesVar])]
  | uproj _ x => dsimp only [CseKey.eval]; rw [h x (by simp [CseKey.usesVar])]
  | sproj _ _ x _ => dsimp only [CseKey.eval]; rw [h x (by simp [CseKey.usesVar])]
  | box _ x => dsimp only [CseKey.eval]; rw [h x (by simp [CseKey.usesVar])]
  | unbox _ x => dsimp only [CseKey.eval]; rw [h x (by simp [CseKey.usesVar])]
  | prim _ args =>
    dsimp only [CseKey.eval]
    rw [PValEnv.evalArgs_agree (fun y hy => h y (by simpa [CseKey.usesVar] using hy))]

theorem CseKey.ofVal_sound {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {key : CseKey} {K : PPost} {X : PXPost}
    (hkey : CseKey.ofVal ty v = some key)
    (hwp : PVal.wp ar Δ ρ ty v K X) :
    ∃ r, key.eval ρ = some r ∧ K r := by
  cases v with
  | lit l =>
    cases l <;> simp only [CseKey.ofVal, Option.some.injEq] at hkey <;> subst hkey
    · exact ⟨_, rfl, hwp⟩
    · exact ⟨_, rfl, hwp⟩
    · exact ⟨_, rfl, hwp⟩
  | erased =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    exact ⟨.erased, rfl, hwp⟩
  | ctor ci as =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc] at hkey
      simp only [Option.some.injEq] at hkey; subst hkey
      dsimp only [PVal.wp] at hwp
      cases has : ρ.evalArgs as with
      | none => simp [has] at hwp
      | some vs =>
        simp only [has, PVal.mkCtor, hsc, ↓reduceIte] at hwp
        cases hty : ty.isScalar with
        | true =>
          simp only [hty, ↓reduceIte] at hwp
          exact ⟨_, by simp [CseKey.eval], hwp⟩
        | false =>
          simp only [hty, Bool.false_eq_true, ↓reduceIte] at hwp
          exact ⟨_, by simp [CseKey.eval], hwp⟩
    · rw [ite_eq_right hsc] at hkey; cases hkey
  | oproj i x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ x).bind (·.getObj? i) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp; exact ⟨r, hp, hwp⟩
  | uproj i x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ x).bind (·.getUsize? i) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp; exact ⟨r, hp, hwp⟩
  | sproj n off x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ x).bind (·.getScalar? n off ty) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp; exact ⟨r, hp, hwp⟩
  | box t x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ x).bind (PVal.box t) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp; exact ⟨r, hp, hwp⟩
  | unbox x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp
    cases hp : (ρ x).bind (PVal.unbox ty) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp; exact ⟨r, hp, hwp⟩
  | fap f args =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · rw [ite_eq_left hp] at hkey
      simp only [Option.some.injEq] at hkey; subst hkey
      simp only [Bool.and_eq_true, bne_iff_ne] at hp
      dsimp only [PVal.wp] at hwp
      cases has : ρ.evalArgs args with
      | none => simp [has] at hwp
      | some vs =>
        have hoob : (f == "outOfBounds._redArg") = false := beq_false_of_ne hp.2
        simp only [has, hoob, Bool.false_eq_true, ↓reduceIte, hp.1] at hwp
        cases hpr : primP f vs with
        | none => simp [hpr] at hwp
        | some r =>
          simp only [hpr] at hwp
          exact ⟨r, by simp [CseKey.eval, has, hpr], hwp⟩
    · rw [ite_eq_right hp] at hkey; cases hkey
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | isShared _ =>
    simp [CseKey.ofVal] at hkey

theorem CseKey.ofVal_wp_of_eval {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {key : CseKey} {K₁ K₂ : PPost} {X : PXPost}
    (hkey : CseKey.ofVal ty v = some key)
    (hwp : PVal.wp ar Δ ρ ty v K₁ X)
    (hK : ∀ r, key.eval ρ = some r → K₁ r → K₂ r) :
    PVal.wp ar Δ ρ ty v K₂ X := by
  cases v with
  | lit l =>
    cases l <;> simp only [CseKey.ofVal, Option.some.injEq] at hkey <;> subst hkey
    · exact hK _ rfl hwp
    · exact hK _ rfl hwp
    · exact hK _ rfl hwp
  | erased =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    exact hK .erased rfl hwp
  | ctor ci as =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc] at hkey
      simp only [Option.some.injEq] at hkey; subst hkey
      dsimp only [PVal.wp] at hwp ⊢
      cases has : ρ.evalArgs as with
      | none => simp [has] at hwp
      | some vs =>
        simp only [has, PVal.mkCtor, hsc, ↓reduceIte] at hwp ⊢
        cases hty : ty.isScalar with
        | true =>
          simp only [hty, ↓reduceIte] at hK hwp ⊢
          exact hK _ (by simp [CseKey.eval]) hwp
        | false =>
          simp only [hty, Bool.false_eq_true, ↓reduceIte] at hK hwp ⊢
          exact hK _ (by simp [CseKey.eval]) hwp
    · rw [ite_eq_right hsc] at hkey; cases hkey
  | oproj i x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp ⊢
    cases hp : (ρ x).bind (·.getObj? i) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp ⊢; exact hK r hp hwp
  | uproj i x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp ⊢
    cases hp : (ρ x).bind (·.getUsize? i) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp ⊢; exact hK r hp hwp
  | sproj n off x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp ⊢
    cases hp : (ρ x).bind (·.getScalar? n off ty) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp ⊢; exact hK r hp hwp
  | box t x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp ⊢
    cases hp : (ρ x).bind (PVal.box t) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp ⊢; exact hK r hp hwp
  | unbox x =>
    simp only [CseKey.ofVal, Option.some.injEq] at hkey; subst hkey
    dsimp only [PVal.wp] at hwp ⊢
    cases hp : (ρ x).bind (PVal.unbox ty) with
    | none => simp [hp] at hwp
    | some r => simp only [hp] at hwp ⊢; exact hK r hp hwp
  | fap f args =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · rw [ite_eq_left hp] at hkey
      simp only [Option.some.injEq] at hkey; subst hkey
      simp only [Bool.and_eq_true, bne_iff_ne] at hp
      dsimp only [PVal.wp] at hwp ⊢
      cases has : ρ.evalArgs args with
      | none => simp [has] at hwp
      | some vs =>
        have hoob : (f == "outOfBounds._redArg") = false := beq_false_of_ne hp.2
        simp only [has, hoob, Bool.false_eq_true, ↓reduceIte, hp.1] at hwp ⊢
        cases hpr : primP f vs with
        | none => simp [hpr] at hwp
        | some r => simp only [hpr] at hwp ⊢; exact hK r (by simp [CseKey.eval, has, hpr]) hwp
    · rw [ite_eq_right hp] at hkey; cases hkey
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | isShared _ =>
    simp [CseKey.ofVal] at hkey

/-! ## 2. CSE Table Invariant (`TableOk`) -/

/-- Available-expression table invariant against the transformed environment `ρ₂`. -/
@[expose] def TableOk (tbl : List (CseKey × Nat)) (ρ₂ : PValEnv) : Prop :=
  ∀ key x, (key, x) ∈ tbl → ∃ v, key.eval ρ₂ = some v ∧ ρ₂ x = some v

/-- Filter out all table entries mentioning variable `x` as key operand or cached target. -/
@[expose] def killCseVar (x : Nat) (tbl : List (CseKey × Nat)) : List (CseKey × Nat) :=
  tbl.filter fun p => !p.1.usesVar x && p.2 != x

/-- Filter out all table entries mentioning any parameter in `ps`. -/
@[expose] def killCseParams (ps : List LcParam) (tbl : List (CseKey × Nat)) :
    List (CseKey × Nat) :=
  tbl.filter fun p => !p.1.usesAnyParam ps && !paramsHasId p.2 ps

theorem TableOk.set {tbl : List (CseKey × Nat)} {ρ₂ : PValEnv} (x : Nat) (r : PVal)
    (h : TableOk tbl ρ₂) : TableOk (killCseVar x tbl) (ρ₂.set x r) := by
  intro key y hmem
  have hm := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hm
  obtain ⟨v, hev, hρ⟩ := h key y hm.1
  refine ⟨v, ?_, ?_⟩
  · rw [← hev]
    refine CseKey.eval_agree fun z hz => ?_
    have hzx : z ≠ x := fun heq => by rw [heq, hm.2.1] at hz; cases hz
    simp [PValEnv.set, hzx]
  · simp [PValEnv.set, hm.2.2, hρ]

theorem TableOk.insert {tbl : List (CseKey × Nat)} {ρ₂ : PValEnv}
    {key : CseKey} {x : Nat} {r : PVal}
    (h : TableOk tbl ρ₂) (hev : key.eval ρ₂ = some r) (hnu : key.usesVar x = false) :
    TableOk ((key, x) :: killCseVar x tbl) (ρ₂.set x r) := by
  intro k y hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq
    refine ⟨r, ?_, by simp [PValEnv.set]⟩
    rw [← hev]
    refine CseKey.eval_agree fun z hz => ?_
    have hzx : z ≠ x := fun h' => by rw [h', hnu] at hz; cases hz
    simp [PValEnv.set, hzx]
  · exact TableOk.set x r h k y htail

theorem TableOk.bindAll {tbl : List (CseKey × Nat)} {ρ₂ : PValEnv}
    (ps : List LcParam) (as : List PVal) (h : TableOk tbl ρ₂) :
    TableOk (killCseParams ps tbl) (ρ₂.bindAll ps as) := by
  intro key y hmem
  have hm := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨v, hev, hρ⟩ := h key y hm.1
  refine ⟨v, ?_, ?_⟩
  · rw [← hev]
    refine CseKey.eval_agree fun z hz => ?_
    exact PValEnv.bindAll_of_not_mem (CseKey.usesVar_false_of_not_usesAnyParam hm.2.1 hz)
  · rw [PValEnv.bindAll_of_not_mem hm.2.2, hρ]

/-! ## 3. Dominator-Scoped CSE Pass (`cseCode`, `cse`) & Soundness -/

mutual
/-- Dominator-scoped CSE pass carrying active substitution `sub` and expression table `tbl`. -/
@[expose] def cseCode (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat)) : LcCode → LcCode
  | .let_ x ty v k =>
    let v' := substVal sub v
    let subKeep := sub.filter fun p => p.1 != x
    let tblKeep := killCseVar x tbl
    match CseKey.ofVal ty v' with
    | some key =>
      match tbl.find? (fun p => decide (p.1 = key)) with
      | some (_, prev) =>
        if !codeMutatesVar x k && !codeBindsOrMutates prev k then
          cseCode ((x, prev) :: subKeep) tbl k
        else
          let tblNext := if !key.usesVar x then (key, x) :: tblKeep else tblKeep
          .let_ x ty v' (cseCode subKeep tblNext k)
      | none =>
        let tblNext := if !key.usesVar x then (key, x) :: tblKeep else tblKeep
        .let_ x ty v' (cseCode subKeep tblNext k)
    | none => .let_ x ty v' (cseCode subKeep tblKeep k)
  | .jp j ps b k =>
    let subB := sub.filter fun p => !paramsHasId p.1 ps
    let tblB := killCseParams ps tbl
    .jp j ps (cseCode subB tblB b) (cseCode sub tbl k)
  | .jmp j as => .jmp j (as.map (substArg sub))
  | .cases x alts => .cases (substVar sub x) (cseAlts sub tbl alts)
  | .ret a => .ret (substArg sub a)
  | .unreach => .unreach
  | .oset x i y k => .oset x i (substArg sub y) (cseCode sub (killCseVar x tbl) k)
  | .uset x i y k => .uset x i (substVar sub y) (cseCode sub (killCseVar x tbl) k)
  | .sset x n off y ty k => .sset x n off (substVar sub y) ty (cseCode sub (killCseVar x tbl) k)
  | .setTag x cidx k => .setTag x cidx (cseCode sub (killCseVar x tbl) k)
  | .inc x n chk k => .inc (substVar sub x) n chk (cseCode sub tbl k)
  | .dec x n chk k => .dec (substVar sub x) n chk (cseCode sub tbl k)
  | .del x k => .del (substVar sub x) (cseCode sub tbl k)

/-- Apply `cseCode` independently to every arm of a `cases` (dominator-scoped). -/
@[expose] def cseAlts (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat)) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, cseCode sub tbl b) :: cseAlts sub tbl rest
end

/-- Top-level dominator-scoped CSE pass on `LcCode`. -/
@[expose] def cse (c : LcCode) : LcCode :=
  cseCode [] [] c

private theorem noShadow_keepLet {sub : List (Nat × Nat)} {x : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} (hns : NoShadow sub (.let_ x ty v k)) :
    NoShadow (sub.filter fun p => p.1 != x) k := by
  intro p hp
  have h0 := hns p (List.mem_filter.mp hp).1
  simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0
  exact h0.2

private theorem noMutKey_keepLet {sub : List (Nat × Nat)} {x : Nat} {ty : LcTy}
    {v : LcVal} {k : LcCode} (hnm : NoMutKey sub (.let_ x ty v k)) :
    NoMutKey (sub.filter fun p => p.1 != x) k :=
  fun p hp => hnm p (List.mem_filter.mp hp).1

mutual
private theorem cseCode_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat))
      {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      SubstOk sub ρ₁ ρ₂ c → NoShadow sub c → NoMutKey sub c → TableOk tbl ρ₂ →
      PWp ar Δ J ρ₁ Q X c → PWp ar Δ J ρ₂ Q X (cseCode sub tbl c)
  | .let_ x ty v k, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode]
    have hwp2 : PVal.wp ar Δ ρ₂ ty (substVal sub v)
        (fun r => PWp ar Δ J (ρ₁.set x r) Q X k) X :=
      PVal.wp_subst (fun y hy => hok y (by simp [codeUsesVar, hy])) hwp
    have hnsK := noShadow_keepLet hns
    have hnmK := noMutKey_keepLet hnm
    cases hkey : CseKey.ofVal ty (substVal sub v) with
    | none =>
      dsimp only [PWp]
      refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) hwp2
      exact cseCode_sound_go k _ _ (SubstOk.keepLet r hok hns) hnsK hnmK (htbl.set x r) hk
    | some key =>
      dsimp only
      obtain ⟨r0, hkeyEv, hkr0⟩ := CseKey.ofVal_sound hkey hwp2
      have keepBranch :
          PWp ar Δ J ρ₂ Q X (.let_ x ty (substVal sub v)
            (cseCode (sub.filter fun p => p.1 != x)
              (if !key.usesVar x then (key, x) :: killCseVar x tbl else killCseVar x tbl) k)) := by
        dsimp only [PWp]
        refine CseKey.ofVal_wp_of_eval hkey hwp2 fun r hkev hk => ?_
        by_cases hnu : (!key.usesVar x) = true
        · rw [ite_eq_left hnu]
          simp only [Bool.not_eq_true'] at hnu
          exact cseCode_sound_go k _ _ (SubstOk.keepLet r hok hns) hnsK hnmK
            (htbl.insert hkev hnu) hk
        · rw [ite_eq_right hnu]
          exact cseCode_sound_go k _ _ (SubstOk.keepLet r hok hns) hnsK hnmK (htbl.set x r) hk
      cases hfind : tbl.find? (fun p => decide (p.1 = key)) with
      | none => exact keepBranch
      | some pair =>
        rcases pair with ⟨kFound, prev⟩
        dsimp only
        by_cases hsafe : (!codeMutatesVar x k && !codeBindsOrMutates prev k) = true
        · rw [ite_eq_left hsafe]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsafe
          have hmem : (kFound, prev) ∈ tbl := find_eq_some_mem hfind
          have hpred : decide (kFound = key) = true :=
            find_eq_some_pred (p := fun p : CseKey × Nat => decide (p.1 = key)) hfind
          have hkEq : kFound = key := of_decide_eq_true hpred
          rw [hkEq] at hmem
          obtain ⟨v0, hv0Ev, hρPrev⟩ := htbl key prev hmem
          rw [hkeyEv, Option.some.injEq] at hv0Ev
          subst hv0Ev
          have hns' : NoShadow ((x, prev) :: sub.filter fun p => p.1 != x) k := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htail
            · exact hsafe.2
            · exact hnsK p htail
          have hnm' : NoMutKey ((x, prev) :: sub.filter fun p => p.1 != x) k := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | htail
            · exact hsafe.1
            · exact hnmK p htail
          exact cseCode_sound_go k _ tbl (SubstOk.dropLet hok hρPrev) hns' hnm' htbl hkr0
        · rw [ite_eq_right hsafe]
          exact keepBranch
  | .jp j ps b k, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    intro Jj hcl
    have hnsK : NoShadow sub k := fun p hp => by
      have h0 := hns p hp
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
    have hnmK : NoMutKey sub k := fun p hp => by
      have h0 := hnm p hp
      simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2
    have hokK : SubstOk sub ρ₁ ρ₂ k := fun y hy => hok y (by simp [codeUsesVar, hy])
    refine cseCode_sound_go k sub tbl hokK hnsK hnmK htbl (hwp Jj fun as hlen hb => ?_)
    have hnsB : NoShadow (sub.filter fun p => !paramsHasId p.1 ps) b := fun p hp => by
      have h0 := hns p (List.mem_filter.mp hp).1
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.1.2
    have hnmB : NoMutKey (sub.filter fun p => !paramsHasId p.1 ps) b := fun p hp => by
      have h0 := hnm p (List.mem_filter.mp hp).1
      simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.1
    exact hcl as hlen (cseCode_sound_go b _ _ (SubstOk.jpBody hlen hok hns) hnsB hnmB
      (htbl.bindAll ps as) hb)
  | .jmp j as, sub, _, J, ρ₁, ρ₂, hok, _, _, _, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => hok y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .cases x alts, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← hok x (by simp [codeUsesVar])]
    cases ht : (ρ₁ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact cseAlts_ctor_sound alts sub tbl
        (fun y hy => hok y (by simp [codeUsesVar, hy]))
        (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
        (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
        htbl
        (cseAlts_dflt_sound alts sub tbl
          (fun y hy => hok y (by simp [codeUsesVar, hy]))
          (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
          (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
          htbl)
        hwp
  | .ret a, sub, _, J, ρ₁, ρ₂, hok, _, _, _, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← evalArg_subst (fun y hy => hok y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .unreach, _, _, _, _, _, _, _, _, _, hwp => hwp
  | .oset x i y k, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    have hx_self : substVar sub x = x :=
      substVar_eq_self_of_noMutKey hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by
      have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq, ← evalArg_subst (fun z hz => hok z (by simp [codeUsesVar, hz]))]
    cases hx : ρ₁ x <;> cases hy' : ρ₁.evalArg y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      exact cseCode_sound_go k sub (killCseVar x tbl)
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        (htbl.set x xv') hwp
  | .uset x i y k, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    have hx_self : substVar sub x = x :=
      substVar_eq_self_of_noMutKey hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by
      have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq, ← hok y (by simp [codeUsesVar])]
    cases hx : ρ₁ x <;> cases hy' : ρ₁ y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      exact cseCode_sound_go k sub (killCseVar x tbl)
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        (htbl.set x xv') hwp
  | .sset x n off y ty k, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    have hx_self : substVar sub x = x :=
      substVar_eq_self_of_noMutKey hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by
      have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq, ← hok y (by simp [codeUsesVar])]
    cases hx : ρ₁ x <;> cases hy' : ρ₁ y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      exact cseCode_sound_go k sub (killCseVar x tbl)
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        (htbl.set x xv') hwp
  | .setTag x cidx k, sub, tbl, J, ρ₁, ρ₂, hok, hns, hnm, htbl, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    have hx_self : substVar sub x = x :=
      substVar_eq_self_of_noMutKey hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by
      have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq]
    cases hs : (ρ₁ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      exact cseCode_sound_go k sub (killCseVar x tbl)
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        (htbl.set x xv') hwp
  | .inc _ _ _ k, sub, tbl, _, _, _, hok, hns, hnm, htbl, hwp =>
    cseCode_sound_go k sub tbl (fun z hz => hok z (by simp [codeUsesVar, hz])) hns hnm htbl hwp
  | .dec _ _ _ k, sub, tbl, _, _, _, hok, hns, hnm, htbl, hwp =>
    cseCode_sound_go k sub tbl (fun z hz => hok z (by simp [codeUsesVar, hz])) hns hnm htbl hwp
  | .del _ k, sub, tbl, _, _, _, hok, hns, hnm, htbl, hwp =>
    cseCode_sound_go k sub tbl (fun z hz => hok z (by simp [codeUsesVar, hz])) hns hnm htbl hwp

private theorem cseAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat))
      {kD₁ kD₂ : Prop},
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar sub y)) →
      (∀ p ∈ sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ sub, altsMutateVar p.1 alts = false) →
      TableOk tbl ρ₂ →
      (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ₁ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ₂ Q X tag (cseAlts sub tbl alts) kD₂
  | [], _, _, _, _, _, _, _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, sub, tbl, _, _, hok, hns, hnm, htbl, hkD, hwp => by
    dsimp only [cseAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact cseCode_sound_go b sub tbl
        (fun y hy => hok y (by simp [altsUseVar, hy]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.1)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.1)
        htbl hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact cseAlts_ctor_sound rest sub tbl
        (fun y hy => hok y (by simp [altsUseVar, hy]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        htbl hkD hwp
  | (.dflt, _) :: rest, sub, tbl, _, _, hok, hns, hnm, htbl, hkD, hwp =>
    cseAlts_ctor_sound rest sub tbl
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => by
        have h0 := hns p hp
        simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun p hp => by
        have h0 := hnm p hp
        simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.2)
      htbl hkD hwp

private theorem cseAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)) (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat)),
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar sub y)) →
      (∀ p ∈ sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ sub, altsMutateVar p.1 alts = false) →
      TableOk tbl ρ₂ →
      PWpDfltAlts ar Δ J ρ₁ Q X alts →
      PWpDfltAlts ar Δ J ρ₂ Q X (cseAlts sub tbl alts)
  | [], _, _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, sub, tbl, hok, hns, hnm, htbl, hwp =>
    cseCode_sound_go b sub tbl
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => by
        have h0 := hns p hp
        simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.1)
      (fun p hp => by
        have h0 := hnm p hp
        simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.1)
      htbl hwp
  | (.ctor _ _, _) :: rest, sub, tbl, hok, hns, hnm, htbl, hwp =>
    cseAlts_dflt_sound rest sub tbl
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => by
        have h0 := hns p hp
        simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun p hp => by
        have h0 := hnm p hp
        simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.2)
      htbl hwp
end

/-- Unconditional Tier-P soundness of `cse` against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem cse_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (c : LcCode)
    (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (cse c) :=
  cseCode_sound_go c [] [] (fun _ _ => rfl) (fun _ hp => nomatch hp)
    (fun _ hp => nomatch hp) (fun _ _ hp => nomatch hp) h

/-- Apply `cse` to a single declaration. -/
@[expose] def cseDecl (d : LcDecl) : LcDecl :=
  { d with body := cse d.body }

/-- Apply `cse` to every declaration in a module. -/
@[expose] def cseModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map cseDecl }

end LeanQbe.T.LeanLCNF.Passes
