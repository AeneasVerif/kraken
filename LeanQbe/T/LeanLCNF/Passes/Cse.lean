module

public import LeanQbe.T.LeanLCNF.Passes.ElimDead
public import LeanQbe.T.LeanLCNF.Passes.GrindAttr

/-!
# Verified Dominator-Scoped Common Subexpression Elimination for Impure `LeanLCNF` (`Cse`)

Eliminates redundant dominator-scoped pure `LcVal` bindings (literals, `.erased`, scalar ctors,
projections, box/unbox, and pure built-in primitives). Mutations (`oset`, `uset`, `sset`, `setTag`),
`let_` rebindings, and `jp` parameter bindings invalidate affected entries; capture/mutation is
prevented via `NoShadow` and `NoMutKey`. Proved unconditionally sound against `Sem.PWp`
(`cse_sound`, `<= std3`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Pure CSE Keys & Evaluation -/

@[expose] section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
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
end

abbrev CseKeyTuple := Nat × Nat × Nat × Nat × String × LcTy × List LcArg

@[expose] def CseKey.encode : CseKey → CseKeyTuple
  | .litNat n => (0, n, 0, 0, "", .object, [])
  | .litStr s => (1, 0, 0, 0, s, .object, [])
  | .litScalar w n => (2, w, n, 0, "", .object, [])
  | .erased => (3, 0, 0, 0, "", .object, [])
  | .ctorScalar b w c => (4, b.toNat, w, c, "", .object, [])
  | .oproj i x => (5, i, x, 0, "", .object, [])
  | .uproj i x => (6, i, x, 0, "", .object, [])
  | .sproj n o x t => (7, n, o, x, "", t, [])
  | .box t x => (8, x, 0, 0, "", t, [])
  | .unbox t x => (9, x, 0, 0, "", t, [])
  | .prim f as => (10, 0, 0, 0, f, .object, as)

@[expose] def CseKey.beq (a b : CseKey) : Bool :=
  let p := a.encode; let q := b.encode
  p.1 == q.1 && p.2.1 == q.2.1 && p.2.2.1 == q.2.2.1 && p.2.2.2.1 == q.2.2.2.1 &&
    p.2.2.2.2.1 == q.2.2.2.2.1 && decide (p.2.2.2.2.2.1 = q.2.2.2.2.2.1) &&
    decide (p.2.2.2.2.2.2 = q.2.2.2.2.2.2)

instance : BEq CseKey := ⟨CseKey.beq⟩
instance : Repr CseKey := ⟨fun _ _ => "CseKey"⟩

private def CseKey.decode (p : CseKeyTuple) : Option CseKey :=
  match p.1 with
  | 0 => some (.litNat p.2.1)
  | 1 => some (.litStr p.2.2.2.2.1)
  | 2 => some (.litScalar p.2.1 p.2.2.1)
  | 3 => some .erased
  | 4 => some (.ctorScalar (p.2.1 != 0) p.2.2.1 p.2.2.2.1)
  | 5 => some (.oproj p.2.1 p.2.2.1)
  | 6 => some (.uproj p.2.1 p.2.2.1)
  | 7 => some (.sproj p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1)
  | 8 => some (.box p.2.2.2.2.2.1 p.2.1)
  | 9 => some (.unbox p.2.2.2.2.2.1 p.2.1)
  | 10 => some (.prim p.2.2.2.2.1 p.2.2.2.2.2.2)
  | _ => none

private theorem CseKey.decode_encode : ∀ (k : CseKey), CseKey.decode k.encode = some k
  | .ctorScalar b _ _ => by cases b <;> rfl
  | .litNat _ | .litStr _ | .litScalar _ _ | .erased | .oproj _ _ | .uproj _ _
  | .sproj _ _ _ _ | .box _ _ | .unbox _ _ | .prim _ _ => rfl

private theorem and2_eq {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h
private theorem not_eq_t {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

theorem CseKey.beq_refl (k : CseKey) : CseKey.beq k k = true := by
  dsimp only [CseKey.beq]
  rw [beq_self_eq_true, beq_self_eq_true, beq_self_eq_true, beq_self_eq_true,
    beq_self_eq_true, decide_eq_true rfl, decide_eq_true rfl]
  rfl

theorem CseKey.eq_of_beq {a b : CseKey} (h : CseKey.beq a b = true) : a = b := by
  dsimp only [CseKey.beq] at h
  obtain ⟨h6, h7⟩ := and2_eq h; obtain ⟨h5, h6⟩ := and2_eq h6
  obtain ⟨h4, h5⟩ := and2_eq h5; obtain ⟨h3, h4⟩ := and2_eq h4
  obtain ⟨h2, h3⟩ := and2_eq h3; obtain ⟨h1, h2⟩ := and2_eq h2
  have he : a.encode = b.encode :=
    Prod.ext (beq_iff_eq.mp h1) (Prod.ext (beq_iff_eq.mp h2) (Prod.ext (beq_iff_eq.mp h3)
      (Prod.ext (beq_iff_eq.mp h4) (Prod.ext (beq_iff_eq.mp h5)
        (Prod.ext (of_decide_eq_true h6) (of_decide_eq_true h7))))))
  have hd := congrArg CseKey.decode he
  rw [CseKey.decode_encode, CseKey.decode_encode] at hd
  exact Option.some.inj hd

instance : DecidableEq CseKey := fun a b =>
  if h : CseKey.beq a b = true then isTrue (CseKey.eq_of_beq h)
  else isFalse fun heq => h (heq ▸ CseKey.beq_refl a)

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
def CseKey.eval (ρ : PValEnv) : CseKey → Option PVal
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

private theorem or_t_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
private theorem or_t_r {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a <;> first | rfl | exact h
private theorem or_f_l {a b : Bool} (h : (a || b) = false) : a = false :=
  (Bool.or_eq_false_iff.mp h).1
private theorem or_f_r {a b : Bool} (h : (a || b) = false) : b = false :=
  (Bool.or_eq_false_iff.mp h).2
private theorem envSet_ne {ρ : PValEnv} {x y : Nat} {v : PVal} (hne : y ≠ x) :
    ρ.set x v y = ρ y := by dsimp only [PValEnv.set]; exact ite_eq_right hne
private theorem envSet_eq (ρ : PValEnv) (x : Nat) (v : PVal) : ρ.set x v x = some v := by
  dsimp only [PValEnv.set]; exact ite_eq_left rfl

theorem CseKey.usesVar_false_of_not_usesAnyParam {key : CseKey} :
    ∀ {ps : List LcParam}, key.usesAnyParam ps = false →
      ∀ {y : Nat}, key.usesVar y = true → paramsHasId y ps = false
  | [], _, _, _ => rfl
  | p :: ps, h, y, hy => by
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
    have hne : p.id ≠ y := fun heq => by rw [heq, hy] at h1; cases h1
    dsimp only [paramsHasId]; rw [beq_false_of_ne hne, Bool.false_or]
    exact CseKey.usesVar_false_of_not_usesAnyParam h2 hy

theorem CseKey.eval_agree {key : CseKey} {ρ₁ ρ₂ : PValEnv}
    (h : ∀ y, key.usesVar y = true → ρ₁ y = ρ₂ y) :
    key.eval ρ₁ = key.eval ρ₂ := by
  cases key with
  | litNat _ | litStr _ | litScalar _ _ | erased | ctorScalar _ _ _ => rfl
  | oproj _ x | uproj _ x | sproj _ _ x _ | box _ x | unbox _ x =>
    dsimp only [CseKey.eval]; rw [h x (beq_self_eq_true x)]
  | prim _ args => dsimp only [CseKey.eval]; rw [PValEnv.evalArgs_agree (fun y hy => h y hy)]

private theorem ofVal_isEliminable {ty : LcTy} {v : LcVal} {key : CseKey}
    (hkey : CseKey.ofVal ty v = some key) : valIsEliminable v = true := by
  cases v with
  | lit _ | erased | ctor _ _ | oproj _ _ | uproj _ _ | sproj _ _ _ | box _ _ | unbox _ => rfl
  | fap f _ =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · exact hp
    · rw [ite_eq_right hp] at hkey; cases hkey
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | isShared _ => cases hkey

private theorem optBind_wp_conseq {α : Type} {o : Option α} {f : α → Option PVal}
    {K₁ K₂ : PPost} (hwp : match o.bind f with | some r => K₁ r | none => False)
    (hK : ∀ r, o.bind f = some r → K₁ r → K₂ r) :
    match o.bind f with | some r => K₂ r | none => False := by
  cases hp : o.bind f with
  | none => rw [hp] at hwp; exact hwp
  | some r => rw [hp] at hwp; exact hK r hp hwp

theorem CseKey.ofVal_wp_of_eval {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {key : CseKey} {K₁ K₂ : PPost} {X : PXPost}
    (hkey : CseKey.ofVal ty v = some key) (hwp : PVal.wp ar Δ ρ ty v K₁ X)
    (hK : ∀ r, key.eval ρ = some r → K₁ r → K₂ r) : PVal.wp ar Δ ρ ty v K₂ X := by
  cases v with
  | lit l => cases l <;> (cases hkey; exact hK _ rfl hwp)
  | erased => cases hkey; exact hK .erased rfl hwp
  | ctor ci as =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hsc : ci.isScalar = true
    · rw [ite_eq_left hsc] at hkey; cases hkey; dsimp only [PVal.wp] at hwp ⊢
      cases has : ρ.evalArgs as with
      | none => rw [has] at hwp; exact hwp
      | some _ =>
        rw [has] at hwp; dsimp only [PVal.mkCtor] at hwp ⊢; rw [ite_eq_left hsc] at hwp ⊢
        cases hty : ty.isScalar <;>
          (rw [hty] at hwp; exact hK _ (by dsimp only [CseKey.eval]; rw [hty]; rfl) hwp)
    · rw [ite_eq_right hsc] at hkey; cases hkey
  | oproj _ _ | uproj _ _ | sproj _ _ _ | box _ _ | unbox _ =>
    cases hkey; exact optBind_wp_conseq hwp hK
  | fap f args =>
    dsimp only [CseKey.ofVal] at hkey
    by_cases hp : (pIsPrimName f && f != "outOfBounds._redArg") = true
    · rw [ite_eq_left hp] at hkey; cases hkey; obtain ⟨hpr0, hne0⟩ := and2_eq hp
      dsimp only [PVal.wp] at hwp ⊢
      cases has : ρ.evalArgs args with
      | none => rw [has] at hwp; exact hwp
      | some vs =>
        rw [has] at hwp; dsimp only at hwp ⊢
        rw [ite_eq_right (by rw [beq_false_of_ne (bne_iff_ne.mp hne0)]; decide),
          ite_eq_left hpr0] at hwp ⊢
        cases hpr : primP f vs with
        | none => rw [hpr] at hwp; exact hwp
        | some r =>
          rw [hpr] at hwp; exact hK r (by dsimp only [CseKey.eval]; rw [has]; exact hpr) hwp
    · rw [ite_eq_right hp] at hkey; cases hkey
  | ap _ _ | pap _ _ | reset _ _ | reuse _ _ _ _ | isShared _ => cases hkey

theorem CseKey.ofVal_sound {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {key : CseKey} {K : PPost} {X : PXPost}
    (hkey : CseKey.ofVal ty v = some key) (hwp : PVal.wp ar Δ ρ ty v K X) :
    ∃ r, key.eval ρ = some r ∧ K r :=
  PVal.wp_elim (ofVal_isEliminable hkey)
    (CseKey.ofVal_wp_of_eval hkey hwp fun _ hev hk => ⟨hev, hk⟩)

/-! ## 2. CSE Table Invariant (`TableOk`) -/

/-- Available-expression table invariant against the transformed environment `ρ₂`. -/
def TableOk (tbl : List (CseKey × Nat)) (ρ₂ : PValEnv) : Prop :=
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
  have hm := List.mem_filter.mp hmem; obtain ⟨hnu0, hne0⟩ := and2_eq hm.2
  have hnu := not_eq_t hnu0; obtain ⟨v, hev, hρ⟩ := h key y hm.1
  refine ⟨v, ?_, by rw [envSet_ne (bne_iff_ne.mp hne0), hρ]⟩
  rw [← hev]
  exact CseKey.eval_agree fun z hz => envSet_ne fun heq => by rw [heq, hnu] at hz; cases hz

theorem TableOk.insert {tbl : List (CseKey × Nat)} {ρ₂ : PValEnv}
    {key : CseKey} {x : Nat} {r : PVal}
    (h : TableOk tbl ρ₂) (hev : key.eval ρ₂ = some r) (hnu : key.usesVar x = false) :
    TableOk ((key, x) :: killCseVar x tbl) (ρ₂.set x r) := by
  intro k y hmem
  rcases List.mem_cons.mp hmem with heq | htail
  · cases heq; refine ⟨r, ?_, envSet_eq ρ₂ x r⟩; rw [← hev]
    exact CseKey.eval_agree fun z hz => envSet_ne fun h' => by rw [h', hnu] at hz; cases hz
  · exact TableOk.set x r h k y htail

theorem TableOk.bindAll {tbl : List (CseKey × Nat)} {ρ₂ : PValEnv}
    (ps : List LcParam) (as : List PVal) (h : TableOk tbl ρ₂) :
    TableOk (killCseParams ps tbl) (ρ₂.bindAll ps as) := by
  intro key y hmem
  have hm := List.mem_filter.mp hmem; obtain ⟨h1, h2⟩ := and2_eq hm.2
  obtain ⟨v, hev, hρ⟩ := h key y hm.1
  refine ⟨v, ?_, by rw [PValEnv.bindAll_of_not_mem (not_eq_t h2), hρ]⟩
  rw [← hev]
  exact CseKey.eval_agree fun z hz =>
    PValEnv.bindAll_of_not_mem (CseKey.usesVar_false_of_not_usesAnyParam (not_eq_t h1) hz)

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
      match tbl.find? (fun p => CseKey.beq p.1 key) with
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
@[expose] def cse (c : LcCode) : LcCode := cseCode [] [] c

private def CseInv (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat))
    (ρ₁ ρ₂ : PValEnv) (c : LcCode) : Prop :=
  SubstOk sub ρ₁ ρ₂ c ∧ NoShadow sub c ∧ NoMutKey sub c ∧ TableOk tbl ρ₂

private def AltsCseInv (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat))
    (ρ₁ ρ₂ : PValEnv) (alts : List (LcPat × LcCode)) : Prop :=
  (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar sub y)) ∧
  (∀ p ∈ sub, altsBindOrMutate p.2 alts = false) ∧
  (∀ p ∈ sub, altsMutateVar p.1 alts = false) ∧ TableOk tbl ρ₂

private theorem mut_hx_eq {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv} {x : Nat} {c : LcCode}
    (hok : SubstOk sub ρ₁ ρ₂ c) (hnm : NoMutKey sub c)
    (hu : codeUsesVar x c = true) (hm : codeMutatesVar x c = true) : ρ₁ x = ρ₂ x :=
  (hok x hu).trans (congrArg ρ₂ (substVar_eq_self_of_noMutKey hnm hm))

private theorem mut_inv_step {sub : List (Nat × Nat)} {tbl : List (CseKey × Nat)}
    {ρ₁ ρ₂ : PValEnv} {x : Nat} {c k : LcCode} (xv' : PVal)
    (inv : CseInv sub tbl ρ₁ ρ₂ c)
    (hbm : ∀ y, codeBindsOrMutates y c = ((x == y) || codeBindsOrMutates y k))
    (hmu : ∀ y, codeMutatesVar y c = ((x == y) || codeMutatesVar y k))
    (huse : ∀ z, codeUsesVar z k = true → codeUsesVar z c = true) :
    CseInv sub (killCseVar x tbl) (ρ₁.set x xv') (ρ₂.set x xv') k :=
  ⟨SubstOk.mutStep xv' inv.1 inv.2.1 inv.2.2.1
      (by rw [hbm x]; exact or_t_l (beq_self_eq_true x))
      (by rw [hmu x]; exact or_t_l (beq_self_eq_true x)) huse,
    fun p hp => or_f_r (hbm p.2 ▸ inv.2.1 p hp),
    fun p hp => or_f_r (hmu p.1 ▸ inv.2.2.1 p hp), inv.2.2.2.set x xv'⟩

private theorem oset_step {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
    {Q : PPost} {X : PXPost} {x i : Nat} {y₁ y₂ : LcArg} {k₁ k₂ : LcCode}
    (hx : ρ₁ x = ρ₂ x) (hy : ρ₁.evalArg y₁ = ρ₂.evalArg y₂)
    (hk : ∀ xv', PWp ar Δ J (ρ₁.set x xv') Q X k₁ → PWp ar Δ J (ρ₂.set x xv') Q X k₂) :
    PWp ar Δ J ρ₁ Q X (.oset x i y₁ k₁) → PWp ar Δ J ρ₂ Q X (.oset x i y₂ k₂) := by
  dsimp only [PWp]; rw [← hx, ← hy]
  cases ρ₁ x with | none => exact id | some xv =>
  cases ρ₁.evalArg y₁ with | none => exact id | some yv =>
  dsimp only; cases xv.setObj i yv with | none => exact id | some xv' => exact hk xv'

private theorem uset_step {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
    {Q : PPost} {X : PXPost} {x i y₁ y₂ : Nat} {k₁ k₂ : LcCode}
    (hx : ρ₁ x = ρ₂ x) (hy : ρ₁ y₁ = ρ₂ y₂)
    (hk : ∀ xv', PWp ar Δ J (ρ₁.set x xv') Q X k₁ → PWp ar Δ J (ρ₂.set x xv') Q X k₂) :
    PWp ar Δ J ρ₁ Q X (.uset x i y₁ k₁) → PWp ar Δ J ρ₂ Q X (.uset x i y₂ k₂) := by
  dsimp only [PWp]; rw [← hx, ← hy]
  cases ρ₁ x with | none => exact id | some xv =>
  cases ρ₁ y₁ with | none => exact id | some yv =>
  dsimp only; cases xv.setUsize i yv with | none => exact id | some xv' => exact hk xv'

private theorem sset_step {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
    {Q : PPost} {X : PXPost} {x n off y₁ y₂ : Nat} {ty : LcTy} {k₁ k₂ : LcCode}
    (hx : ρ₁ x = ρ₂ x) (hy : ρ₁ y₁ = ρ₂ y₂)
    (hk : ∀ xv', PWp ar Δ J (ρ₁.set x xv') Q X k₁ → PWp ar Δ J (ρ₂.set x xv') Q X k₂) :
    PWp ar Δ J ρ₁ Q X (.sset x n off y₁ ty k₁) → PWp ar Δ J ρ₂ Q X (.sset x n off y₂ ty k₂) := by
  dsimp only [PWp]; rw [← hx, ← hy]
  cases ρ₁ x with | none => exact id | some xv =>
  cases ρ₁ y₁ with | none => exact id | some yv =>
  dsimp only; cases xv.setScalar n off ty yv with | none => exact id | some xv' => exact hk xv'

mutual
private theorem cseCode_sound_go {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat))
      {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      CseInv sub tbl ρ₁ ρ₂ c →
      PWp ar Δ J ρ₁ Q X c → PWp ar Δ J ρ₂ Q X (cseCode sub tbl c)
  | .let_ x ty v k, sub, tbl, J, ρ₁, ρ₂, inv, hwp => by
    dsimp only [cseCode]
    have hwp2 : PVal.wp ar Δ ρ₂ ty (substVal sub v)
        (fun r => PWp ar Δ J (ρ₁.set x r) Q X k) X :=
      PVal.wp_subst (fun y hy => inv.1 y (or_t_l hy)) hwp
    have hnsK : NoShadow (sub.filter fun p => p.1 != x) k :=
      fun p hp => or_f_r (inv.2.1 p (List.mem_filter.mp hp).1)
    have hnmK : NoMutKey (sub.filter fun p => p.1 != x) k :=
      fun p hp => inv.2.2.1 p (List.mem_filter.mp hp).1
    cases hkey : CseKey.ofVal ty (substVal sub v) with
    | none =>
      dsimp only [PWp]
      refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx) hwp2
      exact cseCode_sound_go k _ _
        ⟨SubstOk.keepLet r inv.1 inv.2.1, hnsK, hnmK, inv.2.2.2.set x r⟩ hk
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
          exact cseCode_sound_go k _ _
            ⟨SubstOk.keepLet r inv.1 inv.2.1, hnsK, hnmK, inv.2.2.2.insert hkev (not_eq_t hnu)⟩ hk
        · rw [ite_eq_right hnu]
          exact cseCode_sound_go k _ _
            ⟨SubstOk.keepLet r inv.1 inv.2.1, hnsK, hnmK, inv.2.2.2.set x r⟩ hk
      cases hfind : tbl.find? (fun p => CseKey.beq p.1 key) with
      | none => exact keepBranch
      | some pair =>
        rcases pair with ⟨kFound, prev⟩
        dsimp only
        by_cases hsafe : (!codeMutatesVar x k && !codeBindsOrMutates prev k) = true
        · rw [ite_eq_left hsafe]
          obtain ⟨hnm0, hns0⟩ := and2_eq hsafe
          have hmem : (kFound, prev) ∈ tbl := find_eq_some_mem hfind
          have hkEq : kFound = key := CseKey.eq_of_beq
            (find_eq_some_pred (p := fun p : CseKey × Nat => CseKey.beq p.1 key) hfind)
          rw [hkEq] at hmem
          obtain ⟨v0, hv0Ev, hρPrev⟩ := inv.2.2.2 key prev hmem
          rw [hkeyEv] at hv0Ev; cases hv0Ev
          exact cseCode_sound_go k _ tbl
            ⟨SubstOk.dropLet inv.1 hρPrev,
              fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ not_eq_t hns0) (hnsK p),
              fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ not_eq_t hnm0) (hnmK p),
              inv.2.2.2⟩ hkr0
        · rw [ite_eq_right hsafe]; exact keepBranch
  | .jp j ps b k, sub, tbl, J, ρ₁, ρ₂, inv, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    intro Jj hcl
    refine cseCode_sound_go k sub tbl
      ⟨fun y hy => inv.1 y (or_t_r hy), fun p hp => or_f_r (inv.2.1 p hp),
        fun p hp => or_f_r (inv.2.2.1 p hp), inv.2.2.2⟩
      (hwp Jj fun as hlen hb => hcl as hlen (cseCode_sound_go b _ _
        ⟨SubstOk.jpBody hlen inv.1 inv.2.1,
          fun p hp => or_f_r (or_f_l (inv.2.1 p (List.mem_filter.mp hp).1)),
          fun p hp => or_f_l (inv.2.2.1 p (List.mem_filter.mp hp).1),
          inv.2.2.2.bindAll ps as⟩ hb))
  | .jmp _ _, _, _, _, _, _, inv, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => inv.1 y hy)]; exact hwp
  | .cases x alts, sub, tbl, _, ρ₁, _, inv, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← inv.1 x (or_t_l (beq_self_eq_true x))]
    cases ht : (ρ₁ x).bind PVal.tag? with
    | none => rw [ht] at hwp; exact hwp
    | some _ =>
      rw [ht] at hwp
      have ainv : AltsCseInv sub tbl ρ₁ _ alts :=
        ⟨fun y hy => inv.1 y (or_t_r hy), inv.2.1, inv.2.2.1, inv.2.2.2⟩
      exact cseAlts_ctor_sound alts sub tbl ainv (cseAlts_dflt_sound alts sub tbl ainv) hwp
  | .ret _, _, _, _, _, _, inv, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← evalArg_subst (fun y hy => inv.1 y hy)]; exact hwp
  | .unreach, _, _, _, _, _, _, hwp => hwp
  | .oset x _ _ k, sub, tbl, _, _, _, inv, hwp =>
    have hx := mut_hx_eq inv.1 inv.2.2.1 (or_t_l (or_t_l (beq_self_eq_true x)))
      (or_t_l (beq_self_eq_true x))
    oset_step hx (evalArg_subst (fun _ hz => inv.1 _ (or_t_l (or_t_r hz))))
      (fun xv' hk => cseCode_sound_go k sub (killCseVar x tbl)
        (mut_inv_step xv' inv (fun _ => rfl) (fun _ => rfl) (fun _ => or_t_r)) hk) hwp
  | .uset x _ y k, sub, tbl, _, _, _, inv, hwp =>
    have hx := mut_hx_eq inv.1 inv.2.2.1 (or_t_l (or_t_l (beq_self_eq_true x)))
      (or_t_l (beq_self_eq_true x))
    uset_step hx (inv.1 y (or_t_l (or_t_r (beq_self_eq_true y))))
      (fun xv' hk => cseCode_sound_go k sub (killCseVar x tbl)
        (mut_inv_step xv' inv (fun _ => rfl) (fun _ => rfl) (fun _ => or_t_r)) hk) hwp
  | .sset x _ _ y _ k, sub, tbl, _, _, _, inv, hwp =>
    have hx := mut_hx_eq inv.1 inv.2.2.1 (or_t_l (or_t_l (beq_self_eq_true x)))
      (or_t_l (beq_self_eq_true x))
    sset_step hx (inv.1 y (or_t_l (or_t_r (beq_self_eq_true y))))
      (fun xv' hk => cseCode_sound_go k sub (killCseVar x tbl)
        (mut_inv_step xv' inv (fun _ => rfl) (fun _ => rfl) (fun _ => or_t_r)) hk) hwp
  | .setTag x cidx k, sub, tbl, _, ρ₁, _, inv, hwp => by
    dsimp only [cseCode, PWp] at hwp ⊢
    rw [← mut_hx_eq inv.1 inv.2.2.1 (or_t_l (beq_self_eq_true x)) (or_t_l (beq_self_eq_true x))]
    cases hs : (ρ₁ x).bind (·.setTag cidx) with
    | none => rw [hs] at hwp; exact hwp
    | some xv' =>
      rw [hs] at hwp
      exact cseCode_sound_go k sub (killCseVar x tbl)
        (mut_inv_step xv' inv (fun _ => rfl) (fun _ => rfl) (fun _ => or_t_r)) hwp
  | .inc _ _ _ k, sub, tbl, _, _, _, inv, hwp
  | .dec _ _ _ k, sub, tbl, _, _, _, inv, hwp
  | .del _ k, sub, tbl, _, _, _, inv, hwp =>
    cseCode_sound_go k sub tbl ⟨fun z hz => inv.1 z (or_t_r hz), inv.2.1, inv.2.2.1, inv.2.2.2⟩ hwp

private theorem cseAlts_ctor_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat))
      {kD₁ kD₂ : Prop}, AltsCseInv sub tbl ρ₁ ρ₂ alts → (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ₁ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ₂ Q X tag (cseAlts sub tbl alts) kD₂
  | [], _, _, _, _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, sub, tbl, _, _, inv, hkD, hwp => by
    dsimp only [cseAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact cseCode_sound_go b sub tbl
        ⟨fun y hy => inv.1 y (or_t_l hy), fun p hp => or_f_l (inv.2.1 p hp),
          fun p hp => or_f_l (inv.2.2.1 p hp), inv.2.2.2⟩ hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact cseAlts_ctor_sound rest sub tbl
        ⟨fun y hy => inv.1 y (or_t_r hy), fun p hp => or_f_r (inv.2.1 p hp),
          fun p hp => or_f_r (inv.2.2.1 p hp), inv.2.2.2⟩ hkD hwp
  | (.dflt, _) :: rest, sub, tbl, _, _, inv, hkD, hwp =>
    cseAlts_ctor_sound rest sub tbl
      ⟨fun y hy => inv.1 y (or_t_r hy), fun p hp => or_f_r (inv.2.1 p hp),
        fun p hp => or_f_r (inv.2.2.1 p hp), inv.2.2.2⟩ hkD hwp

private theorem cseAlts_dflt_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)) (sub : List (Nat × Nat)) (tbl : List (CseKey × Nat)),
      AltsCseInv sub tbl ρ₁ ρ₂ alts →
      PWpDfltAlts ar Δ J ρ₁ Q X alts → PWpDfltAlts ar Δ J ρ₂ Q X (cseAlts sub tbl alts)
  | [], _, _, _, h => False.elim h
  | (.dflt, b) :: _, sub, tbl, inv, hwp =>
    cseCode_sound_go b sub tbl
      ⟨fun y hy => inv.1 y (or_t_l hy), fun p hp => or_f_l (inv.2.1 p hp),
        fun p hp => or_f_l (inv.2.2.1 p hp), inv.2.2.2⟩ hwp
  | (.ctor _ _, _) :: rest, sub, tbl, inv, hwp =>
    cseAlts_dflt_sound rest sub tbl
      ⟨fun y hy => inv.1 y (or_t_r hy), fun p hp => or_f_r (inv.2.1 p hp),
        fun p hp => or_f_r (inv.2.2.1 p hp), inv.2.2.2⟩ hwp
end

/-- Unconditional Tier-P soundness of `cse` against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem cse_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (c : LcCode) (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (cse c) :=
  cseCode_sound_go c [] []
    ⟨fun _ _ => rfl, (fun _ hp => nomatch hp), (fun _ hp => nomatch hp),
      (fun _ _ hp => nomatch hp)⟩ h

/-- Apply `cse` to a single declaration. -/
@[expose] def cseDecl (d : LcDecl) : LcDecl := { d with body := cse d.body }

/-- Apply `cse` to every declaration in a module. -/
@[expose] def cseModule (m : LcModule) : LcModule := { m with decls := m.decls.map cseDecl }

end LeanQbe.T.LeanLCNF.Passes
