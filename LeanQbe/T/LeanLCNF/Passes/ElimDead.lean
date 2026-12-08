module

public import LeanQbe.T.LeanLCNF.Sem.PLemmas

/-!
# Verified Dead-Code Elimination for Impure `LeanLCNF` (`ElimDead`)

Provides:
1. Variable and join-point occurrence/binding/mutation predicates (`codeUsesVar`, `codeUsesJp`,
   `codeMutatesVar`, `codeBindsOrMutates`, `codeBindsJp`).
2. Tier-P environment-agreement metatheory (`PWp_agree_var`, `PWp_agree_jp`) and reusable
   capture-avoiding variable-substitution invariants (`SubstOk`, `NoShadow`, `NoMutKey`,
   `PWp_substCode`).
3. Bottom-up dead-code elimination `elimDead : LcCode → LcCode` removing unused pure `let`
   bindings (`LcVal.isEliminable`) and unreachable/unused `jp` join points, proved sound
   unconditionally against `LeanQbe.T.LeanLCNF.Sem.PWp` (`elimDead_sound`, `<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Variable & Join-Point Occurrence, Binding, and Mutation Predicates -/

/-- Whether variable `x` occurs in `LcArg`. -/
@[expose] def argUsesVar (x : Nat) : LcArg → Bool
  | .erased => false
  | .var y => y == x

/-- Whether variable `x` occurs in a list of `LcArg`s. -/
@[expose] def argsUseVar (x : Nat) : List LcArg → Bool
  | [] => false
  | a :: as => argUsesVar x a || argsUseVar x as

/-- Whether variable `x` occurs in `LcVal`. -/
@[expose] def valUsesVar (x : Nat) : LcVal → Bool
  | .lit _ | .erased => false
  | .ap f as => f == x || argsUseVar x as
  | .ctor _ as | .fap _ as | .pap _ as => argsUseVar x as
  | .oproj _ y | .uproj _ y | .sproj _ _ y
  | .reset _ y | .box _ y | .unbox y | .isShared y => y == x
  | .reuse y _ _ as => y == x || argsUseVar x as

/-- Whether `x` is a parameter id in `ps`. -/
@[expose] def paramsHasId (x : Nat) : List LcParam → Bool
  | [] => false
  | p :: ps => p.id == x || paramsHasId x ps

mutual
/-- Whether variable `x` occurs free in `LcCode` (counting RC ops to keep scoping intact). -/
@[expose] def codeUsesVar (x : Nat) : LcCode → Bool
  | .let_ y _ v k => valUsesVar x v || (y != x && codeUsesVar x k)
  | .jp _ ps b k => (!paramsHasId x ps && codeUsesVar x b) || codeUsesVar x k
  | .jmp _ as => argsUseVar x as
  | .cases y alts => y == x || altsUseVar x alts
  | .ret a => argUsesVar x a
  | .unreach => false
  | .oset y _ z k => y == x || argUsesVar x z || codeUsesVar x k
  | .uset y _ z k => y == x || z == x || codeUsesVar x k
  | .sset y _ _ z _ k => y == x || z == x || codeUsesVar x k
  | .setTag y _ k | .inc y _ _ k | .dec y _ _ k | .del y k => y == x || codeUsesVar x k

/-- Whether variable `x` occurs free in any `cases` alternative. -/
@[expose] def altsUseVar (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeUsesVar x b || altsUseVar x rest
end

mutual
/-- Whether join point `j` is jumped to free in `LcCode`. -/
@[expose] def codeUsesJp (j : Nat) : LcCode → Bool
  | .let_ _ _ _ k => codeUsesJp j k
  | .jp j' _ b k => if j' == j then false else codeUsesJp j b || codeUsesJp j k
  | .jmp j' _ => j' == j
  | .cases _ alts => altsUseJp j alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeUsesJp j k
  | .ret _ | .unreach => false

/-- Whether join point `j` is jumped to free in any `cases` alternative. -/
@[expose] def altsUseJp (j : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeUsesJp j b || altsUseJp j rest
end

mutual
/-- Whether variable `x` is the target of any in-place mutation (`oset`/`uset`/`sset`/`setTag`)
anywhere in `LcCode`. -/
@[expose] def codeMutatesVar (x : Nat) : LcCode → Bool
  | .let_ _ _ _ k => codeMutatesVar x k
  | .jp _ _ b k => codeMutatesVar x b || codeMutatesVar x k
  | .cases _ alts => altsMutateVar x alts
  | .oset y _ _ k | .uset y _ _ k | .sset y _ _ _ _ k | .setTag y _ k =>
    y == x || codeMutatesVar x k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeMutatesVar x k
  | .jmp _ _ | .ret _ | .unreach => false

/-- Whether variable `x` is mutated in any `cases` alternative. -/
@[expose] def altsMutateVar (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeMutatesVar x b || altsMutateVar x rest
end

mutual
/-- Whether variable `x` is bound (`let_`, `jp` param) or mutated anywhere in `LcCode`. -/
@[expose] def codeBindsOrMutates (x : Nat) : LcCode → Bool
  | .let_ y _ _ k => y == x || codeBindsOrMutates x k
  | .jp _ ps b k => paramsHasId x ps || codeBindsOrMutates x b || codeBindsOrMutates x k
  | .cases _ alts => altsBindOrMutate x alts
  | .oset y _ _ k | .uset y _ _ k | .sset y _ _ _ _ k | .setTag y _ k =>
    y == x || codeBindsOrMutates x k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeBindsOrMutates x k
  | .jmp _ _ | .ret _ | .unreach => false

/-- Whether variable `x` is bound or mutated in any `cases` alternative. -/
@[expose] def altsBindOrMutate (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeBindsOrMutates x b || altsBindOrMutate x rest
end

mutual
/-- Whether join point `j` is bound anywhere in `LcCode`. -/
@[expose] def codeBindsJp (j : Nat) : LcCode → Bool
  | .let_ _ _ _ k => codeBindsJp j k
  | .jp j' _ b k => j' == j || codeBindsJp j b || codeBindsJp j k
  | .cases _ alts => altsBindJp j alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeBindsJp j k
  | .jmp _ _ | .ret _ | .unreach => false

/-- Whether join point `j` is bound in any `cases` alternative. -/
@[expose] def altsBindJp (j : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeBindsJp j b || altsBindJp j rest
end

/-- Whether an `LcVal` is guaranteed panic-free in `PVal.wp` (so an unused binding is dead). -/
@[expose] def valIsEliminable : LcVal → Bool
  | .lit _ | .erased | .ctor _ _ | .oproj _ _ | .uproj _ _ | .sproj _ _ _
  | .pap _ _ | .reset _ _ | .reuse _ _ _ _ | .box _ _ | .unbox _ | .isShared _ => true
  | .fap f _ => pIsPrimName f && f != "outOfBounds._redArg"
  | .ap _ _ => false

/-! ## 2. `PValEnv` & `PVal.wp` Agreement and Elimination Lemmas -/

theorem PValEnv.bindAll_eq_of_mem {ρ₁ ρ₂ : PValEnv} :
    ∀ {ps : List LcParam} {as : List PVal},
      as.length = ps.length →
      ∀ {y : Nat}, paramsHasId y ps = true →
      ρ₁.bindAll ps as y = ρ₂.bindAll ps as y
  | [], [], _, _, hmem => by simp [paramsHasId] at hmem
  | p :: ps, v :: vs, hlen, y, hmem => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [PValEnv.bindAll]
    by_cases htail : paramsHasId y ps = true
    · exact PValEnv.bindAll_eq_of_mem hlen htail
    · have htail' : paramsHasId y ps = false := Bool.eq_false_iff.mpr htail
      simp only [paramsHasId, htail', Bool.or_false, beq_iff_eq] at hmem
      subst hmem
      have h1 : ∀ {ρ₁' ρ₂' : PValEnv}, ρ₁' p.id = ρ₂' p.id →
          ∀ {ps' : List LcParam} {vs' : List PVal}, paramsHasId p.id ps' = false →
          ρ₁'.bindAll ps' vs' p.id = ρ₂'.bindAll ps' vs' p.id := by
        intro ρ₁' ρ₂' heq ps'
        induction ps' generalizing ρ₁' ρ₂' with
        | nil => intro vs' _; cases vs' <;> exact heq
        | cons q qs ih =>
          intro vs' hnm
          simp only [paramsHasId, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
          cases vs' with
          | nil => exact heq
          | cons w ws =>
            dsimp only [PValEnv.bindAll]
            apply ih _ hnm.2
            simp [PValEnv.set, Ne.symm hnm.1, heq]
      exact h1 (by simp [PValEnv.set]) htail'

theorem PValEnv.bindAll_of_not_mem {ρ : PValEnv} :
    ∀ {ps : List LcParam} {as : List PVal} {y : Nat},
      paramsHasId y ps = false →
      ρ.bindAll ps as y = ρ y
  | [], _, _, _ => by cases ‹List PVal› <;> rfl
  | p :: ps, [], _, _ => rfl
  | p :: ps, v :: vs, y, hnm => by
    simp only [paramsHasId, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
    dsimp only [PValEnv.bindAll]
    rw [PValEnv.bindAll_of_not_mem hnm.2]
    simp [PValEnv.set, Ne.symm hnm.1]

theorem PValEnv.bindAll_agree {ρ₁ ρ₂ : PValEnv} {ps : List LcParam} {as : List PVal}
    (hlen : as.length = ps.length) {y : Nat}
    (h : paramsHasId y ps = false → ρ₁ y = ρ₂ y) :
    ρ₁.bindAll ps as y = ρ₂.bindAll ps as y := by
  cases hm : paramsHasId y ps with
  | true => exact PValEnv.bindAll_eq_of_mem hlen hm
  | false =>
    rw [PValEnv.bindAll_of_not_mem hm, PValEnv.bindAll_of_not_mem hm]
    exact h hm

theorem PValEnv.evalArg_agree {ρ₁ ρ₂ : PValEnv} {a : LcArg}
    (h : ∀ y, argUsesVar y a = true → ρ₁ y = ρ₂ y) :
    ρ₁.evalArg a = ρ₂.evalArg a := by
  cases a with
  | erased => rfl
  | var y => exact h y (by simp [argUsesVar])

theorem PValEnv.evalArgs_agree {ρ₁ ρ₂ : PValEnv} :
    ∀ {as : List LcArg},
      (∀ y, argsUseVar y as = true → ρ₁ y = ρ₂ y) →
      ρ₁.evalArgs as = ρ₂.evalArgs as
  | [], _ => rfl
  | a :: as, h => by
    dsimp only [PValEnv.evalArgs]
    rw [PValEnv.evalArg_agree (fun y hy => h y (by simp [argsUseVar, hy]))]
    rw [PValEnv.evalArgs_agree (fun y hy => h y (by simp [argsUseVar, hy]))]

theorem PVal.wp_agree_var {ar : PArity} {Δ : PEnv} {ρ₁ ρ₂ : PValEnv} {ty : LcTy}
    {v : LcVal} {K : PPost} {X : PXPost}
    (h : ∀ y, valUsesVar y v = true → ρ₁ y = ρ₂ y)
    (hwp : PVal.wp ar Δ ρ₁ ty v K X) :
    PVal.wp ar Δ ρ₂ ty v K X := by
  cases v with
  | lit l => cases l <;> exact hwp
  | erased => exact hwp
  | ap f as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h f (by simp [valUsesVar]),
      ← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | ctor ci as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | oproj i x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | uproj i x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | sproj n off x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | fap f as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | pap f as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | reset n x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | reuse x ci upd as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar]),
      ← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | box t x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | unbox x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | isShared x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp

theorem PVal.wp_elim {ar : PArity} {Δ : PEnv} {ρ : PValEnv} {ty : LcTy}
    {v : LcVal} {K : PPost} {X : PXPost}
    (hpure : valIsEliminable v = true)
    (h : PVal.wp ar Δ ρ ty v K X) : ∃ r, K r := by
  cases v with
  | lit l => cases l <;> exact ⟨_, h⟩
  | erased => exact ⟨.erased, h⟩
  | ap _ _ => simp [valIsEliminable] at hpure
  | ctor ci as =>
    dsimp only [PVal.wp] at h
    cases has : ρ.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      simp only [has] at h
      cases hmk : PVal.mkCtor ty ci vs with
      | none => simp [hmk] at h
      | some r => simp only [hmk] at h; exact ⟨r, h⟩
  | oproj i x =>
    dsimp only [PVal.wp] at h
    cases hp : (ρ x).bind (·.getObj? i) with
    | none => simp [hp] at h
    | some r => simp only [hp] at h; exact ⟨r, h⟩
  | uproj i x =>
    dsimp only [PVal.wp] at h
    cases hp : (ρ x).bind (·.getUsize? i) with
    | none => simp [hp] at h
    | some r => simp only [hp] at h; exact ⟨r, h⟩
  | sproj n off x =>
    dsimp only [PVal.wp] at h
    cases hp : (ρ x).bind (·.getScalar? n off ty) with
    | none => simp [hp] at h
    | some r => simp only [hp] at h; exact ⟨r, h⟩
  | fap f as =>
    simp only [valIsEliminable, Bool.and_eq_true, bne_iff_ne] at hpure
    dsimp only [PVal.wp] at h
    cases has : ρ.evalArgs as with
    | none => simp [has] at h
    | some vs =>
      have hoob : (f == "outOfBounds._redArg") = false := beq_false_of_ne hpure.2
      simp only [has, hoob, Bool.false_eq_true, ↓reduceIte, hpure.1] at h
      cases hpr : primP f vs with
      | none => simp [hpr] at h
      | some r => simp only [hpr] at h; exact ⟨r, h⟩
  | pap f as =>
    dsimp only [PVal.wp] at h
    cases ha : ar f <;> cases has : ρ.evalArgs as <;> simp [ha, has] at h
    exact ⟨_, h.2⟩
  | reset n x =>
    dsimp only [PVal.wp] at h
    cases hx : ρ x with
    | none => simp [hx] at h
    | some _ => simp only [hx] at h; exact ⟨.erased, h⟩
  | reuse x ci upd as =>
    dsimp only [PVal.wp] at h
    cases hx : ρ x <;> cases has : ρ.evalArgs as <;> simp [hx, has] at h
    rename_i vs
    cases hmk : PVal.mkCtor ty ci vs with
    | none => simp [hmk] at h
    | some r => simp only [hmk] at h; exact ⟨r, h⟩
  | box t x =>
    dsimp only [PVal.wp] at h
    cases hb : (ρ x).bind (PVal.box t) with
    | none => simp [hb] at h
    | some r => simp only [hb] at h; exact ⟨r, h⟩
  | unbox x =>
    dsimp only [PVal.wp] at h
    cases hu : (ρ x).bind (PVal.unbox ty) with
    | none => simp [hu] at h
    | some r => simp only [hu] at h; exact ⟨r, h⟩
  | isShared x => exact ⟨PVal.bool false, h.2 false⟩

/-! ## 3. `PWp` Variable & Join-Point Agreement -/

mutual
theorem PWp_agree_var {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ y, codeUsesVar y c = true → ρ₁ y = ρ₂ y) →
      PWp ar Δ J ρ₁ Q X c → PWp ar Δ J ρ₂ Q X c
  | .let_ x ty v k, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx)
      (PVal.wp_agree_var (fun y hy => h y (by simp [codeUsesVar, hy])) hwp)
    refine PWp_agree_var k (fun y hy => ?_) hk
    dsimp only [PValEnv.set]
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [hyx, ↓reduceIte]
      exact h y (by simp [codeUsesVar, hy, Ne.symm hyx])
  | .jp j ps b k, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    intro Jj hcl
    refine PWp_agree_var k (fun y hy => h y (by simp [codeUsesVar, hy]))
      (hwp Jj fun as hlen hb => ?_)
    refine hcl as hlen (PWp_agree_var b (fun y hy => ?_) hb)
    exact PValEnv.bindAll_agree hlen fun hnm => h y (by simp [codeUsesVar, hnm, hy])
  | .jmp j as, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← PValEnv.evalArgs_agree (fun y hy => h y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .cases x alts, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← h x (by simp [codeUsesVar])]
    cases ht : (ρ₁ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact PWpCtorAlts_agree_var alts (fun y hy => h y (by simp [codeUsesVar, hy]))
        (PWpDfltAlts_agree_var alts (fun y hy => h y (by simp [codeUsesVar, hy]))) hwp
  | .ret a, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← PValEnv.evalArg_agree (fun y hy => h y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .unreach, _, _, _, _, hwp => hwp
  | .oset x i y k, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← h x (by simp [codeUsesVar]),
      ← PValEnv.evalArg_agree (fun z hz => h z (by simp [codeUsesVar, hz]))]
    cases hx : ρ₁ x <;> cases hy' : ρ₁.evalArg y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      refine PWp_agree_var k (fun z hz => ?_) hwp
      dsimp only [PValEnv.set]
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]; exact h z (by simp [codeUsesVar, hz])
  | .uset x i y k, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← h x (by simp [codeUsesVar]), ← h y (by simp [codeUsesVar])]
    cases hx : ρ₁ x <;> cases hy' : ρ₁ y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      refine PWp_agree_var k (fun z hz => ?_) hwp
      dsimp only [PValEnv.set]
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]; exact h z (by simp [codeUsesVar, hz])
  | .sset x n off y ty k, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← h x (by simp [codeUsesVar]), ← h y (by simp [codeUsesVar])]
    cases hx : ρ₁ x <;> cases hy' : ρ₁ y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      refine PWp_agree_var k (fun z hz => ?_) hwp
      dsimp only [PValEnv.set]
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]; exact h z (by simp [codeUsesVar, hz])
  | .setTag x cidx k, J, ρ₁, ρ₂, h, hwp => by
    dsimp only [PWp] at hwp ⊢
    rw [← h x (by simp [codeUsesVar])]
    cases hs : (ρ₁ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      refine PWp_agree_var k (fun z hz => ?_) hwp
      dsimp only [PValEnv.set]
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ↓reduceIte]; exact h z (by simp [codeUsesVar, hz])
  | .inc _ _ _ k, _, _, _, h, hwp =>
    PWp_agree_var k (fun z hz => h z (by simp [codeUsesVar, hz])) hwp
  | .dec _ _ _ k, _, _, _, h, hwp =>
    PWp_agree_var k (fun z hz => h z (by simp [codeUsesVar, hz])) hwp
  | .del _ k, _, _, _, h, hwp =>
    PWp_agree_var k (fun z hz => h z (by simp [codeUsesVar, hz])) hwp

theorem PWpCtorAlts_agree_var {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ y) →
      (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ₁ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ₂ Q X tag alts kD₂
  | [], _, _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, h, hkD, hwp => by
    dsimp only [PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact PWp_agree_var b (fun y hy => h y (by simp [altsUseVar, hy])) hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact PWpCtorAlts_agree_var rest (fun y hy => h y (by simp [altsUseVar, hy])) hkD hwp
  | (.dflt, _) :: rest, _, _, h, hkD, hwp =>
    PWpCtorAlts_agree_var rest (fun y hy => h y (by simp [altsUseVar, hy])) hkD hwp

theorem PWpDfltAlts_agree_var {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ y) →
      PWpDfltAlts ar Δ J ρ₁ Q X alts →
      PWpDfltAlts ar Δ J ρ₂ Q X alts
  | [], _, h => False.elim h
  | (.dflt, b) :: _, h, hwp =>
    PWp_agree_var b (fun y hy => h y (by simp [altsUseVar, hy])) hwp
  | (.ctor _ _, _) :: rest, h, hwp =>
    PWpDfltAlts_agree_var rest (fun y hy => h y (by simp [altsUseVar, hy])) hwp
end

mutual
theorem PWp_agree_jp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv},
      (∀ j, codeUsesJp j c = true → J₁ j = J₂ j) →
      ∀ (ρ : PValEnv), PWp ar Δ J₁ ρ Q X c → PWp ar Δ J₂ ρ Q X c
  | .let_ x ty v k, J₁, J₂, h, ρ, hwp =>
    PVal.wp_conseq (PEnv.le_refl Δ)
      (fun r hk => PWp_agree_jp k (fun j hj => h j hj) (ρ.set x r) hk) (fun _ hx => hx) hwp
  | .jp j' ps b k, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    intro Jj hcl
    have hset : ∀ {c' : LcCode} (hs : ∀ j, j ≠ j' → codeUsesJp j c' = true → J₁ j = J₂ j),
        ∀ j, codeUsesJp j c' = true → (J₁.set j' Jj) j = (J₂.set j' Jj) j := by
      intro c' hs j hj
      dsimp only [PJEnv.set]
      by_cases hjj : j = j'
      · simp [hjj]
      · simp only [hjj, ↓reduceIte]; exact hs j hjj hj
    have hb_eq : ∀ j, j ≠ j' → codeUsesJp j b = true → J₁ j = J₂ j := fun j hne hj =>
      h j (by simp [codeUsesJp, beq_false_of_ne (Ne.symm hne), hj])
    have hk_eq : ∀ j, j ≠ j' → codeUsesJp j k = true → J₁ j = J₂ j := fun j hne hj =>
      h j (by simp [codeUsesJp, beq_false_of_ne (Ne.symm hne), hj])
    refine PWp_agree_jp k (hset hk_eq) ρ (hwp Jj fun as hlen hb => ?_)
    exact hcl as hlen (PWp_agree_jp b (hset hb_eq) (ρ.bindAll ps as) hb)
  | .jmp j as, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    cases has : ρ.evalArgs as with
    | none => simp [has] at hwp
    | some vs =>
      simp only [has] at hwp ⊢
      rw [← h j (by simp [codeUsesJp])]
      exact hwp
  | .cases x alts, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact PWpCtorAlts_agree_jp alts (fun j hj => h j hj)
        (PWpDfltAlts_agree_jp alts (fun j hj => h j hj) ρ) ρ hwp
  | .ret _, _, _, _, _, hwp => hwp
  | .unreach, _, _, _, _, hwp => hwp
  | .oset x i y k, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy' : ρ.evalArg y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact PWp_agree_jp k (fun j hj => h j hj) _ hwp
  | .uset x i y k, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy' : ρ y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact PWp_agree_jp k (fun j hj => h j hj) _ hwp
  | .sset x n off y ty k, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    cases hx : ρ x <;> cases hy' : ρ y <;> simp [hx, hy'] at hwp ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact PWp_agree_jp k (fun j hj => h j hj) _ hwp
  | .setTag x cidx k, J₁, J₂, h, ρ, hwp => by
    dsimp only [PWp] at hwp ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' => simp only [hs] at hwp ⊢; exact PWp_agree_jp k (fun j hj => h j hj) _ hwp
  | .inc _ _ _ k, _, _, h, ρ, hwp => PWp_agree_jp k (fun j hj => h j hj) ρ hwp
  | .dec _ _ _ k, _, _, h, ρ, hwp => PWp_agree_jp k (fun j hj => h j hj) ρ hwp
  | .del _ k, _, _, h, ρ, hwp => PWp_agree_jp k (fun j hj => h j hj) ρ hwp

theorem PWpCtorAlts_agree_jp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J₁ J₂ : PJEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop},
      (∀ j, altsUseJp j alts = true → J₁ j = J₂ j) →
      (kD₁ → kD₂) →
      ∀ (ρ : PValEnv),
        PWpCtorAlts ar Δ J₁ ρ Q X tag alts kD₁ →
        PWpCtorAlts ar Δ J₂ ρ Q X tag alts kD₂
  | [], _, _, _, hkD, _, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, h, hkD, ρ, hwp => by
    dsimp only [PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact PWp_agree_jp b (fun j hj => h j (by simp [altsUseJp, hj])) ρ hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact PWpCtorAlts_agree_jp rest (fun j hj => h j (by simp [altsUseJp, hj])) hkD ρ hwp
  | (.dflt, _) :: rest, _, _, h, hkD, ρ, hwp =>
    PWpCtorAlts_agree_jp rest (fun j hj => h j (by simp [altsUseJp, hj])) hkD ρ hwp

theorem PWpDfltAlts_agree_jp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J₁ J₂ : PJEnv} :
    ∀ (alts : List (LcPat × LcCode)),
      (∀ j, altsUseJp j alts = true → J₁ j = J₂ j) →
      ∀ (ρ : PValEnv),
        PWpDfltAlts ar Δ J₁ ρ Q X alts →
        PWpDfltAlts ar Δ J₂ ρ Q X alts
  | [], _, _, h => False.elim h
  | (.dflt, b) :: _, h, ρ, hwp =>
    PWp_agree_jp b (fun j hj => h j (by simp [altsUseJp, hj])) ρ hwp
  | (.ctor _ _, _) :: rest, h, ρ, hwp =>
    PWpDfltAlts_agree_jp rest (fun j hj => h j (by simp [altsUseJp, hj])) ρ hwp
end

/-! ## 4. Shared Variable-Renaming / Substitution Infrastructure -/

/-- Look up variable `x` in an association substitution list (defaulting to `x`). -/
@[expose] def substVar (sub : List (Nat × Nat)) (x : Nat) : Nat :=
  match sub.find? (fun p => p.1 == x) with
  | some (_, y) => y
  | none => x

/-- Apply a variable substitution to an `LcArg`. -/
@[expose] def substArg (sub : List (Nat × Nat)) : LcArg → LcArg
  | .erased => .erased
  | .var x => .var (substVar sub x)

/-- Apply a variable substitution to an `LcVal`. -/
@[expose] def substVal (sub : List (Nat × Nat)) : LcVal → LcVal
  | .lit l => .lit l
  | .erased => .erased
  | .ap f as => .ap (substVar sub f) (as.map (substArg sub))
  | .ctor ci as => .ctor ci (as.map (substArg sub))
  | .oproj i x => .oproj i (substVar sub x)
  | .uproj i x => .uproj i (substVar sub x)
  | .sproj n off x => .sproj n off (substVar sub x)
  | .fap f as => .fap f (as.map (substArg sub))
  | .pap f as => .pap f (as.map (substArg sub))
  | .reset n x => .reset n (substVar sub x)
  | .reuse x ci upd as => .reuse (substVar sub x) ci upd (as.map (substArg sub))
  | .box t x => .box t (substVar sub x)
  | .unbox x => .unbox (substVar sub x)
  | .isShared x => .isShared (substVar sub x)

mutual
/-- Apply a variable substitution to `LcCode`, respecting lexical shadowing. -/
@[expose] def substCode (sub : List (Nat × Nat)) : LcCode → LcCode
  | .let_ x ty v k =>
    .let_ x ty (substVal sub v) (substCode (sub.filter fun p => p.1 != x) k)
  | .jp j ps b k =>
    .jp j ps (substCode (sub.filter fun p => !paramsHasId p.1 ps) b) (substCode sub k)
  | .jmp j as => .jmp j (as.map (substArg sub))
  | .cases x alts => .cases (substVar sub x) (substAlts sub alts)
  | .ret a => .ret (substArg sub a)
  | .unreach => .unreach
  | .oset x i y k => .oset x i (substArg sub y) (substCode sub k)
  | .uset x i y k => .uset x i (substVar sub y) (substCode sub k)
  | .sset x n off y ty k => .sset x n off (substVar sub y) ty (substCode sub k)
  | .setTag x cidx k => .setTag x cidx (substCode sub k)
  | .inc x n chk k => .inc (substVar sub x) n chk (substCode sub k)
  | .dec x n chk k => .dec (substVar sub x) n chk (substCode sub k)
  | .del x k => .del (substVar sub x) (substCode sub k)

/-- Apply a variable substitution to `cases` alternatives. -/
@[expose] def substAlts (sub : List (Nat × Nat)) :
    List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, substCode sub b) :: substAlts sub rest
end

/-- `ρ₁` matches `ρ₂` through substitution `sub` on every free variable of `c`. -/
@[expose] def SubstOk (sub : List (Nat × Nat)) (ρ₁ ρ₂ : PValEnv) (c : LcCode) : Prop :=
  ∀ v, codeUsesVar v c = true → ρ₁ v = ρ₂ (substVar sub v)

/-- No target variable of `sub` is bound or mutated anywhere in `c`. -/
@[expose] def NoShadow (sub : List (Nat × Nat)) (c : LcCode) : Prop :=
  ∀ p ∈ sub, codeBindsOrMutates p.2 c = false

/-- No source key of `sub` is mutated anywhere in `c`. -/
@[expose] def NoMutKey (sub : List (Nat × Nat)) (c : LcCode) : Prop :=
  ∀ p ∈ sub, codeMutatesVar p.1 c = false

theorem substVar_find_mem {sub : List (Nat × Nat)} {x y : Nat}
    (h : sub.find? (fun p => p.1 == x) = some (x, y)) : (x, y) ∈ sub :=
  find_eq_some_mem h

theorem substVar_eq_self_or_mem (sub : List (Nat × Nat)) (x : Nat) :
    substVar sub x = x ∨ (x, substVar sub x) ∈ sub := by
  dsimp only [substVar]
  cases hf : sub.find? (fun p => p.1 == x) with
  | none => exact Or.inl rfl
  | some p =>
    rcases p with ⟨k, y⟩
    have hpred : (k == x) = true := find_eq_some_pred (p := fun p : Nat × Nat => p.1 == x) hf
    have hk : k = x := beq_iff_eq.mp hpred
    subst hk
    exact Or.inr (find_eq_some_mem hf)

theorem substVar_filter_ne (sub : List (Nat × Nat)) {x v : Nat} (hne : v ≠ x) :
    substVar (sub.filter fun p => p.1 != x) v = substVar sub v := by
  dsimp only [substVar]
  suffices h : (sub.filter fun p => p.1 != x).find? (fun p => p.1 == v) =
      sub.find? (fun p => p.1 == v) by rw [h]
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, y⟩
    simp only [List.filter_cons, List.find?_cons]
    by_cases hkx : k = x
    · subst hkx
      have hkv : (k == v) = false := beq_false_of_ne (Ne.symm hne)
      simp [hkv, ih]
    · have hne' : (k != x) = true := bne_iff_ne.mpr hkx
      simp only [hne', ↓reduceIte, List.find?_cons]
      by_cases hkv : k = v
      · subst hkv; simp
      · simp [beq_false_of_ne hkv, ih]

theorem substVar_filter_eq (sub : List (Nat × Nat)) (x : Nat) :
    substVar (sub.filter fun p => p.1 != x) x = x := by
  dsimp only [substVar]
  suffices h : (sub.filter fun p => p.1 != x).find? (fun p => p.1 == x) = none by rw [h]
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, y⟩
    simp only [List.filter_cons]
    by_cases hkx : k = x
    · subst hkx; simp [ih]
    · simp [bne_iff_ne.mpr hkx, beq_false_of_ne hkx, ih]

theorem substVar_filter_params_mem (sub : List (Nat × Nat)) {ps : List LcParam} {v : Nat}
    (hm : paramsHasId v ps = true) :
    substVar (sub.filter fun p => !paramsHasId p.1 ps) v = v := by
  dsimp only [substVar]
  suffices h : (sub.filter fun p => !paramsHasId p.1 ps).find? (fun p => p.1 == v) = none by rw [h]
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, y⟩
    simp only [List.filter_cons]
    cases hkp : paramsHasId k ps with
    | true => simp [ih]
    | false =>
      have hne : k ≠ v := fun heq => by rw [heq, hm] at hkp; cases hkp
      simp [beq_false_of_ne hne, ih]

theorem substVar_filter_params_not_mem (sub : List (Nat × Nat)) {ps : List LcParam} {v : Nat}
    (hnm : paramsHasId v ps = false) :
    substVar (sub.filter fun p => !paramsHasId p.1 ps) v = substVar sub v := by
  dsimp only [substVar]
  suffices h : (sub.filter fun p => !paramsHasId p.1 ps).find? (fun p => p.1 == v) =
      sub.find? (fun p => p.1 == v) by rw [h]
  induction sub with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, y⟩
    simp only [List.filter_cons, List.find?_cons]
    cases hkp : paramsHasId k ps with
    | true =>
      have hne : k ≠ v := fun heq => by rw [heq, hnm] at hkp; cases hkp
      simp [beq_false_of_ne hne, ih]
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.find?_cons]
      by_cases hkv : k = v
      · subst hkv; simp
      · simp [beq_false_of_ne hkv, ih]

theorem substVar_cons_eq (sub : List (Nat × Nat)) (x y : Nat) :
    substVar ((x, y) :: sub) x = y := by
  simp [substVar]

theorem substVar_cons_ne (sub : List (Nat × Nat)) {x y v : Nat} (hne : v ≠ x) :
    substVar ((x, y) :: sub) v = substVar sub v := by
  simp [substVar, beq_false_of_ne (Ne.symm hne)]

theorem substVar_ne_of_noShadow {sub : List (Nat × Nat)} {c : LcCode} {x v : Nat}
    (hns : NoShadow sub c) (hbx : codeBindsOrMutates x c = true) (hne : v ≠ x) :
    substVar sub v ≠ x := by
  rcases substVar_eq_self_or_mem sub v with heq | hmem
  · rw [heq]; exact hne
  · intro heq
    have h0 := hns _ hmem
    rw [heq, hbx] at h0
    cases h0

theorem substVar_eq_self_of_noMutKey {sub : List (Nat × Nat)} {c : LcCode} {x : Nat}
    (hnm : NoMutKey sub c) (hmx : codeMutatesVar x c = true) :
    substVar sub x = x := by
  rcases substVar_eq_self_or_mem sub x with heq | hmem
  · exact heq
  · have h0 := hnm _ hmem
    rw [hmx] at h0
    cases h0

theorem evalArg_subst {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv} {a : LcArg}
    (h : ∀ v, argUsesVar v a = true → ρ₁ v = ρ₂ (substVar sub v)) :
    ρ₁.evalArg a = ρ₂.evalArg (substArg sub a) := by
  cases a with
  | erased => rfl
  | var v => exact h v (by simp [argUsesVar])

theorem evalArgs_subst {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv} :
    ∀ {as : List LcArg},
      (∀ v, argsUseVar v as = true → ρ₁ v = ρ₂ (substVar sub v)) →
      ρ₁.evalArgs as = ρ₂.evalArgs (as.map (substArg sub))
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.map_cons, PValEnv.evalArgs]
    rw [evalArg_subst (fun v hv => h v (by simp [argsUseVar, hv])),
      evalArgs_subst (fun v hv => h v (by simp [argsUseVar, hv]))]

theorem PVal.wp_subst {ar : PArity} {Δ : PEnv} {sub : List (Nat × Nat)}
    {ρ₁ ρ₂ : PValEnv} {ty : LcTy} {v : LcVal} {K : PPost} {X : PXPost}
    (h : ∀ y, valUsesVar y v = true → ρ₁ y = ρ₂ (substVar sub y))
    (hwp : PVal.wp ar Δ ρ₁ ty v K X) :
    PVal.wp ar Δ ρ₂ ty (substVal sub v) K X := by
  cases v with
  | lit l => cases l <;> exact hwp
  | erased => exact hwp
  | ap f as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h f (by simp [valUsesVar]),
      ← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | ctor ci as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | oproj i x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | uproj i x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | sproj n off x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | fap f as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | pap f as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | reset n x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | reuse x ci upd as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar]),
      ← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | box t x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | unbox x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | isShared x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp

theorem SubstOk.keepLet {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv}
    {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} (r : PVal)
    (hok : SubstOk sub ρ₁ ρ₂ (.let_ x ty v k))
    (hns : NoShadow sub (.let_ x ty v k)) :
    SubstOk (sub.filter fun p => p.1 != x) (ρ₁.set x r) (ρ₂.set x r) k := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; rw [substVar_filter_eq]; simp [PValEnv.set]
  · rw [substVar_filter_ne _ hyx]
    have hne : substVar sub y ≠ x :=
      substVar_ne_of_noShadow hns (by simp [codeBindsOrMutates]) hyx
    simp only [PValEnv.set, hyx, hne, ↓reduceIte]
    exact hok y (by simp [codeUsesVar, hy, Ne.symm hyx])

theorem SubstOk.dropLet {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv}
    {x y' : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} {r : PVal}
    (hok : SubstOk sub ρ₁ ρ₂ (.let_ x ty v k))
    (hr : ρ₂ y' = some r) :
    SubstOk ((x, y') :: sub.filter fun p => p.1 != x) (ρ₁.set x r) ρ₂ k := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; rw [substVar_cons_eq, hr]; simp [PValEnv.set]
  · rw [substVar_cons_ne _ hzx, substVar_filter_ne _ hzx]
    simp only [PValEnv.set, hzx, ↓reduceIte]
    exact hok z (by simp [codeUsesVar, hz, Ne.symm hzx])

theorem SubstOk.jpBody {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv}
    {j : Nat} {ps : List LcParam} {b k : LcCode} {as : List PVal}
    (hlen : as.length = ps.length)
    (hok : SubstOk sub ρ₁ ρ₂ (.jp j ps b k))
    (hns : NoShadow sub (.jp j ps b k)) :
    SubstOk (sub.filter fun p => !paramsHasId p.1 ps)
      (ρ₁.bindAll ps as) (ρ₂.bindAll ps as) b := by
  intro y hy
  cases hmem : paramsHasId y ps with
  | true =>
    rw [substVar_filter_params_mem _ hmem]
    exact PValEnv.bindAll_eq_of_mem hlen hmem
  | false =>
    rw [substVar_filter_params_not_mem _ hmem]
    have htarget : paramsHasId (substVar sub y) ps = false := by
      rcases substVar_eq_self_or_mem sub y with heq | hm
      · rw [heq]; exact hmem
      · have h0 := hns _ hm
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0
        exact h0.1.1
    rw [PValEnv.bindAll_of_not_mem hmem, PValEnv.bindAll_of_not_mem htarget]
    exact hok y (by simp [codeUsesVar, hmem, hy])

theorem SubstOk.mutStep {sub : List (Nat × Nat)} {ρ₁ ρ₂ : PValEnv}
    {x : Nat} {c k : LcCode} (xv' : PVal)
    (hok : SubstOk sub ρ₁ ρ₂ c)
    (hns : NoShadow sub c) (hnm : NoMutKey sub c)
    (hbx : codeBindsOrMutates x c = true) (hmx : codeMutatesVar x c = true)
    (hsub : ∀ z, codeUsesVar z k = true → codeUsesVar z c = true) :
    SubstOk sub (ρ₁.set x xv') (ρ₂.set x xv') k := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx
    rw [substVar_eq_self_of_noMutKey hnm hmx]
    simp [PValEnv.set]
  · have hne : substVar sub z ≠ x := substVar_ne_of_noShadow hns hbx hzx
    simp only [PValEnv.set, hzx, hne, ↓reduceIte]
    exact hok z (hsub z hz)

theorem NoShadow.filter {sub : List (Nat × Nat)} {c : LcCode} (pred : Nat × Nat → Bool)
    (h : NoShadow sub c) : NoShadow (sub.filter pred) c :=
  fun p hp => h p (List.mem_filter.mp hp).1

theorem NoMutKey.filter {sub : List (Nat × Nat)} {c : LcCode} (pred : Nat × Nat → Bool)
    (h : NoMutKey sub c) : NoMutKey (sub.filter pred) c :=
  fun p hp => h p (List.mem_filter.mp hp).1

mutual
theorem PWp_substCode {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) (sub : List (Nat × Nat)) {J : PJEnv} {ρ₁ ρ₂ : PValEnv},
      SubstOk sub ρ₁ ρ₂ c → NoShadow sub c → NoMutKey sub c →
      PWp ar Δ J ρ₁ Q X c → PWp ar Δ J ρ₂ Q X (substCode sub c)
  | .let_ x ty v k, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
    refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx)
      (PVal.wp_subst (fun y hy => hok y (by simp [codeUsesVar, hy])) hwp)
    exact PWp_substCode k (sub.filter fun p => p.1 != x)
      (SubstOk.keepLet r hok hns)
      (fun p hp => by
        have h0 := hns p (List.mem_filter.mp hp).1
        simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun p hp => hnm p (List.mem_filter.mp hp).1) hk
  | .jp j ps b k, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
    intro Jj hcl
    have hns_k : NoShadow sub k := fun p hp => by
      have h0 := hns p hp
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2
    have hnm_k : NoMutKey sub k := fun p hp => by
      have h0 := hnm p hp
      simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2
    have hok_k : SubstOk sub ρ₁ ρ₂ k := fun y hy => hok y (by simp [codeUsesVar, hy])
    refine PWp_substCode k sub hok_k hns_k hnm_k (hwp Jj fun as hlen hb => ?_)
    have hns_b : NoShadow (sub.filter fun p => !paramsHasId p.1 ps) b := fun p hp => by
      have h0 := hns p (List.mem_filter.mp hp).1
      simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.1.2
    have hnm_b : NoMutKey (sub.filter fun p => !paramsHasId p.1 ps) b := fun p hp => by
      have h0 := hnm p (List.mem_filter.mp hp).1
      simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.1
    exact hcl as hlen (PWp_substCode b _ (SubstOk.jpBody hlen hok hns) hns_b hnm_b hb)
  | .jmp j as, sub, J, ρ₁, ρ₂, hok, _, _, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => hok y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .cases x alts, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
    rw [← hok x (by simp [codeUsesVar])]
    cases ht : (ρ₁ x).bind PVal.tag? with
    | none => simp [ht] at hwp
    | some tag =>
      simp only [ht] at hwp ⊢
      exact PWpCtorAlts_substCode alts sub
        (fun y hy => hok y (by simp [codeUsesVar, hy]))
        (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
        (fun p hp => by simpa [codeMutatesVar] using hnm p hp)
        (PWpDfltAlts_substCode alts sub
          (fun y hy => hok y (by simp [codeUsesVar, hy]))
          (fun p hp => by simpa [codeBindsOrMutates] using hns p hp)
          (fun p hp => by simpa [codeMutatesVar] using hnm p hp))
        hwp
  | .ret a, sub, J, ρ₁, ρ₂, hok, _, _, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
    rw [← evalArg_subst (fun y hy => hok y (by simpa [codeUsesVar] using hy))]
    exact hwp
  | .unreach, _, _, _, _, _, _, _, hwp => hwp
  | .oset x i y k, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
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
      exact PWp_substCode k sub
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        hwp
  | .uset x i y k, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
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
      exact PWp_substCode k sub
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        hwp
  | .sset x n off y ty k, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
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
      exact PWp_substCode k sub
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        hwp
  | .setTag x cidx k, sub, J, ρ₁, ρ₂, hok, hns, hnm, hwp => by
    dsimp only [substCode, PWp] at hwp ⊢
    have hx_self : substVar sub x = x :=
      substVar_eq_self_of_noMutKey hnm (by simp [codeMutatesVar])
    have hx_eq : ρ₁ x = ρ₂ x := by
      have h0 := hok x (by simp [codeUsesVar]); rwa [hx_self] at h0
    rw [← hx_eq]
    cases hs : (ρ₁ x).bind (·.setTag cidx) with
    | none => simp [hs] at hwp
    | some xv' =>
      simp only [hs] at hwp ⊢
      exact PWp_substCode k sub
        (SubstOk.mutStep xv' hok hns hnm (by simp [codeBindsOrMutates])
          (by simp [codeMutatesVar]) (fun z hz => by simp [codeUsesVar, hz]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [codeBindsOrMutates, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [codeMutatesVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        hwp
  | .inc _ _ _ k, sub, _, _, _, hok, hns, hnm, hwp =>
    PWp_substCode k sub (fun z hz => hok z (by simp [codeUsesVar, hz])) hns hnm hwp
  | .dec _ _ _ k, sub, _, _, _, hok, hns, hnm, hwp =>
    PWp_substCode k sub (fun z hz => hok z (by simp [codeUsesVar, hz])) hns hnm hwp
  | .del _ k, sub, _, _, _, hok, hns, hnm, hwp =>
    PWp_substCode k sub (fun z hz => hok z (by simp [codeUsesVar, hz])) hns hnm hwp

theorem PWpCtorAlts_substCode {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) (sub : List (Nat × Nat)) {kD₁ kD₂ : Prop},
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar sub y)) →
      (∀ p ∈ sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ sub, altsMutateVar p.1 alts = false) →
      (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ₁ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ₂ Q X tag (substAlts sub alts) kD₂
  | [], _, _, _, _, _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, sub, _, _, hok, hns, hnm, hkD, hwp => by
    dsimp only [substAlts, PWpCtorAlts] at hwp ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at hwp ⊢
      exact PWp_substCode b sub
        (fun y hy => hok y (by simp [altsUseVar, hy]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.1)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.1)
        hwp
    · rw [ite_eq_right hci] at hwp ⊢
      exact PWpCtorAlts_substCode rest sub
        (fun y hy => hok y (by simp [altsUseVar, hy]))
        (fun p hp => by
          have h0 := hns p hp
          simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
        (fun p hp => by
          have h0 := hnm p hp
          simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.2)
        hkD hwp
  | (.dflt, _) :: rest, sub, _, _, hok, hns, hnm, hkD, hwp =>
    PWpCtorAlts_substCode rest sub
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => by
        have h0 := hns p hp
        simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun p hp => by
        have h0 := hnm p hp
        simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.2)
      hkD hwp

theorem PWpDfltAlts_substCode {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    {J : PJEnv} {ρ₁ ρ₂ : PValEnv} :
    ∀ (alts : List (LcPat × LcCode)) (sub : List (Nat × Nat)),
      (∀ y, altsUseVar y alts = true → ρ₁ y = ρ₂ (substVar sub y)) →
      (∀ p ∈ sub, altsBindOrMutate p.2 alts = false) →
      (∀ p ∈ sub, altsMutateVar p.1 alts = false) →
      PWpDfltAlts ar Δ J ρ₁ Q X alts →
      PWpDfltAlts ar Δ J ρ₂ Q X (substAlts sub alts)
  | [], _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, sub, hok, hns, hnm, hwp =>
    PWp_substCode b sub
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => by
        have h0 := hns p hp
        simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.1)
      (fun p hp => by
        have h0 := hnm p hp
        simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.1)
      hwp
  | (.ctor _ _, _) :: rest, sub, hok, hns, hnm, hwp =>
    PWpDfltAlts_substCode rest sub
      (fun y hy => hok y (by simp [altsUseVar, hy]))
      (fun p hp => by
        have h0 := hns p hp
        simp only [altsBindOrMutate, Bool.or_eq_false_iff] at h0; exact h0.2)
      (fun p hp => by
        have h0 := hnm p hp
        simp only [altsMutateVar, Bool.or_eq_false_iff] at h0; exact h0.2)
      hwp
end

/-! ## 5. Bottom-Up Dead-Code Elimination (`elimDead`) & Soundness -/

mutual
/-- Bottom-up dead-code elimination removing unused pure `let` bindings and unused `jp`s. -/
@[expose] def elimDead : LcCode → LcCode
  | .let_ x ty v k =>
    let k' := elimDead k
    if valIsEliminable v && !codeUsesVar x k' then k'
    else .let_ x ty v k'
  | .jp j ps b k =>
    let k' := elimDead k
    if !codeUsesJp j k' then k'
    else .jp j ps (elimDead b) k'
  | .cases x alts => .cases x (elimDeadAlts alts)
  | .oset x i y k => .oset x i y (elimDead k)
  | .uset x i y k => .uset x i y (elimDead k)
  | .sset x n off y ty k => .sset x n off y ty (elimDead k)
  | .setTag x cidx k => .setTag x cidx (elimDead k)
  | .inc x n chk k => .inc x n chk (elimDead k)
  | .dec x n chk k => .dec x n chk (elimDead k)
  | .del x k => .del x (elimDead k)
  | .jmp j as => .jmp j as
  | .ret a => .ret a
  | .unreach => .unreach

/-- Apply `elimDead` to every alternative of a `cases`. -/
@[expose] def elimDeadAlts : List (LcPat × LcCode) → List (LcPat × LcCode)
  | [] => []
  | (p, b) :: rest => (p, elimDead b) :: elimDeadAlts rest
end

mutual
/-- Soundness of `elimDead` directly against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem elimDead_sound {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J : PJEnv} {ρ : PValEnv},
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (elimDead c)
  | .let_ x ty v k, J, ρ, h => by
    dsimp only [elimDead]
    by_cases hdrop : (valIsEliminable v && !codeUsesVar x (elimDead k)) = true
    · rw [ite_eq_left hdrop]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdrop
      obtain ⟨r, hr⟩ := PVal.wp_elim hdrop.1 h
      have hk' := elimDead_sound k hr
      refine PWp_agree_var (elimDead k) (fun y hy => ?_) hk'
      have hne : y ≠ x := fun heq => by rw [heq, hdrop.2] at hy; cases hy
      simp [PValEnv.set, hne]
    · rw [ite_eq_right hdrop]
      exact PVal.wp_conseq (PEnv.le_refl Δ)
        (fun r hr => elimDead_sound k hr) (fun _ hx => hx) h
  | .jp j ps b k, J, ρ, h => by
    dsimp only [elimDead]
    by_cases hdrop : (!codeUsesJp j (elimDead k)) = true
    · rw [ite_eq_left hdrop]
      simp only [Bool.not_eq_true'] at hdrop
      have hk : PWp ar Δ (J.set j (fun _ => True)) ρ Q X k :=
        h (fun _ => True) (fun _ _ _ => trivial)
      have hk' := elimDead_sound k hk
      refine PWp_agree_jp (elimDead k) (fun j' hj' => ?_) ρ hk'
      have hne : j' ≠ j := fun heq => by rw [heq, hdrop] at hj'; cases hj'
      simp [PJEnv.set, hne]
    · rw [ite_eq_right hdrop]
      dsimp only [PWp] at h ⊢
      intro Jj hcl
      refine elimDead_sound k (h Jj fun as hlen hb => ?_)
      exact hcl as hlen (elimDead_sound b hb)
  | .jmp j as, _, _, h => h
  | .cases x alts, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at h
    | some tag =>
      simp only [ht] at h ⊢
      exact elimDeadAlts_ctor_sound alts (elimDeadAlts_dflt_sound alts) h
  | .ret _, _, _, h => h
  | .unreach, _, _, h => h
  | .oset x i y k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact elimDead_sound k h
  | .uset x i y k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact elimDead_sound k h
  | .sset x n off y ty k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at h ⊢
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact elimDead_sound k h
  | .setTag x cidx k, J, ρ, h => by
    dsimp only [elimDead, PWp] at h ⊢
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at h
    | some xv' => simp only [hs] at h ⊢; exact elimDead_sound k h
  | .inc _ _ _ k, _, _, h => elimDead_sound k h
  | .dec _ _ _ k, _, _, h => elimDead_sound k h
  | .del _ k, _, _, h => elimDead_sound k h

theorem elimDeadAlts_ctor_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {tag : Nat} :
    ∀ (alts : List (LcPat × LcCode)) {kD₁ kD₂ : Prop}, (kD₁ → kD₂) →
      PWpCtorAlts ar Δ J ρ Q X tag alts kD₁ →
      PWpCtorAlts ar Δ J ρ Q X tag (elimDeadAlts alts) kD₂
  | [], _, _, hkD, h => hkD h
  | (.ctor ci _, b) :: rest, _, _, hkD, h => by
    dsimp only [elimDeadAlts, PWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢; exact elimDead_sound b h
    · rw [ite_eq_right hci] at h ⊢; exact elimDeadAlts_ctor_sound rest hkD h
  | (.dflt, _) :: rest, _, _, hkD, h => elimDeadAlts_ctor_sound rest hkD h

theorem elimDeadAlts_dflt_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)),
      PWpDfltAlts ar Δ J ρ Q X alts →
      PWpDfltAlts ar Δ J ρ Q X (elimDeadAlts alts)
  | [], h => False.elim h
  | (.dflt, b) :: _, h => elimDead_sound b h
  | (.ctor _ _, _) :: rest, h => elimDeadAlts_dflt_sound rest h
end

/-- Apply `elimDead` to a single declaration. -/
@[expose] def elimDeadDecl (d : LcDecl) : LcDecl :=
  { d with body := elimDead d.body }

/-- Apply `elimDead` to every declaration in a module. -/
@[expose] def elimDeadModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map elimDeadDecl }

end LeanQbe.T.LeanLCNF.Passes
