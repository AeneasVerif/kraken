module

public import LeanQbe.T.LeanLCNF.Sem.PLemmas
public import LeanQbe.T.LeanLCNF.Sem.PAdequacy
public import LeanQbe.T.LeanLCNF.Sem.H

/-!
# Shared LCNF Compiler-Pass Metatheory Kit (`Passes.PassKit`)

Reusable, lightweight foundation for verified impure `LeanLCNF` compiler passes:
1. **Syntax, Freshness & Max-IDs**: `PassM`, `freshId`, variable/join-point usage, binding,
   exact-type, and mutation predicates (`codeUsesVar`, `codeUsesJp`, `codeUsesExactTy`,
   `codeMutatesVar`, `codeBindsOrMutates`, `codeBindsJp`, `valIsEliminable`), max-ID bounds
   (`codeMaxId`, `altsMaxId`, `declMaxId`), and `*_false_of_gt` freshness theorems.
2. **Tier-P & Tier-H Environment Agreement**: `PWp_env_agree` (+ `PWp_agree_var`, `PWp_agree_jp`),
   `PVal.wp_env_agree`, `PVal.wp_elim`, and `HWp_env_agree` (+ `HVal.wp_env_agree`).
3. **Variable Substitution Kit**: capture-avoiding `substVar`/`substArg`/`substVal`/`substCode`/
   `substAlts`, invariants `SubstOk`/`NoShadow`/`NoMutKey`, and `PWp_substCode`.
4. **Generic `PEval` Pass Adequacy**: `PEvalFuel`, `PModuleOkIdx_PEvalFuel`,
   `PModuleOkIdx_peval_sound`, and `PModuleOkIdx_peval_eq`.
5. **Primitive Algebra (`primNatP` / `primUintP` / `primIntP` / `primInt64P` / `primFloatP` /
   `primStringP` / `primByteArrayP` / `primP`)**: operator-grouped identity, absorbing, and
   diagonal simplification lemmas.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Syntax, Freshness & Max-IDs -/

/-- Fresh-identifier state monad for pure `LcCode` transformations. -/
abbrev PassM := StateM Nat

/-- Allocate one fresh variable or join-point `Nat` identifier. -/
@[expose] def freshId : PassM Nat :=
  modifyGet fun n => (n, n + 1)

theorem passM_pure_run {α : Type} (a : α) (n : Nat) :
    (pure a : PassM α).run n = (a, n) := rfl

theorem passM_bind_run {α β : Type} (m : PassM α) (f : α → PassM β) (n : Nat) :
    (m >>= f).run n = (f (m.run n).1).run (m.run n).2 := rfl

theorem freshId_run (n : Nat) :
    freshId.run n = (n, n + 1) := rfl

/-- Whether variable `x` occurs in `LcArg`. -/
@[expose] def argUsesVar (x : Nat) : LcArg → Bool
  | .erased => false
  | .var y => y == x

/-- Whether variable `x` occurs in a list of `LcArg`s. -/
@[expose] def argsUseVar (x : Nat) : List LcArg → Bool
  | [] => false
  | a :: as => argUsesVar x a || argsUseVar x as

theorem argsUseVar_eq_any (x : Nat) :
    ∀ (as : List LcArg), argsUseVar x as = as.any (argUsesVar x)
  | [] => rfl
  | a :: as => by simp [argsUseVar, argsUseVar_eq_any x as]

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

theorem paramsHasId_eq_any (x : Nat) :
    ∀ (ps : List LcParam), paramsHasId x ps = ps.any (·.id == x)
  | [] => rfl
  | p :: ps => by simp [paramsHasId, paramsHasId_eq_any x ps]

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
  | .uset y _ z k | .sset y _ _ z _ k => y == x || z == x || codeUsesVar x k
  | .setTag y _ k | .inc y _ _ k | .dec y _ _ k | .del y k => y == x || codeUsesVar x k

/-- Whether variable `x` occurs free in any `cases` alternative. -/
@[expose] def altsUseVar (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeUsesVar x b || altsUseVar x rest
end

/-- Alias for `altsUseVar`. -/
abbrev altsUsesVar := altsUseVar

mutual
/-- Whether join point `j` is jumped to free in `LcCode`. -/
@[expose] def codeUsesJp (j : Nat) : LcCode → Bool
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeUsesJp j k
  | .jp j' _ b k => (j' != j) && (codeUsesJp j b || codeUsesJp j k)
  | .jmp j' _ => j' == j
  | .cases _ alts => altsUseJp j alts
  | .ret _ | .unreach => false

/-- Whether join point `j` is jumped to free in any `cases` alternative. -/
@[expose] def altsUseJp (j : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeUsesJp j b || altsUseJp j rest
end

/-- Alias for `altsUseJp`. -/
abbrev altsUsesJp := altsUseJp

mutual
/-- Whether `LcCode` inspects the exact `LcTy` (not just `.width`) of free variable `x`
(i.e. at `.cases x`, `.inc x`, or `.dec x`). -/
@[expose] def codeUsesExactTy (x : Nat) : LcCode → Bool
  | .let_ y _ _ k => (y != x) && codeUsesExactTy x k
  | .jp _ ps b k => (!paramsHasId x ps && codeUsesExactTy x b) || codeUsesExactTy x k
  | .jmp _ _ | .ret _ | .unreach => false
  | .cases y alts => y == x || altsUsesExactTy x alts
  | .inc y _ _ k | .dec y _ _ k => y == x || codeUsesExactTy x k
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .del _ k => codeUsesExactTy x k

/-- `codeUsesExactTy` across `cases` alternatives. -/
@[expose] def altsUsesExactTy (x : Nat) : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeUsesExactTy x b || altsUsesExactTy x rest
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

/-- Maximum variable ID in an `LcArg`. -/
@[expose] def argMaxId : LcArg → Nat
  | .erased => 0
  | .var x => x

/-- Maximum variable ID in a list of `LcArg`s. -/
@[expose] def maxArgIds : List LcArg → Nat
  | [] => 0
  | a :: as => Nat.max (argMaxId a) (maxArgIds as)

/-- Maximum variable ID in an `LcVal`. -/
@[expose] def valMaxId : LcVal → Nat
  | .lit _ | .erased => 0
  | .ap f as => Nat.max f (maxArgIds as)
  | .ctor _ as | .fap _ as | .pap _ as => maxArgIds as
  | .oproj _ x | .uproj _ x | .sproj _ _ x => x
  | .reset _ x | .box _ x | .unbox x | .isShared x => x
  | .reuse x _ _ as => Nat.max x (maxArgIds as)

/-- Maximum parameter ID in a parameter list. -/
@[expose] def maxParamIds : List LcParam → Nat
  | [] => 0
  | p :: ps => Nat.max p.id (maxParamIds ps)

mutual
/-- Maximum variable or join-point ID occurring anywhere in `LcCode`. -/
@[expose] def codeMaxId : LcCode → Nat
  | .let_ x _ v k => Nat.max x (Nat.max (valMaxId v) (codeMaxId k))
  | .jp j ps b k =>
    Nat.max j (Nat.max (maxParamIds ps) (Nat.max (codeMaxId b) (codeMaxId k)))
  | .jmp j as => Nat.max j (maxArgIds as)
  | .cases x alts => Nat.max x (altsMaxId alts)
  | .ret a => argMaxId a
  | .unreach => 0
  | .oset x _ a k => Nat.max x (Nat.max (argMaxId a) (codeMaxId k))
  | .uset x _ y k | .sset x _ _ y _ k => Nat.max x (Nat.max y (codeMaxId k))
  | .setTag x _ k | .inc x _ _ k | .dec x _ _ k | .del x k => Nat.max x (codeMaxId k)

/-- `codeMaxId` across `cases` alternatives. -/
@[expose] def altsMaxId : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => Nat.max (codeMaxId b) (altsMaxId rest)
end

/-- Maximum variable or join-point ID occurring in an `LcDecl`. -/
@[expose] def declMaxId (d : LcDecl) : Nat :=
  Nat.max (maxParamIds d.params) (codeMaxId d.body)

theorem argUsesVar_false_of_gt {a : LcArg} {x : Nat} (h : argMaxId a < x) :
    argUsesVar x a = false := by
  cases a with
  | erased => rfl
  | var y => simp only [argMaxId] at h; exact beq_false_of_ne (Nat.ne_of_lt h)

theorem argsUseVar_false_of_gt :
    ∀ {as : List LcArg} {x : Nat}, maxArgIds as < x → argsUseVar x as = false
  | [], _, _ => rfl
  | a :: as, x, h => by
    simp only [maxArgIds, Nat.max_lt] at h
    simp [argsUseVar, argUsesVar_false_of_gt h.1, argsUseVar_false_of_gt h.2]

theorem any_argUsesVar_false_of_gt {as : List LcArg} {x : Nat} (h : maxArgIds as < x) :
    as.any (argUsesVar x) = false := by
  rw [← argsUseVar_eq_any]; exact argsUseVar_false_of_gt h

theorem valUsesVar_false_of_gt {v : LcVal} {x : Nat} (h : valMaxId v < x) :
    valUsesVar x v = false := by
  cases v with
  | lit _ | erased => rfl
  | ap f as =>
    simp only [valMaxId, Nat.max_lt] at h
    simp [valUsesVar, beq_false_of_ne (Nat.ne_of_lt h.1), argsUseVar_false_of_gt h.2]
  | ctor _ as | fap _ as | pap _ as =>
    simp only [valMaxId] at h; exact argsUseVar_false_of_gt h
  | oproj _ y | uproj _ y | sproj _ _ y | reset _ y | box _ y | unbox y | isShared y =>
    simp only [valMaxId] at h; exact beq_false_of_ne (Nat.ne_of_lt h)
  | reuse y _ _ as =>
    simp only [valMaxId, Nat.max_lt] at h
    simp [valUsesVar, beq_false_of_ne (Nat.ne_of_lt h.1), argsUseVar_false_of_gt h.2]

theorem paramsHasId_false_of_gt :
    ∀ {ps : List LcParam} {x : Nat}, maxParamIds ps < x → paramsHasId x ps = false
  | [], _, _ => rfl
  | p :: ps, x, h => by
    simp only [maxParamIds, Nat.max_lt] at h
    simp [paramsHasId, beq_false_of_ne (Nat.ne_of_lt h.1), paramsHasId_false_of_gt h.2]

theorem any_param_id_false_of_gt {ps : List LcParam} {x : Nat} (h : maxParamIds ps < x) :
    ps.any (·.id == x) = false := by
  rw [← paramsHasId_eq_any]; exact paramsHasId_false_of_gt h

mutual
/-- No variable strictly above `codeMaxId c` occurs free in `c`. -/
theorem codeUsesVar_false_of_gt :
    ∀ (c : LcCode) {x : Nat}, codeMaxId c < x → codeUsesVar x c = false
  | .let_ _ _ v k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesVar, valUsesVar_false_of_gt h.2.1, codeUsesVar_false_of_gt k h.2.2]
  | .jp _ _ b k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesVar, codeUsesVar_false_of_gt b h.2.2.1, codeUsesVar_false_of_gt k h.2.2.2]
  | .jmp _ as, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h; exact argsUseVar_false_of_gt h.2
  | .cases y alts, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesVar, beq_false_of_ne (Nat.ne_of_lt h.1), altsUseVar_false_of_gt alts h.2]
  | .ret a, _, h => argUsesVar_false_of_gt h
  | .unreach, _, _ => rfl
  | .oset y _ a k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesVar, beq_false_of_ne (Nat.ne_of_lt h.1),
      argUsesVar_false_of_gt h.2.1, codeUsesVar_false_of_gt k h.2.2]
  | .uset y _ z k, _, h | .sset y _ _ z _ k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesVar, beq_false_of_ne (Nat.ne_of_lt h.1),
      beq_false_of_ne (Nat.ne_of_lt h.2.1), codeUsesVar_false_of_gt k h.2.2]
  | .setTag y _ k, _, h | .inc y _ _ k, _, h | .dec y _ _ k, _, h | .del y k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesVar, beq_false_of_ne (Nat.ne_of_lt h.1), codeUsesVar_false_of_gt k h.2]

/-- No variable strictly above `altsMaxId alts` occurs free in `alts`. -/
theorem altsUseVar_false_of_gt :
    ∀ (alts : List (LcPat × LcCode)) {x : Nat}, altsMaxId alts < x → altsUseVar x alts = false
  | [], _, _ => rfl
  | (_, b) :: rest, _, h => by
    simp only [altsMaxId, Nat.max_lt] at h
    simp [altsUseVar, codeUsesVar_false_of_gt b h.1, altsUseVar_false_of_gt rest h.2]
end

mutual
/-- No join point strictly above `codeMaxId c` occurs free in `c`. -/
theorem codeUsesJp_false_of_gt :
    ∀ (c : LcCode) {j : Nat}, codeMaxId c < j → codeUsesJp j c = false
  | .let_ _ _ _ k, _, h | .oset _ _ _ k, _, h | .uset _ _ _ k, _, h | .sset _ _ _ _ _ k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h; exact codeUsesJp_false_of_gt k h.2.2
  | .setTag _ _ k, _, h | .inc _ _ _ k, _, h | .dec _ _ _ k, _, h | .del _ k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h; exact codeUsesJp_false_of_gt k h.2
  | .jp _ _ b k, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h
    simp [codeUsesJp, codeUsesJp_false_of_gt b h.2.2.1, codeUsesJp_false_of_gt k h.2.2.2]
  | .jmp j' _, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h; exact beq_false_of_ne (Nat.ne_of_lt h.1)
  | .cases _ alts, _, h => by
    simp only [codeMaxId, Nat.max_lt] at h; exact altsUseJp_false_of_gt alts h.2
  | .ret _, _, _ | .unreach, _, _ => rfl

/-- No join point strictly above `altsMaxId alts` occurs free in `alts`. -/
theorem altsUseJp_false_of_gt :
    ∀ (alts : List (LcPat × LcCode)) {j : Nat}, altsMaxId alts < j → altsUseJp j alts = false
  | [], _, _ => rfl
  | (_, b) :: rest, _, h => by
    simp only [altsMaxId, Nat.max_lt] at h
    simp [altsUseJp, codeUsesJp_false_of_gt b h.1, altsUseJp_false_of_gt rest h.2]
end

/-! ## 2. `PWp` & `HWp` Environment Agreement -/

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
    rw [PValEnv.evalArg_agree (fun y hy => h y (by simp [argsUseVar, hy])),
      PValEnv.evalArgs_agree (fun y hy => h y (by simp [argsUseVar, hy]))]

theorem PValEnv.bindAll_of_not_mem {ρ : PValEnv} :
    ∀ {ps : List LcParam} {as : List PVal} {y : Nat},
      paramsHasId y ps = false →
      ρ.bindAll ps as y = ρ y
  | [], _, _, _ => by cases ‹List PVal› <;> rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, v :: vs, y, hnm => by
    simp only [paramsHasId, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
    dsimp only [PValEnv.bindAll]
    rw [PValEnv.bindAll_of_not_mem hnm.2]
    simp [PValEnv.set, Ne.symm hnm.1]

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
      rw [PValEnv.bindAll_of_not_mem htail', PValEnv.bindAll_of_not_mem htail']
      simp [PValEnv.set]

theorem PValEnv.bindAll_agree {ρ₁ ρ₂ : PValEnv} {ps : List LcParam} {as : List PVal}
    (hlen : as.length = ps.length) {y : Nat}
    (h : paramsHasId y ps = false → ρ₁ y = ρ₂ y) :
    ρ₁.bindAll ps as y = ρ₂.bindAll ps as y := by
  cases hm : paramsHasId y ps with
  | true => exact PValEnv.bindAll_eq_of_mem hlen hm
  | false =>
    rw [PValEnv.bindAll_of_not_mem hm, PValEnv.bindAll_of_not_mem hm]
    exact h hm

theorem PVal.wp_env_agree {ar : PArity} {Δ : PEnv} {ρ₁ ρ₂ : PValEnv} {ty : LcTy}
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
  | ctor _ as | fap _ as | pap _ as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | oproj _ x | uproj _ x | sproj _ _ x | reset _ x | box _ x | unbox x | isShared x =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]
    exact hwp
  | reuse x _ _ as =>
    dsimp only [PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar]),
      ← PValEnv.evalArgs_agree (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp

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
  | reset _ x =>
    dsimp only [PVal.wp] at h
    cases hx : ρ x with
    | none => simp [hx] at h
    | some _ => simp only [hx] at h; exact ⟨.erased, h⟩
  | reuse x ci _ as =>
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
  | isShared _ => exact ⟨PVal.bool false, h.2 false⟩

mutual
/-- `PWp` depends only on variables in `codeUsesVar` and join points in `codeUsesJp`. -/
theorem PWp_env_agree {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (c : LcCode) {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ x, codeUsesVar x c = true → ρ₁ x = ρ₂ x) →
      (∀ j, codeUsesJp j c = true → ∀ vs, J₁ j vs → J₂ j vs) →
      PWp ar Δ J₁ ρ₁ Q X c → PWp ar Δ J₂ ρ₂ Q X c
  | .let_ z ty v k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    refine PVal.wp_conseq (PEnv.le_refl Δ) (fun r hk => ?_) (fun _ hx => hx)
      (PVal.wp_env_agree (fun x hx => hρ x (by simp [codeUsesVar, hx])) h)
    refine PWp_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) hk
    by_cases hxz : x = z
    · subst hxz; simp [PValEnv.set]
    · have hne : (z != x) = true := bne_iff_ne.mpr (Ne.symm hxz)
      simp only [PValEnv.set, hxz, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hne, hx])
  | .jp j ps body k, J₁, J₂, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    intro Jj hcl
    have hJset : ∀ i, ((j != i) = true → codeUsesJp i (.jp j ps body k) = true) →
        ∀ vs, (J₁.set j Jj) i vs → (J₂.set j Jj) i vs := by
      intro i hi vs h1
      by_cases hij : i = j
      · subst hij; simpa [PJEnv.set] using h1
      · simp only [PJEnv.set, hij, ↓reduceIte] at h1 ⊢
        exact hJ i (hi (bne_iff_ne.mpr (Ne.symm hij))) vs h1
    refine PWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) (h Jj ?_)
    intro as hlen hb1
    refine hcl as hlen (PWp_env_agree body ?_
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) hb1)
    intro x hx
    exact PValEnv.bindAll_agree hlen fun hnm => hρ x (by simp [codeUsesVar, hnm, hx])
  | .jmp j as, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    rw [← PValEnv.evalArgs_agree (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    cases hev : ρ₁.evalArgs as <;> simp [hev] at h ⊢
    exact hJ j (by simp [codeUsesJp]) _ h
  | .cases y alts, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    rw [← hρ y (by simp [codeUsesVar])]
    cases ht : (ρ₁ y).bind PVal.tag? <;> simp [ht] at h ⊢
    exact PWpCtorAlts_env_agree _ alts
      (PWpDfltAlts_env_agree alts
        (fun x hx => hρ x (by simp [codeUsesVar, hx]))
        (fun j hj => hJ j hj))
      (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h
  | .ret a, _, _, ρ₁, ρ₂, hρ, _, h => by
    dsimp only [PWp] at h ⊢
    rw [← PValEnv.evalArg_agree (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    exact h
  | .unreach, _, _, _, _, _, _, h => h
  | .oset y i a k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    rw [← hρ y (by simp [codeUsesVar]),
      ← PValEnv.evalArg_agree (fun x hx => hρ x (by simp [codeUsesVar, hx]))]
    cases hvy : ρ₁ y <;> cases hva : ρ₁.evalArg a <;> simp [hvy, hva] at h ⊢
    rename_i xv yv
    cases hs : xv.setObj i yv <;> simp [hs] at h ⊢
    refine PWp_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hx])
  | .uset y i z k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    rw [← hρ y (by simp [codeUsesVar]), ← hρ z (by simp [codeUsesVar])]
    cases hvy : ρ₁ y <;> cases hvz : ρ₁ z <;> simp [hvy, hvz] at h ⊢
    rename_i xv zv
    cases hs : xv.setUsize i zv <;> simp [hs] at h ⊢
    refine PWp_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hx])
  | .sset y m off z ty k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    rw [← hρ y (by simp [codeUsesVar]), ← hρ z (by simp [codeUsesVar])]
    cases hvy : ρ₁ y <;> cases hvz : ρ₁ z <;> simp [hvy, hvz] at h ⊢
    rename_i xv zv
    cases hs : xv.setScalar m off ty zv <;> simp [hs] at h ⊢
    refine PWp_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hx])
  | .setTag y cidx k, _, _, ρ₁, ρ₂, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    rw [← hρ y (by simp [codeUsesVar])]
    cases hs : (ρ₁ y).bind (·.setTag cidx) <;> simp [hs] at h ⊢
    refine PWp_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) h
    by_cases hxy : x = y
    · subst hxy; simp [PValEnv.set]
    · simp only [PValEnv.set, hxy, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hx])
  | .inc _ _ _ k, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    exact PWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h
  | .dec _ _ _ k, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    exact PWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h
  | .del _ k, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWp] at h ⊢
    exact PWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) h

theorem PWpCtorAlts_env_agree {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : Prop}, (d₁ → d₂) →
      ∀ {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ vs, J₁ j vs → J₂ j vs) →
      PWpCtorAlts ar Δ J₁ ρ₁ Q X tag alts d₁ → PWpCtorAlts ar Δ J₂ ρ₂ Q X tag alts d₂
  | [], _, _, hd, _, _, _, _, _, _, h => hd h
  | (.ctor ci _, b) :: rest, _, _, hd, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢
      exact PWp_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
    · rw [ite_eq_right hci] at h ⊢
      exact PWpCtorAlts_env_agree tag rest hd
        (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.dflt, _) :: rest, _, _, hd, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWpCtorAlts] at h ⊢
    exact PWpCtorAlts_env_agree tag rest hd
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h

theorem PWpDfltAlts_env_agree {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J₁ J₂ : PJEnv} {ρ₁ ρ₂ : PValEnv},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ vs, J₁ j vs → J₂ j vs) →
      PWpDfltAlts ar Δ J₁ ρ₁ Q X alts → PWpDfltAlts ar Δ J₂ ρ₂ Q X alts
  | [], _, _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWpDfltAlts] at h ⊢
    exact PWp_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.ctor _ _, _) :: rest, _, _, _, _, hρ, hJ, h => by
    dsimp only [PWpDfltAlts] at h ⊢
    exact PWpDfltAlts_env_agree rest
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
end

/-- `PWp` depends only on free variables (`codeUsesVar`). -/
theorem PWp_agree_var {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (c : LcCode) {J : PJEnv} {ρ₁ ρ₂ : PValEnv}
    (h : ∀ y, codeUsesVar y c = true → ρ₁ y = ρ₂ y)
    (hwp : PWp ar Δ J ρ₁ Q X c) : PWp ar Δ J ρ₂ Q X c :=
  PWp_env_agree c h (fun _ _ _ hj => hj) hwp

/-- `PWp` depends only on free join points (`codeUsesJp`). -/
theorem PWp_agree_jp {ar : PArity} {Δ : PEnv} {Q : PPost} {X : PXPost}
    (c : LcCode) {J₁ J₂ : PJEnv}
    (h : ∀ j, codeUsesJp j c = true → J₁ j = J₂ j)
    (ρ : PValEnv) (hwp : PWp ar Δ J₁ ρ Q X c) : PWp ar Δ J₂ ρ Q X c :=
  PWp_env_agree c (fun _ _ => rfl) (fun j hj vs h1 => by rw [← h j hj]; exact h1) hwp

theorem HValEnv.evalArgAt_agree {ρ₁ ρ₂ : HValEnv} {a : LcArg} (t : LcTy)
    (h : ∀ x, argUsesVar x a = true → ρ₁ x = ρ₂ x) :
    ρ₁.evalArgAt a t = ρ₂.evalArgAt a t := by
  cases a with
  | erased => rfl
  | var x => simp [HValEnv.evalArgAt, h x (by simp [argUsesVar])]

theorem HValEnv.evalArgOwn_agree {ρ₁ ρ₂ : HValEnv} {a : LcArg}
    (h : ∀ x, argUsesVar x a = true → ρ₁ x = ρ₂ x) :
    ρ₁.evalArgOwn a = ρ₂.evalArgOwn a := by
  cases a with
  | erased => rfl
  | var x => simp [HValEnv.evalArgOwn, h x (by simp [argUsesVar])]

theorem HValEnv.evalArgsOwn_agree {ρ₁ ρ₂ : HValEnv} :
    ∀ {as : List LcArg},
      (∀ x, argsUseVar x as = true → ρ₁ x = ρ₂ x) →
      ρ₁.evalArgsOwn as = ρ₂.evalArgsOwn as
  | [], _ => rfl
  | a :: as, h => by
    dsimp only [HValEnv.evalArgsOwn]
    rw [HValEnv.evalArgOwn_agree (fun x hx => h x (by simp [argsUseVar, hx])),
      HValEnv.evalArgsOwn_agree (fun x hx => h x (by simp [argsUseVar, hx]))]

theorem HValEnv.evalObjArgs_agree {ρ₁ ρ₂ : HValEnv} :
    ∀ {as : List LcArg},
      (∀ x, argsUseVar x as = true → ρ₁ x = ρ₂ x) →
      ρ₁.evalObjArgs as = ρ₂.evalObjArgs as
  | [], _ => rfl
  | a :: as, h => by
    dsimp only [HValEnv.evalObjArgs]
    rw [HValEnv.evalArgAt_agree .tobject (fun x hx => h x (by simp [argsUseVar, hx])),
      HValEnv.evalObjArgs_agree (fun x hx => h x (by simp [argsUseVar, hx]))]

theorem HValEnv.bindAll_agree :
    ∀ {ps : List LcParam} {as : List Word} {ρ₁ ρ₂ : HValEnv} {x : Nat},
      paramsMatch ps as → (paramsHasId x ps = true ∨ ρ₁ x = ρ₂ x) →
      (ρ₁.bindAll ps as) x = (ρ₂.bindAll ps as) x
  | [], [], _, _, _, _, h => h.elim (fun h0 => nomatch h0) id
  | p :: ps, w :: ws, _, _, x, hpm, h => by
    dsimp only [HValEnv.bindAll]
    refine HValEnv.bindAll_agree hpm.2 ?_
    by_cases hpx : p.id = x
    · subst hpx; exact Or.inr (by simp [HValEnv.set])
    · rcases h with h1 | h2
      · simp only [paramsHasId, beq_false_of_ne hpx, Bool.false_or] at h1; exact Or.inl h1
      · exact Or.inr (by simp [HValEnv.set, Ne.symm hpx, h2])
  | [], _ :: _, _, _, _, hpm, _ | _ :: _, [], _, _, _, hpm, _ => False.elim hpm

theorem HVal.wp_env_agree {Δ : HEnv} {rt : BitVec 64} {ρ₁ ρ₂ : HValEnv} {ty : LcTy}
    {v : LcVal} {K : HPost} {X : HXPost} {σ : HState}
    (hρ : ∀ x, valUsesVar x v = true → ρ₁ x = ρ₂ x)
    (h : HVal.wp Δ rt ρ₁ ty v K X σ) : HVal.wp Δ rt ρ₂ ty v K X σ := by
  cases v with
  | lit l => cases l <;> exact h
  | erased => exact h
  | ap f as =>
    have hf : ρ₁.evalArgOwn (.var f) = ρ₂.evalArgOwn (.var f) := by
      simp [HValEnv.evalArgOwn, hρ f (by simp [valUsesVar])]
    have has := HValEnv.evalArgsOwn_agree (as := as) (fun x hx => hρ x (by simp [valUsesVar, hx]))
    dsimp only [HVal.wp] at h ⊢; rwa [← hf, ← has]
  | ctor _ as =>
    have has := HValEnv.evalObjArgs_agree (as := as) (fun x hx => hρ x (by simp [valUsesVar, hx]))
    dsimp only [HVal.wp] at h ⊢; rwa [← has]
  | fap _ as | pap _ as =>
    have has := HValEnv.evalArgsOwn_agree (as := as) (fun x hx => hρ x (by simp [valUsesVar, hx]))
    dsimp only [HVal.wp] at h ⊢; rwa [← has]
  | oproj _ x | uproj _ x | sproj _ _ x | reset _ x | unbox x | isShared x =>
    have hx : ρ₁.getBV64? x = ρ₂.getBV64? x := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ x (by simp [valUsesVar])]
    dsimp only [HVal.wp] at h ⊢; rwa [← hx]
  | box t x =>
    have hx : ρ₁.evalArgAt (.var x) t = ρ₂.evalArgAt (.var x) t := by
      simp [HValEnv.evalArgAt, hρ x (by simp [valUsesVar])]
    dsimp only [HVal.wp] at h ⊢; rwa [← hx]
  | reuse x _ _ as =>
    have hx : ρ₁.getBV64? x = ρ₂.getBV64? x := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ x (by simp [valUsesVar])]
    have has := HValEnv.evalObjArgs_agree (as := as) (fun y hy => hρ y (by simp [valUsesVar, hy]))
    dsimp only [HVal.wp] at h ⊢; rwa [← hx, ← has]

mutual
/-- `HWp` depends only on variables in `codeUsesVar` and join points in `codeUsesJp`. -/
theorem HWp_env_agree {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {Q : HPost} {X : HXPost} :
    ∀ (c : LcCode) {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState},
      (∀ x, codeUsesVar x c = true → ρ₁ x = ρ₂ x) →
      (∀ j, codeUsesJp j c = true → ∀ ws σ', J₁ j ws σ' → J₂ j ws σ') →
      HWp Δ rt retTy J₁ ρ₁ Q X c σ → HWp Δ rt retTy J₂ ρ₂ Q X c σ
  | .let_ z ty v k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    refine HVal.wp_conseq (HEnv.le_refl Δ) (fun r σ' hk => ?_) (fun _ _ hx => hx)
      (HVal.wp_env_agree (fun x hx => hρ x (by simp [codeUsesVar, hx])) h)
    refine HWp_env_agree k (fun x hx => ?_) (fun j hj => hJ j hj) hk
    by_cases hxz : x = z
    · subst hxz; simp [HValEnv.set]
    · have hne : (z != x) = true := bne_iff_ne.mpr (Ne.symm hxz)
      simp only [HValEnv.set, hxz, ↓reduceIte]
      exact hρ x (by simp [codeUsesVar, hne, hx])
  | .jp j ps body k, J₁, J₂, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    intro Jj hcl
    have hJset : ∀ i, ((j != i) = true → codeUsesJp i (.jp j ps body k) = true) →
        ∀ ws σ', (J₁.set j Jj) i ws σ' → (J₂.set j Jj) i ws σ' := by
      intro i hi ws σ' h1
      by_cases hij : i = j
      · subst hij; simpa [HJEnv.set] using h1
      · simp only [HJEnv.set, hij, ↓reduceIte] at h1 ⊢
        exact hJ i (hi (bne_iff_ne.mpr (Ne.symm hij))) ws σ' h1
    refine HWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) (h Jj ?_)
    intro as σ' hpm hb1
    refine hcl as σ' hpm (HWp_env_agree body ?_
      (fun i hi => hJset i fun hne => by simp [codeUsesJp, hne, hi]) hb1)
    intro x hx
    cases hsh : paramsHasId x ps with
    | true => exact HValEnv.bindAll_agree hpm (Or.inl hsh)
    | false =>
      exact HValEnv.bindAll_agree hpm (Or.inr (hρ x (by simp [codeUsesVar, hsh, hx])))
  | .jmp j as, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    rw [← HValEnv.evalArgsOwn_agree (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    cases hev : ρ₁.evalArgsOwn as <;> simp [hev] at h ⊢
    exact hJ j (by simp [codeUsesJp]) _ _ h
  | .cases y alts, _, _, ρ₁, ρ₂, σ, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    rcases h with ⟨tag, htag, halts⟩
    have htag2 : σ.casesTag ρ₂ y tag := by
      simpa only [HState.casesTag, ← hρ y (by simp [codeUsesVar])] using htag
    exact ⟨tag, htag2, HWpCtorAlts_env_agree tag alts
      (fun _ hd => HWpDfltAlts_env_agree alts
        (fun x hx => hρ x (by simp [codeUsesVar, hx]))
        (fun j hj => hJ j hj) hd)
      (fun x hx => hρ x (by simp [codeUsesVar, hx]))
      (fun j hj => hJ j hj) halts⟩
  | .ret a, _, _, ρ₁, ρ₂, _, hρ, _, h => by
    dsimp only [HWp] at h ⊢
    rw [← HValEnv.evalArgAt_agree retTy (fun x hx => hρ x (by simpa [codeUsesVar] using hx))]
    exact h
  | .unreach, _, _, _, _, _, _, _, h => h
  | .oset y _ a k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    rw [← hy, ← HValEnv.evalArgAt_agree .tobject (fun x hx => hρ x (by simp [codeUsesVar, hx]))]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : (ρ₁.evalArgAt a .tobject).bind Word.toBV64? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, HWp_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .uset y _ z k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    have hz : ρ₁.getBV64? z = ρ₂.getBV64? z := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ z (by simp [codeUsesVar])]
    rw [← hy, ← hz]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : ρ₁.getBV64? z <;> simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, c4, HWp_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .sset y _ _ z ty k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    have hz : ρ₁.evalArgAt (.var z) ty = ρ₂.evalArgAt (.var z) ty := by
      simp [HValEnv.evalArgAt, hρ z (by simp [codeUsesVar])]
    rw [← hy, ← hz]
    cases h1 : ρ₁.getBV64? y <;> cases h2 : (ρ₁.evalArgAt (.var z) ty).bind Word.toNat? <;>
      simp [h1, h2] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, c4, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, c4, HWp_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .setTag y _ k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getBV64? y <;> simp [h1] at h ⊢
    rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
    exact ⟨idx, hidx, c1, c2, c3, HWp_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .inc y n _ k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getTypedBV64? y = ρ₂.getTypedBV64? y := by
      simp [HValEnv.getTypedBV64?, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getTypedBV64? y with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨ty, addr⟩
      simp only [h1] at h ⊢
      by_cases hsk : (!ty.needsRc || n == 0) = true
      · rw [ite_eq_left hsk] at h ⊢
        exact HWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
          (fun j hj => hJ j hj) h
      · rw [ite_eq_right hsk] at h ⊢
        by_cases hsc : (addr &&& 1#64) ≠ 0#64
        · rw [ite_eq_left hsc] at h ⊢
          exact ⟨h.1, h.2.1, HWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
            (fun j hj => hJ j hj) h.2.2⟩
        · rw [ite_eq_right hsc] at h ⊢
          rcases h with ⟨idx, hidx, c1, c2, c3, hk⟩
          exact ⟨idx, hidx, c1, c2, c3, HWp_env_agree k
            (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk⟩
  | .dec y n _ k, _, _, ρ₁, ρ₂, σ, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getTypedBV64? y = ρ₂.getTypedBV64? y := by
      simp [HValEnv.getTypedBV64?, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getTypedBV64? y <;> simp [h1] at h ⊢
    exact HDecN_mono (fun _ hk => HWp_env_agree k
      (fun x hx => hρ x (by simp [codeUsesVar, hx])) (fun j hj => hJ j hj) hk) n σ h
  | .del y k, _, _, ρ₁, ρ₂, _, hρ, hJ, h => by
    dsimp only [HWp] at h ⊢
    have hy : ρ₁.getBV64? y = ρ₂.getBV64? y := by
      simp [HValEnv.getBV64?, HValEnv.evalArgOwn, hρ y (by simp [codeUsesVar])]
    rw [← hy]
    cases h1 : ρ₁.getBV64? y with
    | none => simp [h1] at h
    | some addr =>
      simp only [h1] at h ⊢
      by_cases hsc : (addr &&& 1#64) ≠ 0#64
      · rw [ite_eq_left hsc] at h ⊢
        exact HWp_env_agree k (fun x hx => hρ x (by simp [codeUsesVar, hx]))
          (fun j hj => hJ j hj) h
      · rw [ite_eq_right hsc] at h ⊢
        rcases h with ⟨idx, hidx, ha1, hk⟩
        exact ⟨idx, hidx, ha1, fun st' m1 m2 m3 => HWp_env_agree k
          (fun x hx => hρ x (by simp [codeUsesVar, hx]))
          (fun j hj => hJ j hj) (hk st' m1 m2 m3)⟩

theorem HWpCtorAlts_env_agree {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) {d₁ d₂ : HState → Prop}, (∀ σ, d₁ σ → d₂ σ) →
      ∀ {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ ws σ', J₁ j ws σ' → J₂ j ws σ') →
      HWpCtorAlts Δ rt retTy J₁ ρ₁ Q X tag alts d₁ σ →
      HWpCtorAlts Δ rt retTy J₂ ρ₂ Q X tag alts d₂ σ
  | [], _, _, hd, _, _, _, _, σ, _, _, h => hd σ h
  | (.ctor ci _, b) :: rest, _, _, hd, _, _, _, _, _, hρ, hJ, h => by
    dsimp only [HWpCtorAlts] at h ⊢
    by_cases hci : ci = tag
    · rw [ite_eq_left hci] at h ⊢
      exact HWp_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
    · rw [ite_eq_right hci] at h ⊢
      exact HWpCtorAlts_env_agree tag rest hd
        (fun x hx => hρ x (by simp [altsUseVar, hx]))
        (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.dflt, _) :: rest, _, _, hd, _, _, _, _, _, hρ, hJ, h => by
    dsimp only [HWpCtorAlts] at h ⊢
    exact HWpCtorAlts_env_agree tag rest hd
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h

theorem HWpDfltAlts_env_agree {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {Q : HPost} {X : HXPost} :
    ∀ (alts : List (LcPat × LcCode)) {J₁ J₂ : HJEnv} {ρ₁ ρ₂ : HValEnv} {σ : HState},
      (∀ x, altsUseVar x alts = true → ρ₁ x = ρ₂ x) →
      (∀ j, altsUseJp j alts = true → ∀ ws σ', J₁ j ws σ' → J₂ j ws σ') →
      HWpDfltAlts Δ rt retTy J₁ ρ₁ Q X alts σ →
      HWpDfltAlts Δ rt retTy J₂ ρ₂ Q X alts σ
  | [], _, _, _, _, _, _, _, h => False.elim h
  | (.dflt, b) :: _, _, _, _, _, _, hρ, hJ, h => by
    dsimp only [HWpDfltAlts] at h ⊢
    exact HWp_env_agree b (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
  | (.ctor _ _, _) :: rest, _, _, _, _, _, hρ, hJ, h => by
    dsimp only [HWpDfltAlts] at h ⊢
    exact HWpDfltAlts_env_agree rest
      (fun x hx => hρ x (by simp [altsUseVar, hx]))
      (fun j hj => hJ j (by simp [altsUseJp, hj])) h
end

/-! ## 3. Variable Substitution Kit -/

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
    · subst hkx; simp [beq_false_of_ne (Ne.symm hne), ih]
    · simp only [bne_iff_ne.mpr hkx, ↓reduceIte, List.find?_cons]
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
  | ctor _ as | fap _ as | pap _ as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp
  | oproj _ x | uproj _ x | sproj _ _ x | reset _ x | box _ x | unbox x | isShared x =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar])]; exact hwp
  | reuse x _ _ as =>
    dsimp only [substVal, PVal.wp] at hwp ⊢
    rw [← h x (by simp [valUsesVar]),
      ← evalArgs_subst (fun y hy => h y (by simp [valUsesVar, hy]))]
    exact hwp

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

/-! ## 4. Generic `PEval` Pass Adequacy -/

/-- Fuel-bounded `PEval`-induced `PEnv` at fuel budget `k`. -/
@[expose] def PEvalFuel (m : LcModule) (shared : Bool) (k : Nat) : PEnv :=
  fun fn args Q X => ∃ out, PEval k m fn args shared = some out ∧ OutcomeOk Q X out

theorem find_decl_of_nodup :
    ∀ {ds : List LcDecl}, (ds.map (·.name)).Nodup →
      ∀ d ∈ ds, ds.find? (·.name == d.name) = some d
  | [], _, _, hd => nomatch hd
  | d0 :: rest, hnd, d, hd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · simp
    · have hne : d0.name ≠ d.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hmem)
      simp only [beq_false_of_ne hne]
      exact find_decl_of_nodup hnd.2 d hmem

private theorem PApply_of_PEvalApply_fuel {m : LcModule} {shared : Bool} {f F : Nat}
    (hfF : f ≤ F) {K : PPost} {X : PXPost} (fn : PVal) (args : List PVal) {out : POutcome}
    (hev : PEvalApply (PEvalCallAt m shared f) fn args = some out) (hok : OutcomeOk K X out) :
    PApply (PEvalFuel m shared F) fn args K X := by
  cases fn with
  | clo g arity fixed =>
    unfold PEvalApply at hev
    unfold PApply
    by_cases hemp : args.isEmpty = true
    · rw [ite_eq_left hemp] at hev ⊢; cases hev; exact hok
    · rw [ite_eq_right hemp] at hev ⊢
      by_cases hrem : arity - fixed.length = 0
      · rw [dite_eq_left hrem] at hev ⊢; cases hev; exact hok
      · rw [dite_eq_right hrem] at hev ⊢
        by_cases hlt : args.length < arity - fixed.length
        · rw [dite_eq_left hlt] at hev ⊢; cases hev; exact hok
        · rw [dite_eq_right hlt] at hev ⊢
          by_cases heq : args.length = arity - fixed.length
          · rw [dite_eq_left heq] at hev ⊢
            rw [PEvalCallAt_eq_PEval] at hev
            have hevF := PEval_fuel_mono hfF hev
            cases out with
            | ret r =>
              exact ⟨fun y => y = r, fun _ => False, ⟨.ret r, hevF, rfl⟩,
                fun y hy => by subst hy; exact hok, fun _ hf => False.elim hf⟩
            | panic c =>
              exact ⟨fun _ => False, fun z => z = c, ⟨.panic c, hevF, rfl⟩,
                fun _ hf => False.elim hf, fun z hz => by subst hz; exact hok⟩
          · rw [dite_eq_right heq] at hev ⊢
            cases hres : PEvalCallAt m shared f g (fixed ++ args.take (arity - fixed.length)) with
            | none => simp [hres] at hev
            | some o1 =>
              rw [hres] at hev
              rw [PEvalCallAt_eq_PEval] at hres
              have hresF := PEval_fuel_mono hfF hres
              cases o1 with
              | panic c =>
                cases hev
                exact ⟨fun _ => False, fun z => z = c, ⟨.panic c, hresF, rfl⟩,
                  fun _ hf => False.elim hf, fun _ hz => by subst hz; exact hok⟩
              | ret r =>
                exact ⟨fun y => y = r, fun _ => False, ⟨.ret r, hresF, rfl⟩,
                  fun y hy => by rw [hy]; exact PApply_of_PEvalApply_fuel hfF r _ hev hok,
                  fun _ hf => False.elim hf⟩
  | erased | bits _ _ | nat _ | int _ | ctor _ _ _ | str _ | arr _ | barr _ =>
    unfold PEvalApply at hev; unfold PApply; cases hev; exact hok
termination_by args.length
decreasing_by
  simp only [List.length_drop]
  omega

mutual
private theorem PEval_complete_fuel_go {m : LcModule} {shared : Bool} {F k : Nat}
    (hkF : k ≤ F)
    (ihJmp : ∀ f < k, ∀ jps J ρ c Q X,
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps f →
      ∀ out, PEvalCode (f + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalFuel m shared F) J ρ Q X c) :
    ∀ (c : LcCode) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv) (Q : PPost) (X : PXPost),
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps k →
      ∀ out, PEvalCode (k + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalFuel m shared F) J ρ Q X c
  | .let_ x ty v kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    simp only [noIsSharedCode, Bool.and_eq_true] at hno
    rcases hno with ⟨hnv, hnk⟩
    rw [PEvalCode_succ_eq] at hev
    dsimp only [PEvalStep] at hev
    dsimp only [PWp]
    cases v with
    | lit l =>
      cases l <;>
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x _) Q X hnk hJ out hev hok
    | erased =>
      exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x .erased) Q X hnk hJ out hev hok
    | ap f as =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hf : ρ f <;> cases has : ρ.evalArgs as <;> simp [hf, has] at hev
      rename_i fn vs
      cases hap : PEvalApply (PEvalCallAt m shared k) fn vs with
      | none => simp [hap] at hev
      | some o1 =>
        rw [hap] at hev
        refine PApply_of_PEvalApply_fuel hkF fn vs hap ?_
        cases o1 with
        | ret r =>
          exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
        | panic _ => cases hev; exact hok
    | ctor ci as =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases has : ρ.evalArgs as with
      | none => simp [has] at hev
      | some vs =>
        simp only [has, Option.bind_some] at hev; dsimp only
        cases hmk : PVal.mkCtor ty ci vs with
        | none => simp [hmk] at hev
        | some r =>
          simp only [hmk, Option.map_some] at hev; dsimp only
          exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | oproj i y =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hp : (ρ y).bind (·.getObj? i) with
      | none => simp [hp] at hev
      | some r =>
        simp only [hp, Option.map_some] at hev
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | uproj i y =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hp : (ρ y).bind (·.getUsize? i) with
      | none => simp [hp] at hev
      | some r =>
        simp only [hp, Option.map_some] at hev
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | sproj n off y =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hp : (ρ y).bind (·.getScalar? n off ty) with
      | none => simp [hp] at hev
      | some r =>
        simp only [hp, Option.map_some] at hev
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | fap f as =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases has : ρ.evalArgs as with
      | none => simp [has] at hev
      | some vs =>
        simp only [has, Option.bind_some] at hev; dsimp only
        by_cases hoob : (f == "outOfBounds._redArg") = true
        · rw [ite_eq_left hoob] at hev ⊢
          rcases vs with _ | ⟨dv, _ | _⟩ <;> simp at hev
          exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x dv) Q X hnk hJ out hev hok
        · rw [ite_eq_right hoob] at hev ⊢
          by_cases hp : pIsPrimName f = true
          · rw [ite_eq_left hp] at hev ⊢
            cases hpr : primP f vs with
            | none => simp [hpr] at hev
            | some r =>
              simp only [hpr, Option.map_some] at hev
              exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
          · rw [ite_eq_right hp] at hev ⊢
            cases hres : PEvalCallAt m shared k f vs with
            | none => simp [hres] at hev
            | some o1 =>
              rw [hres] at hev; rw [PEvalCallAt_eq_PEval] at hres
              have hresF := PEval_fuel_mono hkF hres
              cases o1 with
              | ret r =>
                refine ⟨fun y => y = r, fun _ => False, ⟨.ret r, hresF, rfl⟩,
                  fun y hy => ?_, fun _ hf => False.elim hf⟩
                rw [hy]
                exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ
                  out hev hok
              | panic c =>
                cases hev
                exact ⟨fun _ => False, fun z => z = c, ⟨.panic c, hresF, rfl⟩,
                  fun _ hf => False.elim hf, fun _ hz => by subst hz; exact hok⟩
    | pap f as =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases ha : modArityOf m f <;> cases has : ρ.evalArgs as <;> simp [ha, has] at hev
      rename_i a vs; dsimp only
      by_cases hlt : vs.length < a
      · rw [ite_eq_left hlt] at hev ⊢
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x (.clo f a vs)) Q X hnk hJ
          out hev hok
      · rw [ite_eq_right hlt] at hev; simp at hev
    | reset _ y =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hy : ρ y with
      | none => simp [hy] at hev
      | some _ =>
        simp only [hy, Option.map_some] at hev
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x .erased) Q X hnk hJ out hev hok
    | reuse y ci _ as =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hy : ρ y <;> cases has : ρ.evalArgs as <;> simp [hy, has] at hev
      rename_i vs; dsimp only
      cases hmk : PVal.mkCtor ty ci vs with
      | none => simp [hmk] at hev
      | some r =>
        simp only [hmk, Option.map_some] at hev; dsimp only
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | box t y =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hb : (ρ y).bind (PVal.box t) with
      | none => simp [hb] at hev
      | some r =>
        simp only [hb, Option.map_some] at hev
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | unbox y =>
      dsimp only [PEvalVal] at hev; dsimp only [PVal.wp]
      cases hu : (ρ y).bind (PVal.unbox ty) with
      | none => simp [hu] at hev
      | some r =>
        simp only [hu, Option.map_some] at hev
        exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x r) Q X hnk hJ out hev hok
    | isShared _ => simp [noIsSharedVal] at hnv
  | .jp j ps body kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    simp only [noIsSharedCode, Bool.and_eq_true] at hno
    rcases hno with ⟨hnb, hnk⟩
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    intro Jj hcl
    have hJall : ∀ f ≤ k, JPEvalCompl m shared Q X (J.set j Jj) ((j, ps, body, ρ) :: jps) f := by
      intro f
      induction f using Nat.strongRecOn with
      | _ f ihf =>
        intro hf j' vs ps' body' ρ0' outer hdw hlen ⟨g, hg, out', hev', hok'⟩
        by_cases heq : j' = j
        · rw [heq] at hdw hev'
          simp only [List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.cons.injEq, Prod.mk.injEq] at hdw
          rcases hdw with ⟨⟨_, hps, hbody, hρ⟩, houter⟩
          subst hps hbody hρ houter
          simp only [PJEnv.set, heq, ↓reduceIte]
          cases g with
          | zero => simp [PEvalCode] at hev'
          | succ g' =>
            exact hcl vs hlen (ihJmp g' (by omega) ((j, ps, body, ρ) :: jps) (J.set j Jj)
              (ρ.bindAll ps vs) body Q X hnb (ihf g' (by omega) (by omega)) out' hev' hok')
        · have hne : (j, ps, body, ρ).1 ≠ j' := fun h => heq h.symm
          rw [dropWhile_ne_cons (·.1) (j, ps, body, ρ) hne jps] at hdw
          simp only [PJEnv.set]; rw [ite_eq_right heq]
          exact hJ j' vs ps' body' ρ0' outer hdw hlen ⟨g, by omega, out', hev', hok'⟩
    exact PEval_complete_fuel_go hkF ihJmp kcode ((j, ps, body, ρ) :: jps) (J.set j Jj) ρ Q X hnk
      (hJall k (Nat.le_refl k)) out hev hok
  | .jmp j as, jps, J, ρ, Q, X, _, hJ, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases hdw : jps.dropWhile (fun e => e.1 != j) with
    | nil => simp [hdw] at hev
    | cons hd outer =>
      rcases hd with ⟨j1, ps, body, ρ0⟩
      cases has : ρ.evalArgs as with
      | none => simp [hdw, has] at hev
      | some vs =>
        simp only [hdw, has] at hev ⊢
        have hj1 : j1 = j := dropWhile_head_fst (·.1) j jps hdw
        subst hj1
        by_cases hlen : (vs.length == ps.length) = true
        · rw [ite_eq_left hlen] at hev
          exact hJ j1 vs ps body ρ0 outer hdw (beq_iff_eq.mp hlen)
            ⟨k, Nat.le_refl k, out, hev, hok⟩
        · rw [ite_eq_right hlen] at hev; simp at hev
  | .cases x alts, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases ht : (ρ x).bind PVal.tag? with
    | none => simp [ht] at hev
    | some tag =>
      simp only [ht] at hev
      exact PEvalCtorAlts_complete_fuel_go hkF ihJmp tag alts jps J ρ Q X hno hJ
        (fun hevd hokd =>
          PEvalDfltAlts_complete_fuel_go hkF ihJmp alts jps J ρ Q X hno hJ hevd hokd)
        out hev hok
  | .ret a, _, _, ρ, _, _, _, _, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases ha : ρ.evalArg a with
    | none => simp [ha] at hev
    | some v => simp only [ha, Option.map_some] at hev; cases hev; exact hok
  | .unreach, _, _, _, _, _, _, _, out, hev, hok => by
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; cases hev; exact hok
  | .oset x i y kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases hx : ρ x <;> cases hy : ρ.evalArg y <;> simp [hx, hy] at hev
    rename_i xv yv
    cases hs : xv.setObj i yv with
    | none => simp [hs] at hev
    | some xv' =>
      simp only [hs] at hev ⊢
      exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .uset x i y kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hev
    rename_i xv yv
    cases hs : xv.setUsize i yv with
    | none => simp [hs] at hev
    | some xv' =>
      simp only [hs] at hev ⊢
      exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .sset x n off y ty kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases hx : ρ x <;> cases hy : ρ y <;> simp [hx, hy] at hev
    rename_i xv yv
    cases hs : xv.setScalar n off ty yv with
    | none => simp [hs] at hev
    | some xv' =>
      simp only [hs] at hev ⊢
      exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .setTag x cidx kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    dsimp only [noIsSharedCode] at hno
    rw [PEvalCode_succ_eq] at hev; dsimp only [PEvalStep] at hev; dsimp only [PWp]
    cases hs : (ρ x).bind (·.setTag cidx) with
    | none => simp [hs] at hev
    | some xv' =>
      simp only [hs] at hev
      exact PEval_complete_fuel_go hkF ihJmp kcode jps J (ρ.set x xv') Q X hno hJ out hev hok
  | .inc _ _ _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok =>
    PEval_complete_fuel_go hkF ihJmp kcode jps J ρ Q X hno hJ out hev hok
  | .dec _ _ _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok =>
    PEval_complete_fuel_go hkF ihJmp kcode jps J ρ Q X hno hJ out hev hok
  | .del _ kcode, jps, J, ρ, Q, X, hno, hJ, out, hev, hok =>
    PEval_complete_fuel_go hkF ihJmp kcode jps J ρ Q X hno hJ out hev hok

private theorem PEvalCtorAlts_complete_fuel_go {m : LcModule} {shared : Bool} {F k : Nat}
    (hkF : k ≤ F)
    (ihJmp : ∀ f < k, ∀ jps J ρ c Q X,
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps f →
      ∀ out, PEvalCode (f + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalFuel m shared F) J ρ Q X c)
    (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost) {kDW : Prop} {kDE : Option POutcome},
      noIsSharedAlts alts = true → JPEvalCompl m shared Q X J jps k →
      (∀ {out}, kDE = some out → OutcomeOk Q X out → kDW) →
      ∀ out, PEvalCtorAlts m shared (PEvalCallAt m shared k) (PEvalCode k m shared)
        jps ρ tag alts kDE = some out → OutcomeOk Q X out →
      PWpCtorAlts (modArityOf m) (PEvalFuel m shared F) J ρ Q X tag alts kDW
  | [], _, _, _, _, _, _, _, _, _, hd, _, hev, hok => hd hev hok
  | (.ctor ci _, b) :: rest, jps, J, ρ, Q, X, _, _, hno, hJ, hd, out, hev, hok => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at hno
    dsimp only [PEvalCtorAlts] at hev; dsimp only [PWpCtorAlts]
    by_cases hci : ci = tag
    · rw [ite_eq_left (beq_iff_eq.mpr hci)] at hev
      rw [ite_eq_left hci]
      exact PEval_complete_fuel_go hkF ihJmp b jps J ρ Q X hno.1 hJ out hev hok
    · rw [ite_eq_right (mt beq_iff_eq.mp hci)] at hev
      rw [ite_eq_right hci]
      exact PEvalCtorAlts_complete_fuel_go hkF ihJmp tag rest jps J ρ Q X hno.2 hJ hd out hev hok
  | (.dflt, _) :: rest, jps, J, ρ, Q, X, _, _, hno, hJ, hd, out, hev, hok => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at hno
    exact PEvalCtorAlts_complete_fuel_go hkF ihJmp tag rest jps J ρ Q X hno.2 hJ hd out hev hok

private theorem PEvalDfltAlts_complete_fuel_go {m : LcModule} {shared : Bool} {F k : Nat}
    (hkF : k ≤ F)
    (ihJmp : ∀ f < k, ∀ jps J ρ c Q X,
      noIsSharedCode c = true → JPEvalCompl m shared Q X J jps f →
      ∀ out, PEvalCode (f + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalFuel m shared F) J ρ Q X c) :
    ∀ (alts : List (LcPat × LcCode)) (jps : List PJEntry) (J : PJEnv) (ρ : PValEnv)
      (Q : PPost) (X : PXPost),
      noIsSharedAlts alts = true → JPEvalCompl m shared Q X J jps k →
      ∀ {out}, PEvalDfltAlts m shared (PEvalCallAt m shared k) (PEvalCode k m shared)
        jps ρ alts = some out → OutcomeOk Q X out →
      PWpDfltAlts (modArityOf m) (PEvalFuel m shared F) J ρ Q X alts
  | [], _, _, _, _, _, _, _, _, hev, _ => by simp [PEvalDfltAlts] at hev
  | (.dflt, b) :: _, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at hno
    exact PEval_complete_fuel_go hkF ihJmp b jps J ρ Q X hno.1 hJ out hev hok
  | (.ctor _ _, _) :: rest, jps, J, ρ, Q, X, hno, hJ, out, hev, hok => by
    simp only [noIsSharedAlts, Bool.and_eq_true] at hno
    exact PEvalDfltAlts_complete_fuel_go hkF ihJmp rest jps J ρ Q X hno.2 hJ hev hok
end

private theorem PEvalCode_complete_fuel {m : LcModule} {shared : Bool} (F : Nat) :
    ∀ k ≤ F, ∀ jps J ρ c Q X,
      noIsSharedCode c = true →
      JPEvalCompl m shared Q X J jps k →
      ∀ out, PEvalCode (k + 1) m shared jps ρ c = some out → OutcomeOk Q X out →
      PWp (modArityOf m) (PEvalFuel m shared F) J ρ Q X c := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hkF jps J ρ c Q X hno hJ out hev hok
    exact PEval_complete_fuel_go hkF
      (fun f hf jps' J' ρ' c' Q' X' hno' hJ' out' hev' hok' =>
        ih f hf (Nat.le_trans (Nat.le_of_lt hf) hkF) jps' J' ρ' c' Q' X' hno' hJ' out' hev' hok')
      c jps J ρ Q X hno hJ out hev hok

/-- Every `.isShared`-free module with distinct declaration names satisfies
`PModuleOkIdx (PEvalFuel m shared) m`. -/
theorem PModuleOkIdx_PEvalFuel {m : LcModule} (hno : noIsSharedMod m = true)
    (hnd : (m.decls.map (·.name)).Nodup) (shared : Bool) :
    PModuleOkIdx (PEvalFuel m shared) m := by
  refine ⟨fun k fn args Q X ⟨out, hev, hok⟩ =>
    ⟨out, PEval_fuel_mono (Nat.le_succ k) hev, hok⟩, ?_⟩
  intro k d hd as Q X hlen ⟨out, hev, hok⟩
  dsimp only [PEval] at hev
  rw [find_decl_of_nodup hnd d hd] at hev
  simp only [hlen, beq_self_eq_true, ↓reduceIte] at hev
  cases k with
  | zero => simp [PEvalCode] at hev
  | succ k' =>
    have hdb : noIsSharedCode d.body = true := (List.all_eq_true.mp hno) d hd
    refine PEvalCode_complete_fuel k' k' (Nat.le_refl k') [] PJEnv.empty
      (PValEnv.empty.bindAll d.params as) d.body Q X hdb ?_ out hev hok
    intro _ _ _ _ _ _ hdw _ _
    simp at hdw

/-- Lift any `(name, params)`-preserving `PModuleOkIdx` pass transformer directly to `PEval`
termination and postcondition preservation. -/
theorem PModuleOkIdx_peval_sound {m m' : LcModule} {shared : Bool}
    (hno : noIsSharedMod m = true)
    (hnd : (m.decls.map (·.name)).Nodup)
    (hsig : m'.decls.map (fun d => (d.name, d.params)) =
      m.decls.map (fun d => (d.name, d.params)))
    (hpass : PModuleOkIdx (PEvalFuel m shared) m → PModuleOkIdx (PEvalFuel m shared) m')
    {fuel : Nat} {fn : String} {args : List PVal} {Q : PPost} {X : PXPost}
    {out : POutcome}
    (hev : PEval fuel m fn args shared = some out) (hok : OutcomeOk Q X out) :
    ∃ fuel' out', PEval fuel' m' fn args shared = some out' ∧ OutcomeOk Q X out' := by
  have hm' : PModuleOkIdx (PEvalFuel m shared) m' :=
    hpass (PModuleOkIdx_PEvalFuel hno hnd shared)
  have hnd' : (m'.decls.map (·.name)).Nodup := by
    have hnames : m'.decls.map (·.name) = m.decls.map (·.name) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hsig
    rw [hnames]; exact hnd
  have hLe : ∀ k, PEnv.le (PEvalFuel m shared k) (PEvalInf m' shared) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro f as Q' X' ⟨out', hev', hok'⟩
      dsimp only [PEval] at hev'
      cases hfd : m.decls.find? (·.name == f) with
      | none => simp [hfd] at hev'
      | some d =>
        rw [hfd] at hev'; dsimp only at hev'
        have hd : d ∈ m.decls := find_eq_some_mem hfd
        have hdname : d.name = f :=
          beq_iff_eq.mp (find_eq_some_pred (p := fun d : LcDecl => d.name == f) hfd)
        by_cases hlen : (as.length == d.params.length) = true
        · rw [ite_eq_left hlen] at hev'
          have hmem_sig : (d.name, d.params) ∈ m'.decls.map (fun d => (d.name, d.params)) := by
            rw [hsig]; exact List.mem_map_of_mem hd
          obtain ⟨d', hd', hpair⟩ := List.mem_map.mp hmem_sig
          rcases Prod.mk.inj hpair with ⟨hd'name, hd'params⟩
          have hlen' : as.length = d'.params.length := by
            rw [hd'params]; exact beq_iff_eq.mp hlen
          have hspec' : PEvalFuel m shared k d'.name as Q' X' := by
            refine ⟨out', ?_, hok'⟩
            dsimp only [PEval]
            rw [hd'name, hdname, hfd]; dsimp only; rw [ite_eq_left hlen]; exact hev'
          have hwp := hm'.2 k d' hd' as Q' X' hlen' hspec'
          have hwp' : PWp (modArityOf m') (PEvalInf m' shared) PJEnv.empty
              (PValEnv.empty.bindAll d'.params as) Q' X' d'.body := by
            cases k with
            | zero => exact PWp_env_mono (fun _ _ _ _ hf => False.elim hf) hwp
            | succ k' => exact PWp_env_mono (ih k' (Nat.lt_succ_self k')) hwp
          have hterm := PWp_terminates_PEval hd' hlen' (find_decl_of_nodup hnd' d' hd') hwp'
          rw [hd'name, hdname] at hterm
          exact hterm
        · rw [ite_eq_right hlen] at hev'; cases hev'
  exact hLe fuel fn args Q X ⟨out, hev, hok⟩

/-- Direct outcome-preservation corollary of `PModuleOkIdx_peval_sound`. -/
theorem PModuleOkIdx_peval_eq {m m' : LcModule} {shared : Bool}
    (hno : noIsSharedMod m = true)
    (hnd : (m.decls.map (·.name)).Nodup)
    (hsig : m'.decls.map (fun d => (d.name, d.params)) =
      m.decls.map (fun d => (d.name, d.params)))
    (hpass : PModuleOkIdx (PEvalFuel m shared) m → PModuleOkIdx (PEvalFuel m shared) m')
    {fuel : Nat} {fn : String} {args : List PVal} {out : POutcome}
    (hev : PEval fuel m fn args shared = some out) :
    ∃ fuel', PEval fuel' m' fn args shared = some out := by
  have hok : OutcomeOk (fun r => out = .ret r) (fun c => out = .panic c) out := by
    cases out <;> rfl
  obtain ⟨fuel', out', hev', hok'⟩ := PModuleOkIdx_peval_sound hno hnd hsig hpass hev hok
  cases out' with
  | ret r => dsimp only [OutcomeOk] at hok'; subst hok'; exact ⟨fuel', hev'⟩
  | panic c => dsimp only [OutcomeOk] at hok'; subst hok'; exact ⟨fuel', hev'⟩

/-! ## 5. `primNatP` / `primUintP` / `primIntP` / `primP` Algebra -/

theorem primNatP_right_id {op : String} {va : PVal} {c : Nat} {r : PVal}
    (hop : (c = 0 ∧ (op = "add" ∨ op = "sub" ∨ op = "shiftLeft" ∨ op = "shiftRight" ∨
                     op = "lor" ∨ op = "xor" ∨ op = "gcd")) ∨
           (c = 1 ∧ (op = "mul" ∨ op = "div" ∨ op = "pow")))
    (h : primNatP op [va, .nat c] = some r) : r = va := by
  rcases hop with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
    (cases va with
     | nat a => dsimp only [primNatP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primNatP_left_id {op : String} {c : Nat} {vb : PVal} {r : PVal}
    (hop : (c = 0 ∧ (op = "add" ∨ op = "lor" ∨ op = "xor" ∨ op = "gcd")) ∨
           (c = 1 ∧ op = "mul"))
    (h : primNatP op [.nat c, vb] = some r) : r = vb := by
  rcases hop with ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    (cases vb with
     | nat b => dsimp only [primNatP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primNatP_absorb {op : String} {va vb r : PVal}
    (hop : (va = .nat 0 ∧ (op = "sub" ∨ op = "mul" ∨ op = "land")) ∨
           (vb = .nat 0 ∧ (op = "mul" ∨ op = "land")) ∨
           (vb = .nat 1 ∧ op = "mod"))
    (h : primNatP op [va, vb] = some r) : r = .nat 0 := by
  rcases hop with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · cases vb with
    | nat _ => dsimp only [primNatP] at h; injection h with h; simp [← h] | _ => cases h
  · cases vb with
    | nat _ => dsimp only [primNatP] at h; injection h with h; simp [← h] | _ => cases h
  · cases vb with
    | nat _ => dsimp only [primNatP] at h; injection h with h; simp [← h] | _ => cases h
  · cases va with
    | nat _ => dsimp only [primNatP] at h; injection h with h; simp [← h] | _ => cases h
  · cases va with
    | nat _ => dsimp only [primNatP] at h; injection h with h; simp [← h] | _ => cases h
  · cases va with
    | nat _ => dsimp only [primNatP] at h; injection h with h; simp [← h, Nat.mod_one]
    | _ => cases h

theorem primNatP_pow_zero {va r : PVal}
    (h : primNatP "pow" [va, .nat 0] = some r) : r = .nat 1 := by
  cases va with
  | nat a => dsimp only [primNatP] at h; injection h with h; exact h.symm
  | _ => cases h

theorem primNatP_diag_id {op : String} {va r : PVal}
    (hop : op = "land" ∨ op = "lor")
    (h : primNatP op [va, va] = some r) : r = va := by
  rcases hop with rfl | rfl <;>
    (cases va with
     | nat a => dsimp only [primNatP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primNatP_diag_zero {op : String} {va r : PVal}
    (hop : op = "sub" ∨ op = "xor")
    (h : primNatP op [va, va] = some r) : r = .nat 0 := by
  rcases hop with rfl | rfl <;>
    (cases va with
     | nat a => dsimp only [primNatP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primNatP_diag_true {op : String} {va r : PVal}
    (hop : op = "decEq" ∨ op = "beq" ∨ op = "decLe" ∨ op = "ble")
    (h : primNatP op [va, va] = some r) : r = PVal.bool true := by
  rcases hop with rfl | rfl | rfl | rfl <;>
    (cases va with
     | nat a => dsimp only [primNatP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primNatP_diag_false {op : String} {va r : PVal}
    (hop : op = "decLt" ∨ op = "blt")
    (h : primNatP op [va, va] = some r) : r = PVal.bool false := by
  rcases hop with rfl | rfl <;>
    (cases va with
     | nat a => dsimp only [primNatP] at h; injection h with h; simp [← h]
     | _ => cases h)

/-- Unified diagonal evaluator for `primNatP`. -/
theorem primNatP_diag {op : String} {va r : PVal}
    (h : primNatP op [va, va] = some r) :
    ((op = "land" ∨ op = "lor") → r = va) ∧
    ((op = "sub" ∨ op = "xor") → r = .nat 0) ∧
    ((op = "decEq" ∨ op = "beq" ∨ op = "decLe" ∨ op = "ble") → r = PVal.bool true) ∧
    ((op = "decLt" ∨ op = "blt") → r = PVal.bool false) :=
  ⟨fun hop => primNatP_diag_id hop h,
   fun hop => primNatP_diag_zero hop h,
   fun hop => primNatP_diag_true hop h,
   fun hop => primNatP_diag_false hop h⟩

theorem toBits_eq_some {w : Nat} {v : PVal} {bv : BitVec w}
    (h : v.toBits? w = some bv) : v = .bits w bv := by
  cases v with
  | bits m bv' =>
    dsimp only [PVal.toBits?] at h
    by_cases hm : m = w
    · subst hm; simp only [↓reduceDIte, Option.some.injEq] at h; subst h; rfl
    · simp [hm] at h
  | _ => simp [PVal.toBits?] at h

private theorem primUintP_bin_eval {w : Nat} {va vb r : PVal}
    {f : BitVec w → BitVec w → PVal}
    (h : (match va.toBits? w, vb.toBits? w with
          | some av, some bv => some (f av bv) | _, _ => none) = some r) :
    ∃ av bv, va = .bits w av ∧ vb = .bits w bv ∧ r = f av bv := by
  cases hta : va.toBits? w with
  | none => rw [hta] at h; cases h
  | some av =>
    rw [hta] at h
    cases htb : vb.toBits? w with
    | none => rw [htb] at h; cases h
    | some bv =>
      rw [htb] at h; injection h with hr
      exact ⟨av, bv, toBits_eq_some hta, toBits_eq_some htb, hr.symm⟩

theorem primUintP_right_id {w : Nat} {op : String} {va : PVal} {c : Nat} {r : PVal}
    (hop : (c = 0 ∧ (op = "add" ∨ op = "sub" ∨ op = "lor" ∨ op = "xor" ∨
                     op = "shiftLeft" ∨ op = "shiftRight")) ∨
           (c = 1 ∧ op = "mul"))
    (h : primUintP w op [va, .bits w (BitVec.ofNat w c)] = some r) : r = va := by
  have hb0 : ∀ {z : Nat} {bv : BitVec w}, PVal.bits w (BitVec.ofNat w z) = PVal.bits w bv →
      bv = BitVec.ofNat w z := fun e => by
    have ht : (PVal.bits w (BitVec.ofNat w _)).toBits? w = (PVal.bits w _).toBits? w :=
      congrArg (·.toBits? w) e
    simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
  rcases hop with ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    (obtain ⟨av, bv, rfl, hbv, rfl⟩ := primUintP_bin_eval h
     rw [hb0 hbv]; simp)

theorem primUintP_left_id {w : Nat} {op : String} {c : Nat} {vb : PVal} {r : PVal}
    (hop : (c = 0 ∧ (op = "add" ∨ op = "lor" ∨ op = "xor")) ∨
           (c = 1 ∧ op = "mul"))
    (h : primUintP w op [.bits w (BitVec.ofNat w c), vb] = some r) : r = vb := by
  have hb0 : ∀ {z : Nat} {av : BitVec w}, PVal.bits w (BitVec.ofNat w z) = PVal.bits w av →
      av = BitVec.ofNat w z := fun e => by
    have ht : (PVal.bits w (BitVec.ofNat w _)).toBits? w = (PVal.bits w _).toBits? w :=
      congrArg (·.toBits? w) e
    simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
  rcases hop with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    (obtain ⟨av, bv, hav, rfl, rfl⟩ := primUintP_bin_eval h
     rw [hb0 hav]; simp)

theorem primUintP_absorb_zero {w : Nat} {op : String} {va vb r : PVal}
    (hop : (va = .bits w (BitVec.ofNat w 0) ∨ vb = .bits w (BitVec.ofNat w 0)) ∧
           (op = "mul" ∨ op = "land"))
    (h : primUintP w op [va, vb] = some r) : r = .bits w (BitVec.ofNat w 0) := by
  have hb0 : ∀ {bv : BitVec w}, PVal.bits w (BitVec.ofNat w 0) = PVal.bits w bv →
      bv = BitVec.ofNat w 0 := fun e => by
    have ht : (PVal.bits w (BitVec.ofNat w 0)).toBits? w = (PVal.bits w _).toBits? w :=
      congrArg (·.toBits? w) e
    simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
  rcases hop with ⟨rfl | rfl, rfl | rfl⟩
  · obtain ⟨av, bv, hav, _, rfl⟩ := primUintP_bin_eval h; rw [hb0 hav]; simp
  · obtain ⟨av, bv, hav, _, rfl⟩ := primUintP_bin_eval h; rw [hb0 hav]; simp
  · obtain ⟨av, bv, _, hbv, rfl⟩ := primUintP_bin_eval h; rw [hb0 hbv]; simp
  · obtain ⟨av, bv, _, hbv, rfl⟩ := primUintP_bin_eval h; rw [hb0 hbv]; simp

theorem primUintP_diag_id {w : Nat} {op : String} {va r : PVal}
    (hop : op = "land" ∨ op = "lor")
    (h : primUintP w op [va, va] = some r) : r = va := by
  rcases hop with rfl | rfl <;>
    (obtain ⟨av, bv, hva, hvb, rfl⟩ := primUintP_bin_eval h
     have heq : bv = av := by
       have ht := congrArg (·.toBits? w) (hva.symm.trans hvb)
       simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
     rw [heq, hva]; simp)

theorem primUintP_diag_zero {w : Nat} {op : String} {va r : PVal}
    (hop : op = "sub" ∨ op = "xor")
    (h : primUintP w op [va, va] = some r) : r = .bits w (BitVec.ofNat w 0) := by
  rcases hop with rfl | rfl <;>
    (obtain ⟨av, bv, hva, hvb, rfl⟩ := primUintP_bin_eval h
     have heq : bv = av := by
       have ht := congrArg (·.toBits? w) (hva.symm.trans hvb)
       simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
     rw [heq]; simp)

theorem primUintP_diag_true {w : Nat} {op : String} {va r : PVal}
    (hop : op = "decEq" ∨ op = "beq" ∨ op = "decLe" ∨ op = "ble")
    (h : primUintP w op [va, va] = some r) : r = PVal.bool true := by
  rcases hop with rfl | rfl | rfl | rfl <;>
    (obtain ⟨av, bv, hva, hvb, rfl⟩ := primUintP_bin_eval h
     have heq : bv = av := by
       have ht := congrArg (·.toBits? w) (hva.symm.trans hvb)
       simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
     rw [heq]; simp)

theorem primUintP_diag_false {w : Nat} {op : String} {va r : PVal}
    (hop : op = "decLt" ∨ op = "blt")
    (h : primUintP w op [va, va] = some r) : r = PVal.bool false := by
  rcases hop with rfl | rfl <;>
    (obtain ⟨av, bv, hva, hvb, rfl⟩ := primUintP_bin_eval h
     have heq : bv = av := by
       have ht := congrArg (·.toBits? w) (hva.symm.trans hvb)
       simp only [PVal.toBits?, ↓reduceDIte, Option.some.injEq] at ht; exact ht.symm
     rw [heq]; simp)

/-- Unified diagonal evaluator for `primUintP`. -/
theorem primUintP_diag {w : Nat} {op : String} {va r : PVal}
    (h : primUintP w op [va, va] = some r) :
    ((op = "land" ∨ op = "lor") → r = va) ∧
    ((op = "sub" ∨ op = "xor") → r = .bits w (BitVec.ofNat w 0)) ∧
    ((op = "decEq" ∨ op = "beq" ∨ op = "decLe" ∨ op = "ble") → r = PVal.bool true) ∧
    ((op = "decLt" ∨ op = "blt") → r = PVal.bool false) :=
  ⟨fun hop => primUintP_diag_id hop h,
   fun hop => primUintP_diag_zero hop h,
   fun hop => primUintP_diag_true hop h,
   fun hop => primUintP_diag_false hop h⟩

theorem primIntP_right_id {op : String} {va : PVal} {c : Int} {r : PVal}
    (hop : (c = 0 ∧ (op = "add" ∨ op = "sub")) ∨ (c = 1 ∧ op = "mul"))
    (h : primIntP op [va, .int c] = some r) : r = va := by
  rcases hop with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    (cases va with
     | int a => dsimp only [primIntP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primIntP_left_id {op : String} {c : Int} {vb : PVal} {r : PVal}
    (hop : (c = 0 ∧ op = "add") ∨ (c = 1 ∧ op = "mul"))
    (h : primIntP op [.int c, vb] = some r) : r = vb := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (cases vb with
     | int b => dsimp only [primIntP] at h; injection h with h; simp [← h]
     | _ => cases h)

theorem primIntP_diag {op : String} {va r : PVal}
    (h : primIntP op [va, va] = some r) :
    (op = "sub" → r = .int 0) ∧
    ((op = "decEq" ∨ op = "decLe") → r = PVal.bool true) ∧
    (op = "decLt" → r = PVal.bool false) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    cases va with
    | int a => dsimp only [primIntP] at h; injection h with h; simp [← h]
    | _ => cases h
  · rintro (rfl | rfl) <;>
      (cases va with
       | int a => dsimp only [primIntP] at h; injection h with h; simp [← h]
       | _ => cases h)
  · rintro rfl
    cases va with
    | int a => dsimp only [primIntP] at h; injection h with h; simp [← h]
    | _ => cases h

private theorem bits64_of_primInt64P_cmp {op : String} {va r : PVal}
    (hop : op = "decEq" ∨ op = "decLe" ∨ op = "decLt")
    (h : primInt64P op [va, va] = some r) :
    ∃ bv : BitVec 64, va = .bits 64 bv := by
  rcases hop with rfl | rfl | rfl <;>
    (cases va with
     | bits m bv =>
       by_cases hm : m = 64
       · subst hm; exact ⟨bv, rfl⟩
       · unfold primInt64P primInt64P.match_1 at h
         dsimp only [PVal.beqList._sparseCasesOn_1, PVal.beqList._sparseCasesOn_2,
           PVal.beq._sparseCasesOn_2] at h
         simp only [String.reduceEq, hm, dite_false, dite_true, reduceCtorEq] at h
     | _ => cases h)

theorem primInt64P_diag {op : String} {va r : PVal}
    (h : primInt64P op [va, va] = some r) :
    ((op = "decEq" ∨ op = "decLe") → r = PVal.bool true) ∧
    (op = "decLt" → r = PVal.bool false) := by
  refine ⟨?_, ?_⟩
  · intro hop
    obtain ⟨bv, rfl⟩ := bits64_of_primInt64P_cmp (hop.elim Or.inl (Or.inr ∘ Or.inl)) h
    rcases hop with rfl | rfl
    · dsimp only [primInt64P] at h; injection h with h; rw [← h, beq_self_eq_true]
    · have hle : bv.sle bv = true := by simp [BitVec.sle]
      dsimp only [primInt64P] at h; injection h with h; rw [← h, hle]
  · rintro rfl
    obtain ⟨bv, rfl⟩ := bits64_of_primInt64P_cmp (Or.inr (Or.inr rfl)) h
    have hnf : bv.slt bv = false := by simp [BitVec.slt]
    dsimp only [primInt64P] at h; injection h with h; rw [← h, hnf]

theorem primFloatP_unary_id {op : String} {va r : PVal}
    (hop : op = "toBits" ∨ op = "ofBits" ∨ op = "toModel" ∨ op = "ofModel")
    (h : primFloatP op [va] = some r) : r = va := by
  rcases hop with rfl | rfl | rfl | rfl <;>
    (dsimp only [primFloatP] at h; exact (Option.some.inj h).symm)

theorem primStringP_append_id {parts : List String} {va vb r : PVal}
    (hp : parts = ["append"] ∨ parts = ["Internal", "append"])
    (h : primStringP parts [va, vb] = some r) :
    (vb = .str "" → r = va) ∧ (va = .str "" → r = vb) := by
  cases va with
  | str sa =>
    cases vb with
    | str sb =>
      rcases hp with rfl | rfl <;>
        (dsimp only [primStringP] at h; have hr := Option.some.inj h; subst hr;
         exact ⟨fun h0 => by cases h0; simp, fun h0 => by cases h0; simp⟩)
    | _ => rcases hp with rfl | rfl <;> (dsimp only [primStringP] at h; cases h)
  | _ => rcases hp with rfl | rfl <;> (dsimp only [primStringP] at h; cases h)

theorem primStringP_diag {va r : PVal}
    (h : primStringP ["decEq"] [va, va] = some r) : r = PVal.bool true := by
  cases va with
  | str s =>
    dsimp only [primStringP] at h
    have hr : PVal.bool (s == s) = r := Option.some.inj h
    rw [beq_self_eq_true] at hr; exact hr.symm
  | _ => dsimp only [primStringP] at h; cases h

theorem primByteArrayP_diag {op : String} {va r : PVal}
    (hop : op = "beq" ∨ op = "decEq")
    (h : primByteArrayP op [va, va] = some r) : r = PVal.bool true := by
  cases va with
  | barr bs =>
    rcases hop with rfl | rfl <;>
      (dsimp only [primByteArrayP] at h
       have hr : PVal.bool (bs == bs) = r := Option.some.inj h
       rw [beq_self_eq_true] at hr; exact hr.symm)
  | _ => rcases hop with rfl | rfl <;> (dsimp only [primByteArrayP] at h; cases h)

theorem primP_propagateMark_id {f : String} {as : List PVal} {y r : PVal}
    (h : primP f as = some r)
    (hcase : (f = "String.propagateMark" ∧ ∃ a, as = [a, y]) ∨
             (f = "ByteArray.propagateMark" ∧ ∃ a, as = [a, y]) ∨
             (f = "Array.propagateMark" ∧ ∃ a b c, as = [a, b, c, y])) :
    r = y := by
  rcases hcase with ⟨rfl, a, rfl⟩ | ⟨rfl, a, rfl⟩ | ⟨rfl, a, b, c, rfl⟩
  · have hs : splitDot "String.propagateMark" = ["String", "propagateMark"] := by decide
    dsimp only [primP] at h; rw [hs] at h; dsimp only [primStringP] at h
    exact (Option.some.inj h).symm
  · have hs : splitDot "ByteArray.propagateMark" = ["ByteArray", "propagateMark"] := by decide
    dsimp only [primP] at h; rw [hs] at h; dsimp only [primByteArrayP] at h
    exact (Option.some.inj h).symm
  · have hs : splitDot "Array.propagateMark" = ["Array", "propagateMark"] := by decide
    dsimp only [primP] at h; rw [hs] at h; dsimp only [primArrayP] at h
    exact (Option.some.inj h).symm

section WpStepEqs
section PWp
variable {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv} {Q : PPost} {X : PXPost}
theorem pwp_eq_1 {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} :
    PWp ar Δ J ρ Q X (.let_ x ty v k) =
      PVal.wp ar Δ ρ ty v (fun r => PWp ar Δ J (ρ.set x r) Q X k) X := rfl
theorem pwp_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} :
    PWp ar Δ J ρ Q X (.jp j ps body k) = ∀ (Jj : List PVal → Prop),
      (∀ as, as.length = ps.length → PWp ar Δ (J.set j Jj) (ρ.bindAll ps as) Q X body → Jj as) →
      PWp ar Δ (J.set j Jj) ρ Q X k := rfl
theorem pwp_eq_3 {j : Nat} {as : List LcArg} : PWp ar Δ J ρ Q X (.jmp j as) =
    match ρ.evalArgs as with | some vs => J j vs | none => False := rfl
theorem pwp_eq_4 {x : Nat} {alts : List (LcPat × LcCode)} : PWp ar Δ J ρ Q X (.cases x alts) =
    match (ρ x).bind PVal.tag? with
    | some tag => PWpCtorAlts ar Δ J ρ Q X tag alts (PWpDfltAlts ar Δ J ρ Q X alts)
    | none => False := rfl
theorem pwp_eq_5 {a : LcArg} : PWp ar Δ J ρ Q X (.ret a) =
    match ρ.evalArg a with | some v => Q v | none => False := rfl
theorem pwp_eq_6 : PWp ar Δ J ρ Q X .unreach = X panicUnreachable := rfl
theorem pwp_eq_7 {x i : Nat} {y : LcArg} {k : LcCode} : PWp ar Δ J ρ Q X (.oset x i y k) =
    match ρ x, ρ.evalArg y with
    | some xv, some yv =>
      match xv.setObj i yv with | some xv' => PWp ar Δ J (ρ.set x xv') Q X k | none => False
    | _, _ => False := rfl
theorem pwp_eq_8 {x i y : Nat} {k : LcCode} : PWp ar Δ J ρ Q X (.uset x i y k) =
    match ρ x, ρ y with
    | some xv, some yv =>
      match xv.setUsize i yv with | some xv' => PWp ar Δ J (ρ.set x xv') Q X k | none => False
    | _, _ => False := rfl
theorem pwp_eq_9 {x n off y : Nat} {ty : LcTy} {k : LcCode} :
    PWp ar Δ J ρ Q X (.sset x n off y ty k) =
      match ρ x, ρ y with
      | some xv, some yv => match xv.setScalar n off ty yv with
        | some xv' => PWp ar Δ J (ρ.set x xv') Q X k | none => False
      | _, _ => False := rfl
theorem pwp_eq_10 {x cidx : Nat} {k : LcCode} : PWp ar Δ J ρ Q X (.setTag x cidx k) =
    match (ρ x).bind (·.setTag cidx) with
    | some xv' => PWp ar Δ J (ρ.set x xv') Q X k | none => False := rfl
theorem pwp_eq_11 {x n : Nat} {chk : Bool} {k : LcCode} :
    PWp ar Δ J ρ Q X (.inc x n chk k) = PWp ar Δ J ρ Q X k := rfl
theorem pwp_eq_12 {x n : Nat} {chk : Bool} {k : LcCode} :
    PWp ar Δ J ρ Q X (.dec x n chk k) = PWp ar Δ J ρ Q X k := rfl
theorem pwp_eq_13 {x : Nat} {k : LcCode} : PWp ar Δ J ρ Q X (.del x k) = PWp ar Δ J ρ Q X k := rfl
theorem pwpCtorAlts_eq_1 {tag : Nat} {kDflt : Prop} :
    PWpCtorAlts ar Δ J ρ Q X tag [] kDflt = kDflt := rfl
theorem pwpCtorAlts_eq_2 {tag ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : Prop} :
    PWpCtorAlts ar Δ J ρ Q X tag ((.ctor ci nm, b) :: rest) kDflt =
      if ci = tag then PWp ar Δ J ρ Q X b else PWpCtorAlts ar Δ J ρ Q X tag rest kDflt := rfl
theorem pwpCtorAlts_eq_3 {tag : Nat} {b : LcCode} {rest : List (LcPat × LcCode)} {kDflt : Prop} :
    PWpCtorAlts ar Δ J ρ Q X tag ((.dflt, b) :: rest) kDflt =
      PWpCtorAlts ar Δ J ρ Q X tag rest kDflt := rfl
theorem pwpDfltAlts_eq_1 : PWpDfltAlts ar Δ J ρ Q X [] = False := rfl
theorem pwpDfltAlts_eq_2 {b : LcCode} {rest : List (LcPat × LcCode)} :
    PWpDfltAlts ar Δ J ρ Q X ((.dflt, b) :: rest) = PWp ar Δ J ρ Q X b := rfl
theorem pwpDfltAlts_eq_3 {ci : Nat} {nm : String} {b : LcCode} {rest : List (LcPat × LcCode)} :
    PWpDfltAlts ar Δ J ρ Q X ((.ctor ci nm, b) :: rest) = PWpDfltAlts ar Δ J ρ Q X rest := rfl
end PWp

section HWp
variable {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy} {J : HJEnv} {ρ : HValEnv} {Q : HPost}
variable {X : HXPost}
theorem hwp_eq_1 {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.let_ x ty v k) σ =
      HVal.wp Δ rt ρ ty v (fun r σ' => HWp Δ rt retTy J (ρ.set x ty r) Q X k σ') X σ := rfl
theorem hwp_eq_2 {j : Nat} {ps : List LcParam} {body k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.jp j ps body k) σ = ∀ (Jj : List Word → HState → Prop),
      (∀ as σ', paramsMatch ps as →
        HWp Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ' → Jj as σ') →
      HWp Δ rt retTy (J.set j Jj) ρ Q X k σ := rfl
theorem hwp_eq_3 {j : Nat} {as : List LcArg} {σ : HState} : HWp Δ rt retTy J ρ Q X (.jmp j as) σ =
    match ρ.evalArgsOwn as with | some ws => J j ws σ | none => False := rfl
theorem hwp_eq_4 {x : Nat} {alts : List (LcPat × LcCode)} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.cases x alts) σ = ∃ tag, σ.casesTag ρ x tag ∧
      HWpCtorAlts Δ rt retTy J ρ Q X tag alts (HWpDfltAlts Δ rt retTy J ρ Q X alts) σ := rfl
theorem hwp_eq_5 {a : LcArg} {σ : HState} : HWp Δ rt retTy J ρ Q X (.ret a) σ =
    match ρ.evalArgAt a retTy with | some w => Q w σ | none => False := rfl
theorem hwp_eq_6 {σ : HState} :
    HWp Δ rt retTy J ρ Q X .unreach σ = X (BitVec.ofNat 64 panicUnreachable) σ := rfl
theorem hwp_eq_7 {x i : Nat} {y : LcArg} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.oset x i y k) σ =
      match ρ.getBV64? x, (ρ.evalArgAt y .tobject).bind Word.toBV64? with
      | some addr, some yv => ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx; o.addr = addr ∧ o.tag ≤ 244 ∧ i < o.fields.length ∧
        HWp Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with fields := o.fields.set i yv } }
      | _, _ => False := rfl
theorem hwp_eq_8 {x i y : Nat} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.uset x i y k) σ =
      match ρ.getBV64? x, ρ.getBV64? y with
      | some addr, some yv => ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx; o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
        8 * (i - o.fields.length) + 8 ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData (8 * (i - o.fields.length)) (writeNatLE yv.toNat 8)
        HWp Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
      | _, _ => False := rfl
theorem hwp_eq_9 {x n off y : Nat} {ty : LcTy} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.sset x n off y ty k) σ =
      match ρ.getBV64? x, (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
      | some addr, some yNat => ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx; o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
        let bOff := 8 * (n - o.fields.length) + off
        bOff + ty.toTTy.bytes ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yNat ty.toTTy.bytes)
        HWp Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
      | _, _ => False := rfl
theorem hwp_eq_10 {x cidx : Nat} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.setTag x cidx k) σ =
      match ρ.getBV64? x with
      | some addr => ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx; o.addr = addr ∧ o.tag ≤ 244 ∧ cidx ≤ 244 ∧
        HWp Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with tag := cidx } }
      | none => False := rfl
theorem hwp_eq_11 {x n : Nat} {chk : Bool} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.inc x n chk k) σ =
      match ρ.getTypedBV64? x with
      | some (ty, addr) =>
        if !ty.needsRc || n == 0 then HWp Δ rt retTy J ρ Q X k σ
        else if (addr &&& 1#64) ≠ 0#64 then chk = true ∧ ty = .tobject ∧ HWp Δ rt retTy J ρ Q X k σ
        else ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ (0 < o.rc.toInt → o.rc.toNat + n < 2 ^ 31 - 1) ∧
          let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 n else o.rc
          HWp Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx (o.withRc rc') }
      | none => False := rfl
theorem hwp_eq_12 {x n : Nat} {chk : Bool} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.dec x n chk k) σ =
      match ρ.getTypedBV64? x with
      | some (ty, addr) => HDecN addr ty chk n (HWp Δ rt retTy J ρ Q X k) σ | none => False := rfl
theorem hwp_eq_13 {x : Nat} {k : LcCode} {σ : HState} :
    HWp Δ rt retTy J ρ Q X (.del x k) σ =
      match ρ.getBV64? x with
      | some addr =>
        if (addr &&& 1#64) ≠ 0#64 then HWp Δ rt retTy J ρ Q X k σ
        else ∃ (idx : Nat) (hidx : idx < σ.objs.length), σ.objs[idx].addr = addr ∧
          ∀ st', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → st'.workBuf = σ.st.workBuf →
            HWp Δ rt retTy J ρ Q X k { σ with st := st', objs := σ.objs.eraseIdx idx }
      | none => False := rfl
theorem hwpCtorAlts_eq_1 {tag : Nat} {kDflt : HState → Prop} {σ : HState} :
    HWpCtorAlts Δ rt retTy J ρ Q X tag [] kDflt σ = kDflt σ := rfl
theorem hwpCtorAlts_eq_2 {tag ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : HState → Prop} {σ : HState} :
    HWpCtorAlts Δ rt retTy J ρ Q X tag ((.ctor ci nm, b) :: rest) kDflt σ =
      if ci = tag then HWp Δ rt retTy J ρ Q X b σ
      else HWpCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ := rfl
theorem hwpCtorAlts_eq_3 {tag : Nat} {b : LcCode}
    {rest : List (LcPat × LcCode)} {kDflt : HState → Prop} {σ : HState} :
    HWpCtorAlts Δ rt retTy J ρ Q X tag ((.dflt, b) :: rest) kDflt σ =
      HWpCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ := rfl
theorem hwpDfltAlts_eq_1 {σ : HState} : HWpDfltAlts Δ rt retTy J ρ Q X [] σ = False := rfl
theorem hwpDfltAlts_eq_2 {b : LcCode} {rest : List (LcPat × LcCode)} {σ : HState} :
    HWpDfltAlts Δ rt retTy J ρ Q X ((.dflt, b) :: rest) σ = HWp Δ rt retTy J ρ Q X b σ := rfl
theorem hwpDfltAlts_eq_3 {ci : Nat} {nm : String} {b : LcCode}
    {rest : List (LcPat × LcCode)} {σ : HState} :
    HWpDfltAlts Δ rt retTy J ρ Q X ((.ctor ci nm, b) :: rest) σ =
      HWpDfltAlts Δ rt retTy J ρ Q X rest σ := rfl
end HWp
end WpStepEqs

end LeanQbe.T.LeanLCNF.Passes
