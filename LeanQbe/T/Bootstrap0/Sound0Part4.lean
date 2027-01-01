module

public import LeanQbe.T.Bootstrap0.Sound0Part3

/-!
# Bootstrap Stage B (`Sound0Part4`): Guards, Bounds, Worklist Decomposition, & `PrePass0`

Establishes structural and pass-level invariants for `LeanQbe.T.Bootstrap0.Compiler0` without
modifying `Compiler0.lean` (Option a), adding:
* **AST bounds (`TFlatFn0.boundsFitU32`)** and full guard bundle (`TFlatFn0.okGuardsFull`,
  `TFlatModule0.okGuardsFull`).
* **Worklist decomposition (`preRunAux0` / `regaRunAux0`)**: exact fuel-independence, append
  splitting, `revDirs` prepend decomposition, and `patchEpilogues0` equations.
* **`PrePass0` invariants & exact spine accounting (`preNoteNode0_spec`, `preRunAux0_inv`,
  `compileFnPre0_inv`)**: exact `uses`/`escaped`/`defScope` accounting and `UInt32` safety bounds.
  Lockstep `Rega0` and label uniqueness continue in `Sound0Part5`
  (x64-only `Compiler0` verification targeting `LeanQbe.T.Amd64.ScalarTarg` via `Sound0Part1`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64

/-! ## 1. AST Bounds & `okGuardsFull` -/

private theorem add_succ_comm4 (a b : Nat) : a + (b + 1) = a + 1 + b := by
  rw [Nat.add_comm b 1, ← Nat.add_assoc]
private theorem add_assoc_swap4 (a b c : Nat) : a + b + c = b + (a + c) := by
  rw [Nat.add_comm a b, Nat.add_assoc]
private theorem add_1_eq4 (a b : Nat) : a + b + 1 = 1 + a + b := by
  rw [Nat.add_comm _ 1, ← Nat.add_assoc]
private theorem add_1_jnz4 (a b c : Nat) : a + (b + c) + 1 = 1 + a + b + c := by
  rw [Nat.add_comm _ 1, ← Nat.add_assoc, ← Nat.add_assoc]
private theorem add_1_grp4 (a b c : Nat) : a + (b + c) + 1 = 1 + b + a + c := by
  rw [Nat.add_comm _ 1, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc 1 a b,
    Nat.add_comm a b, ← Nat.add_assoc]
private theorem add_sub1_eq4 (a b : Nat) : a - 1 - b = a - (b + 1) := by
  rw [Nat.sub_sub, Nat.add_comm]
private theorem le_sub1_of_add1_le4 {a b : Nat} (h : a + 1 ≤ b) : a ≤ b - 1 :=
  Nat.le_sub_of_add_le h
private theorem lt_of_add_lt_left4 {a b c d : Nat} (h : a + (b + c) < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right b c) a) h
private theorem lt_of_add_lt_right4 {a b c d : Nat} (h : a + (b + c) < d) : a + c < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_left c b) a) h
private theorem lt_of_add_add_lt4 {a b c d : Nat} (h : a + (b + c) < d) : a + b + c < d := by
  rwa [Nat.add_assoc]
private theorem lt_of_add_le_lt4 {a b c d : Nat} (h1 : b ≤ c) (h2 : a + c < d) : a + b < d :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left h1 a) h2
private theorem u32_ne_zero_of_pos4 {x : UInt32} (h : 0 < x.toNat) : x ≠ 0 :=
  fun hz => Nat.ne_of_gt h (by rw [hz]; rfl)

theorem nodeCount0_pos (n : TFlat0) : 0 < nodeCount0 n := by
  cases n <;> dsimp only [nodeCount0]
  all_goals
    first
    | exact Nat.zero_lt_one
    | exact Nat.add_pos_left Nat.zero_lt_one _
    | exact Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _

/-- Total AST node count over a worklist of `TFlat0` nodes. -/
@[expose] def workNodeCount0 : List TFlat0 → Nat
  | [] => 0
  | n :: rest => nodeCount0 n + workNodeCount0 rest

theorem workNodeCount0_append (xs ys : List TFlat0) :
    workNodeCount0 (xs ++ ys) = workNodeCount0 xs + workNodeCount0 ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => dsimp only [List.cons_append, workNodeCount0]; rw [ih, Nat.add_assoc]

theorem workNodeCount0_map_snd (bs : List (List Ty0 × TFlat0)) :
    workNodeCount0 (bs.map Prod.snd) = blocksNodeCount0 bs := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨_, b⟩
    rw [List.map_cons]
    dsimp only [workNodeCount0, blocksNodeCount0]
    rw [ih]

mutual
/-- Total variable binders introduced inside a `TFlat0` AST. -/
@[expose] def binderCount0 : TFlat0 → Nat
  | .let1 _ _ k => 1 + binderCount0 k
  | .let2Umulw64 _ _ k => 2 + binderCount0 k
  | .load _ _ k => 1 + binderCount0 k
  | .store _ _ _ k => binderCount0 k
  | .call _ _ bs _ k => bs.length + binderCount0 k
  | .jnz _ t e => binderCount0 t + binderCount0 e
  | .group bodies k => blocksBinderCount0 bodies + binderCount0 k
  | _ => 0

/-- Total variable binders across a list of `.group` blocks. -/
@[expose] def blocksBinderCount0 : List (List Ty0 × TFlat0) → Nat
  | [] => 0
  | (pts, b) :: rest => pts.length + binderCount0 b + blocksBinderCount0 rest
end

mutual
/-- Maximum argument list length at any `.jump` inside `n`. -/
@[expose] def maxJumpArity0 : TFlat0 → Nat
  | .let1 _ _ k | .let2Umulw64 _ _ k | .load _ _ k | .store _ _ _ k | .call _ _ _ _ k =>
    maxJumpArity0 k
  | .jnz _ t e => max (maxJumpArity0 t) (maxJumpArity0 e)
  | .jump _ args => args.length
  | .group bodies k => max (blocksMaxJumpArity0 bodies) (maxJumpArity0 k)
  | _ => 0

/-- Maximum `.jump` argument list length across `.group` blocks. -/
@[expose] def blocksMaxJumpArity0 : List (List Ty0 × TFlat0) → Nat
  | [] => 0
  | (_, b) :: rest => max (maxJumpArity0 b) (blocksMaxJumpArity0 rest)
end

mutual
/-- Total AST operand occurrences inside a `TFlat0` AST. -/
@[expose] def argCount0 : TFlat0 → Nat
  | .let1 _ args k => args.length + argCount0 k
  | .let2Umulw64 _ _ k => 2 + argCount0 k
  | .load _ _ k => 1 + argCount0 k
  | .store _ _ _ k => 2 + argCount0 k
  | .call _ _ _ args k => args.length + argCount0 k
  | .tailCall _ _ args => args.length
  | .jump _ args => args.length
  | .ret vs => vs.length
  | .exit _ _ args => args.length
  | .jnz _ t e => 1 + argCount0 t + argCount0 e
  | .group bodies k => blocksArgCount0 bodies + argCount0 k
  | .hlt => 0

/-- Total AST operand occurrences across `.group` blocks. -/
@[expose] def blocksArgCount0 : List (List Ty0 × TFlat0) → Nat
  | [] => 0
  | (_, b) :: rest => argCount0 b + blocksArgCount0 rest
end

/-- Total binder count across a `TFlat0` worklist. -/
@[expose] def workBinderCount0 : List TFlat0 → Nat
  | [] => 0
  | n :: rest => binderCount0 n + workBinderCount0 rest

/-- Maximum `.jump` arity across a `TFlat0` worklist. -/
@[expose] def workMaxJumpArity0 : List TFlat0 → Nat
  | [] => 0
  | n :: rest => max (maxJumpArity0 n) (workMaxJumpArity0 rest)

/-- Total operand occurrence count across a `TFlat0` worklist. -/
@[expose] def workArgCount0 : List TFlat0 → Nat
  | [] => 0
  | n :: rest => argCount0 n + workArgCount0 rest

theorem workBinderCount0_append (xs ys : List TFlat0) :
    workBinderCount0 (xs ++ ys) = workBinderCount0 xs + workBinderCount0 ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => dsimp only [List.cons_append, workBinderCount0]; rw [ih, Nat.add_assoc]

theorem workMaxJumpArity0_append (xs ys : List TFlat0) :
    workMaxJumpArity0 (xs ++ ys) = max (workMaxJumpArity0 xs) (workMaxJumpArity0 ys) := by
  induction xs with
  | nil => dsimp only [List.nil_append, workMaxJumpArity0]; simp only [Nat.zero_max]
  | cons x xs ih =>
    dsimp only [List.cons_append, workMaxJumpArity0]
    rw [ih, Nat.max_assoc]

theorem workMaxJumpArity0_map_snd (bs : List (List Ty0 × TFlat0)) :
    workMaxJumpArity0 (bs.map Prod.snd) = blocksMaxJumpArity0 bs := by
  induction bs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨_, b⟩
    rw [List.map_cons]
    dsimp only [workMaxJumpArity0, blocksMaxJumpArity0]
    rw [ih]

theorem workArgCount0_append (xs ys : List TFlat0) :
    workArgCount0 (xs ++ ys) = workArgCount0 xs + workArgCount0 ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => dsimp only [List.cons_append, workArgCount0]; rw [ih, Nat.add_assoc]

/-- Decidable `UInt32` overflow-safety bounds for variables, slots, scopes, labels, and uses. -/
@[expose] def TFlatFn0.boundsFitU32 (fn : TFlatFn0) : Bool :=
  decide (fn.as.length + binderCount0 fn.body + maxJumpArity0 fn.body + 1 < 2 ^ 31) &&
  decide (nodeCount0 fn.body < 2 ^ 30) &&
  decide (argCount0 fn.body < 2 ^ 31)

/-- Full decidable precondition bundle on one `TFlatFn0` (Bug B + `UInt32` bounds). -/
@[expose] def TFlatFn0.okGuardsFull (fn : TFlatFn0) : Bool :=
  fn.okGuards && fn.sigLensFitU32 && fn.boundsFitU32

/-- Full decidable precondition bundle on a `TFlatModule0`. -/
@[expose] def TFlatModule0.okGuardsFull (mod : TFlatModule0) : Bool :=
  decide (mod.fns.length < 2 ^ 32) &&
  mod.fns.all TFlatFn0.okGuardsFull &&
  mod.externs.all (fun ex => listLenFitsU32 ex.as && listLenFitsU32 ex.rs)

theorem TFlatFn0.okGuardsFull_okGuards {fn : TFlatFn0} (h : fn.okGuardsFull = true) :
    fn.okGuards = true := by
  simp only [TFlatFn0.okGuardsFull, Bool.and_eq_true] at h; exact h.1.1

theorem TFlatFn0.okGuardsFull_noNegBool {fn : TFlatFn0} (h : fn.okGuardsFull = true) :
    fn.body.noNegBool = true :=
  fn.okGuardsFull_okGuards h

theorem TFlatFn0.okGuardsFull_sigLensFitU32 {fn : TFlatFn0} (h : fn.okGuardsFull = true) :
    fn.sigLensFitU32 = true := by
  simp only [TFlatFn0.okGuardsFull, Bool.and_eq_true] at h; exact h.1.2

theorem TFlatFn0.okGuardsFull_boundsFitU32 {fn : TFlatFn0} (h : fn.okGuardsFull = true) :
    fn.boundsFitU32 = true := by
  simp only [TFlatFn0.okGuardsFull, Bool.and_eq_true] at h; exact h.2

theorem TFlatModule0.okGuardsFull_sigLensFitU32 {mod : TFlatModule0}
    (h : mod.okGuardsFull = true) : mod.sigLensFitU32 = true := by
  simp only [TFlatModule0.okGuardsFull, TFlatModule0.sigLensFitU32, Bool.and_eq_true,
    List.all_eq_true] at h ⊢
  exact ⟨fun fn hf => TFlatFn0.okGuardsFull_sigLensFitU32 (h.1.2 fn hf), h.2⟩

theorem TFlatModule0.okGuardsFull_fns_length {mod : TFlatModule0}
    (h : mod.okGuardsFull = true) : mod.fns.length < 2 ^ 32 := by
  simp only [TFlatModule0.okGuardsFull, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem u32_ext_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_toNat_ofNat (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := by
  rw [← UInt32.toNat_toBitVec]
  exact BitVec.toNat_ofNat n 32

theorem u32_sub1_toNat {x : UInt32} (hx : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  refine UInt32.toNat_sub_of_le x 1 ?_
  exact UInt32.le_iff_toNat_le.mpr (by rw [UInt32.toNat_one]; exact hx)

theorem u32_add1_toNat {x : UInt32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt hx]

private theorem u32_sub1_eq_of_succ4 {x : UInt32} {m : Nat} (h : x.toNat = m + 1) :
    (x - 1).toNat = m := by
  rw [u32_sub1_toNat (h ▸ Nat.zero_lt_succ m), h]; exact Nat.add_sub_cancel m 1

private theorem u32_add_ofNat_lt4 {a : UInt32} {m : Nat} (h : a.toNat + m < 2 ^ 32) :
    (a + UInt32.ofNat m).toNat = a.toNat + m := by
  rw [UInt32.toNat_add, u32_toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h), Nat.mod_eq_of_lt h]

theorem u32_add_zero (a : UInt32) : a + UInt32.ofNat 0 = a := by
  apply u32_ext_toNat
  rw [UInt32.toNat_add, u32_toNat_ofNat]
  simp [Nat.mod_eq_of_lt (UInt32.toNat_lt a)]

private theorem u32_succ_add_ofNat (nxt : UInt32) (k : Nat) :
    (nxt + 1) + UInt32.ofNat k = nxt + UInt32.ofNat (k + 1) := by
  apply u32_ext_toNat
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_one,
    u32_toNat_ofNat, u32_toNat_ofNat, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc,
    Nat.add_comm 1 k, Nat.add_mod_mod]

theorem u32_eq_add_of_toNat {a b : UInt32} {m : Nat} (h : b.toNat = a.toNat + m)
    (hlt : a.toNat + m < 2 ^ 32) : b = a + UInt32.ofNat m := by
  apply u32_ext_toNat
  rw [h, UInt32.toNat_add, u32_toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt), Nat.mod_eq_of_lt hlt]

theorem argLenU0_eq_of_lt {xs : List Arg0} (hlt : xs.length < 2 ^ 32) :
    (argLenU0 xs 0).toNat = xs.length := by
  have aux : ∀ (ys : List Arg0) (acc : UInt32),
      (argLenU0 ys acc).toNat = (acc.toNat + ys.length) % 2 ^ 32 := by
    intro ys
    induction ys with
    | nil =>
      intro acc
      dsimp only [argLenU0, List.length_nil]
      rw [Nat.add_zero, Nat.mod_eq_of_lt (UInt32.toNat_lt acc)]
    | cons _ rest ih =>
      intro acc; dsimp only [argLenU0, List.length_cons]
      rw [ih, UInt32.toNat_add, UInt32.toNat_one]; simp [Nat.add_assoc, Nat.add_comm 1]
  rw [aux xs 0, UInt32.toNat_zero, Nat.zero_add, Nat.mod_eq_of_lt hlt]

theorem listGetU32_eq_listGetD : ∀ (xs : List UInt32) (i : UInt32),
    listGetU32 xs i = xs.getD i.toNat 0
  | [], _ => rfl
  | x :: rest, i => by
    dsimp only [listGetU32]
    by_cases hi : i = 0
    · subst hi; simp [List.getD]
    · have hnz : i.toNat ≠ 0 := fun hz => hi (by
        calc i = UInt32.ofNat i.toNat := UInt32.ofNat_toNat.symm
          _ = UInt32.ofNat 0 := by rw [hz]
          _ = 0 := rfl)
      have hpos : 0 < i.toNat := Nat.pos_of_ne_zero hnz
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnz
      simp only [hi, ↓reduceIte, hm, List.getD_cons_succ]
      rw [listGetU32_eq_listGetD rest (i - 1), u32_sub1_toNat hpos, hm, Nat.succ_sub_one]

private theorem u32_ofNat_succ_add (x : UInt32) (k : Nat) :
    UInt32.ofNat ((x + 1).toNat + k) = UInt32.ofNat (x.toNat + (k + 1)) := by
  apply u32_ext_toNat
  rw [u32_toNat_ofNat, u32_toNat_ofNat, UInt32.toNat_add, UInt32.toNat_one,
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-! ## 2. Worklist Splitting & Directive Prepend Decomposition -/

/-- Nat-fueled structural version of `preRunAux0` (avoids WF `.eq_def` bloat). -/
@[expose] def preRunAuxNat0 : Nat → UInt32 → PreSt0 → List PreItem0 → UInt32 × PreSt0
  | 0, nextSc, st, _ => (nextSc, st)
  | _, nextSc, st, [] => (nextSc, st)
  | m + 1, nextSc, st, cur :: rest =>
    let st1 := preNoteNode0 cur.scope cur.venv cur.node st
    let out := preStepPush0 cur st1 nextSc rest
    preRunAuxNat0 m out.nextScope out.st out.work

/-- Auxiliary `PrePass0` worklist runner also returning final `nextScope`. -/
@[expose] def preRunAux0 (fuel nextSc : UInt32) (st : PreSt0)
    (work : List PreItem0) : UInt32 × PreSt0 :=
  preRunAuxNat0 fuel.toNat nextSc st work

/-- Nat-fueled structural version of `regaRunAux0` (avoids WF `.eq_def` bloat). -/
@[expose] def regaRunAuxNat0 : Nat → Array Nat → RegaSt0 → CtrlSt0 → List RegaTask0 →
    RegaSt0 × CtrlSt0
  | 0, _, st, ctrl, _ => (st, ctrl)
  | _, _, st, ctrl, [] => (st, ctrl)
  | m + 1, esc, st, ctrl, cur :: rest =>
    let st0 := regaPrependLbl0 cur st ctrl
    let ls := regaStep0 esc cur st0 ctrl rest
    regaRunAuxNat0 m esc ls.st ls.ctrl ls.work

/-- Auxiliary `Rega0` worklist runner also returning final `CtrlSt0`. -/
@[expose] def regaRunAux0 (fuel : UInt32) (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0)
    (work : List RegaTask0) : RegaSt0 × CtrlSt0 :=
  regaRunAuxNat0 fuel.toNat esc st ctrl work

theorem regaRunAux0_zero (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0)
    (work : List RegaTask0) :
    regaRunAux0 0 esc st ctrl work = (st, ctrl) := rfl

theorem preRunAux0_nil (fuel nextSc : UInt32) (st : PreSt0) :
    preRunAux0 fuel nextSc st [] = (nextSc, st) := by
  dsimp only [preRunAux0]; cases fuel.toNat <;> rfl

theorem regaRunAux0_nil (fuel : UInt32) (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0) :
    regaRunAux0 fuel esc st ctrl [] = (st, ctrl) := by
  dsimp only [regaRunAux0]; cases fuel.toNat <;> rfl

theorem preRunAux0_succ {fuel : UInt32} (hf : fuel ≠ 0) (nextSc : UInt32) (st : PreSt0)
    (cur : PreItem0) (rest : List PreItem0) :
    preRunAux0 fuel nextSc st (cur :: rest) =
      preRunAux0 (fuel - 1)
        (preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).nextScope
        (preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).st
        (preStepPush0 cur (preNoteNode0 cur.scope cur.venv cur.node st) nextSc rest).work := by
  have hpos : 0 < fuel.toNat :=
    (Nat.eq_zero_or_pos fuel.toNat).elim (fun hz => absurd (u32_ext_toNat hz) hf) id
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  dsimp only [preRunAux0]; rw [hm, u32_sub1_eq_of_succ4 hm]; rfl

theorem regaRunAux0_succ {fuel : UInt32} (hf : fuel ≠ 0) (esc : Array Nat) (st : RegaSt0)
    (ctrl : CtrlSt0) (cur : RegaTask0) (rest : List RegaTask0) :
    regaRunAux0 fuel esc st ctrl (cur :: rest) =
      regaRunAux0 (fuel - 1) esc
        (regaStep0 esc cur (regaPrependLbl0 cur st ctrl) ctrl rest).st
        (regaStep0 esc cur (regaPrependLbl0 cur st ctrl) ctrl rest).ctrl
        (regaStep0 esc cur (regaPrependLbl0 cur st ctrl) ctrl rest).work := by
  have hpos : 0 < fuel.toNat :=
    (Nat.eq_zero_or_pos fuel.toNat).elim (fun hz => absurd (u32_ext_toNat hz) hf) id
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  dsimp only [regaRunAux0]; rw [hm, u32_sub1_eq_of_succ4 hm]; rfl

theorem preRunAux0_snd_eq_preWorkLoop0 (fuel nextSc : UInt32) (st : PreSt0)
    (work : List PreItem0) :
    (preRunAux0 fuel nextSc st work).2 = preWorkLoop0 fuel nextSc st work := by
  suffices h : ∀ (m : Nat) (fuel nextSc : UInt32) (st : PreSt0) (work : List PreItem0),
      fuel.toNat = m → (preRunAux0 fuel nextSc st work).2 = preWorkLoop0 fuel nextSc st work from
    h fuel.toNat fuel nextSc st work rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro fuel nextSc st work hfuel
    rw [preWorkLoop0.eq_def]
    by_cases hne : fuel = 0
    · subst hne; simp only [↓reduceDIte]; rfl
    · simp only [hne, ↓reduceDIte]
      cases work with
      | nil => rw [preRunAux0_nil]
      | cons cur rest =>
        rw [preRunAux0_succ hne]; dsimp only
        exact ih (fuel - 1).toNat (hfuel ▸ u32Sub1Lt0 fuel hne) (fuel - 1) _ _ _ rfl

theorem regaRunAux0_fst_eq_regaWorkLoop0 (fuel : UInt32) (esc : Array Nat) (st : RegaSt0)
    (ctrl : CtrlSt0) (work : List RegaTask0) :
    (regaRunAux0 fuel esc st ctrl work).1 = regaWorkLoop0 fuel esc st ctrl work := by
  suffices h : ∀ (m : Nat) (fuel : UInt32) (st : RegaSt0) (ctrl : CtrlSt0)
      (work : List RegaTask0),
      fuel.toNat = m → (regaRunAux0 fuel esc st ctrl work).1 = regaWorkLoop0 fuel esc st ctrl work
    from h fuel.toNat fuel st ctrl work rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro fuel st ctrl work hfuel
    rw [regaWorkLoop0.eq_def]
    by_cases hne : fuel = 0
    · subst hne; simp only [↓reduceDIte]; rfl
    · simp only [hne, ↓reduceDIte]
      cases work with
      | nil => rw [regaRunAux0_nil]
      | cons cur rest =>
        rw [regaRunAux0_succ hne]; dsimp only
        exact ih (fuel - 1).toNat (hfuel ▸ u32Sub1Lt0 fuel hne) (fuel - 1) _ _ _ rfl

theorem preWorkNodeCount0_children (cur : PreItem0) (st1 : PreSt0) (nextSc : UInt32)
    (rest : List PreItem0) :
    let out := preStepPush0 cur st1 nextSc rest
    workNodeCount0 (out.work.map PreItem0.node) + 1 =
      workNodeCount0 ((cur :: rest).map PreItem0.node) := by
  have hgrp_cnt : ∀ bs venv (st : PreSt0) (s : UInt32) (w : List PreItem0),
      workNodeCount0 ((prePushGroup0 bs venv (PreOut0.mk st s w)).work.map PreItem0.node) =
        blocksNodeCount0 bs + workNodeCount0 (w.map PreItem0.node) := by
    intro bs
    induction bs with
    | nil => intro _ _ _ _; exact (Nat.zero_add _).symm
    | cons p bs ih =>
      intro venv st s w; rcases p with ⟨pts, b⟩
      dsimp only [prePushGroup0, prePushOne0]
      rw [ih, List.map_cons]; dsimp only [workNodeCount0, blocksNodeCount0]
      exact (add_assoc_swap4 ..).symm
  have henq_cnt : ∀ (staged w : List PreItem0),
      workNodeCount0 ((preEnqueueGroup0 staged w).map PreItem0.node) =
        workNodeCount0 (staged.map PreItem0.node) + workNodeCount0 (w.map PreItem0.node) := by
    intro staged
    induction staged with
    | nil => intro w; exact (Nat.zero_add _).symm
    | cons item restS ih =>
      intro w; dsimp only [preEnqueueGroup0]
      rw [ih, List.map_cons, List.map_cons]; dsimp only [workNodeCount0]
      exact (add_assoc_swap4 ..).symm
  rcases cur with ⟨nd, venv, scope⟩
  dsimp only [preStepPush0]
  cases nd with
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt =>
    change workNodeCount0 (rest.map PreItem0.node) + 1 =
      1 + workNodeCount0 (rest.map PreItem0.node)
    exact Nat.add_comm _ 1
  | jnz _ t e =>
    dsimp only [isTerm0]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [preStepJnz0]
    rw [List.map_cons, List.map_cons, List.map_cons]
    dsimp only [workNodeCount0, nodeCount0]; exact add_1_grp4 ..
  | group bodies k =>
    dsimp only [isTerm0]; simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [preStepGroup0]
    rw [List.map_cons, List.map_cons]; dsimp only [workNodeCount0, nodeCount0]
    rw [henq_cnt, hgrp_cnt, List.map_nil]
    dsimp only [workNodeCount0]; rw [Nat.add_zero]
    exact add_1_grp4 ..
  | let1 _ _ k | let2Umulw64 _ _ k | load _ _ k | store _ _ _ k | call _ _ _ _ k =>
    change nodeCount0 k + workNodeCount0 (rest.map PreItem0.node) + 1 =
      1 + nodeCount0 k + workNodeCount0 (rest.map PreItem0.node)
    exact add_1_eq4 ..

private theorem preStepPush0_append (cur : PreItem0) (st1 : PreSt0) (nextSc : UInt32)
    (w₁ w₂ : List PreItem0) :
    preStepPush0 cur st1 nextSc (w₁ ++ w₂) =
      let out := preStepPush0 cur st1 nextSc w₁
      PreOut0.mk out.st out.nextScope (out.work ++ w₂) := by
  have henq : ∀ (staged w₁ w₂ : List PreItem0),
      preEnqueueGroup0 staged (w₁ ++ w₂) = preEnqueueGroup0 staged w₁ ++ w₂ := by
    intro staged
    induction staged with
    | nil => intro _ _; rfl
    | cons item restS ih =>
      intro w₁ w₂; dsimp only [preEnqueueGroup0]
      rw [← List.cons_append]; exact ih (item :: w₁) w₂
  rcases cur with ⟨nd, venv, scope⟩
  cases nd with
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt | jnz _ _ _
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ => rfl
  | group bodies k =>
    dsimp only [preStepPush0, isTerm0, preStepGroup0]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [henq]; rfl

theorem preRunAux0_split_and_fuel :
    ∀ (N : Nat) (fuel fuel₁ nextSc : UInt32) (st : PreSt0) (w₁ w₂ : List PreItem0),
      workNodeCount0 (w₁.map PreItem0.node) = N →
      N ≤ fuel.toNat → N ≤ fuel₁.toNat →
      preRunAux0 fuel nextSc st (w₁ ++ w₂) =
        let r1 := preRunAux0 fuel₁ nextSc st w₁
        preRunAux0 (UInt32.ofNat (fuel.toNat - N)) r1.1 r1.2 w₂ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel fuel₁ nextSc st w₁ w₂ hN hle hle₁
    cases w₁ with
    | nil =>
      subst hN; rw [List.map_nil]; dsimp only [workNodeCount0]
      rw [Nat.sub_zero, List.nil_append, preRunAux0_nil, UInt32.ofNat_toNat]
    | cons cur rest =>
      have hpos_N : 0 < N := hN ▸ Nat.add_pos_left (nodeCount0_pos cur.node) _
      have hf_pos : 0 < fuel.toNat := Nat.lt_of_lt_of_le hpos_N hle
      have hf₁_pos : 0 < fuel₁.toNat := Nat.lt_of_lt_of_le hpos_N hle₁
      have hf_ne : fuel ≠ 0 := u32_ne_zero_of_pos4 hf_pos
      have hf₁_ne : fuel₁ ≠ 0 := u32_ne_zero_of_pos4 hf₁_pos
      have hsub : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat hf_pos
      have hsub₁ : (fuel₁ - 1).toNat = fuel₁.toNat - 1 := u32_sub1_toNat hf₁_pos
      let st1 := preNoteNode0 cur.scope cur.venv cur.node st
      let out := preStepPush0 cur st1 nextSc rest
      have hcnt : workNodeCount0 (out.work.map PreItem0.node) + 1 = N :=
        (preWorkNodeCount0_children cur st1 nextSc rest).trans hN
      have hlt : workNodeCount0 (out.work.map PreItem0.node) < N :=
        hcnt ▸ Nat.lt_succ_self _
      have h_ih := ih (workNodeCount0 (out.work.map PreItem0.node)) hlt (fuel - 1) (fuel₁ - 1)
        out.nextScope out.st out.work w₂ rfl
        (hsub ▸ le_sub1_of_add1_le4 (hcnt.symm ▸ hle))
        (hsub₁ ▸ le_sub1_of_add1_le4 (hcnt.symm ▸ hle₁))
      have h1 : preRunAux0 fuel nextSc st ((cur :: rest) ++ w₂) =
          preRunAux0 (fuel - 1) out.nextScope out.st (out.work ++ w₂) := by
        rw [List.cons_append, preRunAux0_succ hf_ne, preStepPush0_append cur st1 nextSc rest w₂]
      have h2 : preRunAux0 fuel₁ nextSc st (cur :: rest) =
          preRunAux0 (fuel₁ - 1) out.nextScope out.st out.work :=
        preRunAux0_succ hf₁_ne nextSc st cur rest
      rw [h1, h_ih, ← h2]
      congr 1
      rw [hsub, add_sub1_eq4, hcnt]

theorem preRunAux0_fuel_indep {f₁ f₂ nextSc : UInt32} {st : PreSt0} {w : List PreItem0}
    (hf₁ : workNodeCount0 (w.map PreItem0.node) ≤ f₁.toNat)
    (hf₂ : workNodeCount0 (w.map PreItem0.node) ≤ f₂.toNat) :
    preRunAux0 f₁ nextSc st w = preRunAux0 f₂ nextSc st w := by
  have h1 := preRunAux0_split_and_fuel (workNodeCount0 (w.map PreItem0.node)) f₁ f₂ nextSc st w []
    rfl hf₁ hf₂
  rw [List.append_nil] at h1
  rw [h1, preRunAux0_nil]

private theorem regaEnqueueGroup0_append (metas : List GroupMeta0) (lenv' free : List UInt32)
    (nxt : UInt32) (w₁ w₂ : List RegaTask0) :
    regaEnqueueGroup0 metas lenv' free nxt (w₁ ++ w₂) =
      regaEnqueueGroup0 metas lenv' free nxt w₁ ++ w₂ := by
  induction metas generalizing w₁ with
  | nil => rfl
  | cons gm rest ih =>
    dsimp only [regaEnqueueGroup0]
    have h := ih (RegaTask0.mk gm.lbl gm.body gm.venv lenv' free nxt :: w₁)
    simpa only [List.cons_append] using h

private theorem regaStep0_append (esc : Array Nat) (cur : RegaTask0) (st0 : RegaSt0)
    (ctrl : CtrlSt0) (w₁ w₂ : List RegaTask0) :
    regaStep0 esc cur st0 ctrl (w₁ ++ w₂) =
      let ls := regaStep0 esc cur st0 ctrl w₁
      LoopStep0.mk ls.st ls.ctrl (ls.work ++ w₂) := by
  rcases cur with ⟨lbl, nd, venv, lenv, free, nextSlot⟩
  cases nd with
  | jnz _ _ _ | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _
  | call _ _ _ _ _ | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => rfl
  | group bodies k =>
    dsimp only [regaStep0, stepGroupFinish0, groupEnqCont0]
    rw [regaEnqueueGroup0_append]; rfl

theorem regaWorkNodeCount0_children (esc : Array Nat) (cur : RegaTask0) (st0 : RegaSt0)
    (ctrl : CtrlSt0) (rest : List RegaTask0) :
    let ls := regaStep0 esc cur st0 ctrl rest
    workNodeCount0 (ls.work.map RegaTask0.node) + 1 =
      workNodeCount0 ((cur :: rest).map RegaTask0.node) := by
  have hprep : ∀ bodies venv gp,
      workNodeCount0 ((regaPrepGroup0 bodies venv gp).metas.map GroupMeta0.body) =
        blocksNodeCount0 bodies + workNodeCount0 (gp.metas.map GroupMeta0.body) := by
    intro bodies
    induction bodies with
    | nil => intro _ _; exact (Nat.zero_add _).symm
    | cons p restB ih =>
      intro venv gp; rcases p with ⟨pts, b⟩
      dsimp only [regaPrepGroup0, prepOneBlock0, prepFinishBlock0]
      rw [ih, List.map_cons]; dsimp only [workNodeCount0, blocksNodeCount0]
      exact (add_assoc_swap4 ..).symm
  have heq : ∀ metas lenv' free nxt w,
      workNodeCount0 ((regaEnqueueGroup0 metas lenv' free nxt w).map RegaTask0.node) =
        workNodeCount0 (metas.map GroupMeta0.body) + workNodeCount0 (w.map RegaTask0.node) := by
    intro metas
    induction metas with
    | nil => intro _ _ _ _; exact (Nat.zero_add _).symm
    | cons gm restM ih =>
      intro lenv' free nxt w; dsimp only [regaEnqueueGroup0]
      rw [ih, List.map_cons, List.map_cons]; dsimp only [workNodeCount0]
      exact (add_assoc_swap4 ..).symm
  rcases cur with ⟨lbl, nd, venv, lenv, free, nextSlot⟩
  cases nd with
  | jnz c t e =>
    dsimp only [regaStep0, stepJnzPush0]
    rw [List.map_cons, List.map_cons, List.map_cons]
    dsimp only [workNodeCount0, nodeCount0]; exact add_1_grp4 ..
  | group bodies k =>
    dsimp only [regaStep0, stepGroupFinish0, groupEnqCont0, stepGroupPrep0]
    rw [List.map_cons, List.map_cons]; dsimp only [workNodeCount0, nodeCount0]
    rw [heq, hprep, List.map_nil]; dsimp only [workNodeCount0]; rw [Nat.add_zero]
    exact add_1_grp4 ..
  | let1 _ _ k | let2Umulw64 _ _ k | load _ _ k | store _ _ _ k | call _ _ _ _ k =>
    change nodeCount0 k + workNodeCount0 (rest.map RegaTask0.node) + 1 =
      1 + nodeCount0 k + workNodeCount0 (rest.map RegaTask0.node)
    exact add_1_eq4 ..
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt =>
    change workNodeCount0 (rest.map RegaTask0.node) + 1 =
      1 + workNodeCount0 (rest.map RegaTask0.node)
    exact Nat.add_comm _ 1

theorem regaRunAux0_split_and_fuel :
    ∀ (N : Nat) (fuel fuel₁ : UInt32) (esc : Array Nat) (st : RegaSt0) (ctrl : CtrlSt0)
      (w₁ w₂ : List RegaTask0),
      workNodeCount0 (w₁.map RegaTask0.node) = N →
      N ≤ fuel.toNat → N ≤ fuel₁.toNat →
      regaRunAux0 fuel esc st ctrl (w₁ ++ w₂) =
        let r1 := regaRunAux0 fuel₁ esc st ctrl w₁
        regaRunAux0 (UInt32.ofNat (fuel.toNat - N)) esc r1.1 r1.2 w₂ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro fuel fuel₁ esc st ctrl w₁ w₂ hN hle hle₁
    cases w₁ with
    | nil =>
      subst hN; rw [List.map_nil]; dsimp only [workNodeCount0]
      rw [Nat.sub_zero, List.nil_append, regaRunAux0_nil, UInt32.ofNat_toNat]
    | cons cur rest =>
      have hpos_N : 0 < N := hN ▸ Nat.add_pos_left (nodeCount0_pos cur.node) _
      have hf_pos : 0 < fuel.toNat := Nat.lt_of_lt_of_le hpos_N hle
      have hf₁_pos : 0 < fuel₁.toNat := Nat.lt_of_lt_of_le hpos_N hle₁
      have hf_ne : fuel ≠ 0 := u32_ne_zero_of_pos4 hf_pos
      have hf₁_ne : fuel₁ ≠ 0 := u32_ne_zero_of_pos4 hf₁_pos
      have hsub : (fuel - 1).toNat = fuel.toNat - 1 := u32_sub1_toNat hf_pos
      have hsub₁ : (fuel₁ - 1).toNat = fuel₁.toNat - 1 := u32_sub1_toNat hf₁_pos
      let st0 := regaPrependLbl0 cur st ctrl
      let ls := regaStep0 esc cur st0 ctrl rest
      have hcnt : workNodeCount0 (ls.work.map RegaTask0.node) + 1 = N :=
        (regaWorkNodeCount0_children esc cur st0 ctrl rest).trans hN
      have hlt : workNodeCount0 (ls.work.map RegaTask0.node) < N :=
        hcnt ▸ Nat.lt_succ_self _
      have h_ih := ih (workNodeCount0 (ls.work.map RegaTask0.node)) hlt (fuel - 1) (fuel₁ - 1)
        esc ls.st ls.ctrl ls.work w₂ rfl
        (hsub ▸ le_sub1_of_add1_le4 (hcnt.symm ▸ hle))
        (hsub₁ ▸ le_sub1_of_add1_le4 (hcnt.symm ▸ hle₁))
      have h1 : regaRunAux0 fuel esc st ctrl ((cur :: rest) ++ w₂) =
          regaRunAux0 (fuel - 1) esc ls.st ls.ctrl (ls.work ++ w₂) := by
        rw [List.cons_append, regaRunAux0_succ hf_ne, regaStep0_append esc cur st0 ctrl rest w₂]
      have h2 : regaRunAux0 fuel₁ esc st ctrl (cur :: rest) =
          regaRunAux0 (fuel₁ - 1) esc ls.st ls.ctrl ls.work :=
        regaRunAux0_succ hf₁_ne esc st ctrl cur rest
      rw [h1, h_ih, ← h2]
      congr 1
      rw [hsub, add_sub1_eq4, hcnt]

theorem bindOneSlot0_revDirs (esc : Array Nat) (reg : Reg64) (st : RegaSt0)
    (free : List UInt32) (nxt : UInt32) :
    let bo := bindOneSlot0 esc reg st free nxt
    bo.st = { (bindOneSlot0 esc reg { st with revDirs := [] } free nxt).st with
      revDirs := (bindOneSlot0 esc reg { st with revDirs := [] } free nxt).st.revDirs ++
        st.revDirs } ∧
    ListNoSpZero0 (bindOneSlot0 esc reg { st with revDirs := [] } free nxt).st.revDirs ∧
    bo.free = (bindOneSlot0 esc reg { st with revDirs := [] } free nxt).free ∧
    bo.nxt = (bindOneSlot0 esc reg { st with revDirs := [] } free nxt).nxt ∧
    bo.vid = st.nextVid := by
  dsimp only [bindOneSlot0]
  by_cases hn : (decide (0 < arrGetU0 st.remUses st.nextVid) ||
      decide (0 < arrGetU0 esc st.nextVid)) = true
  · simp only [hn, ↓reduceIte]
    obtain ⟨h1, h2⟩ := emitSlotMem0_acc false reg (allocSlot0 free nxt st.maxSlots).slot st.revDirs
    exact ⟨by simp [h1], h2, trivial, trivial, trivial⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp, listNoSpZero0_nil, trivial, trivial, trivial⟩

private theorem bindRetsN0_zero (esc : Array Nat) (idx : UInt32) (bl : BindListOut0) :
    bindRetsN0 esc 0 idx bl = bl := by
  rw [bindRetsN0.eq_def]; simp

private theorem bindRetsN0_succ (esc : Array Nat) {rem idx : UInt32} (hr : rem ≠ 0)
    (bl : BindListOut0) :
    bindRetsN0 esc rem idx bl =
      let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
      bindRetsN0 esc (rem - 1) (idx + 1) ⟨bo.vid :: bl.venv, bo.st, bo.free, bo.nxt⟩ := by
  have h := bindRetsN0.eq_def esc rem idx bl
  simp only [hr, ↓reduceDIte] at h
  exact h

theorem bindRetsN0_revDirs (esc : Array Nat) :
    ∀ (n : Nat) (rem idx : UInt32) (bl : BindListOut0),
      rem.toNat = n →
      let b0 := bindRetsN0 esc rem idx { bl with st := { bl.st with revDirs := [] } }
      let b := bindRetsN0 esc rem idx bl
      b.venv = b0.venv ∧ b.free = b0.free ∧ b.nxt = b0.nxt ∧
      b.st = { b0.st with revDirs := b0.st.revDirs ++ bl.st.revDirs } ∧
      ListNoSpZero0 b0.st.revDirs := by
  intro n
  induction n with
  | zero =>
    intro rem idx bl hrem
    have hr0 : rem = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hrem)
    subst hr0
    dsimp only
    rw [bindRetsN0_zero, bindRetsN0_zero]
    refine ⟨rfl, rfl, rfl, ?_, listNoSpZero0_nil⟩
    cases bl.st; simp
  | succ m ih =>
    intro rem idx bl hrem
    have hpos : 0 < rem.toNat := hrem ▸ Nat.zero_lt_succ m
    have hrne : rem ≠ 0 := u32_ne_zero_of_pos4 hpos
    have hsub : (rem - 1).toNat = m := u32_sub1_eq_of_succ4 hrem
    dsimp only
    rw [bindRetsN0_succ esc hrne bl, bindRetsN0_succ esc hrne]
    let bo := bindOneSlot0 esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
    let bo0 := bindOneSlot0 esc (abiRegAt0 true idx) { bl.st with revDirs := [] } bl.free bl.nxt
    have h1 := bindOneSlot0_revDirs esc (abiRegAt0 true idx) bl.st bl.free bl.nxt
    dsimp only at h1
    have h0 := bindOneSlot0_revDirs esc (abiRegAt0 true idx)
      { bl.st with revDirs := [] } bl.free bl.nxt
    dsimp only at h0
    have hvid_eq : bo.vid = bo0.vid := h1.2.2.2.2.trans h0.2.2.2.2.symm
    let bl1 : BindListOut0 := ⟨bo.vid :: bl.venv, bo.st, bo.free, bo.nxt⟩
    let bl0' : BindListOut0 := ⟨bo0.vid :: bl.venv, bo0.st, bo0.free, bo0.nxt⟩
    have ih1 := ih (rem - 1) (idx + 1) bl1 hsub
    have ih0 := ih (rem - 1) (idx + 1) bl0' hsub
    dsimp only at ih1 ih0
    have hbl_eq : { bl1 with st := { bl1.st with revDirs := [] } } =
        { bl0' with st := { bl0'.st with revDirs := [] } } := by
      have hst_z : { bl1.st with revDirs := [] } = { bl0'.st with revDirs := [] } := by
        dsimp only [bl1, bl0']; rw [h1.1]
      dsimp only [bl1, bl0']
      rw [hvid_eq, h1.2.2.1, h1.2.2.2.1, hst_z]
    rw [hbl_eq] at ih1
    let bz := bindRetsN0 esc (rem - 1) (idx + 1)
      { bl0' with st := { bl0'.st with revDirs := [] } }
    change (bindRetsN0 esc (rem - 1) (idx + 1) bl1).venv =
        (bindRetsN0 esc (rem - 1) (idx + 1) bl0').venv ∧
      (bindRetsN0 esc (rem - 1) (idx + 1) bl1).free =
        (bindRetsN0 esc (rem - 1) (idx + 1) bl0').free ∧
      (bindRetsN0 esc (rem - 1) (idx + 1) bl1).nxt =
        (bindRetsN0 esc (rem - 1) (idx + 1) bl0').nxt ∧
      (bindRetsN0 esc (rem - 1) (idx + 1) bl1).st =
        { (bindRetsN0 esc (rem - 1) (idx + 1) bl0').st with
          revDirs := (bindRetsN0 esc (rem - 1) (idx + 1) bl0').st.revDirs ++ bl.st.revDirs } ∧
      ListNoSpZero0 (bindRetsN0 esc (rem - 1) (idx + 1) bl0').st.revDirs
    refine ⟨ih1.1.trans ih0.1.symm, ih1.2.1.trans ih0.2.1.symm,
      ih1.2.2.1.trans ih0.2.2.1.symm, ?_, ?_⟩
    · have hsr : bl1.st.revDirs = bo0.st.revDirs ++ bl.st.revDirs := by
        dsimp only [bl1]; rw [h1.1]
      rw [ih1.2.2.2.1, ih0.2.2.2.1, hsr]
      change { bz.st with revDirs := bz.st.revDirs ++ (bo0.st.revDirs ++ bl.st.revDirs) } =
        { ({ bz.st with revDirs := bz.st.revDirs ++ bo0.st.revDirs } : RegaSt0) with
          revDirs := (bz.st.revDirs ++ bo0.st.revDirs) ++ bl.st.revDirs }
      cases bz.st; simp [List.append_assoc]
    · rw [ih0.2.2.2.1]
      exact listNoSpZero0_append ih0.2.2.2.2 h0.2.1

theorem emitJump0_revDirs (j : UInt32) (args : List Arg0) (task : RegaTask0) (st : RegaSt0)
    (ctrl : CtrlSt0) :
    let st' := emitJump0 j args task st ctrl
    let st0 := emitJump0 j args task { st with revDirs := [] } ctrl
    st' = { st0 with revDirs := st0.revDirs ++ st.revDirs } ∧ ListNoSpZero0 st0.revDirs := by
  dsimp only [emitJump0]
  cases args with
  | nil =>
    exact ⟨rfl, listNoSpZero0_cons (by intro h; cases h) listNoSpZero0_nil⟩
  | cons a rest =>
    cases rest with
    | nil =>
      dsimp only [emitJumpOne0]
      obtain ⟨h1, h2⟩ := emitJumpOneDir0_acc (arrGetLL0 ctrl.lblSlots (listGetU32 task.lenv j))
        a task.venv st.vslot st.revDirs
      exact ⟨by simp [h1], listNoSpZero0_cons (by intro h; cases h) h2⟩
    | cons head tail =>
      dsimp only [emitJumpMulti0]
      obtain ⟨hs1, hs2⟩ := jumpStageLoop0_acc (a :: head :: tail) task.nextSlot task.venv
        st.vslot st.revDirs
      obtain ⟨hc1, hc2⟩ := jumpCopyLoop0_acc (arrGetLL0 ctrl.lblSlots (listGetU32 task.lenv j))
        task.nextSlot (jumpStageLoop0 (a :: head :: tail) task.nextSlot task.venv st.vslot
          st.revDirs)
      obtain ⟨hc0, _⟩ := jumpCopyLoop0_acc (arrGetLL0 ctrl.lblSlots (listGetU32 task.lenv j))
        task.nextSlot (jumpStageLoop0 (a :: head :: tail) task.nextSlot task.venv st.vslot [])
      have hcomb : jumpCopyLoop0 (arrGetLL0 ctrl.lblSlots (listGetU32 task.lenv j)) task.nextSlot
          (jumpStageLoop0 (a :: head :: tail) task.nextSlot task.venv st.vslot st.revDirs) =
          jumpCopyLoop0 (arrGetLL0 ctrl.lblSlots (listGetU32 task.lenv j)) task.nextSlot
            (jumpStageLoop0 (a :: head :: tail) task.nextSlot task.venv st.vslot []) ++
            st.revDirs := by
        rw [hc1, hs1, hc0, List.append_assoc]
      refine ⟨by rw [hcomb]; rfl,
        listNoSpZero0_cons (by intro h; cases h) (by rw [hc0]; exact listNoSpZero0_append hc2 hs2)⟩

private theorem stepLinear0_revDirs_append (esc : Array Nat) (task : RegaTask0) (p0 : RegaSt0)
    (d : List Dir0) (ctrl : CtrlSt0) (rest : List RegaTask0) :
    let ls0 := stepLinear0 esc task p0 ctrl rest
    let ls := stepLinear0 esc task { p0 with revDirs := p0.revDirs ++ d } ctrl rest
    ls.work = ls0.work ∧ ls.ctrl = ls0.ctrl ∧
    ls.st = { ls0.st with revDirs := ls0.st.revDirs ++ d } := by
  dsimp only [stepLinear0, stepLinBindPush0, linBindPush0]
  obtain ⟨hl1, _⟩ := emitLinNode0_acc task { p0 with revDirs := p0.revDirs ++ d }
  obtain ⟨hl0, _⟩ := emitLinNode0_acc task p0
  have hl : emitLinNode0 task { p0 with revDirs := p0.revDirs ++ d } =
      emitLinNode0 task p0 ++ d := by
    rw [hl1, hl0]
    change emitLinNode0 task { p0 with revDirs := [] } ++ (p0.revDirs ++ d) =
      (emitLinNode0 task { p0 with revDirs := [] } ++ p0.revDirs) ++ d
    simp only [List.append_assoc]
  let rr := relNodeArgs0 esc p0.vslot task.venv task.node
    (RelRes0.mk p0.remUses task.freeSlots)
  have hbr := bindRetsN0_revDirs esc (linCnt0 task.node).toNat (linCnt0 task.node) 0
    ⟨task.venv, { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 },
      rr.free, task.nextSlot⟩ rfl
  have hbr_s := bindRetsN0_revDirs esc (linCnt0 task.node).toNat (linCnt0 task.node) 0
    ⟨task.venv, { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 ++ d },
      rr.free, task.nextSlot⟩ rfl
  dsimp only [relAndUpdateSt0] at *
  rw [hl]
  let bz := { p0 with remUses := rr.remUses, revDirs := [] }
  let stA : RegaSt0 := { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 ++ d }
  let stB : RegaSt0 := { p0 with remUses := rr.remUses, revDirs := emitLinNode0 task p0 }
  refine ⟨?_, rfl, ?_⟩
  · have hbz_eq : { stA with revDirs := [] } = bz := rfl
    have hbz_eq0 : { stB with revDirs := [] } = bz := rfl
    rw [hbr_s.1, hbr_s.2.1, hbr_s.2.2.1, hbz_eq, ← hbz_eq0, ← hbr.1, ← hbr.2.1, ← hbr.2.2.1]
  · have hbz_eq : { stA with revDirs := [] } = bz := rfl
    rw [hbr_s.2.2.2.1, hbr.2.2.2.1, hbz_eq]
    dsimp only
    simp only [List.append_assoc]

private theorem regaStep0_revDirs_append (esc : Array Nat) (cur : RegaTask0) (st : RegaSt0)
    (ctrl : CtrlSt0) (rest : List RegaTask0) :
    let st0 := regaPrependLbl0 cur { st with revDirs := [] } ctrl
    let ls0 := regaStep0 esc cur st0 ctrl rest
    let ls := regaStep0 esc cur (regaPrependLbl0 cur st ctrl) ctrl rest
    ls.work = ls0.work ∧ ls.ctrl = ls0.ctrl ∧
    ls.st = { ls0.st with revDirs := ls0.st.revDirs ++ st.revDirs } := by
  have hpre : ∀ s : RegaSt0,
      regaPrependLbl0 cur s ctrl =
        { (regaPrependLbl0 cur { s with revDirs := [] } ctrl) with
          revDirs :=
            (regaPrependLbl0 cur { s with revDirs := [] } ctrl).revDirs ++ s.revDirs } := by
    intro s; dsimp only [regaPrependLbl0]
    by_cases h0 : cur.lblId = 0 <;>
      simp only [h0, ↓reduceIte, List.nil_append, List.singleton_append]
  rw [hpre st]
  let p0 := regaPrependLbl0 cur { st with revDirs := [] } ctrl
  rcases cur with ⟨lbl, nd, venv, lenv, free, nextSlot⟩
  dsimp only [regaStep0]
  cases nd with
  | jnz c t e =>
    dsimp only [stepJnzPush0, jnzBuildSt0, jnzWrapRes0]
    obtain ⟨hj1, _⟩ := jnzPrep0_revDirs esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
      { p0 with revDirs := p0.revDirs ++ st.revDirs } ctrl
    obtain ⟨hj0, _⟩ := jnzPrep0_revDirs esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
      p0 ctrl
    have hj : (jnzPrep0 esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
        { p0 with revDirs := p0.revDirs ++ st.revDirs } ctrl).2 =
        (jnzPrep0 esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩ p0 ctrl).2 ++ st.revDirs := by
      rw [hj1, hj0]
      change (jnzPrep0 esc c ⟨lbl, .jnz c t e, venv, lenv, free, nextSlot⟩
          { p0 with revDirs := [] } ctrl).2 ++ (p0.revDirs ++ st.revDirs) = _
      simp only [List.append_assoc]
    rw [hj]
    exact ⟨rfl, rfl, rfl⟩
  | group bodies k =>
    have hp : ∀ bs venv' (gp : GroupPrepOut0) d,
        regaPrepGroup0 bs venv' { gp with st := { gp.st with revDirs := gp.st.revDirs ++ d } } =
        let r := regaPrepGroup0 bs venv' gp
        { r with st := { r.st with revDirs := r.st.revDirs ++ d } } := by
      intro bs
      induction bs with
      | nil => intro _ _ _; rfl
      | cons p bs ih =>
        intro venv' gp d; rcases p with ⟨pts, b⟩
        have hbb : ∀ ts v (s0 : RegaSt0) f n d',
            bindBlockParams0 ts v { s0 with revDirs := s0.revDirs ++ d' } f n =
              let bb := bindBlockParams0 ts v s0 f n
              { bb with st := { bb.st with revDirs := bb.st.revDirs ++ d' } } := by
          intro ts
          induction ts with
          | nil => intro _ _ _ _ _; rfl
          | cons _ _ ihb =>
            intro v s0 f n d'
            dsimp only [bindBlockParams0, bindOneBlockSlot0]
            let s1 : RegaSt0 :=
              { s0 with
                nextVid := s0.nextVid + 1
                maxSlots := (allocSlot0 f n s0.maxSlots).maxSlots
                vslot := s0.vslot.push (allocSlot0 f n s0.maxSlots).slot.toNat }
            exact ihb (s0.nextVid :: v) s1
              (allocSlot0 f n s0.maxSlots).free (allocSlot0 f n s0.maxSlots).nxt d'
        dsimp only [regaPrepGroup0, prepOneBlock0, prepOneBind0, prepFinishBlock0, prepUpdCtrl0]
        rw [hbb]
        let bb := bindBlockParams0 pts venv' gp.st gp.free gp.nxt
        let slots := slotsOfVids0 (tyLenU0 pts 0) bb.venv bb.st.vslot []
        let ctrl1 : CtrlSt0 :=
          CtrlSt0.mk gp.ctrl.fnIdx (gp.ctrl.nextLbl + 1) (gp.ctrl.lblSlots.push slots)
        let gm1 : GroupMeta0 := GroupMeta0.mk gp.ctrl.nextLbl b bb.venv
        let gp1 : GroupPrepOut0 :=
          GroupPrepOut0.mk (gp.ctrl.nextLbl :: gp.lenv) bb.st ctrl1 bb.free bb.nxt
            (gm1 :: gp.metas)
        exact ih venv' gp1 d
    dsimp only [stepGroupFinish0, stepGroupPrep0, groupEnqCont0]
    have hp' := hp bodies venv ⟨lenv, p0, ctrl, free, nextSlot, []⟩ st.revDirs
    dsimp only at hp'
    rw [hp']
    exact ⟨rfl, rfl, rfl⟩
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ | store _ _ _ _ | call _ _ _ _ _ =>
    exact stepLinear0_revDirs_append esc ⟨lbl, _, venv, lenv, free, nextSlot⟩
      p0 st.revDirs ctrl rest
  | tailCall _ as args | exit _ as args =>
    dsimp only [regaStepCtrl0, stepTail0]
    obtain ⟨hla1, _⟩ := loadRegArgs0_acc ⟨false, true, venv, p0.vslot⟩ as args 0
      (p0.revDirs ++ st.revDirs)
    obtain ⟨hla0, _⟩ := loadRegArgs0_acc ⟨false, true, venv, p0.vslot⟩ as args 0 p0.revDirs
    have hla : loadRegArgs0 ⟨false, true, venv, p0.vslot⟩ as args 0 (p0.revDirs ++ st.revDirs) =
        loadRegArgs0 ⟨false, true, venv, p0.vslot⟩ as args 0 p0.revDirs ++ st.revDirs := by
      rw [hla1, hla0, List.append_assoc]
    rw [hla]; exact ⟨rfl, rfl, rfl⟩
  | jump j args =>
    dsimp only [regaStepCtrl0]
    obtain ⟨hj1, _⟩ := emitJump0_revDirs j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
      { p0 with revDirs := p0.revDirs ++ st.revDirs } ctrl
    obtain ⟨hj0, _⟩ := emitJump0_revDirs j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
      p0 ctrl
    have hj : emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
          { p0 with revDirs := p0.revDirs ++ st.revDirs } ctrl =
        { emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩ p0 ctrl with
          revDirs := (emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩ p0
            ctrl).revDirs ++ st.revDirs } := by
      rw [hj1, hj0]
      cases emitJump0 j args ⟨lbl, .jump j args, venv, lenv, free, nextSlot⟩
        { p0 with revDirs := [] } ctrl
      simp only [List.append_assoc]
    rw [hj]; exact ⟨rfl, rfl, rfl⟩
  | ret vs =>
    dsimp only [regaStepCtrl0, stepRet0]
    obtain ⟨hla1, _⟩ := loadRegArgs0_acc ⟨true, false, venv, p0.vslot⟩ [] vs 0
      (p0.revDirs ++ st.revDirs)
    obtain ⟨hla0, _⟩ := loadRegArgs0_acc ⟨true, false, venv, p0.vslot⟩ [] vs 0 p0.revDirs
    have hla : loadRegArgs0 ⟨true, false, venv, p0.vslot⟩ [] vs 0
        (p0.revDirs ++ st.revDirs) =
        loadRegArgs0 ⟨true, false, venv, p0.vslot⟩ [] vs 0 p0.revDirs ++ st.revDirs := by
      rw [hla1, hla0, List.append_assoc]
    rw [hla]; exact ⟨rfl, rfl, rfl⟩
  | hlt => dsimp only [regaStepCtrl0]; exact ⟨rfl, rfl, rfl⟩

theorem regaRunAux0_revDirs_append (fuel : UInt32) (esc : Array Nat) (st : RegaSt0)
    (ctrl : CtrlSt0) (work : List RegaTask0) :
    let r0 := regaRunAux0 fuel esc { st with revDirs := [] } ctrl work
    regaRunAux0 fuel esc st ctrl work =
      ({ r0.1 with revDirs := r0.1.revDirs ++ st.revDirs }, r0.2) := by
  suffices h : ∀ (m : Nat) (fuel : UInt32) (st : RegaSt0) (ctrl : CtrlSt0)
      (work : List RegaTask0),
      fuel.toNat = m →
      let r0 := regaRunAux0 fuel esc { st with revDirs := [] } ctrl work
      regaRunAux0 fuel esc st ctrl work =
        ({ r0.1 with revDirs := r0.1.revDirs ++ st.revDirs }, r0.2) from
    h fuel.toNat fuel st ctrl work rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro fuel st ctrl work hfuel
    by_cases hf0 : fuel = 0
    · subst hf0; cases st; simp only [regaRunAux0_zero, List.nil_append]
    · have hlt : (fuel - 1).toNat < m := hfuel ▸ u32Sub1Lt0 fuel hf0
      cases work with
      | nil => cases st; simp only [regaRunAux0_nil, List.nil_append]
      | cons cur rest =>
        have hdef1 := regaRunAux0_succ hf0 esc st ctrl cur rest
        have hdef0 := regaRunAux0_succ hf0 esc { st with revDirs := [] } ctrl cur rest
        have hstep := regaStep0_revDirs_append esc cur st ctrl rest
        dsimp only at hstep
        let st0 := regaPrependLbl0 cur { st with revDirs := [] } ctrl
        let ls0 := regaStep0 esc cur st0 ctrl rest
        have ih1 := ih (fuel - 1).toNat hlt (fuel - 1) ls0.st ls0.ctrl ls0.work rfl
        have ih2 := ih (fuel - 1).toNat hlt (fuel - 1)
          { ls0.st with revDirs := ls0.st.revDirs ++ st.revDirs } ls0.ctrl ls0.work rfl
        have hz : { RegaSt0.mk ls0.st.nextVid ls0.st.maxSlots ls0.st.vslot ls0.st.remUses
            (ls0.st.revDirs ++ st.revDirs) with revDirs := [] } =
            { ls0.st with revDirs := [] } := rfl
        dsimp only at ih1 ih2
        rw [hz] at ih2
        dsimp only
        rw [hdef1, hdef0, hstep.1, hstep.2.1, hstep.2.2, ih2, ih1]
        simp only [List.append_assoc]

theorem bindOneEntryArg0_acc (i : UInt32) (t : Ty0) (st : RegaSt0) :
    let st' := bindOneEntryArg0 i t st
    let st0 := bindOneEntryArg0 i t { st with revDirs := [] }
    st' = { st0 with revDirs := st0.revDirs ++ st.revDirs } ∧ ListNoSpZero0 st0.revDirs ∧
    st'.nextVid = st.nextVid + 1 ∧ st'.maxSlots = u32Max0 st.maxSlots (i + 1) ∧
    st'.vslot = st.vslot.push i.toNat ∧ st'.remUses = st.remUses := by
  dsimp only [bindOneEntryArg0]
  obtain ⟨hc1, hc2⟩ := emitCanon0_acc (tyWidth0 t) (abiRegAt0 false i) st.revDirs
  obtain ⟨hs1, hs2⟩ := emitSlotMem0_acc false (abiRegAt0 false i) i
    (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) st.revDirs)
  obtain ⟨hs0, _⟩ := emitSlotMem0_acc false (abiRegAt0 false i) i
    (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) [])
  have hrev : emitSlotMem0 false (abiRegAt0 false i) i
      (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) st.revDirs) =
      emitSlotMem0 false (abiRegAt0 false i) i
        (emitCanon0 (tyWidth0 t) (abiRegAt0 false i) []) ++ st.revDirs := by
    rw [hs1, hc1, hs0, List.append_assoc]
  exact ⟨by simp [hrev], hs0 ▸ listNoSpZero0_append hs2 hc2, rfl, rfl, rfl, rfl⟩

theorem bindEntryArgs0_acc :
    ∀ (ts : List Ty0) (i : UInt32) (venv : List UInt32) (st : RegaSt0),
      let bl := bindEntryArgs0 ts i venv st
      let bl0 := bindEntryArgs0 ts i venv { st with revDirs := [] }
      bl.venv = bl0.venv ∧ bl.free = [] ∧ bl0.free = [] ∧
      bl.nxt = UInt32.ofNat (i.toNat + ts.length) ∧
      bl.st = { bl0.st with revDirs := bl0.st.revDirs ++ st.revDirs } ∧
      ListNoSpZero0 bl0.st.revDirs ∧
      bl.st.nextVid = UInt32.ofNat (st.nextVid.toNat + ts.length) ∧
      bl.st.remUses = st.remUses ∧
      bl.st.vslot.size = st.vslot.size + ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro i venv st
    dsimp only [bindEntryArgs0, List.length_nil]
    simp [listNoSpZero0_nil, UInt32.ofNat_toNat]
  | cons t rest ih =>
    intro i venv st
    dsimp only [bindEntryArgs0]
    have h1 := bindOneEntryArg0_acc i t st
    let st10 := bindOneEntryArg0 i t { st with revDirs := [] }
    have ih1 := ih (i + 1) (st.nextVid :: venv)
      { st10 with revDirs := st10.revDirs ++ st.revDirs }
    have ih0 := ih (i + 1) (st.nextVid :: venv) st10
    have hst1 : bindOneEntryArg0 i t st =
        { st10 with revDirs := st10.revDirs ++ st.revDirs } := h1.1
    have hz : { RegaSt0.mk st10.nextVid st10.maxSlots st10.vslot st10.remUses
        (st10.revDirs ++ st.revDirs) with revDirs := [] } =
        { st10 with revDirs := [] } := rfl
    have hz0 : (bindOneEntryArg0 i t { st with revDirs := [] }).nextVid = st.nextVid + 1 := rfl
    rw [hst1]
    refine ⟨?_, ih1.2.1, ih0.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ih1.1, hz, ih0.1]
    · rw [ih1.2.2.2.1, u32_ofNat_succ_add]; rfl
    · rw [ih1.2.2.2.2.1, hz, ih0.2.2.2.2.1]
      cases (bindEntryArgs0 rest (i + 1) (st.nextVid :: venv)
        { st10 with revDirs := [] }).st
      simp [List.append_assoc]
    · rw [ih0.2.2.2.2.1]
      exact listNoSpZero0_append ih0.2.2.2.2.2.1 h1.2.1
    · rw [ih1.2.2.2.2.2.2.1, hz0, u32_ofNat_succ_add]; rfl
    · rw [ih1.2.2.2.2.2.2.2.1]; exact h1.2.2.2.2.2
    · rw [ih1.2.2.2.2.2.2.2.2]
      dsimp only [st10, bindOneEntryArg0]
      rw [Array.size_push]
      simp [List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-! ## 3. Arrays, `PrePass0` Invariants, & Exact Spine Occurrence Accounting -/

private theorem arrGetU0_eq (arr : Array Nat) (i : UInt32) :
    (arrGetU0 arr i).toNat = arr.getD i.toNat 0 % 2 ^ 32 := by
  dsimp only [arrGetU0]
  rw [u32_toNat_ofNat]

theorem arrGetU0_of_lt (arr : Array Nat) (i : UInt32)
    (hlt : arr.getD i.toNat 0 < 2 ^ 32) :
    (arrGetU0 arr i).toNat = arr.getD i.toNat 0 := by
  rw [arrGetU0_eq, Nat.mod_eq_of_lt hlt]

theorem arrSetU0_size (arr : Array Nat) (i v : UInt32) :
    (arrSetU0 arr i v).size = arr.size := by
  dsimp only [arrSetU0, Array.set!]
  exact Array.size_setIfInBounds

theorem arrSetU0_getD (arr : Array Nat) (i v : UInt32) (hi : i.toNat < arr.size)
    (j : Nat) :
    (arrSetU0 arr i v).getD j 0 = if j = i.toNat then v.toNat else arr.getD j 0 := by
  dsimp only [arrSetU0, Array.set!, Array.getD]
  by_cases hj : j < arr.size
  · have hlt : j < (arr.setIfInBounds i.toNat v.toNat).size := by
      rw [Array.size_setIfInBounds]; exact hj
    simp only [hj, hlt, ↓reduceDIte]
    change (arr.setIfInBounds i.toNat v.toNat)[j] = if j = i.toNat then v.toNat else arr[j]
    rw [Array.getElem_setIfInBounds hj]
    by_cases heq : i.toNat = j
    · subst heq; simp only [↓reduceIte]
    · simp only [heq, Ne.symm heq, ↓reduceIte]
  · have hge : ¬ j < (arr.setIfInBounds i.toNat v.toNat).size := by
      rw [Array.size_setIfInBounds]; exact hj
    simp only [hj, hge, ↓reduceDIte]
    have hne : j ≠ i.toNat := fun h => hj (h ▸ hi)
    simp only [hne, ↓reduceIte]

theorem arrPush_getD {α : Type} (arr : Array α) (x d : α) (j : Nat) :
    (arr.push x).getD j d =
      if j < arr.size then arr.getD j d else if j = arr.size then x else d := by
  dsimp only [Array.getD]
  by_cases hj : j < arr.size
  · have hlt : j < (arr.push x).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt hj
    simp only [hj, hlt, ↓reduceDIte]
    exact Array.getElem_push_lt hj
  · by_cases heq : j = arr.size
    · subst heq
      have hlt : arr.size < (arr.push x).size := by rw [Array.size_push]; exact Nat.lt_succ_self _
      simp only [Nat.lt_irrefl, hlt, ↓reduceDIte]
      exact Array.getElem_push_eq
    · have hge : ¬ j < (arr.push x).size := by
        rw [Array.size_push]
        exact fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim hj heq
      simp only [hj, heq, hge, ↓reduceDIte, ite_false]

/-- Functional `venv` extension matching `preBindLoop0`, `bindRetsN0`, `bindBlockParams0`,
and `bindEntryArgs0`. -/
@[expose] def pushFreshVids0 : Nat → UInt32 → List UInt32 → List UInt32
  | 0, _, venv => venv
  | n + 1, nxt, venv => pushFreshVids0 n (nxt + 1) (nxt :: venv)

theorem pushFreshVids0_length (n : Nat) (nxt : UInt32) (venv : List UInt32) :
    (pushFreshVids0 n nxt venv).length = venv.length + n := by
  induction n generalizing nxt venv with
  | zero => rfl
  | succ m ih =>
    dsimp only [pushFreshVids0]
    rw [ih, List.length_cons, ← add_succ_comm4]

theorem mem_pushFreshVids0 :
    ∀ (n : Nat) (nxt : UInt32) (venv : List UInt32) (v : UInt32),
      v ∈ pushFreshVids0 n nxt venv ↔
        v ∈ venv ∨ ∃ k < n, v = nxt + UInt32.ofNat k
  | 0, _, venv, v => by
    dsimp only [pushFreshVids0]
    exact ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, nxt, venv, v => by
    dsimp only [pushFreshVids0]
    rw [mem_pushFreshVids0 m (nxt + 1) (nxt :: venv) v, List.mem_cons]
    constructor
    · rintro ((rfl | hv) | ⟨k, hk, rfl⟩)
      · exact Or.inr ⟨0, Nat.zero_lt_succ m, (u32_add_zero v).symm⟩
      · exact Or.inl hv
      · exact Or.inr ⟨k + 1, Nat.succ_lt_succ hk, u32_succ_add_ofNat nxt k⟩
    · rintro (hv | ⟨k, hk, rfl⟩)
      · exact Or.inl (Or.inr hv)
      · cases k with
        | zero => exact Or.inl (Or.inl (u32_add_zero nxt))
        | succ k' =>
          exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, (u32_succ_add_ofNat nxt k').symm⟩

private theorem preBindLoop0_zero (scope : UInt32) (venv : List UInt32) (st : PreSt0) :
    preBindLoop0 0 scope venv st = (venv, st) := by
  rw [preBindLoop0.eq_def]; simp

private theorem preBindLoop0_succ {n scope : UInt32} (hn : n ≠ 0) (venv : List UInt32)
    (st : PreSt0) :
    preBindLoop0 n scope venv st =
      preBindLoop0 (n - 1) scope (st.nextVid :: venv)
        { nextVid := st.nextVid + 1
          defScope := st.defScope.push scope.toNat
          uses := st.uses.push 0
          escaped := st.escaped.push 0 } := by
  have h := preBindLoop0.eq_def n scope venv st
  simp only [hn, ↓reduceDIte] at h
  exact h

theorem preBindLoop0_spec :
    ∀ (m : Nat) (n scope : UInt32) (venv : List UInt32) (st : PreSt0),
      n.toNat = m → st.nextVid.toNat + m < 2 ^ 32 →
      st.defScope.size = st.nextVid.toNat →
      st.uses.size = st.nextVid.toNat →
      st.escaped.size = st.nextVid.toNat →
      let out := preBindLoop0 n scope venv st
      out.1 = pushFreshVids0 m st.nextVid venv ∧
      out.2.nextVid.toNat = st.nextVid.toNat + m ∧
      out.2.defScope.size = st.nextVid.toNat + m ∧
      out.2.uses.size = st.nextVid.toNat + m ∧
      out.2.escaped.size = st.nextVid.toNat + m ∧
      (∀ v, out.2.defScope.getD v 0 =
        if v < st.nextVid.toNat then st.defScope.getD v 0
        else if v < st.nextVid.toNat + m then scope.toNat else 0) ∧
      (∀ v, out.2.uses.getD v 0 =
        if v < st.nextVid.toNat then st.uses.getD v 0 else 0) ∧
      (∀ v, out.2.escaped.getD v 0 =
        if v < st.nextVid.toNat then st.escaped.getD v 0 else 0) := by
  intro m
  induction m with
  | zero =>
    intro n scope venv st hn hlt hs1 hs2 hs3
    have hn0 : n = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
    subst hn0; dsimp only; rw [preBindLoop0_zero]
    dsimp only [pushFreshVids0]; rw [Nat.add_zero]
    have hget0 : ∀ (arr : Array Nat), arr.size = st.nextVid.toNat → ∀ v,
        arr.getD v 0 = if v < st.nextVid.toNat then arr.getD v 0 else 0 := fun arr hs v => by
      by_cases hv : v < st.nextVid.toNat
      · simp only [hv, ↓reduceIte]
      · simp only [hv, ↓reduceIte]; dsimp only [Array.getD]; simp only [hs.symm ▸ hv, ↓reduceDIte]
    refine ⟨rfl, rfl, hs1, hs2, hs3, fun v => ?_, hget0 _ hs2, hget0 _ hs3⟩
    by_cases hv : v < st.nextVid.toNat
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte]; dsimp only [Array.getD]; simp only [hs1.symm ▸ hv, ↓reduceDIte]
  | succ m ih =>
    intro n scope venv st hn hlt hs1 hs2 hs3
    have hn_ne : n ≠ 0 := u32_ne_zero_of_pos4 (hn ▸ Nat.zero_lt_succ m)
    have hn1 : (n - 1).toNat = m := u32_sub1_eq_of_succ4 hn
    have hnv : (st.nextVid + 1).toNat = st.nextVid.toNat + 1 :=
      u32_add1_toNat (Nat.lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) _) hlt)
    dsimp only; rw [preBindLoop0_succ hn_ne]; dsimp only [pushFreshVids0]
    let st' : PreSt0 :=
      { nextVid := st.nextVid + 1, defScope := st.defScope.push scope.toNat,
        uses := st.uses.push 0, escaped := st.escaped.push 0 }
    have hs1' : st'.defScope.size = st'.nextVid.toNat := by
      dsimp only [st']; rw [Array.size_push, hs1, hnv]
    have hs2' : st'.uses.size = st'.nextVid.toNat := by
      dsimp only [st']; rw [Array.size_push, hs2, hnv]
    have hs3' : st'.escaped.size = st'.nextVid.toNat := by
      dsimp only [st']; rw [Array.size_push, hs3, hnv]
    have hlt' : st'.nextVid.toNat + m < 2 ^ 32 := by
      dsimp only [st']; rw [hnv, ← add_succ_comm4]; exact hlt
    have h_ih := ih (n - 1) scope (st.nextVid :: venv) st' hn1 hlt' hs1' hs2' hs3'
    dsimp only at h_ih
    have hstep0 : ∀ (arr : Array Nat) (f : Nat → Nat), arr.size = st.nextVid.toNat →
        (∀ v, f v = if v < st.nextVid.toNat + 1 then (arr.push 0).getD v 0 else 0) →
        ∀ v, f v = if v < st.nextVid.toNat then arr.getD v 0 else 0 := fun arr f hs hf v => by
      rw [hf v, arrPush_getD arr 0 0 v, hs]
      by_cases hv1 : v < st.nextVid.toNat
      · simp only [hv1, Nat.lt_succ_of_lt hv1, ↓reduceIte]
      · by_cases hv2 : v = st.nextVid.toNat
        · subst hv2; simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
        · have hv3 : ¬ v < st.nextVid.toNat + 1 :=
            fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim hv1 hv2
          simp only [hv1, hv3, ↓reduceIte]
    refine ⟨h_ih.1,
      by rw [h_ih.2.1, hnv, ← add_succ_comm4], by rw [h_ih.2.2.1, hnv, ← add_succ_comm4],
      by rw [h_ih.2.2.2.1, hnv, ← add_succ_comm4], by rw [h_ih.2.2.2.2.1, hnv, ← add_succ_comm4],
      fun v => ?_,
      hstep0 st.uses _ hs2 (fun v => hnv ▸ h_ih.2.2.2.2.2.2.1 v),
      hstep0 st.escaped _ hs3 (fun v => hnv ▸ h_ih.2.2.2.2.2.2.2 v)⟩
    rw [h_ih.2.2.2.2.2.1 v, hnv]; dsimp only [st']
    rw [arrPush_getD st.defScope scope.toNat 0 v, hs1, ← add_succ_comm4]
    by_cases hv1 : v < st.nextVid.toNat
    · simp only [hv1, Nat.lt_succ_of_lt hv1, ↓reduceIte]
    · by_cases hv2 : v = st.nextVid.toNat
      · subst hv2
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, Nat.lt_add_of_pos_right (Nat.zero_lt_succ m),
          ↓reduceIte]
      · have hv3 : ¬ v < st.nextVid.toNat + 1 :=
          fun h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim hv1 hv2
        simp only [hv1, hv3, ↓reduceIte]

theorem bindEntryArgs0_venv :
    ∀ (ts : List Ty0) (i : UInt32) (venv : List UInt32) (st : RegaSt0),
      (bindEntryArgs0 ts i venv st).venv = pushFreshVids0 ts.length st.nextVid venv
  | [], _, venv, _ => rfl
  | t :: rest, i, venv, st => by
    dsimp only [bindEntryArgs0, pushFreshVids0, List.length_cons]
    exact bindEntryArgs0_venv rest (i + 1) (st.nextVid :: venv) (bindOneEntryArg0 i t st)

theorem bindBlockParams0_venv :
    ∀ (pts : List Ty0) (venv : List UInt32) (st : RegaSt0) (free : List UInt32) (nxt : UInt32),
      (bindBlockParams0 pts venv st free nxt).venv = pushFreshVids0 pts.length st.nextVid venv
  | [], venv, _, _, _ => rfl
  | _ :: rest, venv, st, free, nxt => by
    dsimp only [bindBlockParams0, pushFreshVids0, List.length_cons, bindOneBlockSlot0]
    exact bindBlockParams0_venv rest (st.nextVid :: venv) _ _ _

/-- Syntactic count of operand uses of `vid` in one `Arg0`. -/
@[expose] def argUses0 (vid : UInt32) (venv : List UInt32) : Arg0 → Nat
  | .var idx => if listGetU32 venv idx = vid then 1 else 0
  | _ => 0

/-- Syntactic count of operand uses of `vid` in a `List Arg0`. -/
@[expose] def argsUses0 (vid : UInt32) (venv : List UInt32) : List Arg0 → Nat
  | [] => 0
  | a :: rest => argUses0 vid venv a + argsUses0 vid venv rest

/-- Syntactic count of operand uses of `vid` in the immediate node `n`. -/
@[expose] def nodeArgsUses0 (vid : UInt32) (venv : List UInt32) : TFlat0 → Nat
  | .let1 _ args _ => argsUses0 vid venv args
  | .let2Umulw64 a b _ => argUses0 vid venv a + argUses0 vid venv b
  | .load _ addr _ => argUses0 vid venv addr
  | .store _ val addr _ => argUses0 vid venv val + argUses0 vid venv addr
  | .call _ _ _ args _ => argsUses0 vid venv args
  | .tailCall _ _ args => argsUses0 vid venv args
  | .jump _ args => argsUses0 vid venv args
  | .ret args => argsUses0 vid venv args
  | .exit _ _ args => argsUses0 vid venv args
  | .jnz c _ _ => argUses0 vid venv c
  | .hlt | .group _ _ => 0

/-- Total same-scope linear spine operand uses of `vid` starting at `(node, venv, nextVid)`. -/
@[expose] def spineUses0 (vid : UInt32) (venv : List UInt32) (nextVid : UInt32) :
    TFlat0 → Nat
  | .let1 _ args k =>
    argsUses0 vid venv args + spineUses0 vid (pushFreshVids0 1 nextVid venv) (nextVid + 1) k
  | .let2Umulw64 a b k =>
    argUses0 vid venv a + argUses0 vid venv b +
      spineUses0 vid (pushFreshVids0 2 nextVid venv) (nextVid + 2) k
  | .load _ addr k =>
    argUses0 vid venv addr + spineUses0 vid (pushFreshVids0 1 nextVid venv) (nextVid + 1) k
  | .store _ val addr k =>
    argUses0 vid venv val + argUses0 vid venv addr + spineUses0 vid venv nextVid k
  | .call _ _ bs args k =>
    argsUses0 vid venv args +
      spineUses0 vid (pushFreshVids0 bs.length nextVid venv)
        (nextVid + UInt32.ofNat bs.length) k
  | node => nodeArgsUses0 vid venv node

private theorem argUses0_le_one4 (vid : UInt32) (venv : List UInt32) (a : Arg0) :
    argUses0 vid venv a ≤ 1 := by
  cases a with
  | var idx =>
    dsimp only [argUses0]
    by_cases h : listGetU32 venv idx = vid <;> simp only [h, ↓reduceIte]
    · exact Nat.le_refl 1
    · exact Nat.zero_le 1
  | immBool _ | immBits _ _ => exact Nat.zero_le 1

private theorem argsUses0_le_length (vid : UInt32) (venv : List UInt32) :
    ∀ (args : List Arg0), argsUses0 vid venv args ≤ args.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    dsimp only [argsUses0, List.length_cons]
    rw [Nat.add_comm _ 1]
    exact Nat.add_le_add (argUses0_le_one4 vid venv a) (argsUses0_le_length vid venv rest)

theorem nodeArgsUses0_le_argCount0 (vid : UInt32) (venv : List UInt32) (n : TFlat0) :
    nodeArgsUses0 vid venv n ≤ argCount0 n := by
  cases n with
  | let1 _ args k | call _ _ _ args k =>
    exact Nat.le_trans (argsUses0_le_length vid venv args) (Nat.le_add_right _ _)
  | let2Umulw64 a b k | store _ a b k =>
    exact Nat.le_trans (Nat.add_le_add (argUses0_le_one4 vid venv a) (argUses0_le_one4 vid venv b))
      (Nat.le_add_right _ _)
  | load _ addr k =>
    exact Nat.le_trans (argUses0_le_one4 vid venv addr) (Nat.le_add_right _ _)
  | tailCall _ _ args | jump _ args | ret args | exit _ _ args =>
    exact argsUses0_le_length vid venv args
  | jnz c t e =>
    exact Nat.le_trans (argUses0_le_one4 vid venv c)
      (Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _))
  | hlt | group _ _ => exact Nat.zero_le _

theorem spineUses0_le_argCount0 :
    ∀ (vid : UInt32) (venv : List UInt32) (nextVid : UInt32) (n : TFlat0),
      spineUses0 vid venv nextVid n ≤ argCount0 n
  | vid, venv, nv, .let1 _ args k =>
    Nat.add_le_add (argsUses0_le_length vid venv args)
      (spineUses0_le_argCount0 vid (pushFreshVids0 1 nv venv) (nv + 1) k)
  | vid, venv, nv, .let2Umulw64 a b k =>
    Nat.add_le_add
      (Nat.add_le_add (argUses0_le_one4 vid venv a) (argUses0_le_one4 vid venv b))
      (spineUses0_le_argCount0 vid (pushFreshVids0 2 nv venv) (nv + 2) k)
  | vid, venv, nv, .load _ addr k =>
    Nat.add_le_add (argUses0_le_one4 vid venv addr)
      (spineUses0_le_argCount0 vid (pushFreshVids0 1 nv venv) (nv + 1) k)
  | vid, venv, nv, .store _ v addr k =>
    Nat.add_le_add
      (Nat.add_le_add (argUses0_le_one4 vid venv v) (argUses0_le_one4 vid venv addr))
      (spineUses0_le_argCount0 vid venv nv k)
  | vid, venv, nv, .call _ _ bs args k =>
    Nat.add_le_add (argsUses0_le_length vid venv args)
      (spineUses0_le_argCount0 vid (pushFreshVids0 bs.length nv venv)
        (nv + UInt32.ofNat bs.length) k)
  | vid, venv, _, .tailCall _ _ _ | vid, venv, _, .jump _ _ | vid, venv, _, .ret _
  | vid, venv, _, .exit _ _ _ | vid, venv, _, .jnz _ _ _ =>
    nodeArgsUses0_le_argCount0 vid venv _
  | _, _, _, .hlt | _, _, _, .group _ _ => Nat.zero_le _

/-- True iff all `.var idx` operands directly referenced by `n` satisfy `idx.toNat < venvLen`. -/
@[expose] def nodeArgsInVenv0 (venvLen : Nat) : TFlat0 → Prop
  | .let1 _ args _ => ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvLen
  | .let2Umulw64 a b _ =>
    (∀ idx, a = .var idx → idx.toNat < venvLen) ∧
    (∀ idx, b = .var idx → idx.toNat < venvLen)
  | .load _ addr _ => ∀ idx, addr = .var idx → idx.toNat < venvLen
  | .store _ val addr _ =>
    (∀ idx, val = .var idx → idx.toNat < venvLen) ∧
    (∀ idx, addr = .var idx → idx.toNat < venvLen)
  | .call _ _ _ args _ => ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvLen
  | .tailCall _ _ args => ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvLen
  | .jump _ args => ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvLen
  | .ret args => ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvLen
  | .exit _ _ args => ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvLen
  | .jnz c _ _ => ∀ idx, c = .var idx → idx.toNat < venvLen
  | .hlt | .group _ _ => True

private theorem listGet?_some_lt {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, listGet? xs i = some x → i < xs.length
  | [], _, _, h => by dsimp only [listGet?] at h; cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rest, k + 1, x, h => Nat.succ_lt_succ (listGet?_some_lt (xs := rest) h)

private theorem checkArg0_lt {venvT : List Ty0} {t : Ty0} {a : Arg0}
    (h : checkArg0 venvT t a = true) : ∀ idx, a = .var idx → idx.toNat < venvT.length := by
  intro idx ha; subst ha
  exact listGet?_some_lt (checkArg0_spec h)

private theorem checkArgs0_lt {venvT : List Ty0} {ts : List Ty0} {args : List Arg0}
    (h : checkArgs0 venvT ts args = true) :
    ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvT.length := by
  obtain ⟨hlen, hall⟩ := checkArgs0_spec h
  intro a ha idx he; subst he
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ha
  exact checkArg0_lt (hall k (hlen.symm ▸ hk) hk) idx hget

private theorem checkOp0_lt {venvT : List Ty0} {op : OpCode0} {args : List Arg0}
    (h : checkOp0 venvT op args = true) :
    ∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venvT.length := by
  have h1 : ∀ {t a}, checkArg0 venvT t a = true →
      ∀ x ∈ [a], ∀ idx, x = .var idx → idx.toNat < venvT.length := fun hc x hx idx he =>
    checkArg0_lt hc idx ((List.mem_singleton.mp hx).symm.trans he)
  have h2 : ∀ {t1 t2 a b}, checkArg0 venvT t1 a = true → checkArg0 venvT t2 b = true →
      ∀ x ∈ [a, b], ∀ idx, x = .var idx → idx.toNat < venvT.length := fun hca hcb x hx idx he =>
    (List.mem_cons.mp hx).elim (fun h => checkArg0_lt hca idx (h.symm.trans he))
      (h1 hcb x · idx he)
  cases op with
  | un u t =>
    cases u with
    | copy | not =>
      rcases args with _ | ⟨a, _ | _⟩
      · cases h
      · exact h1 h
      · cases h
    | neg =>
      cases t with
      | bool => cases h
      | b8 | b16 | b32 | b64 =>
        rcases args with _ | ⟨a, _ | _⟩
        · cases h
        · exact h1 h
        · cases h
  | bin b t =>
    dsimp only [checkOp0, checkOpArith0, checkBinOp0] at h
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩
    · cases h
    · cases h
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact h2 h.1.2 h.2
    · cases h
  | select t =>
    dsimp only [checkOp0, checkOpArith0] at h
    rcases args with _ | ⟨c, _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩⟩
    · cases h
    · cases h
    · cases h
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h
      intro x hx idx he
      exact (List.mem_cons.mp hx).elim (fun hx1 => checkArg0_lt h.1.1 idx (hx1.symm.trans he))
        (h2 h.1.2 h.2 x · idx he)
    · cases h
  | cmp _ t =>
    dsimp only [checkOp0] at h
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩
    · cases h
    · cases h
    · rw [Bool.and_eq_true, Bool.and_eq_true] at h; exact h2 h.1.2 h.2
    · cases h
  | conv c m n =>
    dsimp only [checkOp0, checkConv0] at h
    rcases args with _ | ⟨a, _ | _⟩
    · cases h
    · rw [Bool.and_eq_true] at h; exact h1 h.2
    · cases h
  | div _ w =>
    dsimp only [checkOp0] at h
    rcases args with _ | ⟨a, _ | ⟨bArg, _ | _⟩⟩
    · cases h
    · cases h
    · rw [Bool.and_eq_true] at h; exact h2 h.1 h.2
    · cases h
  | umulw64 => cases h

theorem wfNode0_nodeArgsInVenv0 {ctx : LegalCtx0} {venvT : List Ty0} {lenvT : List (List Ty0)}
    {n : TFlat0} (hwf : WfNode0 ctx venvT lenvT n) : nodeArgsInVenv0 venvT.length n := by
  cases hwf with
  | let1 hop _ => exact checkOp0_lt hop
  | let2Umulw64 ha hb _ => exact ⟨checkArg0_lt ha, checkArg0_lt hb⟩
  | load ha _ => exact checkArg0_lt ha
  | store hv ha _ => exact ⟨checkArg0_lt hv, checkArg0_lt ha⟩
  | call _ _ _ hargs _ => exact checkArgs0_lt hargs
  | tailCall _ _ hargs => exact checkArgs0_lt hargs
  | exit _ _ hargs => exact checkArgs0_lt hargs
  | jnz hc _ _ => exact checkArg0_lt hc
  | jump _ hargs => exact checkArgs0_lt hargs
  | ret hvs => exact checkArgs0_lt hvs
  | hlt | group _ _ => trivial

theorem listGetD_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {d : α}, i < xs.length → xs.getD i d ∈ xs
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, _ + 1, _, hi =>
    List.mem_cons_of_mem _ (listGetD_mem (xs := xs) (Nat.lt_of_succ_lt_succ hi))

private abbrev PreNotePost4 (scope : UInt32) (st st1 : PreSt0) (delta : Nat → Nat) : Prop :=
  st1.nextVid = st.nextVid ∧ st1.defScope = st.defScope ∧
  st1.uses.size = st.nextVid.toNat ∧ st1.escaped.size = st.nextVid.toNat ∧
  (∀ v < st.nextVid.toNat, st1.escaped.getD v 0 = 0 ∨ st1.escaped.getD v 0 = 1) ∧
  (∀ v < st.nextVid.toNat,
    if st.defScope.getD v 0 = scope.toNat then
      st1.uses.getD v 0 = st.uses.getD v 0 + delta v ∧ st1.escaped.getD v 0 = st.escaped.getD v 0
    else
      st1.uses.getD v 0 = st.uses.getD v 0 ∧
      st1.escaped.getD v 0 = if 0 < delta v then 1 else st.escaped.getD v 0)

private theorem preNotePost4_refl (scope : UInt32) (st : PreSt0)
    (hs2 : st.uses.size = st.nextVid.toNat) (hs3 : st.escaped.size = st.nextVid.toNat)
    (hesc : ∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 0 ∨ st.escaped.getD v 0 = 1) :
    PreNotePost4 scope st st (fun _ => 0) :=
  ⟨rfl, rfl, hs2, hs3, hesc, fun v _ => by
    by_cases h : st.defScope.getD v 0 = scope.toNat <;> simp only [h, ↓reduceIte]
    · exact ⟨rfl, trivial⟩
    · exact ⟨trivial, rfl⟩⟩

private theorem preNotePost4_comp {scope : UInt32} {st st1 st2 : PreSt0} {d1 d2 : Nat → Nat}
    (h1 : PreNotePost4 scope st st1 d1) (h2 : PreNotePost4 scope st1 st2 d2) :
    PreNotePost4 scope st st2 (fun v => d1 v + d2 v) := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.1 ▸ h2.2.2.1, h1.1 ▸ h2.2.2.2.1,
    fun v hv => h2.2.2.2.2.1 v (h1.1.symm ▸ hv), fun v hv => ?_⟩
  have hi := h2.2.2.2.2.2 v (h1.1.symm ▸ hv)
  have h1v := h1.2.2.2.2.2 v hv
  rw [h1.2.1] at hi
  by_cases heqs : st.defScope.getD v 0 = scope.toNat
  · simp only [heqs, ↓reduceIte] at hi h1v ⊢
    exact ⟨by rw [hi.1, h1v.1, Nat.add_assoc], hi.2.trans h1v.2⟩
  · simp only [heqs, ↓reduceIte] at hi h1v ⊢
    refine ⟨hi.1.trans h1v.1, ?_⟩
    rw [hi.2, h1v.2]
    rcases Nat.eq_zero_or_pos (d1 v) with h10 | h1p <;>
      rcases Nat.eq_zero_or_pos (d2 v) with h20 | h2p
    · simp only [h10, h20, Nat.add_zero, Nat.lt_irrefl, ↓reduceIte]
    · simp only [h10, Nat.zero_add, h2p, ↓reduceIte]
    · simp only [h20, Nat.add_zero, h1p, Nat.lt_irrefl, ↓reduceIte]
    · simp only [h2p, Nat.add_pos_left h1p, ↓reduceIte]

private theorem preNotePost4_uses_le {scope : UInt32} {st st1 : PreSt0} {d : Nat → Nat}
    (h1 : PreNotePost4 scope st st1 d) {v : Nat} (hv : v < st.nextVid.toNat) :
    st1.uses.getD v 0 ≤ st.uses.getD v 0 + d v := by
  have hspec := h1.2.2.2.2.2 v hv
  by_cases heqs : st.defScope.getD v 0 = scope.toNat
  · simp only [heqs, ↓reduceIte] at hspec; exact hspec.1 ▸ Nat.le_refl _
  · simp only [heqs, ↓reduceIte] at hspec; exact hspec.1 ▸ Nat.le_add_right _ _

private theorem preNoteArg0_spec (scope : UInt32) (venv : List UInt32) (st : PreSt0) (a : Arg0)
    (_hs1 : st.defScope.size = st.nextVid.toNat) (hs2 : st.uses.size = st.nextVid.toNat)
    (hs3 : st.escaped.size = st.nextVid.toNat)
    (hvenv : ∀ v ∈ venv, v.toNat < st.nextVid.toNat)
    (ha : ∀ idx, a = .var idx → idx.toNat < venv.length)
    (hmax : ∀ v < st.nextVid.toNat, st.uses.getD v 0 + 1 < 2 ^ 32)
    (hds : ∀ v < st.nextVid.toNat, st.defScope.getD v 0 < 2 ^ 32)
    (hesc : ∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 0 ∨ st.escaped.getD v 0 = 1) :
    PreNotePost4 scope st (preNoteArg0 scope venv st a)
      (fun v => argUses0 (UInt32.ofNat v) venv a) := by
  cases a with
  | immBool _ | immBits _ _ => exact preNotePost4_refl scope st hs2 hs3 hesc
  | var idx =>
    dsimp only [preNoteArg0]
    let vid := listGetU32 venv idx
    have hidx : idx.toNat < venv.length := ha idx rfl
    have hvid_mem : vid ∈ venv := by
      dsimp only [vid]; rw [listGetU32_eq_listGetD]; exact listGetD_mem hidx
    have hvid_lt : vid.toNat < st.nextVid.toNat := hvenv vid hvid_mem
    have hds_eq : (arrGetU0 st.defScope vid).toNat = st.defScope.getD vid.toNat 0 :=
      arrGetU0_of_lt st.defScope vid (hds vid.toNat hvid_lt)
    have heq_iff : (arrGetU0 st.defScope vid = scope) ↔
        st.defScope.getD vid.toNat 0 = scope.toNat :=
      ⟨fun h => by rw [← hds_eq, h],
       fun h => u32_ext_toNat (hds_eq.trans h)⟩
    have hv_iff : ∀ v < st.nextVid.toNat, (v = vid.toNat) ↔ (vid = UInt32.ofNat v) :=
      fun v hv => ⟨fun h => h ▸ UInt32.ofNat_toNat.symm, fun h => by
        have ht := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans hv (UInt32.toNat_lt st.nextVid))] at ht
        exact ht.symm⟩
    by_cases heqs : arrGetU0 st.defScope vid = scope
    · simp only [vid] at heqs ⊢; simp only [heqs, ↓reduceIte]
      have hu_lt : (arrGetU0 st.uses vid + 1).toNat = st.uses.getD vid.toNat 0 + 1 := by
        have h0 := arrGetU0_of_lt st.uses vid (Nat.lt_trans (Nat.lt_succ_self _)
          (hmax vid.toNat hvid_lt))
        rw [UInt32.toNat_add, UInt32.toNat_one, h0, Nat.mod_eq_of_lt (hmax vid.toNat hvid_lt)]
      refine ⟨rfl, rfl, by rw [arrSetU0_size, hs2], hs3, hesc, fun v hv => ?_⟩
      rw [arrSetU0_getD st.uses vid _ (hs2 ▸ hvid_lt) v]
      dsimp only [argUses0]
      by_cases hvs : st.defScope.getD v 0 = scope.toNat
      · simp only [hvs, ↓reduceIte]
        by_cases hvv : v = vid.toNat
        · subst hvv
          have hvid_e : listGetU32 venv idx = UInt32.ofNat vid.toNat := UInt32.ofNat_toNat.symm
          simp only [hvid_e, ↓reduceIte]; exact ⟨by rw [← hvid_e]; exact hu_lt, trivial⟩
        · have hne_g : listGetU32 venv idx ≠ UInt32.ofNat v := fun h => hvv ((hv_iff v hv).mpr h)
          simp only [hvv, hne_g, ↓reduceIte, Nat.add_zero]; exact ⟨trivial, trivial⟩
      · have hvv : v ≠ vid.toNat := fun h => hvs (h ▸ heq_iff.mp heqs)
        have hne_g : listGetU32 venv idx ≠ UInt32.ofNat v := fun h => hvv ((hv_iff v hv).mpr h)
        simp only [hvs, hvv, hne_g, ↓reduceIte, Nat.lt_irrefl]; exact ⟨trivial, trivial⟩
    · have hne_s : st.defScope.getD vid.toNat 0 ≠ scope.toNat := fun h => heqs (heq_iff.mpr h)
      simp only [vid] at heqs ⊢; simp only [heqs, ↓reduceIte]
      refine ⟨rfl, rfl, hs2, by rw [arrSetU0_size, hs3], fun v hv => ?_, fun v hv => ?_⟩
      · rw [arrSetU0_getD st.escaped vid 1 (hs3 ▸ hvid_lt) v]
        by_cases hvv : v = vid.toNat
        · simp only [hvv, ↓reduceIte]; exact Or.inr rfl
        · simp only [hvv, ↓reduceIte]; exact hesc v hv
      · rw [arrSetU0_getD st.escaped vid 1 (hs3 ▸ hvid_lt) v]
        dsimp only [argUses0]
        by_cases hvs : st.defScope.getD v 0 = scope.toNat
        · have hvv : v ≠ vid.toNat := fun h => hne_s (h ▸ hvs)
          have hne_g : listGetU32 venv idx ≠ UInt32.ofNat v := fun h => hvv ((hv_iff v hv).mpr h)
          simp only [hvs, hvv, hne_g, ↓reduceIte, Nat.add_zero]; exact ⟨trivial, trivial⟩
        · simp only [hvs, ↓reduceIte]
          by_cases hvv : v = vid.toNat
          · subst hvv
            have hvid_e : listGetU32 venv idx = UInt32.ofNat vid.toNat := UInt32.ofNat_toNat.symm
            simp only [hvid_e, ↓reduceIte, UInt32.toNat_one, Nat.zero_lt_one]
            exact ⟨trivial, trivial⟩
          · have hne_g : listGetU32 venv idx ≠ UInt32.ofNat v := fun h => hvv ((hv_iff v hv).mpr h)
            simp only [hvv, hne_g, ↓reduceIte, Nat.lt_irrefl]; exact ⟨trivial, trivial⟩

private theorem preNoteArgs0_spec (scope : UInt32) (venv : List UInt32) :
    ∀ (args : List Arg0) (st : PreSt0),
      st.defScope.size = st.nextVid.toNat → st.uses.size = st.nextVid.toNat →
      st.escaped.size = st.nextVid.toNat →
      (∀ v ∈ venv, v.toNat < st.nextVid.toNat) →
      (∀ a ∈ args, ∀ idx, a = .var idx → idx.toNat < venv.length) →
      (∀ v < st.nextVid.toNat, st.uses.getD v 0 + args.length < 2 ^ 32) →
      (∀ v < st.nextVid.toNat, st.defScope.getD v 0 < 2 ^ 32) →
      (∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 0 ∨ st.escaped.getD v 0 = 1) →
      PreNotePost4 scope st (preNoteArgs0 scope venv st args)
        (fun v => argsUses0 (UInt32.ofNat v) venv args)
  | [], st, _, hs2, hs3, _, _, _, _, hesc => preNotePost4_refl scope st hs2 hs3 hesc
  | a :: rest, st, hs1, hs2, hs3, hvenv, ha, hmax, hds, hesc => by
    dsimp only [preNoteArgs0]
    have h1 := preNoteArg0_spec scope venv st a hs1 hs2 hs3 hvenv (ha a List.mem_cons_self)
      (fun v hv => lt_of_add_le_lt4 (Nat.succ_le_succ (Nat.zero_le _)) (hmax v hv)) hds hesc
    let st1 := preNoteArg0 scope venv st a
    have hmax1 : ∀ v < st1.nextVid.toNat, st1.uses.getD v 0 + rest.length < 2 ^ 32 := by
      intro v hv; have hv0 : v < st.nextVid.toNat := h1.1 ▸ hv
      have hle := Nat.add_le_add_right (Nat.le_trans (preNotePost4_uses_le h1 hv0)
        (Nat.add_le_add_left (argUses0_le_one4 _ venv a) _)) rest.length
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length] at hle
      exact Nat.lt_of_le_of_lt hle (hmax v hv0)
    have ih := preNoteArgs0_spec scope venv rest st1 (h1.1.symm ▸ h1.2.1.symm ▸ hs1)
      (h1.1.symm ▸ h1.2.2.1) (h1.1.symm ▸ h1.2.2.2.1) (h1.1.symm ▸ hvenv)
      (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hmax1 (h1.1.symm ▸ h1.2.1.symm ▸ hds)
      (fun v hv => h1.2.2.2.2.1 v (h1.1 ▸ hv))
    exact preNotePost4_comp h1 ih

theorem preNoteNode0_spec (scope : UInt32) (venv : List UInt32) (node : TFlat0) (st : PreSt0)
    (hs1 : st.defScope.size = st.nextVid.toNat) (hs2 : st.uses.size = st.nextVid.toNat)
    (hs3 : st.escaped.size = st.nextVid.toNat)
    (hvenv : ∀ v ∈ venv, v.toNat < st.nextVid.toNat)
    (hargs : nodeArgsInVenv0 venv.length node)
    (hmax : ∀ v < st.nextVid.toNat, st.uses.getD v 0 + argCount0 node < 2 ^ 32)
    (hds : ∀ v < st.nextVid.toNat, st.defScope.getD v 0 < 2 ^ 32)
    (hesc : ∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 0 ∨ st.escaped.getD v 0 = 1) :
    let st1 := preNoteNode0 scope venv node st
    st1.nextVid = st.nextVid ∧ st1.defScope = st.defScope ∧
    st1.uses.size = st.nextVid.toNat ∧ st1.escaped.size = st.nextVid.toNat ∧
    (∀ v < st.nextVid.toNat, st1.escaped.getD v 0 = 0 ∨ st1.escaped.getD v 0 = 1) ∧
    (∀ v < st.nextVid.toNat,
      if st.defScope.getD v 0 = scope.toNat then
        st1.uses.getD v 0 = st.uses.getD v 0 + nodeArgsUses0 (UInt32.ofNat v) venv node ∧
        st1.escaped.getD v 0 = st.escaped.getD v 0
      else
        st1.uses.getD v 0 = st.uses.getD v 0 ∧
        st1.escaped.getD v 0 =
          if 0 < nodeArgsUses0 (UInt32.ofNat v) venv node then 1 else st.escaped.getD v 0) := by
  have twoArgs : ∀ (a b : Arg0) (nRest : Nat),
      (∀ idx, a = .var idx → idx.toNat < venv.length) →
      (∀ idx, b = .var idx → idx.toNat < venv.length) →
      (∀ v < st.nextVid.toNat, st.uses.getD v 0 + (2 + nRest) < 2 ^ 32) →
      PreNotePost4 scope st (preNoteArg0 scope venv (preNoteArg0 scope venv st a) b)
        (fun v => argUses0 (UInt32.ofNat v) venv a + argUses0 (UInt32.ofNat v) venv b) := by
    intro a b nRest ha hb hm
    have h1 := preNoteArg0_spec scope venv st a hs1 hs2 hs3 hvenv ha
      (fun v hv => lt_of_add_le_lt4 (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right 2 nRest))
        (hm v hv)) hds hesc
    let stA := preNoteArg0 scope venv st a
    have hmA : ∀ v < stA.nextVid.toNat, stA.uses.getD v 0 + 1 < 2 ^ 32 := by
      intro v hv; have hv0 : v < st.nextVid.toNat := h1.1 ▸ hv
      have hle := Nat.add_le_add_right (Nat.le_trans (preNotePost4_uses_le h1 hv0)
        (Nat.add_le_add_left (argUses0_le_one4 _ venv a) _)) 1
      rw [Nat.add_assoc] at hle
      exact Nat.lt_of_le_of_lt hle (lt_of_add_lt_left4 (hm v hv0))
    have h2 := preNoteArg0_spec scope venv stA b (h1.1.symm ▸ h1.2.1.symm ▸ hs1)
      (h1.1.symm ▸ h1.2.2.1) (h1.1.symm ▸ h1.2.2.2.1) (h1.1.symm ▸ hvenv) hb hmA
      (h1.1.symm ▸ h1.2.1.symm ▸ hds) (fun v hv => h1.2.2.2.2.1 v (h1.1 ▸ hv))
    exact preNotePost4_comp h1 h2
  cases node with
  | let1 _ args k | call _ _ _ args k =>
    exact preNoteArgs0_spec scope venv args st hs1 hs2 hs3 hvenv hargs
      (fun v hv => lt_of_add_lt_left4 (hmax v hv)) hds hesc
  | let2Umulw64 a b k | store _ a b k =>
    exact twoArgs a b (argCount0 k) hargs.1 hargs.2 (fun v hv => hmax v hv)
  | load _ addr k =>
    exact preNoteArg0_spec scope venv st addr hs1 hs2 hs3 hvenv hargs
      (fun v hv => lt_of_add_lt_left4 (hmax v hv)) hds hesc
  | tailCall _ _ args | jump _ args | ret args | exit _ _ args =>
    exact preNoteArgs0_spec scope venv args st hs1 hs2 hs3 hvenv hargs hmax hds hesc
  | jnz c t e =>
    exact preNoteArg0_spec scope venv st c hs1 hs2 hs3 hvenv hargs
      (fun v hv => lt_of_add_lt_left4 (lt_of_add_lt_left4 (hmax v hv))) hds hesc
  | hlt | group _ _ => exact preNotePost4_refl scope st hs2 hs3 hesc

/-- Equivalence of `venv₁`/`venv₂` wrt whether each slot resolves to `vid`. -/
@[expose] def AgreeBelow0 (vid : UInt32) (venv₁ venv₂ : List UInt32) : Prop :=
  ∀ idx, listGetU32 venv₁ idx = vid ↔ listGetU32 venv₂ idx = vid

theorem agreeBelow0_refl (vid : UInt32) (venv : List UInt32) :
    AgreeBelow0 vid venv venv := fun _ => Iff.rfl

private theorem agreeBelow0_cons {vid x y : UInt32} {xs ys : List UInt32}
    (hx : vid ≠ x) (hy : vid ≠ y) (h : AgreeBelow0 vid xs ys) :
    AgreeBelow0 vid (x :: xs) (y :: ys) := by
  intro idx
  rw [listGetU32_eq_listGetD, listGetU32_eq_listGetD]
  cases hk : idx.toNat with
  | zero =>
    dsimp only [List.getD]
    exact ⟨fun e => absurd e.symm hx, fun e => absurd e.symm hy⟩
  | succ k =>
    have hlt_k : k < 2 ^ 32 := Nat.lt_trans (hk ▸ Nat.lt_succ_self k) (UInt32.toNat_lt idx)
    have hk' := h (UInt32.ofNat k)
    rw [listGetU32_eq_listGetD, listGetU32_eq_listGetD, u32_toNat_ofNat,
      Nat.mod_eq_of_lt hlt_k] at hk'
    rw [List.getD_cons_succ, List.getD_cons_succ]
    exact hk'

theorem agreeBelow0_pushFreshVids0 :
    ∀ (k : Nat) (vid nv₁ nv₂ : UInt32) (venv₁ venv₂ : List UInt32),
      vid.toNat < nv₁.toNat → vid.toNat < nv₂.toNat →
      nv₁.toNat + k < 2 ^ 32 → nv₂.toNat + k < 2 ^ 32 →
      AgreeBelow0 vid venv₁ venv₂ →
      AgreeBelow0 vid (pushFreshVids0 k nv₁ venv₁) (pushFreshVids0 k nv₂ venv₂)
  | 0, _, _, _, _, _, _, _, _, _, h => h
  | m + 1, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, h => by
    dsimp only [pushFreshVids0]
    have hne1 : vid ≠ nv₁ := fun e => Nat.lt_irrefl _ (e ▸ h1)
    have hne2 : vid ≠ nv₂ := fun e => Nat.lt_irrefl _ (e ▸ h2)
    have hnv1 : (nv₁ + 1).toNat = nv₁.toNat + 1 :=
      u32_add1_toNat (lt_of_add_le_lt4 (Nat.succ_le_succ (Nat.zero_le m)) hb1)
    have hnv2 : (nv₂ + 1).toNat = nv₂.toNat + 1 :=
      u32_add1_toNat (lt_of_add_le_lt4 (Nat.succ_le_succ (Nat.zero_le m)) hb2)
    exact agreeBelow0_pushFreshVids0 m vid (nv₁ + 1) (nv₂ + 1) (nv₁ :: v₁) (nv₂ :: v₂)
      (hnv1 ▸ Nat.lt_succ_of_lt h1) (hnv2 ▸ Nat.lt_succ_of_lt h2)
      (by rw [hnv1, ← add_succ_comm4]; exact hb1) (by rw [hnv2, ← add_succ_comm4]; exact hb2)
      (agreeBelow0_cons hne1 hne2 h)

private theorem nodeArgsUses0_congr {vid : UInt32} {v₁ v₂ : List UInt32}
    (h : AgreeBelow0 vid v₁ v₂) (n : TFlat0) :
    nodeArgsUses0 vid v₁ n = nodeArgsUses0 vid v₂ n := by
  have ha : ∀ a, argUses0 vid v₁ a = argUses0 vid v₂ a := fun a => by
    cases a with
    | var idx => dsimp only [argUses0]; simp only [h idx]
    | immBool _ | immBits _ _ => rfl
  have has : ∀ args, argsUses0 vid v₁ args = argsUses0 vid v₂ args := fun args => by
    induction args with
    | nil => rfl
    | cons a rest ih => dsimp only [argsUses0]; rw [ha a, ih]
  cases n with
  | let1 _ args _ | call _ _ _ args _ | tailCall _ _ args | jump _ args
  | ret args | exit _ _ args => exact has args
  | let2Umulw64 a b _ | store _ a b _ => dsimp only [nodeArgsUses0]; rw [ha a, ha b]
  | load _ addr _ | jnz addr _ _ => exact ha addr
  | hlt | group _ _ => rfl

private theorem spineUses0_step_prep4 {c bc : Nat} {vid nv₁ nv₂ : UInt32} {v₁ v₂ : List UInt32}
    (h1 : vid.toNat < nv₁.toNat) (h2 : vid.toNat < nv₂.toNat)
    (hb1 : nv₁.toNat + (c + bc) < 2 ^ 32) (hb2 : nv₂.toNat + (c + bc) < 2 ^ 32)
    (hag : AgreeBelow0 vid v₁ v₂) :
    vid.toNat < (nv₁ + UInt32.ofNat c).toNat ∧ vid.toNat < (nv₂ + UInt32.ofNat c).toNat ∧
    (nv₁ + UInt32.ofNat c).toNat + bc < 2 ^ 32 ∧ (nv₂ + UInt32.ofNat c).toNat + bc < 2 ^ 32 ∧
    AgreeBelow0 vid (pushFreshVids0 c nv₁ v₁) (pushFreshVids0 c nv₂ v₂) := by
  have h1c := u32_add_ofNat_lt4 (lt_of_add_lt_left4 hb1)
  have h2c := u32_add_ofNat_lt4 (lt_of_add_lt_left4 hb2)
  exact ⟨h1c ▸ Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _),
    h2c ▸ Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _),
    h1c ▸ lt_of_add_add_lt4 hb1, h2c ▸ lt_of_add_add_lt4 hb2,
    agreeBelow0_pushFreshVids0 c vid nv₁ nv₂ v₁ v₂ h1 h2
      (lt_of_add_lt_left4 hb1) (lt_of_add_lt_left4 hb2) hag⟩

theorem spineUses0_congr :
    ∀ (n : TFlat0) (vid nv₁ nv₂ : UInt32) (v₁ v₂ : List UInt32),
      vid.toNat < nv₁.toNat → vid.toNat < nv₂.toNat →
      nv₁.toNat + binderCount0 n < 2 ^ 32 → nv₂.toNat + binderCount0 n < 2 ^ 32 →
      AgreeBelow0 vid v₁ v₂ →
      spineUses0 vid v₁ nv₁ n = spineUses0 vid v₂ nv₂ n
  | .let1 op args k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    have hu := nodeArgsUses0_congr hag (.let1 op args k); dsimp only [nodeArgsUses0] at hu
    obtain ⟨k1, k2, kb1, kb2, khag⟩ := spineUses0_step_prep4 (c := 1) h1 h2 hb1 hb2 hag
    dsimp only [spineUses0]; rw [hu]
    exact congrArg (_ + ·) (spineUses0_congr k vid (nv₁ + 1) (nv₂ + 1) _ _ k1 k2 kb1 kb2 khag)
  | .let2Umulw64 a b k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    have hu := nodeArgsUses0_congr hag (.let2Umulw64 a b k); dsimp only [nodeArgsUses0] at hu
    obtain ⟨k1, k2, kb1, kb2, khag⟩ := spineUses0_step_prep4 (c := 2) h1 h2 hb1 hb2 hag
    dsimp only [spineUses0]; rw [hu]
    exact congrArg (_ + ·) (spineUses0_congr k vid (nv₁ + 2) (nv₂ + 2) _ _ k1 k2 kb1 kb2 khag)
  | .load t addr k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    have hu := nodeArgsUses0_congr hag (.load t addr k); dsimp only [nodeArgsUses0] at hu
    obtain ⟨k1, k2, kb1, kb2, khag⟩ := spineUses0_step_prep4 (c := 1) h1 h2 hb1 hb2 hag
    dsimp only [spineUses0]; rw [hu]
    exact congrArg (_ + ·) (spineUses0_congr k vid (nv₁ + 1) (nv₂ + 1) _ _ k1 k2 kb1 kb2 khag)
  | .store t val addr k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    have hu := nodeArgsUses0_congr hag (.store t val addr k); dsimp only [nodeArgsUses0] at hu
    dsimp only [spineUses0]
    rw [hu, spineUses0_congr k vid nv₁ nv₂ v₁ v₂ h1 h2 hb1 hb2 hag]
  | .call fnSym as bs args k, vid, nv₁, nv₂, v₁, v₂, h1, h2, hb1, hb2, hag => by
    have hu := nodeArgsUses0_congr hag (.call fnSym as bs args k); dsimp only [nodeArgsUses0] at hu
    obtain ⟨k1, k2, kb1, kb2, khag⟩ := spineUses0_step_prep4 (c := bs.length) h1 h2 hb1 hb2 hag
    dsimp only [spineUses0]
    rw [hu, spineUses0_congr k vid _ _ _ _ k1 k2 kb1 kb2 khag]
  | .tailCall _ _ _, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
  | .jump _ _, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
  | .ret _, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
  | .exit _ _ _, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
  | .jnz _ _ _, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
  | .hlt, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
  | .group _ _, _, _, _, _, _, _, _, _, _, hag => nodeArgsUses0_congr hag _
termination_by n => sizeOf n

/-- Structural validity predicate for one `PreItem0` at state `nextVid`. -/
@[expose] def PreItemOk0 (ctx : LegalCtx0) (maxVid : Nat) (p : PreItem0) : Prop :=
  ∃ vT lT, p.venv.length = vT.length ∧ (∀ v ∈ p.venv, v.toNat < maxVid) ∧
    WfNode0 ctx vT lT p.node ∧ p.node.sigLensFitU32 = true ∧ p.node.noNegBool = true

/-- Sum of `spineUses0` across items matching scope `ds`. -/
@[expose] def sameScopeSpineSum0 (vid : UInt32) (ds : Nat) (nextVid : UInt32) :
    List PreItem0 → Nat
  | [] => 0
  | p :: rest =>
    (if ds = p.scope.toNat then spineUses0 vid p.venv nextVid p.node else 0) +
      sameScopeSpineSum0 vid ds nextVid rest

/-- Full `PrePass0` worklist invariant ensuring no `UInt32` overflows and exact use accounting. -/
structure PreWorkInv0 (ctx : LegalCtx0) (nextSc : UInt32) (st : PreSt0)
    (work : List PreItem0) : Prop where
  defScope_sz : st.defScope.size = st.nextVid.toNat
  uses_sz : st.uses.size = st.nextVid.toNat
  escaped_sz : st.escaped.size = st.nextVid.toNat
  defScope_lt : ∀ v < st.nextVid.toNat, st.defScope.getD v 0 < nextSc.toNat
  escaped_bit : ∀ v < st.nextVid.toNat, st.escaped.getD v 0 = 0 ∨ st.escaped.getD v 0 = 1
  scopes_nodup : (work.map PreItem0.scope).Nodup
  scopes_lt : ∀ p ∈ work, p.scope.toNat < nextSc.toNat
  items_ok : ∀ p ∈ work, PreItemOk0 ctx st.nextVid.toNat p
  nextVid_bound : st.nextVid.toNat + workBinderCount0 (work.map PreItem0.node) < 2 ^ 31
  nextSc_bound :
    nextSc.toNat + 2 * workNodeCount0 (work.map PreItem0.node) < 2 ^ 31 + 2 * work.length ∧
    workNodeCount0 (work.map PreItem0.node) < 2 ^ 30
  argCount_bound : workArgCount0 (work.map PreItem0.node) < 2 ^ 31
  uses_bound : ∀ v < st.nextVid.toNat,
    st.uses.getD v 0 + workArgCount0 (work.map PreItem0.node) < 2 ^ 31

theorem workPreNodeCount0_ge_len :
    ∀ (work : List PreItem0), work.length ≤ workNodeCount0 (work.map PreItem0.node)
  | [] => Nat.le_refl 0
  | p :: rest => by
    rw [List.length_cons, List.map_cons, Nat.add_comm _ 1]
    exact Nat.add_le_add (nodeCount0_pos p.node) (workPreNodeCount0_ge_len rest)

theorem sameScopeSpineSum0_eq_zero {vid : UInt32} {ds : Nat} {nxt : UInt32} :
    ∀ {work : List PreItem0},
      (∀ p ∈ work, p.scope.toNat ≠ ds) → sameScopeSpineSum0 vid ds nxt work = 0
  | [], _ => rfl
  | p :: rest, h => by
    have hp : ds ≠ p.scope.toNat := (h p List.mem_cons_self).symm
    have hr := sameScopeSpineSum0_eq_zero (vid := vid) (ds := ds) (nxt := nxt)
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    dsimp only [sameScopeSpineSum0]
    simp only [hp, ↓reduceIte, hr]

theorem sameScopeSpineSum0_congr_nv {vid : UInt32} {ds : Nat} {nv₁ nv₂ : UInt32} :
    ∀ {work : List PreItem0},
      vid.toNat < nv₁.toNat → nv₁.toNat ≤ nv₂.toNat →
      nv₂.toNat + workBinderCount0 (work.map PreItem0.node) < 2 ^ 32 →
      sameScopeSpineSum0 vid ds nv₂ work = sameScopeSpineSum0 vid ds nv₁ work
  | [], _, _, _ => rfl
  | p :: rest, h1, hle, hb => by
    rw [List.map_cons] at hb; dsimp only [workBinderCount0] at hb
    dsimp only [sameScopeSpineSum0]
    have hr := sameScopeSpineSum0_congr_nv (ds := ds) (work := rest) h1 hle (lt_of_add_lt_right4 hb)
    rw [hr]
    by_cases hds : ds = p.scope.toNat
    · simp only [hds, ↓reduceIte]
      have hb2p := lt_of_add_lt_left4 hb
      have hb1p := Nat.lt_of_le_of_lt (Nat.add_le_add_right hle _) hb2p
      rw [spineUses0_congr p.node vid nv₂ nv₁ p.venv p.venv (Nat.lt_of_lt_of_le h1 hle) h1
        hb2p hb1p (agreeBelow0_refl vid p.venv)]
    · simp only [hds, ↓reduceIte]

theorem blocksSigLensFitU32_mem {bodies : List (List Ty0 × TFlat0)}
    (h : blocksSigLensFitU32 bodies = true) {pts : List Ty0} {b : TFlat0} (hm : (pts, b) ∈ bodies) :
    pts.length < 2 ^ 32 ∧ b.sigLensFitU32 = true := by
  induction bodies with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨pts0, b0⟩
    dsimp only [blocksSigLensFitU32, listLenFitsU32] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq; exact h.1
    · exact ih h.2 hrest

theorem blocksNoNegBool_mem {bodies : List (List Ty0 × TFlat0)}
    (h : blocksNoNegBool bodies = true) {pts : List Ty0} {b : TFlat0} (hm : (pts, b) ∈ bodies) :
    b.noNegBool = true := by
  induction bodies with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨pts0, b0⟩
    dsimp only [blocksNoNegBool] at h; rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq; exact h.1
    · exact ih h.2 hrest

theorem wfNode0_group_inv {ctx : LegalCtx0} {vT : List Ty0}
    {lT : List (List Ty0)} {bodies : List (List Ty0 × TFlat0)} {k : TFlat0}
    (hwf : WfNode0 ctx vT lT (.group bodies k))
    (hfit : (TFlat0.group bodies k).sigLensFitU32 = true)
    (hnb : (TFlat0.group bodies k).noNegBool = true) :
    WfNode0 ctx vT (legalAddSigs0 bodies lT) k ∧
    k.sigLensFitU32 = true ∧ k.noNegBool = true ∧
    (∀ entry ∈ bodies,
      entry.1.length < 2 ^ 32 ∧
      WfNode0 ctx (pushTys0 entry.1 vT) (legalAddSigs0 bodies lT) entry.2 ∧
      entry.2.sigLensFitU32 = true ∧ entry.2.noNegBool = true) := by
  cases hwf with
  | group hbs hk =>
    dsimp only [TFlat0.sigLensFitU32] at hfit; rw [Bool.and_eq_true] at hfit
    dsimp only [TFlat0.noNegBool] at hnb; rw [Bool.and_eq_true] at hnb
    refine ⟨hk, hfit.2, hnb.2, fun ⟨pts, b⟩ hm => ?_⟩
    have hf := blocksSigLensFitU32_mem hfit.1 hm
    have hnb_b := blocksNoNegBool_mem hnb.1 hm
    exact ⟨hf.1, hbs (pts, b) hm, hf.2, hnb_b⟩

private theorem let1_noNegBool {op : OpCode0} {args : List Arg0} {k : TFlat0}
    (h : (TFlat0.let1 op args k).noNegBool = true) : k.noNegBool = true := by
  cases op with
  | un u t =>
    cases u <;> cases t <;>
      (dsimp only [TFlat0.noNegBool] at h; first | exact h | cases h)
  | _ => dsimp only [TFlat0.noNegBool] at h; exact h

theorem pushTypes_length : ∀ (ts acc : List Ty0),
    (pushTypes ts acc).length = acc.length + ts.length
  | [], acc => rfl
  | t :: rest, acc => by
    dsimp only [pushTypes]
    rw [pushTypes_length rest (t :: acc), List.length_cons, List.length_cons, ← add_succ_comm4]

theorem wfNode0_lin_inv {ctx : LegalCtx0} {vT : List Ty0} {lT : List (List Ty0)}
    {node : TFlat0} (hwf : WfNode0 ctx vT lT node)
    (hfit : node.sigLensFitU32 = true)
    (hnb : node.noNegBool = true) (hlin : isTerm0 node = false)
    (hnj : ∀ c t e, node ≠ .jnz c t e) (hng : ∀ bodies k, node ≠ .group bodies k) :
    (linCnt0 node).toNat < 2 ^ 32 ∧
    (legalNextVenv0 node vT).length = vT.length + (linCnt0 node).toNat ∧
    WfNode0 ctx (legalNextVenv0 node vT) lT (linK0 node) ∧
    (linK0 node).sigLensFitU32 = true ∧
    (linK0 node).noNegBool = true ∧
    binderCount0 (linK0 node) + (linCnt0 node).toNat = binderCount0 node ∧
    argCount0 (linK0 node) ≤ argCount0 node ∧
    nodeCount0 (linK0 node) + 1 = nodeCount0 node ∧
    maxJumpArity0 (linK0 node) = maxJumpArity0 node := by
  cases node with
  | let1 op args k =>
    cases hwf with
    | let1 _ hk =>
      dsimp only [linCnt0, legalNextVenv0, linK0, binderCount0, argCount0, nodeCount0,
        maxJumpArity0]
      exact ⟨by decide, List.length_cons, hk, hfit, let1_noNegBool hnb,
        Nat.add_comm _ 1, Nat.le_add_left _ _, Nat.add_comm _ 1, rfl⟩
  | let2Umulw64 a b k =>
    cases hwf with
    | let2Umulw64 _ _ hk =>
      dsimp only [linCnt0, legalNextVenv0, linK0, binderCount0, argCount0, nodeCount0,
        maxJumpArity0]
      exact ⟨by decide, by rw [List.length_cons, List.length_cons]; rfl, hk, hfit, hnb,
        Nat.add_comm _ 2, Nat.le_add_left _ _, Nat.add_comm _ 1, rfl⟩
  | load t addr k =>
    cases hwf with
    | load _ hk =>
      dsimp only [linCnt0, legalNextVenv0, linK0, binderCount0, argCount0, nodeCount0,
        maxJumpArity0]
      exact ⟨by decide, List.length_cons, hk, hfit, hnb,
        Nat.add_comm _ 1, Nat.le_add_left _ _, Nat.add_comm _ 1, rfl⟩
  | store t val addr k =>
    cases hwf with
    | store _ _ hk =>
      dsimp only [linCnt0, legalNextVenv0, linK0, binderCount0, argCount0, nodeCount0,
        maxJumpArity0]
      exact ⟨by decide, rfl, hk, hfit, hnb,
        Nat.add_zero _, Nat.le_add_left _ _, Nat.add_comm _ 1, rfl⟩
  | call fnSym as bs args k =>
    cases hwf with
    | call _ _ _ _ hk =>
      dsimp only [TFlat0.sigLensFitU32, listLenFitsU32] at hfit
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfit
      have hcnt : (tyLenU0 bs 0).toNat = bs.length := tyLenU0_eq_of_lt hfit.1.2
      dsimp only [linCnt0, legalNextVenv0, linK0, binderCount0, argCount0, nodeCount0,
        maxJumpArity0]
      rw [hcnt]
      exact ⟨hfit.1.2, by rw [pushTys0_eq_pushTypes, pushTypes_length], hk, hfit.2, hnb,
        Nat.add_comm _ _, Nat.le_add_left _ _, Nat.add_comm _ 1, rfl⟩
  | jnz _ _ _ => exact absurd rfl (hnj _ _ _)
  | group _ _ => exact absurd rfl (hng _ _)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

theorem nodeArgsUses0_add_linK0_le (vid : UInt32) (venv : List UInt32)
    {n : TFlat0} (hlin : isTerm0 n = false)
    (hnj : ∀ c t e, n ≠ .jnz c t e) (hng : ∀ bs k, n ≠ .group bs k) :
    nodeArgsUses0 vid venv n + argCount0 (linK0 n) ≤ argCount0 n := by
  cases n with
  | let1 _ args k | call _ _ _ args k =>
    exact Nat.add_le_add_right (argsUses0_le_length vid venv args) _
  | let2Umulw64 a b k | store _ a b k =>
    exact Nat.add_le_add_right
      (Nat.add_le_add (argUses0_le_one4 vid venv a) (argUses0_le_one4 vid venv b)) _
  | load _ addr k => exact Nat.add_le_add_right (argUses0_le_one4 vid venv addr) _
  | jnz _ _ _ => exact absurd rfl (hnj _ _ _)
  | group _ _ => exact absurd rfl (hng _ _)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

theorem spineUses0_lin (vid : UInt32) (venv : List UInt32) (nv : UInt32)
    {n : TFlat0} (hlin : isTerm0 n = false)
    (hnj : ∀ c t e, n ≠ .jnz c t e) (hng : ∀ bs k, n ≠ .group bs k)
    (hfit : n.sigLensFitU32 = true) :
    spineUses0 vid venv nv n =
      nodeArgsUses0 vid venv n +
        spineUses0 vid (pushFreshVids0 (linCnt0 n).toNat nv venv)
          (nv + UInt32.ofNat (linCnt0 n).toNat) (linK0 n) := by
  cases n with
  | let1 _ _ _ | let2Umulw64 _ _ _ | load _ _ _ => rfl
  | store _ _ _ _ =>
    dsimp only [spineUses0, linCnt0, linK0, nodeArgsUses0, pushFreshVids0]
    rw [UInt32.toNat_zero, u32_add_zero]; rfl
  | call _ _ bs _ _ =>
    dsimp only [TFlat0.sigLensFitU32, listLenFitsU32] at hfit
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfit
    dsimp only [spineUses0, linCnt0, linK0, nodeArgsUses0]
    rw [tyLenU0_eq_of_lt hfit.1.2]
  | jnz _ _ _ => exact absurd rfl (hnj _ _ _)
  | group _ _ => exact absurd rfl (hng _ _)
  | tailCall _ _ _ | jump _ _ | ret _ | exit _ _ _ | hlt => cases hlin

end LeanQbe.T.Bootstrap0
