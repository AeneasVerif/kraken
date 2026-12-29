/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioExecBundle

/-!
# Flat Let-DAG & Depth-3 4-Ary Strict-CPS Symbolic State (`KrakenKit.BioSymTreeBase`)

Core data structures and verified algebraic invariants for `KrakenKit.BioSymExec`:
1. **Flat Let-DAG (`SymBinOp`, `SymNode`, `SymDag`, `SymVal`):** O(1) push reverse-list DAG
   covering all 16 RV32IM 32-bit operations (`lit`, `var`, `add`, `sub`, `xor`, `and`, `or`,
   `sltu`, `slt`, `sll`, `srl`, `sra`, `mul`, `mulh`, `mulhsu`, `mulhu`) with exact constant
   folding and stack-pointer offset arithmetic (`ptr ± const`).
2. **Depth-3 4-Ary Strict-CPS Register Tree (`RegTree18`):** covers `x0..x15, x26, x27` with
   max 4 match arms and `set_option genSizeOf false` (zero matcher or `.olean.private` bloat).
3. **4-Ary Strict-CPS Local SRAM Tree (`WordTree4`):** O(d) LSB-first functional word store.
4. **Symbolic BIO IO & Observation Records (`SymIoOp`, `SymObs`, `BioSymState`, `BioBlockResult`).**
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Flat Let-DAG (`SymBinOp`, `SymNode`, `SymDag`) & Algebraic `SymVal` -/

set_option genSizeOf false in
/-- Binary 32-bit RV32IM arithmetic/bitwise/shift/multiply operation tag. -/
inductive SymBinOp where
  | add | sub | xor | and | or | sltu | slt
  | sll | srl | sra | mul | mulh | mulhsu | mulhu
  deriving DecidableEq

set_option genSizeOf false in
/-- Flat let-DAG node representing a 32-bit RV32IM expression (strictly O(1) per instruction). -/
inductive SymNode where
  | lit (v : BitVec 32)
  | var (id : Nat)
  | add (a b : Nat)
  | sub (a b : Nat)
  | xor (a b : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  | sltu (a b : Nat)
  | slt (a b : Nat)
  | sll (a b : Nat)
  | srl (a b : Nat)
  | sra (a b : Nat)
  | mul (a b : Nat)
  | mulh (a b : Nat)
  | mulhsu (a b : Nat)
  | mulhu (a b : Nat)
  deriving DecidableEq

/-- Convert a `SymBinOp` and two DAG node indices into a `SymNode`. -/
noncomputable def SymBinOp.toNode : SymBinOp → Nat → Nat → SymNode
  | .add, a, b => .add a b
  | .sub, a, b => .sub a b
  | .xor, a, b => .xor a b
  | .and, a, b => .and a b
  | .or, a, b => .or a b
  | .sltu, a, b => .sltu a b
  | .slt, a, b => .slt a b
  | .sll, a, b => .sll a b
  | .srl, a, b => .srl a b
  | .sra, a, b => .sra a b
  | .mul, a, b => .mul a b
  | .mulh, a, b => .mulh a b
  | .mulhsu, a, b => .mulhsu a b
  | .mulhu, a, b => .mulhu a b

/-- Concrete 32-bit RV32IM semantics of `SymBinOp`. -/
noncomputable def SymBinOp.evalConcrete (op : SymBinOp) (a b : BitVec 32) : BitVec 32 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .xor => a ^^^ b
  | .and => a &&& b
  | .or => a ||| b
  | .sltu => if a.ult b then 1#32 else 0#32
  | .slt => if a.slt b then 1#32 else 0#32
  | .sll => a <<< (b.toNat % 32)
  | .srl => a.ushiftRight (b.toNat % 32)
  | .sra => a.sshiftRight (b.toNat % 32)
  | .mul => a * b
  | .mulh => rvMulh a b
  | .mulhsu => rvMulhsu a b
  | .mulhu => rvMulhu a b

/-- Concrete semantics of a single `SymNode` given input map `env` and child evaluator `get`. -/
noncomputable def evalSymNode (env : Nat → BitVec 32) (get : Nat → BitVec 32) :
    SymNode → BitVec 32
  | .lit v => v
  | .var id => env id
  | .add a b => get a + get b
  | .sub a b => get a - get b
  | .xor a b => get a ^^^ get b
  | .and a b => get a &&& get b
  | .or a b => get a ||| get b
  | .sltu a b => if (get a).ult (get b) then 1#32 else 0#32
  | .slt a b => if (get a).slt (get b) then 1#32 else 0#32
  | .sll a b => get a <<< ((get b).toNat % 32)
  | .srl a b => (get a).ushiftRight ((get b).toNat % 32)
  | .sra a b => (get a).sshiftRight ((get b).toNat % 32)
  | .mul a b => get a * get b
  | .mulh a b => rvMulh (get a) (get b)
  | .mulhsu a b => rvMulhsu (get a) (get b)
  | .mulhu a b => rvMulhu (get a) (get b)

theorem evalSymNode_toNode (env : Nat → BitVec 32) (get : Nat → BitVec 32)
    (op : SymBinOp) (a b : Nat) :
    evalSymNode env get (op.toNode a b) = op.evalConcrete (get a) (get b) := by
  cases op <;> rfl

/-- Reverse-list flat let-DAG (`revNodes` newest-first for O(1) push and O(N) bottom-up eval). -/
structure SymDag where
  revNodes : List SymNode
  size : Nat
  deriving DecidableEq

/-- Empty let-DAG. -/
noncomputable def SymDag.empty : SymDag := ⟨[], 0⟩

/-- O(1) append of a new `SymNode`, returning `(dag', newIdx)`. -/
noncomputable def SymDag.push (d : SymDag) (n : SymNode) : SymDag × Nat :=
  ({ revNodes := n :: d.revNodes, size := d.size + 1 }, d.size)

/-- Well-formedness invariant of `SymDag`: `revNodes.length = size`. -/
def SymDag.Wf (d : SymDag) : Prop :=
  d.revNodes.length = d.size

/-- Bottom-up single-pass linear evaluation of `revNodes`. -/
noncomputable def evalRevNodes (env : Nat → BitVec 32) :
    List SymNode → List (BitVec 32) × Nat
  | [] => ([], 0)
  | op :: rest =>
    let (vals, len) := evalRevNodes env rest
    let get (idx : Nat) : BitVec 32 :=
      if idx < len then vals.getD (len - 1 - idx) 0#32 else 0#32
    (evalSymNode env get op :: vals, len + 1)

theorem evalRevNodes_snd (env : Nat → BitVec 32) (ns : List SymNode) :
    (evalRevNodes env ns).2 = ns.length := by
  induction ns with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [evalRevNodes]
    exact congrArg Nat.succ ih

/-- Evaluate node `idx` in `SymDag` under input assignment `env`. -/
noncomputable def SymDag.eval (d : SymDag) (env : Nat → BitVec 32) (idx : Nat) : BitVec 32 :=
  let (vals, len) := evalRevNodes env d.revNodes
  if idx < len then vals.getD (len - 1 - idx) 0#32 else 0#32

theorem SymDag.wf_empty : SymDag.empty.Wf := rfl

theorem SymDag.wf_push {d : SymDag} (hwf : d.Wf) (n : SymNode) : (d.push n).1.Wf := by
  simpa [SymDag.Wf, SymDag.push] using congrArg Nat.succ hwf

theorem SymDag.eval_push_lt {d : SymDag} (hwf : d.Wf) (n : SymNode)
    (env : Nat → BitVec 32) {idx : Nat} (hlt : idx < d.size) :
    (d.push n).1.eval env idx = d.eval env idx := by
  have hlen : (evalRevNodes env d.revNodes).2 = d.size :=
    (evalRevNodes_snd env d.revNodes).trans hwf
  unfold SymDag.eval SymDag.push
  dsimp only [evalRevNodes]
  rcases hev : evalRevNodes env d.revNodes with ⟨vals, len⟩
  rw [hev] at hlen
  dsimp only at hlen ⊢
  subst hlen
  have hlt1 : idx < d.size + 1 := Nat.lt_succ_of_lt hlt
  have hsub : d.size + 1 - 1 - idx = (d.size - 1 - idx) + 1 := by omega
  simp only [hlt, hlt1, ↓reduceIte, hsub, List.getD_cons_succ]

theorem SymDag.eval_push_eq {d : SymDag} (hwf : d.Wf) (n : SymNode)
    (env : Nat → BitVec 32) :
    (d.push n).1.eval env d.size = evalSymNode env (d.eval env) n := by
  have hlen : (evalRevNodes env d.revNodes).2 = d.size :=
    (evalRevNodes_snd env d.revNodes).trans hwf
  unfold SymDag.eval SymDag.push
  dsimp only [evalRevNodes]
  rcases hev : evalRevNodes env d.revNodes with ⟨vals, len⟩
  rw [hev] at hlen
  dsimp only at hlen ⊢
  subst hlen
  have hlt1 : d.size < d.size + 1 := Nat.lt_succ_self d.size
  have hsub : d.size + 1 - 1 - d.size = 0 := by omega
  simp only [hlt1, ↓reduceIte, hsub, List.getD_cons_zero]

/-- Monotonic DAG extension relation: every existing node retains its exact value. -/
def SymDag.Extends (d₁ d₂ : SymDag) : Prop :=
  d₁.Wf ∧ d₂.Wf ∧ d₁.size ≤ d₂.size ∧
  ∀ (env : Nat → BitVec 32) (idx : Nat), idx < d₁.size → d₂.eval env idx = d₁.eval env idx

theorem SymDag.extends_refl {d : SymDag} (hwf : d.Wf) : d.Extends d :=
  ⟨hwf, hwf, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem SymDag.extends_trans {d₁ d₂ d₃ : SymDag}
    (h12 : d₁.Extends d₂) (h23 : d₂.Extends d₃) : d₁.Extends d₃ :=
  ⟨h12.1, h23.2.1, Nat.le_trans h12.2.2.1 h23.2.2.1, fun env idx hlt =>
    (h23.2.2.2 env idx (Nat.lt_of_lt_of_le hlt h12.2.2.1)).trans (h12.2.2.2 env idx hlt)⟩

theorem SymDag.extends_push {d : SymDag} (hwf : d.Wf) (n : SymNode) :
    d.Extends (d.push n).1 :=
  ⟨hwf, wf_push hwf n, Nat.le_succ _, fun env _ hlt => eval_push_lt hwf n env hlt⟩

/-- Build an initial symbolic `SymDag` pre-populated with `n` variables `var 0 .. var (n-1)`. -/
noncomputable def SymDag.withVars : Nat → SymDag
  | 0 => SymDag.empty
  | n + 1 => ((SymDag.withVars n).push (.var n)).1

theorem SymDag.withVars_wf (n : Nat) : (SymDag.withVars n).Wf := by
  induction n with
  | zero => exact SymDag.wf_empty
  | succ k ih => exact SymDag.wf_push ih (.var k)

theorem SymDag.withVars_size (n : Nat) : (SymDag.withVars n).size = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [SymDag.withVars, SymDag.push]
    exact congrArg Nat.succ ih

theorem SymDag.withVars_eval (n : Nat) (env : Nat → BitVec 32) {i : Nat} (hi : i < n) :
    (SymDag.withVars n).eval env i = env i := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · subst he
      have hP := SymDag.eval_push_eq (SymDag.withVars_wf i) (.var i) env
      rw [SymDag.withVars_size] at hP
      exact hP
    · have hlt : i < k := by omega
      have hL := SymDag.eval_push_lt (SymDag.withVars_wf k) (.var k) env
        ((SymDag.withVars_size k).symm ▸ hlt)
      exact hL.trans (ih hlt)

set_option genSizeOf false in
/-- Symbolic 32-bit register/slot value: concrete constant, stack-window pointer offset
(`memBase + off`), or flat let-DAG node index. -/
inductive SymVal where
  | const (v : BitVec 32)
  | ptr (off : BitVec 32)
  | node (idx : Nat)
  deriving DecidableEq

/-- Well-formedness of a `SymVal` with respect to `dag`. -/
def SymVal.Wf (dag : SymDag) : SymVal → Prop
  | .const _ | .ptr _ => True
  | .node idx => idx < dag.size

/-- Concrete 32-bit evaluation of a `SymVal`. -/
noncomputable def SymVal.eval (memBase : BitVec 32) (env : Nat → BitVec 32) (dag : SymDag) :
    SymVal → BitVec 32
  | .const v => v
  | .ptr off => memBase + off
  | .node idx => dag.eval env idx

theorem SymVal.wf_of_extends {d₁ d₂ : SymDag} {v : SymVal}
    (hext : d₁.Extends d₂) (hwf : v.Wf d₁) : v.Wf d₂ := by
  cases v with
  | const _ | ptr _ => trivial
  | node idx => exact Nat.lt_of_lt_of_le hwf hext.2.2.1

theorem SymVal.eval_of_extends {d₁ d₂ : SymDag} {v : SymVal}
    (memBase : BitVec 32) (env : Nat → BitVec 32)
    (hext : d₁.Extends d₂) (hwf : v.Wf d₁) :
    v.eval memBase env d₂ = v.eval memBase env d₁ := by
  cases v with
  | const _ | ptr _ => rfl
  | node idx => exact hext.2.2.2 env idx hwf

/-- Intern a non-pointer `SymVal` into `SymDag` (O(1): reuses existing `.node`, pushes `.lit`
for constants). -/
noncomputable def SymDag.intern (dag : SymDag) : SymVal → Option (SymDag × Nat)
  | .node idx => some (dag, idx)
  | .const v => some (dag.push (.lit v))
  | .ptr _ => none

theorem SymDag.intern_sound {dag dag' : SymDag} {v : SymVal} {idx : Nat}
    (hwf : dag.Wf) (hvwf : v.Wf dag) (hi : dag.intern v = some (dag', idx)) :
    dag.Extends dag' ∧ idx < dag'.size ∧
    ∀ memBase env, dag'.eval env idx = v.eval memBase env dag := by
  cases v with
  | node j =>
    simp only [SymDag.intern, Option.some.injEq, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩
    exact ⟨extends_refl hwf, hvwf, fun _ _ => rfl⟩
  | const c =>
    simp only [SymDag.intern, SymDag.push, Option.some.injEq, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩
    have hPush := eval_push_eq hwf (.lit c)
    refine ⟨extends_push hwf (.lit c), Nat.lt_succ_self _, fun _ env => ?_⟩
    exact hPush env
  | ptr _ => cases hi

noncomputable def SymDag.internBinOp (dag : SymDag) (op : SymBinOp) (a b : SymVal) :
    Option (SymDag × SymVal) :=
  match dag.intern a with
  | none => none
  | some (d1, ia) =>
    match d1.intern b with
    | none => none
    | some (d2, ib) =>
      let (d3, iOut) := d2.push (op.toNode ia ib)
      some (d3, .node iOut)

private theorem SymDag.internBinOp_sound {dag dag' : SymDag} {op : SymBinOp} {a b res : SymVal}
    (hwf : dag.Wf) (ha : a.Wf dag) (hb : b.Wf dag)
    (happ : dag.internBinOp op a b = some (dag', res)) :
    dag.Extends dag' ∧ res.Wf dag' ∧
    ∀ memBase env,
      res.eval memBase env dag' =
        op.evalConcrete (a.eval memBase env dag) (b.eval memBase env dag) := by
  unfold SymDag.internBinOp at happ
  cases h1 : dag.intern a with
  | none => simp [h1] at happ
  | some p1 =>
    rcases p1 with ⟨d1, ia⟩
    rw [h1] at happ
    dsimp only at happ
    cases h2 : d1.intern b with
    | none => simp [h2] at happ
    | some p2 =>
      rcases p2 with ⟨d2, ib⟩
      rw [h2] at happ
      simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      obtain ⟨he1, hia, hva⟩ := intern_sound hwf ha h1
      obtain ⟨he2, hib, hvb⟩ := intern_sound he1.2.1 (SymVal.wf_of_extends he1 hb) h2
      have he3 := extends_push he2.2.1 (op.toNode ia ib)
      refine ⟨extends_trans (extends_trans he1 he2) he3, Nat.lt_succ_self _, fun memBase env => ?_⟩
      dsimp only [SymVal.eval]
      have hPush := eval_push_eq he2.2.1 (op.toNode ia ib) env
      dsimp only [SymDag.push] at hPush
      rw [hPush, evalSymNode_toNode,
        he2.2.2.2 env ia hia, hva memBase env, hvb memBase env,
        SymVal.eval_of_extends memBase env he1 hb]
      rfl

/-- Apply a binary RV32IM operation symbolically with exact constant folding, stack-pointer
offset arithmetic (`ptr ± const`), and O(1) let-DAG sharing. -/
noncomputable def SymDag.applyBinOp (dag : SymDag) (op : SymBinOp) (a b : SymVal) :
    Option (SymDag × SymVal) :=
  match a, b with
  | .const va, .const vb => some (dag, .const (op.evalConcrete va vb))
  | .ptr off, .const c =>
    match op with
    | .add => some (dag, .ptr (off + c))
    | .sub => some (dag, .ptr (off - c))
    | _ => none
  | .const c, .ptr off =>
    match op with
    | .add => some (dag, .ptr (c + off))
    | _ => none
  | _, _ => dag.internBinOp op a b

theorem SymDag.applyBinOp_sound {dag dag' : SymDag} {op : SymBinOp} {a b res : SymVal}
    (hwf : dag.Wf) (ha : a.Wf dag) (hb : b.Wf dag)
    (happ : dag.applyBinOp op a b = some (dag', res)) :
    dag.Extends dag' ∧ res.Wf dag' ∧
    ∀ memBase env,
      res.eval memBase env dag' =
        op.evalConcrete (a.eval memBase env dag) (b.eval memBase env dag) := by
  unfold SymDag.applyBinOp at happ
  cases a with
  | const va =>
    cases b with
    | const vb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      exact ⟨extends_refl hwf, trivial, fun _ _ => rfl⟩
    | ptr off =>
      cases op <;> try (cases happ; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      refine ⟨extends_refl hwf, trivial, fun memBase _ => ?_⟩
      dsimp only [SymVal.eval, SymBinOp.evalConcrete]
      rw [BitVec.add_comm va (memBase + off), BitVec.add_assoc, BitVec.add_comm off va]
    | node jb => exact internBinOp_sound hwf ha hb happ
  | ptr off =>
    cases b with
    | const c =>
      cases op <;> try (cases happ; done)
      · simp only [Option.some.injEq, Prod.mk.injEq] at happ
        rcases happ with ⟨rfl, rfl⟩
        refine ⟨extends_refl hwf, trivial, fun memBase _ => ?_⟩
        dsimp only [SymVal.eval, SymBinOp.evalConcrete]
        exact (BitVec.add_assoc memBase off c).symm
      · simp only [Option.some.injEq, Prod.mk.injEq] at happ
        rcases happ with ⟨rfl, rfl⟩
        refine ⟨extends_refl hwf, trivial, fun memBase _ => ?_⟩
        dsimp only [SymVal.eval, SymBinOp.evalConcrete]
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    | ptr _ => exact internBinOp_sound hwf ha hb happ
    | node _ => exact internBinOp_sound hwf ha hb happ
  | node ja => exact internBinOp_sound hwf ha hb happ

theorem SymDag.intern_wf {dag dag' : SymDag} {v : SymVal} {i : Nat}
    (hwf : dag.Wf) (h : dag.intern v = some (dag', i)) : dag'.Wf := by
  unfold SymDag.intern at h
  split at h
  · cases h
    exact hwf
  · simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ SymDag.wf_push hwf (.lit _)
  · cases h

theorem SymDag.applyBinOp_wf {dag dag' : SymDag} {op : SymBinOp} {a b r : SymVal}
    (hwf : dag.Wf) (h : dag.applyBinOp op a b = some (dag', r)) : dag'.Wf := by
  have hin : ∀ {d d' : SymDag} {x y z : SymVal},
      d.Wf → d.internBinOp op x y = some (d', z) → d'.Wf := by
    intro d d' x y z hd hi
    unfold SymDag.internBinOp at hi
    split at hi
    · cases hi
    · rename_i d1 ia h1
      split at hi
      · cases hi
      · rename_i d2 ib h2
        simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at hi
        exact hi.1 ▸ SymDag.wf_push (SymDag.intern_wf (SymDag.intern_wf hd h1) h2) _
  unfold SymDag.applyBinOp at h
  split at h
  · cases h
    exact hwf
  · split at h <;> cases h
    all_goals exact hwf
  · split at h <;> cases h
    exact hwf
  · exact hin hwf h

/-! ## 2. Depth-3 4-Ary Strict-CPS Register Tree `RegTree18` (`x0..x15, x26, x27`) -/

private theorem nat_lt4_cases {n : Nat} (h : n < 4) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
  omega

set_option genSizeOf false in
/-- 4-register leaf quad (max 4 match arms). -/
structure SymQuad where
  r0 : SymVal
  r1 : SymVal
  r2 : SymVal
  r3 : SymVal
  deriving DecidableEq

noncomputable def SymQuad.get (q : SymQuad) (i : Nat) : SymVal :=
  match i with
  | 0 => q.r0
  | 1 => q.r1
  | 2 => q.r2
  | _ => q.r3

noncomputable def SymQuad.withSet {α : Type} (q : SymQuad) (i : Nat) (v : SymVal)
    (k : SymQuad → α) : α :=
  match q with
  | ⟨a, b, c, d⟩ =>
    match i with
    | 0 => k ⟨v, b, c, d⟩
    | 1 => k ⟨a, v, c, d⟩
    | 2 => k ⟨a, b, v, d⟩
    | _ => k ⟨a, b, c, v⟩

noncomputable def SymQuad.set (q : SymQuad) (i : Nat) (v : SymVal) : SymQuad :=
  q.withSet i v id

theorem SymQuad.withSet_eq {α : Type} (q : SymQuad) (i : Nat) (v : SymVal) (k : SymQuad → α) :
    q.withSet i v k = k (q.set i v) := by
  cases q
  match i with | 0 | 1 | 2 | _ + 3 => rfl

theorem SymQuad.get_set (q : SymQuad) (i j : Nat) (v : SymVal) (hi : i < 4) (hj : j < 4) :
    (q.set i v).get j = if j = i then v else q.get j := by
  cases q
  rcases nat_lt4_cases hi with rfl | rfl | rfl | rfl <;>
    rcases nat_lt4_cases hj with rfl | rfl | rfl | rfl <;> rfl

set_option genSizeOf false in
/-- 16-register 4-ary bank (`x0..x15`, depth 2, max 4 match arms). -/
structure SymBank16 where
  q0 : SymQuad
  q1 : SymQuad
  q2 : SymQuad
  q3 : SymQuad
  deriving DecidableEq

noncomputable def SymBank16.get (b : SymBank16) (i : Nat) : SymVal :=
  let q := i / 4
  if q == 0 then b.q0.get (i % 4)
  else if q == 1 then b.q1.get (i % 4)
  else if q == 2 then b.q2.get (i % 4)
  else b.q3.get (i % 4)

noncomputable def SymBank16.withSet {α : Type} (b : SymBank16) (i : Nat) (v : SymVal)
    (k : SymBank16 → α) : α :=
  match b with
  | ⟨q0, q1, q2, q3⟩ =>
    let q := i / 4
    if q == 0 then q0.withSet (i % 4) v fun q0' => k ⟨q0', q1, q2, q3⟩
    else if q == 1 then q1.withSet (i % 4) v fun q1' => k ⟨q0, q1', q2, q3⟩
    else if q == 2 then q2.withSet (i % 4) v fun q2' => k ⟨q0, q1, q2', q3⟩
    else q3.withSet (i % 4) v fun q3' => k ⟨q0, q1, q2, q3'⟩

noncomputable def SymBank16.set (b : SymBank16) (i : Nat) (v : SymVal) : SymBank16 :=
  b.withSet i v id

theorem SymBank16.withSet_eq {α : Type} (b : SymBank16) (i : Nat) (v : SymVal)
    (k : SymBank16 → α) : b.withSet i v k = k (b.set i v) := by
  cases b
  dsimp only [SymBank16.withSet, SymBank16.set]
  split
  · rw [SymQuad.withSet_eq, SymQuad.withSet_eq]
    rfl
  · split
    · rw [SymQuad.withSet_eq, SymQuad.withSet_eq]
      rfl
    · split
      · rw [SymQuad.withSet_eq, SymQuad.withSet_eq]
        rfl
      · rw [SymQuad.withSet_eq, SymQuad.withSet_eq]
        rfl

private theorem symBank16_same_q (q : SymQuad) (i j : Nat) (v : SymVal) (hq : j / 4 = i / 4) :
    (q.set (i % 4) v).get (j % 4) = if j = i then v else q.get (j % 4) := by
  rw [SymQuad.get_set q (i % 4) (j % 4) v (Nat.mod_lt i (by decide)) (Nat.mod_lt j (by decide))]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
  · have hne : j % 4 ≠ i % 4 := fun hm => h (by
      rw [← Nat.div_add_mod j 4, ← Nat.div_add_mod i 4, hq, hm])
    simp only [h, hne, ↓reduceIte]

theorem SymBank16.get_set (b : SymBank16) (i j : Nat) (v : SymVal)
    (hi : i < 16) (hj : j < 16) :
    (b.set i v).get j = if j = i then v else b.get j := by
  cases b with
  | mk q0 q1 q2 q3 =>
    dsimp only [SymBank16.set, SymBank16.withSet, SymBank16.get]
    have h1 : i / 4 < 4 := by omega
    have h2 : j / 4 < 4 := by omega
    have hNe : ∀ a b : Nat, i / 4 = a → j / 4 = b → a ≠ b → j ≠ i :=
      fun _ _ ha hb hab heq => hab (ha.symm.trans ((congrArg (· / 4) heq.symm).trans hb))
    rcases nat_lt4_cases h1 with hi4 | hi4 | hi4 | hi4 <;>
      rcases nat_lt4_cases h2 with hj4 | hj4 | hj4 | hj4 <;>
      (simp only [hi4, hj4, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
        show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true]
       rw [SymQuad.withSet_eq]
       dsimp only [id]) <;>
      first
      | exact symBank16_same_q _ i j v (hj4.trans hi4.symm)
      | exact (ite_eq_right fun h => absurd h (hNe _ _ hi4 hj4 (by decide))).symm

set_option genSizeOf false in
/-- Depth-3 4-ary strict-CPS register tree covering all 18 BIO GPR + scratch registers
(`x0..x15`, `x26 = gpioMask`, `x27 = eventMask`). Max 4 match arms everywhere. -/
structure RegTree18 where
  lo : SymBank16
  x26 : SymVal
  x27 : SymVal
  deriving DecidableEq

/-- Predicate identifying the 18 symbolic GPR + scratch registers (`x0..x15, x26, x27`). -/
noncomputable def isSymGpr (r : Reg) : Bool :=
  r.toNat < 16 || r == .x26 || r == .x27

noncomputable def RegTree18.get (rt : RegTree18) (r : Reg) : SymVal :=
  let i := r.toFin.val
  if i == 0 then .const 0#32
  else if i < 16 then rt.lo.get i
  else if i == 26 then rt.x26
  else if i == 27 then rt.x27
  else .const 0#32

noncomputable def RegTree18.withSet {α : Type} (rt : RegTree18) (r : Reg) (v : SymVal)
    (k : RegTree18 → α) : α :=
  let i := r.toFin.val
  if i == 0 then k rt
  else match rt with
    | ⟨lo, s26, s27⟩ =>
      if i < 16 then lo.withSet i v fun lo' => k ⟨lo', s26, s27⟩
      else if i == 26 then k ⟨lo, v, s27⟩
      else if i == 27 then k ⟨lo, s26, v⟩
      else k ⟨lo, s26, s27⟩

noncomputable def RegTree18.set (rt : RegTree18) (r : Reg) (v : SymVal) : RegTree18 :=
  rt.withSet r v id

/-- Construct a `RegTree18` from an initializer `f : Reg → SymVal`. -/
noncomputable def RegTree18.ofFn (f : Reg → SymVal) : RegTree18 :=
  { lo := { q0 := ⟨.const 0#32, f .x1, f .x2, f .x3⟩
            q1 := ⟨f .x4, f .x5, f .x6, f .x7⟩
            q2 := ⟨f .x8, f .x9, f .x10, f .x11⟩
            q3 := ⟨f .x12, f .x13, f .x14, f .x15⟩ }
    x26 := f .x26
    x27 := f .x27 }

theorem RegTree18.withSet_eq {α : Type} (rt : RegTree18) (r : Reg) (v : SymVal)
    (k : RegTree18 → α) : rt.withSet r v k = k (rt.set r v) := by
  dsimp only [RegTree18.withSet, RegTree18.set]
  split
  · rfl
  · cases rt
    split
    · rw [SymBank16.withSet_eq, SymBank16.withSet_eq]
      rfl
    · split <;> first | rfl | (split <;> rfl)

theorem RegTree18.get_set (rt : RegTree18) (r r' : Reg) (v : SymVal) :
    (rt.set r v).get r' =
      if r = r' ∧ r ≠ .x0 ∧ isSymGpr r = true then v else rt.get r' := by
  have hfinEq : ∀ a b : Reg, a.toFin.val = b.toFin.val ↔ a = b := fun a b => by
    constructor
    · intro h
      exact Reg.toFin_inj.mp (Fin.ext h)
    · intro h
      subst h
      rfl
  cases rt with
  | mk lo s26 s27 =>
    dsimp only [RegTree18.set, RegTree18.withSet, RegTree18.get]
    by_cases hr0 : r.toFin.val = 0
    · have hrx : r = .x0 := (hfinEq r .x0).mp hr0
      subst hrx
      have h0b : (Reg.x0.toFin.val == 0) = true := rfl
      simp only [h0b, ↓reduceIte, id, ne_eq, not_true_eq_false, false_and, and_false]
    · have hr0b : (r.toFin.val == 0) = false := beq_false_of_ne hr0
      have hrne : r ≠ .x0 := fun h => hr0 ((hfinEq r .x0).mpr h)
      simp only [hr0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : r.toFin.val < 16
      · have hgpr : isSymGpr r = true := by
          unfold isSymGpr
          have h1n : r.toNat < 16 := h1
          simp [h1n]
        simp only [h1, ↓reduceIte, SymBank16.withSet_eq, id, hgpr, and_true]
        by_cases hj0 : r'.toFin.val = 0
        · have hjx : r' = .x0 := (hfinEq r' .x0).mp hj0
          subst hjx
          have h0b : (Reg.x0.toFin.val == 0) = true := rfl
          simp [h0b, hrne]
        · have hj0b : (r'.toFin.val == 0) = false := beq_false_of_ne hj0
          simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : r'.toFin.val < 16
          · simp only [h2, ↓reduceIte]
            rw [SymBank16.get_set _ _ _ _ h1 h2]
            by_cases he : r = r'
            · subst he
              simp [hrne]
            · have hneV : r'.toFin.val ≠ r.toFin.val := fun h => he ((hfinEq r' r).mp h).symm
              simp [he, hneV]
          · simp only [h2, ↓reduceIte]
            have hne : r ≠ r' := fun h => h2 (h ▸ h1)
            simp [hne]
      · simp only [h1, ↓reduceIte]
        by_cases h26 : r.toFin.val = 26
        · have hr26 : r = .x26 := (hfinEq r .x26).mp h26
          subst hr26
          have h26b : (Reg.x26.toFin.val == 26) = true := rfl
          have hg26 : isSymGpr .x26 = true := rfl
          simp only [h26b, ↓reduceIte, id, hg26, and_true]
          by_cases he : Reg.x26 = r'
          · subst he
            have h0b : (Reg.x26.toFin.val == 0) = false := rfl
            have hn16 : ¬ (Reg.x26.toFin.val < 16) := by decide
            simp [h0b, hn16, h26b]
          · have hne26 : (r'.toFin.val == 26) = false :=
              beq_false_of_ne fun h => he ((hfinEq r' .x26).mp h).symm
            simp [he, hne26]
        · have h26b : (r.toFin.val == 26) = false := beq_false_of_ne h26
          simp only [h26b, Bool.false_eq_true, ↓reduceIte]
          by_cases h27 : r.toFin.val = 27
          · have hr27 : r = .x27 := (hfinEq r .x27).mp h27
            subst hr27
            have h27b : (Reg.x27.toFin.val == 27) = true := rfl
            have hg27 : isSymGpr .x27 = true := rfl
            simp only [h27b, ↓reduceIte, id, hg27, and_true]
            by_cases he : Reg.x27 = r'
            · subst he
              have h0b : (Reg.x27.toFin.val == 0) = false := rfl
              have hn16 : ¬ (Reg.x27.toFin.val < 16) := by decide
              have hne26 : (Reg.x27.toFin.val == 26) = false := rfl
              simp [h0b, hn16, hne26, h27b]
            · have hne27 : (r'.toFin.val == 27) = false :=
                beq_false_of_ne fun h => he ((hfinEq r' .x27).mp h).symm
              simp [he, hne27]
          · have h27b : (r.toFin.val == 27) = false := beq_false_of_ne h27
            have hngpr : isSymGpr r = false := by
              cases r <;> first
                | rfl
                | exact absurd (by decide) h1
                | exact absurd rfl h26
                | exact absurd rfl h27
            simp only [h27b, Bool.false_eq_true, ↓reduceIte, id, hngpr, and_false]

/-- Well-formedness of every register entry in `RegTree18` against `dag`. -/
def RegTree18.Wf (dag : SymDag) (rt : RegTree18) : Prop :=
  ∀ r : Reg, (rt.get r).Wf dag

theorem RegTree18.wf_of_extends {d₁ d₂ : SymDag} {rt : RegTree18}
    (hext : d₁.Extends d₂) (hwf : rt.Wf d₁) : rt.Wf d₂ :=
  fun r => SymVal.wf_of_extends hext (hwf r)

theorem RegTree18.wf_set {dag : SymDag} {rt : RegTree18} {r : Reg} {v : SymVal}
    (hrt : rt.Wf dag) (hv : v.Wf dag) : (rt.set r v).Wf dag := by
  intro r'
  rw [RegTree18.get_set]
  split
  · exact hv
  · exact hrt r'

/-! ## 3. 4-Ary Strict-CPS Stack/Scratchpad Tree `WordTree4` -/

set_option genSizeOf false in
/-- Depth-`d` 4-ary functional radix tree over `SymVal` covering `4^d` local SRAM word slots. -/
inductive WordTree4 where
  | leaf (v : SymVal)
  | node (c0 c1 c2 c3 : WordTree4)
  deriving DecidableEq

/-- O(d) LSB-first (`i % 4`, `i / 4`) lookup in `WordTree4`. -/
noncomputable def WordTree4.get : Nat → WordTree4 → Nat → SymVal
  | _, .leaf v, _ => v
  | 0, .node c0 _ _ _, _ => c0.get 0 0
  | d + 1, .node c0 c1 c2 c3, i =>
    let r := i % 4
    if r == 0 then c0.get d (i / 4)
    else if r == 1 then c1.get d (i / 4)
    else if r == 2 then c2.get d (i / 4)
    else c3.get d (i / 4)

noncomputable def WordTree4.withChild0 {β : Type} :
    WordTree4 → WordTree4 → WordTree4 → WordTree4 → (WordTree4 → β) → β
  | .leaf v, c1, c2, c3, k => k (.node (.leaf v) c1 c2 c3)
  | .node d0 d1 d2 d3, c1, c2, c3, k => k (.node (.node d0 d1 d2 d3) c1 c2 c3)

noncomputable def WordTree4.withChild1 {β : Type} (c0 : WordTree4) :
    WordTree4 → WordTree4 → WordTree4 → (WordTree4 → β) → β
  | .leaf v, c2, c3, k => k (.node c0 (.leaf v) c2 c3)
  | .node d0 d1 d2 d3, c2, c3, k => k (.node c0 (.node d0 d1 d2 d3) c2 c3)

noncomputable def WordTree4.withChild2 {β : Type} (c0 c1 : WordTree4) :
    WordTree4 → WordTree4 → (WordTree4 → β) → β
  | .leaf v, c3, k => k (.node c0 c1 (.leaf v) c3)
  | .node d0 d1 d2 d3, c3, k => k (.node c0 c1 (.node d0 d1 d2 d3) c3)

noncomputable def WordTree4.withChild3 {β : Type} (c0 c1 c2 : WordTree4) :
    WordTree4 → (WordTree4 → β) → β
  | .leaf v, k => k (.node c0 c1 c2 (.leaf v))
  | .node d0 d1 d2 d3, k => k (.node c0 c1 c2 (.node d0 d1 d2 d3))

/-- Strict-CPS O(d) LSB-first update in `WordTree4` (max 4 arms, zero thunk buildup). -/
noncomputable def WordTree4.withSet {β : Type} :
    Nat → WordTree4 → Nat → SymVal → (WordTree4 → β) → β
  | 0, _, _, v, k => k (.leaf v)
  | d + 1, .node c0 c1 c2 c3, i, v, k =>
    let r := i % 4
    if r == 0 then c0.withSet d (i / 4) v fun c0' => WordTree4.withChild0 c0' c1 c2 c3 k
    else if r == 1 then c1.withSet d (i / 4) v fun c1' => WordTree4.withChild1 c0 c1' c2 c3 k
    else if r == 2 then c2.withSet d (i / 4) v fun c2' => WordTree4.withChild2 c0 c1 c2' c3 k
    else c3.withSet d (i / 4) v fun c3' => WordTree4.withChild3 c0 c1 c2 c3' k
  | d + 1, .leaf v0, i, v, k =>
    let l := WordTree4.leaf v0
    let r := i % 4
    if r == 0 then l.withSet d (i / 4) v fun c0' => WordTree4.withChild0 c0' l l l k
    else if r == 1 then l.withSet d (i / 4) v fun c1' => WordTree4.withChild1 l c1' l l k
    else if r == 2 then l.withSet d (i / 4) v fun c2' => WordTree4.withChild2 l l c2' l k
    else l.withSet d (i / 4) v fun c3' => WordTree4.withChild3 l l l c3' k

/-- O(d) LSB-first update in `WordTree4`. -/
noncomputable def WordTree4.set (d : Nat) (t : WordTree4) (i : Nat) (v : SymVal) : WordTree4 :=
  t.withSet d i v id

/-- Construct a full depth-`d` `WordTree4` covering `0 .. 4^d - 1` from `f`. -/
noncomputable def WordTree4.ofFn : Nat → (Nat → SymVal) → WordTree4
  | 0, f => .leaf (f 0)
  | d + 1, f =>
    .node (ofFn d (fun k => f (4 * k)))
          (ofFn d (fun k => f (4 * k + 1)))
          (ofFn d (fun k => f (4 * k + 2)))
          (ofFn d (fun k => f (4 * k + 3)))

private theorem WordTree4.withChild0_eq {β : Type} (c0 c1 c2 c3 : WordTree4)
    (k : WordTree4 → β) : WordTree4.withChild0 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by
  cases c0 <;> rfl

private theorem WordTree4.withChild1_eq {β : Type} (c0 c1 c2 c3 : WordTree4)
    (k : WordTree4 → β) : WordTree4.withChild1 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by
  cases c1 <;> rfl

private theorem WordTree4.withChild2_eq {β : Type} (c0 c1 c2 c3 : WordTree4)
    (k : WordTree4 → β) : WordTree4.withChild2 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by
  cases c2 <;> rfl

private theorem WordTree4.withChild3_eq {β : Type} (c0 c1 c2 c3 : WordTree4)
    (k : WordTree4 → β) : WordTree4.withChild3 c0 c1 c2 c3 k = k (.node c0 c1 c2 c3) := by
  cases c3 <;> rfl

theorem WordTree4.withSet_eq {β : Type} :
    ∀ (d : Nat) (t : WordTree4) (i : Nat) (v : SymVal) (k : WordTree4 → β),
      t.withSet d i v k = k (t.set d i v)
  | 0, _, _, _, _ => rfl
  | d + 1, .node c0 c1 c2 c3, i, v, k => by
    dsimp only [WordTree4.withSet, WordTree4.set]
    split
    · rw [withSet_eq, withSet_eq, withChild0_eq, withChild0_eq]
      rfl
    · split
      · rw [withSet_eq, withSet_eq, withChild1_eq, withChild1_eq]
        rfl
      · split
        · rw [withSet_eq, withSet_eq, withChild2_eq, withChild2_eq]
          rfl
        · rw [withSet_eq, withSet_eq, withChild3_eq, withChild3_eq]
          rfl
  | d + 1, .leaf v0, i, v, k => by
    dsimp only [WordTree4.withSet, WordTree4.set]
    split
    · rw [withSet_eq, withSet_eq, withChild0_eq, withChild0_eq]
      rfl
    · split
      · rw [withSet_eq, withSet_eq, withChild1_eq, withChild1_eq]
        rfl
      · split
        · rw [withSet_eq, withSet_eq, withChild2_eq, withChild2_eq]
          rfl
        · rw [withSet_eq, withSet_eq, withChild3_eq, withChild3_eq]
          rfl

private theorem wordTree4_set_step (d : Nat) (c0 c1 c2 c3 : WordTree4) (i : Nat) (v : SymVal) :
    WordTree4.set (d + 1) (.node c0 c1 c2 c3) i v =
      let r := i % 4
      if r == 0 then .node (c0.set d (i / 4) v) c1 c2 c3
      else if r == 1 then .node c0 (c1.set d (i / 4) v) c2 c3
      else if r == 2 then .node c0 c1 (c2.set d (i / 4) v) c3
      else .node c0 c1 c2 (c3.set d (i / 4) v) := by
  dsimp only [WordTree4.set, WordTree4.withSet]
  split
  · rw [WordTree4.withSet_eq, WordTree4.withChild0_eq]
    rfl
  · split
    · rw [WordTree4.withSet_eq, WordTree4.withChild1_eq]
      rfl
    · split
      · rw [WordTree4.withSet_eq, WordTree4.withChild2_eq]
        rfl
      · rw [WordTree4.withSet_eq, WordTree4.withChild3_eq]
        rfl

private theorem wordTree4_set_leaf (d : Nat) (v0 : SymVal) (i : Nat) (v : SymVal) :
    WordTree4.set (d + 1) (.leaf v0) i v =
      WordTree4.set (d + 1) (.node (.leaf v0) (.leaf v0) (.leaf v0) (.leaf v0)) i v := by
  rw [wordTree4_set_step]
  dsimp only [WordTree4.set, WordTree4.withSet]
  split
  · rw [WordTree4.withSet_eq, WordTree4.withChild0_eq]
    rfl
  · split
    · rw [WordTree4.withSet_eq, WordTree4.withChild1_eq]
      rfl
    · split
      · rw [WordTree4.withSet_eq, WordTree4.withChild2_eq]
        rfl
      · rw [WordTree4.withSet_eq, WordTree4.withChild3_eq]
        rfl

private theorem wordTree4_get_set_node (d : Nat)
    (ih : ∀ (t : WordTree4) (i j : Nat) (v : SymVal),
      i < 4 ^ d → j < 4 ^ d → (t.set d i v).get d j = if j = i then v else t.get d j)
    (c0 c1 c2 c3 : WordTree4) (i j : Nat) (v : SymVal)
    (hi : i < 4 ^ (d + 1)) (hj : j < 4 ^ (d + 1)) :
    (WordTree4.set (d + 1) (.node c0 c1 c2 c3) i v).get (d + 1) j =
      if j = i then v else (WordTree4.node c0 c1 c2 c3).get (d + 1) j := by
  rw [wordTree4_set_step]
  have hi4 : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hj4 : j % 4 < 4 := Nat.mod_lt j (by decide)
  have hiD : i / 4 < 4 ^ d := by
    have : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
    omega
  have hjD : j / 4 < 4 ^ d := by
    have : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
    omega
  have hSame : ∀ (c : WordTree4), j % 4 = i % 4 →
      (c.set d (i / 4) v).get d (j / 4) = if j = i then v else c.get d (j / 4) := fun c hmod => by
    rw [ih c (i / 4) (j / 4) v hiD hjD]
    by_cases he : j = i
    · subst he
      simp
    · have hne : j / 4 ≠ i / 4 := fun hdiv => he (by omega)
      simp [he, hne]
  have hDiff : ∀ a b : Nat, i % 4 = a → j % 4 = b → a ≠ b → j ≠ i :=
    fun _ _ ha hb hab he => hab (ha.symm.trans ((congrArg (· % 4) he.symm).trans hb))
  rcases nat_lt4_cases hi4 with him | him | him | him <;>
    rcases nat_lt4_cases hj4 with hjm | hjm | hjm | hjm <;>
    (simp only [him, beq_self_eq_true, ↓reduceIte,
       show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
       show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
       show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true]
     dsimp only [WordTree4.get]
     simp only [hjm, beq_self_eq_true, ↓reduceIte,
       show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
       show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
       show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true]) <;>
    first
    | exact hSame _ (hjm.trans him.symm)
    | exact (ite_eq_right fun h => absurd h (hDiff _ _ him hjm (by decide))).symm

theorem WordTree4.get_set (d : Nat) (t : WordTree4) (i j : Nat) (v : SymVal)
    (hi : i < 4 ^ d) (hj : j < 4 ^ d) :
    (t.set d i v).get d j = if j = i then v else t.get d j := by
  induction d generalizing t i j v with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    rfl
  | succ d ih =>
    cases t with
    | node c0 c1 c2 c3 => exact wordTree4_get_set_node d ih c0 c1 c2 c3 i j v hi hj
    | leaf v0 =>
      rw [wordTree4_set_leaf, wordTree4_get_set_node d ih (.leaf v0) (.leaf v0) (.leaf v0)
        (.leaf v0) i j v hi hj]
      split
      · rfl
      · dsimp only [WordTree4.get]
        split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem WordTree4.get_ofFn :
    ∀ (d : Nat) (f : Nat → SymVal) (i : Nat), i < 4 ^ d →
      (WordTree4.ofFn d f).get d i = f i
  | 0, f, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | d + 1, f, i, hi => by
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by decide)
    have hiD : i / 4 < 4 ^ d := by
      have : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
      omega
    dsimp only [WordTree4.ofFn, WordTree4.get]
    rcases nat_lt4_cases hi4 with hm | hm | hm | hm <;>
      simp only [hm, beq_self_eq_true, ↓reduceIte,
        show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
        show (2 == 1) = false from rfl, show (3 == 0) = false from rfl,
        show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true] <;>
      rw [WordTree4.get_ofFn d _ (i / 4) hiD] <;>
      exact congrArg f (by omega)

/-- Well-formedness of slots `0 .. nSlots - 1` of `WordTree4` against `dag`. -/
def WordTree4.SlotsWf (dag : SymDag) (d nSlots : Nat) (t : WordTree4) : Prop :=
  ∀ i < nSlots, (t.get d i).Wf dag

theorem WordTree4.slotsWf_of_extends {d₁ d₂ : SymDag} {d nSlots : Nat} {t : WordTree4}
    (hext : d₁.Extends d₂) (hwf : t.SlotsWf d₁ d nSlots) : t.SlotsWf d₂ d nSlots :=
  fun i hi => SymVal.wf_of_extends hext (hwf i hi)

theorem WordTree4.slotsWf_set {dag : SymDag} {d nSlots idx : Nat} {t : WordTree4} {v : SymVal}
    (hle : nSlots ≤ 4 ^ d) (hidx : idx < nSlots)
    (ht : t.SlotsWf dag d nSlots) (hv : v.Wf dag) :
    (t.set d idx v).SlotsWf dag d nSlots := by
  intro j hj
  rw [WordTree4.get_set d t idx j v (Nat.lt_of_lt_of_le hidx hle) (Nat.lt_of_lt_of_le hj hle)]
  split
  · exact hv
  · exact ht j hj

/-! ## 4. Symbolic BIO IO Events, Observations & Block State Records -/

set_option genSizeOf false in
/-- Symbolic BIO IO/event boundary operation recorded during straight-line block execution. -/
inductive SymIoOp where
  | fifoPush (fid : FifoId) (val : SymVal)
  | fifoPop (fid : FifoId) (varId : Nat)
  | evSet (val : SymVal)
  | evClr (val : SymVal)
  | evWait (mask : SymVal) (varId : Nat)
  deriving DecidableEq

/-- Well-formedness of a `SymIoOp` against `dag`. -/
def SymIoOp.Wf (dag : SymDag) : SymIoOp → Prop
  | .fifoPush _ v | .evSet v | .evClr v | .evWait v _ => v.Wf dag
  | .fifoPop _ _ => True

/-- Concrete `BioIoOp` produced by evaluating a `SymIoOp`. -/
noncomputable def SymIoOp.eval (memBase : BitVec 32) (env : Nat → BitVec 32) (dag : SymDag) :
    SymIoOp → BioIoOp
  | .fifoPush fid v => .fifoPush fid (v.eval memBase env dag)
  | .fifoPop fid vid => .fifoPop fid (env vid)
  | .evSet v => .evSet ((v.eval memBase env dag).extractLsb' 0 24)
  | .evClr v => .evClr ((v.eval memBase env dag).extractLsb' 0 24)
  | .evWait m vid => .evWait (m.eval memBase env dag) (env vid)

theorem SymIoOp.wf_of_extends {d₁ d₂ : SymDag} {op : SymIoOp}
    (hext : d₁.Extends d₂) (hwf : op.Wf d₁) : op.Wf d₂ := by
  cases op with
  | fifoPop _ _ => trivial
  | fifoPush _ v | evSet v | evClr v | evWait v _ => exact SymVal.wf_of_extends hext hwf

theorem SymIoOp.eval_of_extends {d₁ d₂ : SymDag} {op : SymIoOp}
    (memBase : BitVec 32) (env : Nat → BitVec 32)
    (hext : d₁.Extends d₂) (hwf : op.Wf d₁) :
    op.eval memBase env d₂ = op.eval memBase env d₁ := by
  cases op with
  | fifoPop _ _ => rfl
  | fifoPush _ v | evSet v | evClr v | evWait v _ =>
    dsimp only [SymIoOp.eval]
    rw [SymVal.eval_of_extends memBase env hext hwf]

set_option genSizeOf false in
/-- Secret-independent symbolic step observation (relative memory offset from `memBase`). -/
structure SymObs where
  pc : BitVec 32
  memAccess : Option (Bool × BitVec 32 × Nat)
  deriving DecidableEq

/-- Instantiate a `SymObs` at concrete stack-window base `memBase` into `BioObsStep`. -/
noncomputable def SymObs.eval (memBase : BitVec 32) (o : SymObs) : BioObsStep :=
  { pc := o.pc
    memAccess := o.memAccess.map fun (isSt, off, w) => (isSt, memBase + off, w)
    status := some .stepped }

/-- Symbolic machine state for a straight-line RV32IMC + BIO block. -/
structure BioSymState where
  pc : BitVec 32
  dag : SymDag
  nextVar : Nat
  regs : RegTree18
  depth : Nat
  nSlots : Nat
  mem : WordTree4
  deriving DecidableEq

/-- Symbolic state well-formedness invariant preserved by every `execBioStep`. -/
def BioSymState.Wf (st : BioSymState) : Prop :=
  st.dag.Wf ∧ st.regs.Wf st.dag ∧ st.mem.SlotsWf st.dag st.depth st.nSlots

/-- Result returned by `execBioBlock`: final symbolic state plus exact IO, PC, and obs traces. -/
structure BioBlockResult where
  endState : BioSymState
  ioOps : List SymIoOp
  pcs : List (BitVec 32)
  obs : List SymObs
  deriving DecidableEq


/-! ## 5. Soundness Predicates & BitVec Helpers -/

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

/-- Local SRAM stack-window layout invariant: `memBase` is 4-byte aligned, strictly above
`imemWordsOfImage img` (plus 4B prefetch margin for `StepPrecond`), fits in 4 KiB local SRAM,
and `nSlots ≤ 4 ^ depth`. -/
def StackWindowOk (img : BioCryptoImage) (memBase : BitVec 32) (depth nSlots : Nat) : Prop :=
  memBase.toNat % 4 = 0 ∧
  4 * (imemWordsOfImage img).length + 4 ≤ memBase.toNat ∧
  memBase.toNat + 4 * nSlots ≤ 0x1000 ∧
  nSlots ≤ 4 ^ depth

/-- Agreement between symbolic `RegTree18` and concrete `BioCoreState` on all 18 GPRs
(`x0..x15, x26, x27`). -/
def SymRegsMatch (memBase : BitVec 32) (env : Nat → BitVec 32) (dag : SymDag)
    (regs : RegTree18) (c : BioCoreState) : Prop :=
  (∀ r : Reg, r.toNat < 16 → c.regs.get r = (regs.get r).eval memBase env dag) ∧
  c.gpioMask = (regs.get .x26).eval memBase env dag ∧
  c.eventMask = (regs.get .x27).eval memBase env dag

/-- Agreement between symbolic `WordTree4` and concrete local SRAM stack window
`[memBase, memBase + 4 * nSlots)` on core `cid`. -/
def SymMemMatch (cid : CoreId) (memBase : BitVec 32) (env : Nat → BitVec 32) (dag : SymDag)
    (depth nSlots : Nat) (mem : WordTree4) (sh : BioSharedState) : Prop :=
  ∀ i < nSlots,
    bioReadWord32 cid sh (memBase + BitVec.ofNat 32 (4 * i)) =
      (mem.get depth i).eval memBase env dag

/-- Exact frame preservation outside the local SRAM stack window `[memBase, memBase + 4*nSlots)`. -/
def LocalWindowFrame (cid : CoreId) (memBase : BitVec 32) (nSlots : Nat)
    (sh₀ sh₁ : BioSharedState) : Prop :=
  sh₁.extMem = sh₀.extMem ∧
  sh₁.filter = sh₀.filter ∧
  sh₁.gpio = sh₀.gpio ∧
  (∀ o : CoreId, o ≠ cid → sh₁.imems.get o = sh₀.imems.get o) ∧
  (∀ w : BitVec 10,
    (w.toNat < memBase.toNat / 4 ∨ memBase.toNat / 4 + nSlots ≤ w.toNat) →
    (sh₁.imems.get cid).readWord w = (sh₀.imems.get cid).readWord w)

theorem LocalWindowFrame.refl (cid : CoreId) (memBase : BitVec 32) (nSlots : Nat)
    (sh : BioSharedState) : LocalWindowFrame cid memBase nSlots sh sh :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem LocalWindowFrame.trans {cid : CoreId} {memBase : BitVec 32} {nSlots : Nat}
    {sh₀ sh₁ sh₂ : BioSharedState}
    (h1 : LocalWindowFrame cid memBase nSlots sh₀ sh₁)
    (h2 : LocalWindowFrame cid memBase nSlots sh₁ sh₂) :
    LocalWindowFrame cid memBase nSlots sh₀ sh₂ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   fun o ho => (h2.2.2.2.1 o ho).trans (h1.2.2.2.1 o ho),
   fun w hw => (h2.2.2.2.2 w hw).trans (h1.2.2.2.2 w hw)⟩

/-- Readiness & input-variable binding predicate along a sequence of symbolic BIO IO ops. -/
def SymIoReady (memBase : BitVec 32) (env : Nat → BitVec 32) (dag : SymDag) :
    BioSharedState → List SymIoOp → Prop
  | _, [] => True
  | sh, .fifoPop fid vid :: rest =>
    (sh.fifos.get fid).readable = true ∧
    env vid = (sh.fifos.get fid).peek ∧
    SymIoReady memBase env dag (applyBioIoOp sh (.fifoPop fid (env vid))) rest
  | sh, .fifoPush fid sv :: rest =>
    (sh.fifos.get fid).writable = true ∧
    SymIoReady memBase env dag (applyBioIoOp sh (.fifoPush fid (sv.eval memBase env dag))) rest
  | sh, .evSet sv :: rest =>
    SymIoReady memBase env dag
      (applyBioIoOp sh (.evSet ((sv.eval memBase env dag).extractLsb' 0 24))) rest
  | sh, .evClr sv :: rest =>
    SymIoReady memBase env dag
      (applyBioIoOp sh (.evClr ((sv.eval memBase env dag).extractLsb' 0 24))) rest
  | sh, .evWait maskSv vid :: rest =>
    (maskSv.eval memBase env dag ≠ 0#32 →
      (maskSv.eval memBase env dag &&& sh.aggregatedEvents) ≠ 0#32) ∧
    env vid = sh.aggregatedEvents ∧
    SymIoReady memBase env dag sh rest

theorem symIoReady_congr_dag {d₁ d₂ : SymDag} {memBase : BitVec 32}
    {env : Nat → BitVec 32} {sh : BioSharedState} {ops : List SymIoOp}
    (hext : d₁.Extends d₂) (hwf : ∀ op ∈ ops, op.Wf d₁) :
    SymIoReady memBase env d₂ sh ops ↔ SymIoReady memBase env d₁ sh ops := by
  induction ops generalizing sh with
  | nil => exact Iff.rfl
  | cons op rest ih =>
    have hopWf : op.Wf d₁ := hwf op (List.mem_cons_self ..)
    have hrestWf : ∀ x ∈ rest, x.Wf d₁ := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    cases op with
    | fifoPop fid vid =>
      simp only [SymIoReady]
      exact and_congr_right fun _ => and_congr_right fun _ => ih hrestWf
    | fifoPush fid sv =>
      have hv := SymVal.eval_of_extends memBase env hext hopWf
      simp only [SymIoReady, hv]
      exact and_congr_right fun _ => ih hrestWf
    | evSet sv =>
      have hv := SymVal.eval_of_extends memBase env hext hopWf
      simp only [SymIoReady, hv]
      exact ih hrestWf
    | evClr sv =>
      have hv := SymVal.eval_of_extends memBase env hext hopWf
      simp only [SymIoReady, hv]
      exact ih hrestWf
    | evWait m vid =>
      have hv := SymVal.eval_of_extends memBase env hext hopWf
      simp only [SymIoReady, hv]
      exact and_congr_right fun _ => and_congr_right fun _ => ih hrestWf

theorem symIoReady_congr_comm {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag : SymDag} {sh₁ sh₂ : BioSharedState} {ops : List SymIoOp}
    (hcomm : SharedCommStateEq sh₁ sh₂) :
    SymIoReady memBase env dag sh₁ ops ↔ SymIoReady memBase env dag sh₂ ops := by
  induction ops generalizing sh₁ sh₂ with
  | nil => exact Iff.rfl
  | cons op rest ih =>
    have hAgg : sh₁.aggregatedEvents = sh₂.aggregatedEvents := by
      unfold BioSharedState.aggregatedEvents
      rw [hcomm.1, hcomm.2.1, hcomm.2.2.1]
    cases op with
    | fifoPop fid vid =>
      simp only [SymIoReady, hcomm.1]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        ih (sharedCommStateEq_applyBioIoOp _ hcomm)
    | fifoPush fid sv =>
      simp only [SymIoReady, hcomm.1]
      exact and_congr_right fun _ => ih (sharedCommStateEq_applyBioIoOp _ hcomm)
    | evSet sv =>
      simp only [SymIoReady]
      exact ih (sharedCommStateEq_applyBioIoOp _ hcomm)
    | evClr sv =>
      simp only [SymIoReady]
      exact ih (sharedCommStateEq_applyBioIoOp _ hcomm)
    | evWait m vid =>
      simp only [SymIoReady, hAgg]
      exact and_congr_right fun _ => and_congr_right fun _ => ih hcomm

theorem symIoReady_append {memBase : BitVec 32} {env : Nat → BitVec 32}
    {dag : SymDag} {sh : BioSharedState} {ops₁ ops₂ : List SymIoOp} :
    SymIoReady memBase env dag sh (ops₁ ++ ops₂) ↔
      SymIoReady memBase env dag sh ops₁ ∧
      SymIoReady memBase env dag
        (applyBioIoOps sh (ops₁.map (SymIoOp.eval memBase env dag))) ops₂ := by
  induction ops₁ generalizing sh with
  | nil => simp [SymIoReady, applyBioIoOps]
  | cons op rest ih =>
    cases op with
    | fifoPop fid vid =>
      simp only [List.cons_append, List.map_cons, applyBioIoOps_cons, SymIoReady, SymIoOp.eval,
        ih, and_assoc]
    | fifoPush fid sv =>
      simp only [List.cons_append, List.map_cons, applyBioIoOps_cons, SymIoReady, SymIoOp.eval,
        ih, and_assoc]
    | evSet sv =>
      simp only [List.cons_append, List.map_cons, applyBioIoOps_cons, SymIoReady, SymIoOp.eval, ih]
    | evClr sv =>
      simp only [List.cons_append, List.map_cons, applyBioIoOps_cons, SymIoReady, SymIoOp.eval, ih]
    | evWait m vid =>
      simp only [List.cons_append, List.map_cons, applyBioIoOps_cons, applyBioIoOp,
        SymIoReady, SymIoOp.eval, ih, and_assoc]

theorem symRegsMatch_of_extends {memBase : BitVec 32} {env : Nat → BitVec 32}
    {d₁ d₂ : SymDag} {regs : RegTree18} {c : BioCoreState}
    (hext : d₁.Extends d₂) (hwf : regs.Wf d₁)
    (hm : SymRegsMatch memBase env d₁ regs c) :
    SymRegsMatch memBase env d₂ regs c := by
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · rw [SymVal.eval_of_extends memBase env hext (hwf r)]
    exact hm.1 r hr
  · rw [SymVal.eval_of_extends memBase env hext (hwf .x26)]
    exact hm.2.1
  · rw [SymVal.eval_of_extends memBase env hext (hwf .x27)]
    exact hm.2.2

theorem symMemMatch_of_extends {cid : CoreId} {memBase : BitVec 32}
    {env : Nat → BitVec 32} {d₁ d₂ : SymDag} {depth nSlots : Nat}
    {mem : WordTree4} {sh : BioSharedState}
    (hext : d₁.Extends d₂) (hwf : mem.SlotsWf d₁ depth nSlots)
    (hm : SymMemMatch cid memBase env d₁ depth nSlots mem sh) :
    SymMemMatch cid memBase env d₂ depth nSlots mem sh := by
  intro i hi
  rw [SymVal.eval_of_extends memBase env hext (hwf i hi)]
  exact hm i hi

theorem sym_bv32_and_not1_of_even {a : BitVec 32} (h : a.toNat % 2 = 0) :
    a &&& ~~~1#32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h0 : a.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
      omega
    rw [h0]
    rfl
  | succ k =>
    have hpow : 1 < 2 ^ (k + 1) := by
      have : 2 ≤ 2 ^ (k + 1) := by
        simpa [Nat.pow_one] using
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
      omega
    have h1 : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq,
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.div_eq_of_lt hpow]
      rfl
    rw [h1]
    simp

theorem sym_bv32_int64_setWidth32 (a : BitVec 32) :
    (Int64.ofBitVec (a.zeroExtend 64)).toBitVec.setWidth 32 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Int64.toBitVec_ofBitVec, BitVec.zeroExtend, BitVec.getLsbD_setWidth, show i < 64 by omega]

theorem sym_bv32_extract_lo16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 0 16 = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and, Nat.zero_add,
    BitVec.getLsbD_append, ↓reduceIte]

theorem sym_bv32_extract_hi16 (hi lo : BitVec 16) :
    (hi ++ lo).extractLsb' 16 16 = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have hge : ¬ (16 + i < 16) := by omega
  simp only [BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and,
    BitVec.getLsbD_append, hge, ↓reduceIte, Nat.add_sub_cancel_left]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
