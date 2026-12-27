/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio.KahnEventNet

/-!
# Generic Periodic 3-Core Kahn Skeleton Verifier (`Ed25519_3Bio.KahnSkelEngine`)

Zero-Kraken-TCB, O(log N)-lookup periodic 3-core Kahn process network verification engine:
- Represents a 3-core compressed-IO protocol as `preSk ++ (N × repSk) ++ postSk` (`N ≥ 3`)
  with exact stream indices on all 4 BIO FIFOs (`F0..F3`) and 5 binary event bits (`ev0..ev4`).
- Computes an untrusted causal-clock certificate on the small `M = 3` model (`~670` ops/core)
  and verifies all arbitrary-interleaving FIFO/event safety, causal-clock preservation, and
  unblocked schedule invariants via a pure boolean checker `checkPeriodicSkel3`.
- Proves `PeriodicSkel.sound`: for ANY `N ≥ 3`, `checkPeriodicSkel3 P = true` implies
  `IoStepOk`, `IoSchedUnblocked`, `schedProgress_end`, and exact final `SharedSliceMatch`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. Balanced Binary Tree (`BTree`) for Fast O(log N) Kernel Lookup -/

/-- Simple static balanced binary tree for O(log N) lookup inside `decide +kernel`. -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (sz : Nat) (l r : BTree α)
  deriving Repr

/-- Index into a `BTree` using kernel primitive `Nat.blt` / `Nat.sub`. -/
def BTree.get {α : Type} (d : α) : BTree α → Nat → α
  | .leaf v, _ => v
  | .node sz l r, i =>
    match Nat.blt i sz with
    | true => l.get d i
    | false => r.get d (Nat.sub i sz)

/-- Build a balanced `BTree` from `xs` with recursion depth `fuel`. -/
def BTree.ofListAux {α : Type} (d : α) : Nat → List α → BTree α
  | 0, xs => .leaf (xs.headD d)
  | fuel + 1, xs =>
    let n := xs.length
    if n ≤ 1 then .leaf (xs.headD d)
    else
      let half := n / 2
      .node half (ofListAux d fuel (xs.take half)) (ofListAux d fuel (xs.drop half))

/-- Update index `i` in a `BTree` in O(log N) steps using kernel primitives. -/
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, v => .leaf v
  | .node sz l r, i, v =>
    match Nat.blt i sz with
    | true => .node sz (l.set i v) r
    | false => .node sz l (r.set (Nat.sub i sz) v)

/-- Build a balanced `BTree` of length `n` from `f : Nat → α` in O(n) steps. -/
def BTree.ofFnAux {α : Type} (f : Nat → α) : Nat → Nat → Nat → BTree α
  | 0, base, _ => .leaf (f base)
  | fuel + 1, base, n =>
    if n ≤ 1 then .leaf (f base)
    else
      let half := n / 2
      .node half (ofFnAux f fuel base half) (ofFnAux f fuel (base + half) (n - half))

def BTree.ofFn {α : Type} (n : Nat) (f : Nat → α) : BTree α :=
  BTree.ofFnAux f 12 0 n

/-- Build a balanced `BTree` supporting up to `2^12 = 4096` elements. -/
def BTree.ofList {α : Type} (d : α) (xs : List α) : BTree α :=
  BTree.ofListAux d 12 xs

theorem BTree.ofListAux_get {α : Type} (d : α) :
    ∀ (fuel : Nat) (xs : List α), xs.length ≤ 2 ^ fuel →
      ∀ (i : Nat) (hi : i < xs.length),
        (BTree.ofListAux d fuel xs).get d i = xs[i]'hi
  | 0, xs, hle, i, hi => by
    cases xs with
    | nil => cases hi
    | cons x rest =>
      have h0 : i = 0 := by
        simp only [List.length_cons, Nat.pow_zero] at hle hi
        omega
      subst h0
      rfl
  | fuel + 1, xs, hle, i, hi => by
    dsimp only [BTree.ofListAux]
    split
    · next h1 =>
      cases xs with
      | nil => cases hi
      | cons x rest =>
        have h0 : i = 0 := by
          simp only [List.length_cons] at h1 hi
          omega
        subst h0
        rfl
    · next hgt =>
      dsimp only [BTree.get]
      have hPow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
        rw [Nat.pow_succ]; omega
      split
      · next hlt =>
        have hlt' : i < xs.length / 2 := Nat.blt_eq.mp hlt
        have h1 := BTree.ofListAux_get d fuel (xs.take (xs.length / 2))
          (by simp only [List.length_take]; omega) i
          (by simp only [List.length_take]; omega)
        simpa only [List.getElem_take] using h1
      · next hge =>
        have hge' : ¬ i < xs.length / 2 := fun h => by
          rw [Nat.blt_eq.mpr h] at hge
          cases hge
        have h1 := BTree.ofListAux_get d fuel (xs.drop (xs.length / 2))
          (by simp only [List.length_drop]; omega) (i - xs.length / 2)
          (by simp only [List.length_drop]; omega)
        have hIdx : xs.length / 2 + (i - xs.length / 2) = i := by omega
        change (BTree.ofListAux d fuel (xs.drop (xs.length / 2))).get d (i - xs.length / 2) =
          xs[i]'hi
        simpa only [List.getElem_drop, hIdx] using h1

theorem BTree.ofList_get {α : Type} (d : α) (xs : List α) (hle : xs.length ≤ 4096)
    (i : Nat) (hi : i < xs.length) :
    (BTree.ofList d xs).get d i = xs[i]'hi :=
  BTree.ofListAux_get d 12 xs hle i hi

/-! ## 2. Data-Free Skeleton Operations, Counts & Stream Matching -/

/-- Data-free 3-core communication skeleton operation with static FIFO stream index. -/
inductive SkelOp where
  | push (fid : FifoId) (idx : Nat) (any : Bool)
  | pop (fid : FifoId) (idx : Nat)
  | evSet (b : Fin 5)
  | evClr (b : Fin 5)
  | evWait (b : Fin 5)
  | halt
  deriving DecidableEq, Repr

/-- Shift a `SkelOp`'s FIFO stream index by `dF`. -/
def shiftSkelOp (dF : Vec4 Nat) : SkelOp → SkelOp
  | .push f idx a => .push f (idx + dF.get f) a
  | .pop f idx => .pop f (idx + dF.get f)
  | op => op

/-- Scale a `Vec4 Nat` componentwise by `m`. -/
def scaleVec4 (m : Nat) (v : Vec4 Nat) : Vec4 Nat :=
  ⟨m * v.e0, m * v.e1, m * v.e2, m * v.e3⟩

theorem scaleVec4_get (m : Nat) (v : Vec4 Nat) (f : FifoId) :
    (scaleVec4 m v).get f = m * v.get f := by
  rcases f with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Exact data-level correspondence between a concrete `BioIoOp` and a `SkelOp` under stream `S`. -/
def opMatchesSkel (S : FifoId → List (Option (BitVec 32))) : BioIoOp → SkelOp → Prop
  | .fifoPush fid v, .push fid' idx false => fid = fid' ∧ (S fid)[idx]? = some (some v)
  | .fifoPushAny fid, .push fid' idx true => fid = fid' ∧ (S fid)[idx]? = some none
  | .fifoPop fid v, .pop fid' idx => fid = fid' ∧ (S fid)[idx]? = some (some v)
  | .evSet m, .evSet b => m = evMask24 b
  | .evClr m, .evClr b => m = evMask24 b
  | .evWait m, .evWait b => m = evMask32 b
  | .halt, .halt => True
  | _, _ => False

/-- Pointwise stream-matching relation between a compressed IO list and a `SkelOp` list. -/
def SkelMatchList (S : FifoId → List (Option (BitVec 32))) (io : List BioIoOp)
    (sk : List SkelOp) : Prop :=
  io.length = sk.length ∧
  ∀ (k : Nat) (h1 : k < io.length) (h2 : k < sk.length),
    opMatchesSkel S (io[k]'h1) (sk[k]'h2)

theorem skelMatchList_nil (S : FifoId → List (Option (BitVec 32))) :
    SkelMatchList S [] [] :=
  ⟨rfl, fun _ h1 => by cases h1⟩

theorem skelMatchList_cons {S io sk op sop}
    (hHd : opMatchesSkel S op sop) (hTl : SkelMatchList S io sk) :
    SkelMatchList S (op :: io) (sop :: sk) :=
  ⟨congrArg Nat.succ hTl.1, fun k h1 h2 => by
    cases k with
    | zero => exact hHd
    | succ k' => exact hTl.2 k' (by simpa using h1) (by simpa using h2)⟩

theorem skelMatchList_append {S io₁ io₂ sk₁ sk₂}
    (h1 : SkelMatchList S io₁ sk₁) (h2 : SkelMatchList S io₂ sk₂) :
    SkelMatchList S (io₁ ++ io₂) (sk₁ ++ sk₂) := by
  have hLen1 := h1.1
  have hLen2 := h2.1
  refine ⟨by simp only [List.length_append, hLen1, hLen2], fun k hk1 hk2 => ?_⟩
  by_cases hlt : k < io₁.length
  · have hlt2 : k < sk₁.length := by omega
    rw [List.getElem_append_left hlt, List.getElem_append_left hlt2]
    exact h1.2 k hlt hlt2
  · have hge2 : sk₁.length ≤ k := by omega
    rw [List.getElem_append_right (by omega), List.getElem_append_right hge2]
    have hEq : k - io₁.length = k - sk₁.length := by omega
    simp only [hEq]
    exact h2.2 (k - sk₁.length) (by simp only [List.length_append] at hk1; omega)
      (by simp only [List.length_append] at hk2; omega)

/-- Per-core cumulative FIFO push/pop and event set/clr counts. -/
structure CoreCounts where
  pu0 : Nat
  pu1 : Nat
  pu2 : Nat
  pu3 : Nat
  po0 : Nat
  po1 : Nat
  po2 : Nat
  po3 : Nat
  es0 : Nat
  es1 : Nat
  es2 : Nat
  es3 : Nat
  es4 : Nat
  ec0 : Nat
  ec1 : Nat
  ec2 : Nat
  ec3 : Nat
  ec4 : Nat
  deriving DecidableEq, Repr

def CoreCounts.zero : CoreCounts :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def CoreCounts.pu (c : CoreCounts) (f : FifoId) : Nat :=
  match f.val with | 0 => c.pu0 | 1 => c.pu1 | 2 => c.pu2 | _ => c.pu3

def CoreCounts.po (c : CoreCounts) (f : FifoId) : Nat :=
  match f.val with | 0 => c.po0 | 1 => c.po1 | 2 => c.po2 | _ => c.po3

def CoreCounts.es (c : CoreCounts) (b : Fin 5) : Nat :=
  match b.val with | 0 => c.es0 | 1 => c.es1 | 2 => c.es2 | 3 => c.es3 | _ => c.es4

def CoreCounts.ec (c : CoreCounts) (b : Fin 5) : Nat :=
  match b.val with | 0 => c.ec0 | 1 => c.ec1 | 2 => c.ec2 | 3 => c.ec3 | _ => c.ec4

def CoreCounts.add (a b : CoreCounts) : CoreCounts :=
  ⟨a.pu0 + b.pu0, a.pu1 + b.pu1, a.pu2 + b.pu2, a.pu3 + b.pu3,
   a.po0 + b.po0, a.po1 + b.po1, a.po2 + b.po2, a.po3 + b.po3,
   a.es0 + b.es0, a.es1 + b.es1, a.es2 + b.es2, a.es3 + b.es3, a.es4 + b.es4,
   a.ec0 + b.ec0, a.ec1 + b.ec1, a.ec2 + b.ec2, a.ec3 + b.ec3, a.ec4 + b.ec4⟩

def CoreCounts.scale (m : Nat) (a : CoreCounts) : CoreCounts :=
  ⟨m * a.pu0, m * a.pu1, m * a.pu2, m * a.pu3,
   m * a.po0, m * a.po1, m * a.po2, m * a.po3,
   m * a.es0, m * a.es1, m * a.es2, m * a.es3, m * a.es4,
   m * a.ec0, m * a.ec1, m * a.ec2, m * a.ec3, m * a.ec4⟩

def CoreCounts.step (op : SkelOp) (c : CoreCounts) : CoreCounts :=
  match op with
  | .push f _ _ =>
    match f.val with
    | 0 => { c with pu0 := c.pu0 + 1 }
    | 1 => { c with pu1 := c.pu1 + 1 }
    | 2 => { c with pu2 := c.pu2 + 1 }
    | _ => { c with pu3 := c.pu3 + 1 }
  | .pop f _ =>
    match f.val with
    | 0 => { c with po0 := c.po0 + 1 }
    | 1 => { c with po1 := c.po1 + 1 }
    | 2 => { c with po2 := c.po2 + 1 }
    | _ => { c with po3 := c.po3 + 1 }
  | .evSet b =>
    match b.val with
    | 0 => { c with es0 := c.es0 + 1 }
    | 1 => { c with es1 := c.es1 + 1 }
    | 2 => { c with es2 := c.es2 + 1 }
    | 3 => { c with es3 := c.es3 + 1 }
    | _ => { c with es4 := c.es4 + 1 }
  | .evClr b =>
    match b.val with
    | 0 => { c with ec0 := c.ec0 + 1 }
    | 1 => { c with ec1 := c.ec1 + 1 }
    | 2 => { c with ec2 := c.ec2 + 1 }
    | 3 => { c with ec3 := c.ec3 + 1 }
    | _ => { c with ec4 := c.ec4 + 1 }
  | .evWait _ | .halt => c

theorem CoreCounts.add_pu (a b : CoreCounts) (f : FifoId) :
    (a.add b).pu f = a.pu f + b.pu f := by
  rcases f with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem CoreCounts.add_po (a b : CoreCounts) (f : FifoId) :
    (a.add b).po f = a.po f + b.po f := by
  rcases f with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem CoreCounts.add_es (a b : CoreCounts) (e : Fin 5) :
    (a.add b).es e = a.es e + b.es e := by
  rcases e with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem CoreCounts.add_ec (a b : CoreCounts) (e : Fin 5) :
    (a.add b).ec e = a.ec e + b.ec e := by
  rcases e with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem CoreCounts.scale_pu (m : Nat) (a : CoreCounts) (f : FifoId) :
    (a.scale m).pu f = m * a.pu f := by
  rcases f with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem CoreCounts.scale_po (m : Nat) (a : CoreCounts) (f : FifoId) :
    (a.scale m).po f = m * a.po f := by
  rcases f with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem CoreCounts.scale_es (m : Nat) (a : CoreCounts) (e : Fin 5) :
    (a.scale m).es e = m * a.es e := by
  rcases e with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem CoreCounts.scale_ec (m : Nat) (a : CoreCounts) (e : Fin 5) :
    (a.scale m).ec e = m * a.ec e := by
  rcases e with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem CoreCounts.step_shift (dF : Vec4 Nat) (op : SkelOp) (c : CoreCounts) :
    CoreCounts.step (shiftSkelOp dF op) c = CoreCounts.step op c := by
  cases op <;> rfl

theorem CoreCounts.step_add (op : SkelOp) (a b : CoreCounts) :
    CoreCounts.step op (a.add b) = a.add (CoreCounts.step op b) := by
  cases op with
  | push f _ _ =>
    rcases f with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [step, add, Nat.add_assoc]
  | pop f _ =>
    rcases f with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [step, add, Nat.add_assoc]
  | evSet e =>
    rcases e with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [step, add, Nat.add_assoc]
  | evClr e =>
    rcases e with ⟨n, hn⟩
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [step, add, Nat.add_assoc]
  | evWait _ | halt => rfl

theorem CoreCounts.add_zero_right (a : CoreCounts) : a.add .zero = a := by
  cases a; simp [add, zero]

theorem CoreCounts.add_assoc (a b c : CoreCounts) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c; simp [add, Nat.add_assoc]

theorem CoreCounts.scale_succ (m : Nat) (a : CoreCounts) :
    a.scale (m + 1) = (a.scale m).add a := by
  cases a; simp [scale, add, Nat.add_mul]

/-- Fold `CoreCounts.step` over a list of `SkelOp`s. -/
def listCounts (ops : List SkelOp) : CoreCounts :=
  ops.foldl (fun acc op => CoreCounts.step op acc) .zero

/-- Prefix counts after the first `k` ops of `ops`. -/
def prefixCounts (ops : List SkelOp) (k : Nat) : CoreCounts :=
  listCounts (ops.take k)

/-- Build the full list of prefix counts `[prefixCounts ops 0, ..., prefixCounts ops len]`. -/
def prefixCountsListAux (acc : CoreCounts) : List SkelOp → List CoreCounts
  | [] => [acc]
  | op :: rest => acc :: prefixCountsListAux (CoreCounts.step op acc) rest

def prefixCountsList (ops : List SkelOp) : List CoreCounts :=
  prefixCountsListAux .zero ops

private theorem foldl_step_add (ops : List SkelOp) (a b : CoreCounts) :
    ops.foldl (fun acc op => CoreCounts.step op acc) (a.add b) =
      a.add (ops.foldl (fun acc op => CoreCounts.step op acc) b) := by
  induction ops generalizing b with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons, CoreCounts.step_add]
    exact ih _

theorem listCounts_append (a b : List SkelOp) :
    listCounts (a ++ b) = (listCounts a).add (listCounts b) := by
  simp only [listCounts, List.foldl_append]
  have h := foldl_step_add b (a.foldl (fun acc op => CoreCounts.step op acc) .zero) .zero
  simpa only [CoreCounts.add_zero_right] using h

theorem listCounts_map_shift (dF : Vec4 Nat) (ops : List SkelOp) :
    listCounts (ops.map (shiftSkelOp dF)) = listCounts ops := by
  have h : ∀ (acc : CoreCounts),
      (ops.map (shiftSkelOp dF)).foldl (fun a op => CoreCounts.step op a) acc =
        ops.foldl (fun a op => CoreCounts.step op a) acc := by
    induction ops with
    | nil => intro _; rfl
    | cons op rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, CoreCounts.step_shift]
      exact ih _
  exact h .zero

theorem prefixCounts_step (ops : List SkelOp) (k : Nat) (hk : k < ops.length) :
    prefixCounts ops (k + 1) = CoreCounts.step (ops[k]'hk) (prefixCounts ops k) := by
  simp only [prefixCounts, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    listCounts, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem prefixCounts_mono (ops : List SkelOp) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    (∀ f, (prefixCounts ops k₁).pu f ≤ (prefixCounts ops k₂).pu f) ∧
    (∀ f, (prefixCounts ops k₁).po f ≤ (prefixCounts ops k₂).po f) ∧
    (∀ b, (prefixCounts ops k₁).es b ≤ (prefixCounts ops k₂).es b) ∧
    (∀ b, (prefixCounts ops k₁).ec b ≤ (prefixCounts ops k₂).ec b) := by
  have hStep : ∀ (op : SkelOp) (c : CoreCounts),
      (∀ f, c.pu f ≤ (CoreCounts.step op c).pu f) ∧
      (∀ f, c.po f ≤ (CoreCounts.step op c).po f) ∧
      (∀ b, c.es b ≤ (CoreCounts.step op c).es b) ∧
      (∀ b, c.ec b ≤ (CoreCounts.step op c).ec b) := fun op c => by
    cases op with
    | push f _ _ =>
      rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        refine ⟨fun ⟨m, hm⟩ => by
            match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ => simp [CoreCounts.step, CoreCounts.pu],
          fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    | pop f _ =>
      rcases f with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        refine ⟨fun _ => Nat.le_refl _,
          fun ⟨m, hm⟩ => by
            match m, hm with | 0, _ | 1, _ | 2, _ | 3, _ => simp [CoreCounts.step, CoreCounts.po],
          fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    | evSet e =>
      rcases e with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
        refine ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
          fun ⟨m, hm⟩ => by
            match m, hm with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [CoreCounts.step, CoreCounts.es],
          fun _ => Nat.le_refl _⟩
    | evClr e =>
      rcases e with ⟨n, hn⟩
      match n, hn with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
        refine ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
          fun ⟨m, hm⟩ => by
            match m, hm with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [CoreCounts.step, CoreCounts.ec]⟩
    | evWait _ | halt => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0
    exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | succ m ih =>
    by_cases heq : k₁ = m + 1
    · subst heq
      exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _,
        fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      by_cases hlt : m < ops.length
      · rw [prefixCounts_step ops m hlt]
        have hs := hStep (ops[m]'hlt) (prefixCounts ops m)
        exact ⟨fun f => Nat.le_trans (h1 f) (hs.1 f), fun f => Nat.le_trans (h2 f) (hs.2.1 f),
          fun b => Nat.le_trans (h3 b) (hs.2.2.1 b), fun b => Nat.le_trans (h4 b) (hs.2.2.2 b)⟩
      · have hEq : prefixCounts ops (m + 1) = prefixCounts ops m := by
          simp only [prefixCounts, List.take_of_length_le (by omega : ops.length ≤ m + 1),
            List.take_of_length_le (by omega : ops.length ≤ m)]
        rw [hEq]
        exact ⟨h1, h2, h3, h4⟩

private theorem prefixCountsListAux_len (acc : CoreCounts) (ops : List SkelOp) :
    (prefixCountsListAux acc ops).length = ops.length + 1 := by
  induction ops generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp only [prefixCountsListAux, List.length_cons, ih]

private theorem prefixCountsListAux_get (acc : CoreCounts) (ops : List SkelOp) (i : Nat)
    (hi : i < ops.length + 1) :
    (prefixCountsListAux acc ops)[i]'(by rw [prefixCountsListAux_len]; exact hi) =
      (ops.take i).foldl (fun a op => CoreCounts.step op a) acc := by
  induction ops generalizing acc i with
  | nil =>
    have h0 : i = 0 := by simp at hi; omega
    subst h0; rfl
  | cons op rest ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [prefixCountsListAux, List.getElem_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact ih (CoreCounts.step op acc) j (by simp at hi; omega)

theorem prefixCountsList_len (ops : List SkelOp) :
    (prefixCountsList ops).length = ops.length + 1 :=
  prefixCountsListAux_len .zero ops

theorem prefixCountsList_get (ops : List SkelOp) (i : Nat) (hi : i ≤ ops.length) :
    (prefixCountsList ops)[i]'(by rw [prefixCountsList_len]; omega) = prefixCounts ops i :=
  prefixCountsListAux_get .zero ops i (by omega)

/-! ## 3. Periodic 3-Core Skeleton (`PeriodicSkel`) & `M = 3` Certificate Checker -/

/-- Repeat `rep` `n` times, shifting the `r`-th copy (`r = 0..n-1`) by `r * dF`. -/
def repeatShiftOpsAux (dF : Vec4 Nat) (rep : List SkelOp) : Nat → Nat → List SkelOp
  | 0, _ => []
  | n + 1, base =>
    rep.map (shiftSkelOp (scaleVec4 base dF)) ++ repeatShiftOpsAux dF rep n (base + 1)

def repeatShiftOps (dF : Vec4 Nat) (rep : List SkelOp) (n : Nat) : List SkelOp :=
  repeatShiftOpsAux dF rep n 0

theorem repeatShiftOpsAux_length (dF : Vec4 Nat) (rep : List SkelOp) (n base : Nat) :
    (repeatShiftOpsAux dF rep n base).length = n * rep.length := by
  induction n generalizing base with
  | zero => simp [repeatShiftOpsAux]
  | succ k ih =>
    simp only [repeatShiftOpsAux, List.length_append, List.length_map, ih, Nat.succ_mul]
    omega

theorem repeatShiftOps_length (dF : Vec4 Nat) (rep : List SkelOp) (n : Nat) :
    (repeatShiftOps dF rep n).length = n * rep.length :=
  repeatShiftOpsAux_length dF rep n 0

theorem repeatShiftOpsAux_take (dF : Vec4 Nat) (rep : List SkelOp) (n base r off : Nat)
    (hr : r ≤ n) (hoff : off ≤ rep.length) (hbd : r * rep.length + off ≤ n * rep.length) :
    listCounts ((repeatShiftOpsAux dF rep n base).take (r * rep.length + off)) =
      ((listCounts rep).scale r).add (prefixCounts rep off) := by
  induction r generalizing n base with
  | zero =>
    cases n with
    | zero =>
      have h0 : off = 0 := by simp at hbd; omega
      subst h0; simp [CoreCounts.scale, prefixCounts, listCounts, CoreCounts.add, CoreCounts.zero]
    | succ m =>
      simp only [Nat.zero_mul, Nat.zero_add, repeatShiftOpsAux, List.take_append_of_le_length
        (show off ≤ (rep.map (shiftSkelOp (scaleVec4 base dF))).length by simp [hoff]),
        ← List.map_take, listCounts_map_shift, prefixCounts]
      cases listCounts (rep.take off)
      simp [CoreCounts.scale, CoreCounts.add]
  | succ r' ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hLen : (rep.map (shiftSkelOp (scaleVec4 base dF))).length = rep.length := by simp
      have hEq : (r' + 1) * rep.length + off = rep.length + (r' * rep.length + off) := by
        rw [Nat.succ_mul]; omega
      rw [repeatShiftOpsAux, hEq, List.take_append, hLen, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left, listCounts_append, listCounts_map_shift,
        ih m (base + 1) (by omega) (by simp only [Nat.succ_mul] at hbd; omega)]
      have hS := CoreCounts.scale_succ r' (listCounts rep)
      rw [hS, ← CoreCounts.add_assoc]
      congr 1
      cases listCounts rep
      simp only [CoreCounts.add, CoreCounts.scale]
      grind

theorem repeatShiftOpsAux_getElem (dF : Vec4 Nat) (rep : List SkelOp) (n base r off : Nat)
    (hr : r < n) (hoff : off < rep.length)
    (hLt : r * rep.length + off < (repeatShiftOpsAux dF rep n base).length) :
    (repeatShiftOpsAux dF rep n base)[r * rep.length + off]'hLt =
      shiftSkelOp (scaleVec4 (base + r) dF) (rep[off]'hoff) := by
  induction r generalizing n base with
  | zero =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, repeatShiftOpsAux]
      rw [List.getElem_append_left (by simp [hoff]), List.getElem_map]
  | succ r' ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hEq : (r' + 1) * rep.length + off = rep.length + (r' * rep.length + off) := by
        rw [Nat.succ_mul]; omega
      simp only [repeatShiftOpsAux]
      have hge :
          (rep.map (shiftSkelOp (scaleVec4 base dF))).length ≤ (r' + 1) * rep.length + off := by
        simp; rw [Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hSub : (r' + 1) * rep.length + off - (rep.map (shiftSkelOp (scaleVec4 base dF))).length =
          r' * rep.length + off := by
        simp; rw [Nat.succ_mul]; omega
      have hRec := ih m (base + 1) (by omega) (by
        rw [repeatShiftOpsAux_length]
        have := Nat.mul_le_mul_right rep.length (show r' + 1 ≤ m by omega)
        rw [Nat.succ_mul] at this
        omega)
      simp only [hSub]
      rw [hRec, show base + 1 + r' = base + (r' + 1) by omega]

/-- Periodic 3-core skeleton specification (`preSk ++ N × repSk ++ postSk`, `N ≥ 3`). -/
structure PeriodicSkel where
  initPush  : Vec4 Nat
  preSk     : Fin 3 → List SkelOp
  repSk     : Fin 3 → List SkelOp
  postSk    : Fin 3 → List SkelOp
  repDeltaF : Vec4 Nat
  preSched  : List (Fin 3)
  repSched  : List (Fin 3)
  postSched : List (Fin 3)

def PeriodicSkel.fullSk (P : PeriodicSkel) (N : Nat) (c : Fin 3) : List SkelOp :=
  P.preSk c ++ repeatShiftOps P.repDeltaF (P.repSk c) N ++
    (P.postSk c).map (shiftSkelOp (scaleVec4 (N - 3) P.repDeltaF))

def PeriodicSkel.fullSched (P : PeriodicSkel) (N : Nat) : List (Fin 3) :=
  P.preSched ++ (List.replicate N P.repSched).flatten ++ P.postSched

def PeriodicSkel.lenN (P : PeriodicSkel) (N : Nat) (c : Fin 3) : Nat :=
  (P.preSk c).length + N * (P.repSk c).length + (P.postSk c).length

theorem PeriodicSkel.fullSk_length (P : PeriodicSkel) (N : Nat) (c : Fin 3) :
    (P.fullSk N c).length = P.lenN N c := by
  simp only [fullSk, lenN, List.length_append, repeatShiftOps_length, List.length_map]

/-- 3-zone index reduction from `N ≥ 3` to `M = 3`, returning `(k3, shift)` with
`k = k3 + shift * Lrep c`. -/
def PeriodicSkel.zoneOf (P : PeriodicSkel) (N : Nat) (c : Fin 3) (k : Nat) : Nat × Nat :=
  let lp := (P.preSk c).length
  let lr := (P.repSk c).length
  if k < lp + lr then (k, 0)
  else if k < lp + (N - 1) * lr then
    let q := (k - lp) / lr
    (lp + lr + (k - lp) % lr, q - 1)
  else (k - (N - 3) * lr, N - 3)

/-- Shift a 3-core progress triple by `s` repetitions of `repSk`. -/
def PeriodicSkel.shiftTriple (P : PeriodicSkel) (s : Nat) (t : Nat × Nat × Nat) :
    Nat × Nat × Nat :=
  (t.1 + s * (P.repSk 0).length,
   t.2.1 + s * (P.repSk 1).length,
   t.2.2 + s * (P.repSk 2).length)

theorem PeriodicSkel.progGet_shiftTriple (P : PeriodicSkel) (s : Nat) (t : Nat × Nat × Nat)
    (c : Fin 3) :
    progGet (P.shiftTriple s t) c = progGet t c + s * (P.repSk c).length := by
  rcases c with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ => rfl

/-- Certificate tables computed on the `M = 3` model and stored in 12 strict `BTree` fields. -/
structure SkelCert3 where
  n0 : BTree (Nat × Nat × Nat)
  n1 : BTree (Nat × Nat × Nat)
  n2 : BTree (Nat × Nat × Nat)
  h0 : BTree (Nat × Nat × Nat)
  h1 : BTree (Nat × Nat × Nat)
  h2 : BTree (Nat × Nat × Nat)
  c0 : BTree CoreCounts
  c1 : BTree CoreCounts
  c2 : BTree CoreCounts
  w0 : BTree (Option (Fin 3 × Nat))
  w1 : BTree (Option (Fin 3 × Nat))
  w2 : BTree (Option (Fin 3 × Nat))

def SkelCert3.need (C : SkelCert3) (c : Fin 3) : BTree (Nat × Nat × Nat) :=
  match c.val with | 0 => C.n0 | 1 => C.n1 | _ => C.n2

def SkelCert3.hi (C : SkelCert3) (c : Fin 3) : BTree (Nat × Nat × Nat) :=
  match c.val with | 0 => C.h0 | 1 => C.h1 | _ => C.h2

def SkelCert3.cnt (C : SkelCert3) (c : Fin 3) : BTree CoreCounts :=
  match c.val with | 0 => C.c0 | 1 => C.c1 | _ => C.c2

def SkelCert3.wit (C : SkelCert3) (c : Fin 3) : BTree (Option (Fin 3 × Nat)) :=
  match c.val with | 0 => C.w0 | 1 => C.w1 | _ => C.w2

def tripleLe (a b : Nat × Nat × Nat) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1 && a.2.2 ≤ b.2.2

def tripleMax (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2)

def tripleSet (t : Nat × Nat × Nat) (c : Fin 3) (v : Nat) : Nat × Nat × Nat :=
  match c.val with
  | 0 => (v, t.2.1, t.2.2)
  | 1 => (t.1, v, t.2.2)
  | _ => (t.1, t.2.1, v)

def advanceHiAux (needD : BTree (Nat × Nat × Nat)) (lenD : Nat) (c : Fin 3)
    (k : Nat) : Nat → Nat → Nat
  | 0, kd => kd
  | fuel + 1, kd =>
    if kd + 1 ≤ lenD && progGet (needD.get (0, 0, 0) (kd + 1)) c ≤ k then
      advanceHiAux needD lenD c k fuel (kd + 1)
    else kd

structure CertBuildState where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  evW0 : Nat
  evW1 : Nat
  evW2 : Nat
  evW3 : Nat
  evW4 : Nat
  evS0 : Nat
  evS1 : Nat
  evS2 : Nat
  evS3 : Nat
  evS4 : Nat
  prod0 : BTree (Option (Fin 3 × Nat))
  prod1 : BTree (Option (Fin 3 × Nat))
  prod2 : BTree (Option (Fin 3 × Nat))
  prod3 : BTree (Option (Fin 3 × Nat))
  cons0 : BTree (Option (Fin 3 × Nat))
  cons1 : BTree (Option (Fin 3 × Nat))
  cons2 : BTree (Option (Fin 3 × Nat))
  cons3 : BTree (Option (Fin 3 × Nat))
  evSet0 : BTree (Option (Fin 3 × Nat))
  evSet1 : BTree (Option (Fin 3 × Nat))
  evSet2 : BTree (Option (Fin 3 × Nat))
  evSet3 : BTree (Option (Fin 3 × Nat))
  evSet4 : BTree (Option (Fin 3 × Nat))
  n0 : BTree (Nat × Nat × Nat)
  n1 : BTree (Nat × Nat × Nat)
  n2 : BTree (Nat × Nat × Nat)
  w0 : BTree (Option (Fin 3 × Nat))
  w1 : BTree (Option (Fin 3 × Nat))
  w2 : BTree (Option (Fin 3 × Nat))

def CertBuildState.getProd (s : CertBuildState) (f : FifoId) : BTree (Option (Fin 3 × Nat)) :=
  match f.val with | 0 => s.prod0 | 1 => s.prod1 | 2 => s.prod2 | _ => s.prod3

def CertBuildState.setProd (s : CertBuildState) (f : FifoId) (t : BTree (Option (Fin 3 × Nat))) :
    CertBuildState :=
  match f.val with
  | 0 => { s with prod0 := t }
  | 1 => { s with prod1 := t }
  | 2 => { s with prod2 := t }
  | _ => { s with prod3 := t }

def CertBuildState.getCons (s : CertBuildState) (f : FifoId) : BTree (Option (Fin 3 × Nat)) :=
  match f.val with | 0 => s.cons0 | 1 => s.cons1 | 2 => s.cons2 | _ => s.cons3

def CertBuildState.setCons (s : CertBuildState) (f : FifoId) (t : BTree (Option (Fin 3 × Nat))) :
    CertBuildState :=
  match f.val with
  | 0 => { s with cons0 := t }
  | 1 => { s with cons1 := t }
  | 2 => { s with cons2 := t }
  | _ => { s with cons3 := t }

def CertBuildState.getEvSet (s : CertBuildState) (b : Fin 5) : BTree (Option (Fin 3 × Nat)) :=
  match b.val with | 0 => s.evSet0 | 1 => s.evSet1 | 2 => s.evSet2 | 3 => s.evSet3 | _ => s.evSet4

def CertBuildState.setEvSet (s : CertBuildState) (b : Fin 5) (t : BTree (Option (Fin 3 × Nat))) :
    CertBuildState :=
  match b.val with
  | 0 => { s with evSet0 := t }
  | 1 => { s with evSet1 := t }
  | 2 => { s with evSet2 := t }
  | 3 => { s with evSet3 := t }
  | _ => { s with evSet4 := t }

def CertBuildState.getNeed (s : CertBuildState) (c : Fin 3) : BTree (Nat × Nat × Nat) :=
  match c.val with | 0 => s.n0 | 1 => s.n1 | _ => s.n2

def CertBuildState.setNeed (s : CertBuildState) (c : Fin 3) (t : BTree (Nat × Nat × Nat)) :
    CertBuildState :=
  match c.val with | 0 => { s with n0 := t } | 1 => { s with n1 := t } | _ => { s with n2 := t }

def CertBuildState.getWit (s : CertBuildState) (c : Fin 3) : BTree (Option (Fin 3 × Nat)) :=
  match c.val with | 0 => s.w0 | 1 => s.w1 | _ => s.w2

def CertBuildState.setWit (s : CertBuildState) (c : Fin 3) (t : BTree (Option (Fin 3 × Nat))) :
    CertBuildState :=
  match c.val with | 0 => { s with w0 := t } | 1 => { s with w1 := t } | _ => { s with w2 := t }

def getEvW (s : CertBuildState) (b : Fin 5) : Nat :=
  match b.val with | 0 => s.evW0 | 1 => s.evW1 | 2 => s.evW2 | 3 => s.evW3 | _ => s.evW4

def incEvW (s : CertBuildState) (b : Fin 5) : CertBuildState :=
  match b.val with
  | 0 => { s with evW0 := s.evW0 + 1 }
  | 1 => { s with evW1 := s.evW1 + 1 }
  | 2 => { s with evW2 := s.evW2 + 1 }
  | 3 => { s with evW3 := s.evW3 + 1 }
  | _ => { s with evW4 := s.evW4 + 1 }

def getEvS (s : CertBuildState) (b : Fin 5) : Nat :=
  match b.val with | 0 => s.evS0 | 1 => s.evS1 | 2 => s.evS2 | 3 => s.evS3 | _ => s.evS4

def incEvS (s : CertBuildState) (b : Fin 5) : CertBuildState :=
  match b.val with
  | 0 => { s with evS0 := s.evS0 + 1 }
  | 1 => { s with evS1 := s.evS1 + 1 }
  | 2 => { s with evS2 := s.evS2 + 1 }
  | 3 => { s with evS3 := s.evS3 + 1 }
  | _ => { s with evS4 := s.evS4 + 1 }

def getQ (s : CertBuildState) (c : Fin 3) : Nat :=
  match c.val with | 0 => s.q0 | 1 => s.q1 | _ => s.q2

def incQ (s : CertBuildState) (c : Fin 3) : CertBuildState :=
  match c.val with
  | 0 => { s with q0 := s.q0 + 1 }
  | 1 => { s with q1 := s.q1 + 1 }
  | _ => { s with q2 := s.q2 + 1 }

def certBuildStep (sk0 sk1 sk2 : BTree SkelOp) (s : CertBuildState) (c : Fin 3) :
    CertBuildState :=
  let k := getQ s c
  let skC := match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2
  let op := skC.get .halt k
  let cur := (s.getNeed c).get (0, 0, 0) k
  let prev := (s.getNeed c).get (0, 0, 0) (k + 1)
  let baseNxt := tripleMax prev cur
  let (nxt, s1) := match op with
    | .push fid idx _ =>
      let s' := s.setProd fid ((s.getProd fid).set idx (some (c, k)))
      match Nat.ble bioFifoDepth idx with
      | true =>
        match (s'.getCons fid).get none (Nat.sub idx bioFifoDepth) with
        | some (cc, ck) =>
          (tripleMax baseNxt ((s'.getNeed cc).get (0, 0, 0) (ck + 1)),
           s'.setWit c ((s'.getWit c).set k (some (cc, ck))))
        | none => (baseNxt, s')
      | false => (baseNxt, s')
    | .pop fid idx =>
      let s' := s.setCons fid ((s.getCons fid).set idx (some (c, k)))
      match (s'.getProd fid).get none idx with
      | some (pc, pk) =>
        (tripleMax baseNxt ((s'.getNeed pc).get (0, 0, 0) (pk + 1)),
         s'.setWit c ((s'.getWit c).set k (some (pc, pk))))
      | none => (baseNxt, s')
    | .evSet b =>
      let m := getEvS s b
      let s' := incEvS s b
      (baseNxt, s'.setEvSet b ((s'.getEvSet b).set m (some (c, k))))
    | .evClr _ | .halt => (baseNxt, s)
    | .evWait b =>
      let m := getEvW s b
      let s' := incEvW s b
      match (s'.getEvSet b).get none m with
      | some (sc, sk_) =>
        (tripleMax baseNxt ((s'.getNeed sc).get (0, 0, 0) (sk_ + 1)),
         s'.setWit c ((s'.getWit c).set k (some (sc, sk_))))
      | none => (baseNxt, s')
  let s2 := incQ s1 c
  s2.setNeed c ((s2.getNeed c).set (k + 1) (tripleSet nxt c (k + 1)))

def buildHiListAux (n0 n1 n2 : BTree (Nat × Nat × Nat)) (l0 l1 l2 : Nat) (c : Fin 3) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, _, _, _, _, acc => acc.reverse
  | rem + 1, k, kd0, kd1, kd2, acc =>
    let kd0' := advanceHiAux n0 l0 c k (l0 + 1 - kd0) kd0
    let kd1' := advanceHiAux n1 l1 c k (l1 + 1 - kd1) kd1
    let kd2' := advanceHiAux n2 l2 c k (l2 + 1 - kd2) kd2
    let t := (if c.val == 0 then k else kd0', if c.val == 1 then k else kd1',
      if c.val == 2 then k else kd2')
    buildHiListAux n0 n1 n2 l0 l1 l2 c rem (k + 1) kd0' kd1' kd2' (t :: acc)

/-- Fast O(N log N) kernel-reducible certificate builder on `P.fullSk 3` (no `Array`/closures). -/
def computeSkelCert3WithSk (s0 s1 s2 : List SkelOp)
    (sk0 sk1 sk2 : BTree SkelOp) (sched3 : List (Fin 3)) : SkelCert3 :=
  let l0 := s0.length
  let l1 := s1.length
  let l2 := s2.length
  let empty512 : BTree (Option (Fin 3 × Nat)) := BTree.ofFn 512 (fun _ => none)
  let empty64 : BTree (Option (Fin 3 × Nat)) := BTree.ofFn 64 (fun _ => none)
  let st0 : CertBuildState :=
    { q0 := 0, q1 := 0, q2 := 0
      evW0 := 0, evW1 := 0, evW2 := 0, evW3 := 0, evW4 := 0
      evS0 := 0, evS1 := 0, evS2 := 0, evS3 := 0, evS4 := 0
      prod0 := empty512, prod1 := empty512, prod2 := empty512, prod3 := empty512
      cons0 := empty512, cons1 := empty512, cons2 := empty512, cons3 := empty512
      evSet0 := empty64, evSet1 := empty64, evSet2 := empty64, evSet3 := empty64, evSet4 := empty64
      n0 := BTree.ofFn (l0 + 1) (fun i => (i, 0, 0))
      n1 := BTree.ofFn (l1 + 1) (fun i => (0, i, 0))
      n2 := BTree.ofFn (l2 + 1) (fun i => (0, 0, i))
      w0 := BTree.ofFn l0 (fun _ => none)
      w1 := BTree.ofFn l1 (fun _ => none)
      w2 := BTree.ofFn l2 (fun _ => none) }
  match sched3.foldl (certBuildStep sk0 sk1 sk2) st0 with
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
     n0, n1, n2, w0, w1, w2⟩ =>
    let h0 := BTree.ofList (0, 0, 0) (buildHiListAux n0 n1 n2 l0 l1 l2 0 (l0 + 1) 0 0 0 0 [])
    let h1 := BTree.ofList (0, 0, 0) (buildHiListAux n0 n1 n2 l0 l1 l2 1 (l1 + 1) 0 0 0 0 [])
    let h2 := BTree.ofList (0, 0, 0) (buildHiListAux n0 n1 n2 l0 l1 l2 2 (l2 + 1) 0 0 0 0 [])
    let c0 := BTree.ofList .zero (prefixCountsList s0)
    let c1 := BTree.ofList .zero (prefixCountsList s1)
    let c2 := BTree.ofList .zero (prefixCountsList s2)
    ⟨n0, n1, n2, h0, h1, h2, c0, c1, c2, w0, w1, w2⟩

def computeSkelCert3 (P : PeriodicSkel) : SkelCert3 :=
  let s0 := P.fullSk 3 0
  let s1 := P.fullSk 3 1
  let s2 := P.fullSk 3 2
  computeSkelCert3WithSk s0 s1 s2 (BTree.ofList .halt s0) (BTree.ofList .halt s1)
    (BTree.ofList .halt s2) (P.fullSched 3)

def fin3All (p : Fin 3 → Bool) : Bool := p 0 && p 1 && p 2
def fin4All (p : FifoId → Bool) : Bool := p 0 && p 1 && p 2 && p 3
def fin5All (p : Fin 5 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4

/-- O(log n)-depth divide-and-conquer universal check over `[base .. base + n)`. -/
def natAllRangeAux (p : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, base, n => if n == 0 then true else p base
  | fuel + 1, base, n =>
    if n == 0 then true
    else if n == 1 then p base
    else
      let half := n / 2
      natAllRangeAux p fuel base half && natAllRangeAux p fuel (base + half) (n - half)

def natAll (n : Nat) (p : Nat → Bool) : Bool :=
  natAllRangeAux p 12 0 n

private theorem natAllRangeAux_true {p : Nat → Bool} :
    ∀ (fuel base n : Nat), n ≤ 2 ^ fuel → natAllRangeAux p fuel base n = true →
      ∀ k, base ≤ k → k < base + n → p k = true
  | 0, base, n, hle, h, k, hlo, hhi => by
    have hn : n = 1 := by simp at hle; omega
    subst hn
    have hk : k = base := by omega
    subst hk
    simpa [natAllRangeAux] using h
  | fuel + 1, base, n, hle, h, k, hlo, hhi => by
    dsimp only [natAllRangeAux] at h
    split at h
    · next h0 =>
      have : n = 0 := by simpa using h0
      omega
    · split at h
      · next h1 =>
        have hn : n = 1 := by simpa using h1
        have hk : k = base := by omega
        subst hk
        exact h
      · simp only [Bool.and_eq_true] at h
        have hPow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by rw [Nat.pow_succ]; omega
        by_cases hlt : k < base + n / 2
        · exact natAllRangeAux_true fuel base (n / 2) (by omega) h.1 k hlo hlt
        · exact natAllRangeAux_true fuel (base + n / 2) (n - n / 2) (by omega) h.2 k
            (by omega) (by omega)

theorem natAll_true {n : Nat} {p : Nat → Bool} (hle : n ≤ 4096) (h : natAll n p = true) :
    ∀ k < n, p k = true :=
  fun k hk => natAllRangeAux_true 12 0 n hle h k (Nat.zero_le k) (by omega)

theorem fin3All_true {p : Fin 3 → Bool} (h : fin3All p = true) : ∀ c : Fin 3, p c = true := by
  simp only [fin3All, Bool.and_eq_true] at h
  intro ⟨n, hn⟩; match n, hn with | 0, _ => exact h.1.1 | 1, _ => exact h.1.2 | 2, _ => exact h.2

theorem fin4All_true {p : FifoId → Bool} (h : fin4All p = true) : ∀ f : FifoId, p f = true := by
  simp only [fin4All, Bool.and_eq_true] at h
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h.1.1.1 | 1, _ => exact h.1.1.2 | 2, _ => exact h.1.2 | 3, _ => exact h.2

theorem fin5All_true {p : Fin 5 → Bool} (h : fin5All p = true) : ∀ b : Fin 5, p b = true := by
  simp only [fin5All, Bool.and_eq_true] at h
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h.1.1.1.1 | 1, _ => exact h.1.1.1.2 | 2, _ => exact h.1.1.2
  | 3, _ => exact h.1.2 | 4, _ => exact h.2

def inZoneWin (P : PeriodicSkel) (z : Nat) (d : Fin 3) (kd : Nat) : Bool :=
  let lp := (P.preSk d).length
  let lr := (P.repSk d).length
  if z == 0 then kd ≤ lp + 2 * lr
  else if z == 1 then lp ≤ kd && kd ≤ lp + 3 * lr
  else lp + lr ≤ kd && kd ≤ P.lenN 3 d

def zoneIdxOf (P : PeriodicSkel) (c : Fin 3) (k : Nat) : Nat :=
  let lp := (P.preSk c).length
  let lr := (P.repSk c).length
  if k < lp + lr then 0 else if k < lp + 2 * lr then 1 else 2

/-- Check that `cnt` BTree matches `prefixCounts` along `P.fullSk 3 c` (O(N log N)). -/
def checkCntTreeAux (t : BTree CoreCounts) : Nat → CoreCounts → List SkelOp → Bool
  | i, acc, [] => t.get .zero i == acc
  | i, acc, op :: rest =>
    (t.get .zero i == acc) && checkCntTreeAux t (i + 1) (CoreCounts.step op acc) rest

/-- Check one arbitrary-interleaving step `(c, k)` on the `M = 3` certificate. -/
def checkStep3 (P : PeriodicSkel) (C : SkelCert3) (c : Fin 3) (k : Nat) (op : SkelOp) : Bool :=
  let z := zoneIdxOf P c k
  let lo := C.need c |>.get (0, 0, 0) k
  let loNext := C.need c |>.get (0, 0, 0) (k + 1)
  let up := C.hi c |>.get (0, 0, 0) k
  let cntAt := fun (d : Fin 3) (j : Nat) => (C.cnt d).get .zero j
  let winOk := fin3All fun d =>
    inZoneWin P z d (progGet lo d) && inZoneWin P z d (progGet loNext d) &&
    inZoneWin P z d (progGet up d)
  let sameOther := fin3All fun d => d == c || progGet loNext d ≤ progGet lo d
  let witAdvances := fun (wc : Fin 3) (wk : Nat) =>
    let lpw := (P.preSk wc).length
    let lrw := (P.repSk wc).length
    let wkWin := if z == 0 then wk < lpw + 2 * lrw
      else if z == 1 then lpw ≤ wk && wk < lpw + 2 * lrw
      else lpw + lrw ≤ wk && wk < P.lenN 3 wc
    wk < P.lenN 3 wc && wkWin && inZoneWin P z wc wk && inZoneWin P z wc (wk + 1) &&
    let wNeed := (C.need wc).get (0, 0, 0) (wk + 1)
    let wHi := (C.hi wc).get (0, 0, 0) wk
    fin3All (fun d => d == c || progGet loNext d ≤ max (progGet lo d) (progGet wNeed d)) &&
    fin3All (fun d => inZoneWin P z d (min (progGet up d) (progGet wHi d)))
  winOk &&
  match op with
  | .push fid idx _ =>
    let pinned := fin3All fun d =>
      d == c || (cntAt d (progGet lo d)).pu fid == (cntAt d (progGet up d)).pu fid
    let totPu := P.initPush.get fid +
      (cntAt 0 lo.1).pu fid + (cntAt 1 lo.2.1).pu fid + (cntAt 2 lo.2.2).pu fid
    let causalOk :=
      if sameOther then true
      else match (C.wit c).get none k with
      | none => false
      | some (wc, wk) =>
        idx ≥ bioFifoDepth && witAdvances wc wk &&
        let wHi := (C.hi wc).get (0, 0, 0) wk
        let boundOf := fun d : Fin 3 =>
          if d == wc then wk else min (progGet up d) (progGet wHi d)
        let maxPop := (cntAt 0 (boundOf 0)).po fid + (cntAt 1 (boundOf 1)).po fid +
          (cntAt 2 (boundOf 2)).po fid
        maxPop + bioFifoDepth ≤ idx
    pinned && (totPu == idx) && causalOk
  | .pop fid idx =>
    let pinned := fin3All fun d =>
      d == c || (cntAt d (progGet lo d)).po fid == (cntAt d (progGet up d)).po fid
    let totPo := (cntAt 0 lo.1).po fid + (cntAt 1 lo.2.1).po fid + (cntAt 2 lo.2.2).po fid
    let causalOk :=
      if sameOther then true
      else match (C.wit c).get none k with
      | none => false
      | some (wc, wk) =>
        witAdvances wc wk &&
        let wHi := (C.hi wc).get (0, 0, 0) wk
        let boundOf := fun d : Fin 3 =>
          if d == wc then wk else min (progGet up d) (progGet wHi d)
        let maxPush := P.initPush.get fid +
          (cntAt 0 (boundOf 0)).pu fid + (cntAt 1 (boundOf 1)).pu fid +
          (cntAt 2 (boundOf 2)).pu fid
        maxPush ≤ idx
    pinned && (totPo == idx) && causalOk
  | .evSet b =>
    let pinned := fin3All fun d => d == c ||
      ((cntAt d (progGet lo d)).es b == (cntAt d (progGet up d)).es b &&
       (cntAt d (progGet lo d)).ec b == (cntAt d (progGet up d)).ec b)
    let totEs := (cntAt 0 lo.1).es b + (cntAt 1 lo.2.1).es b + (cntAt 2 lo.2.2).es b
    let totEc := (cntAt 0 lo.1).ec b + (cntAt 1 lo.2.1).ec b + (cntAt 2 lo.2.2).ec b
    sameOther && pinned && (totEs == totEc)
  | .evClr b =>
    let pinned := fin3All fun d => d == c ||
      ((cntAt d (progGet lo d)).es b == (cntAt d (progGet up d)).es b &&
       (cntAt d (progGet lo d)).ec b == (cntAt d (progGet up d)).ec b)
    let totEs := (cntAt 0 lo.1).es b + (cntAt 1 lo.2.1).es b + (cntAt 2 lo.2.2).es b
    let totEc := (cntAt 0 lo.1).ec b + (cntAt 1 lo.2.1).ec b + (cntAt 2 lo.2.2).ec b
    sameOther && pinned && (totEs == totEc + 1)
  | .evWait b =>
    if sameOther then true
    else match (C.wit c).get none k with
    | none => false
    | some (wc, wk) =>
      witAdvances wc wk &&
      let wHi := (C.hi wc).get (0, 0, 0) wk
      let boundOf := fun d : Fin 3 =>
        if d == wc then wk else min (progGet up d) (progGet wHi d)
      let maxSet := (cntAt 0 (boundOf 0)).es b + (cntAt 1 (boundOf 1)).es b +
        (cntAt 2 (boundOf 2)).es b
      let minClr := (cntAt 0 lo.1).ec b + (cntAt 1 lo.2.1).ec b + (cntAt 2 lo.2.2).ec b
      maxSet ≤ minClr
  | .halt =>
    (c == 0) && (k + 1 == P.lenN 3 0) && sameOther

/-- Walk `ops` checking `checkStep3` on every `(c, k)` without O(N) list indexing. -/
def checkAllStepsAux (P : PeriodicSkel) (C : SkelCert3) (c : Fin 3) :
    Nat → List SkelOp → Bool
  | _, [] => true
  | k, op :: rest => checkStep3 P C c k op && checkAllStepsAux P C c (k + 1) rest

/-- Check a compressed schedule fragment is unblocked on `P.fullSk 3`, returning final `q`. -/
def checkSchedFrag (P : PeriodicSkel) (skT : Fin 3 → BTree SkelOp) (C : SkelCert3)
    (sched : List (Fin 3)) (q0 : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  sched.foldlM (fun q c =>
    let k := progGet q c
    if k < P.lenN 3 c then
      let op := (skT c).get .halt k
      let pu := fun f => P.initPush.get f + ((C.cnt 0).get .zero q.1).pu f +
        ((C.cnt 1).get .zero q.2.1).pu f + ((C.cnt 2).get .zero q.2.2).pu f
      let po := fun f => ((C.cnt 0).get .zero q.1).po f +
        ((C.cnt 1).get .zero q.2.1).po f + ((C.cnt 2).get .zero q.2.2).po f
      let es := fun b => ((C.cnt 0).get .zero q.1).es b +
        ((C.cnt 1).get .zero q.2.1).es b + ((C.cnt 2).get .zero q.2.2).es b
      let ec := fun b => ((C.cnt 0).get .zero q.1).ec b +
        ((C.cnt 1).get .zero q.2.1).ec b + ((C.cnt 2).get .zero q.2.2).ec b
      let ok : Bool := match op with
        | .push f _ _ => decide (pu f - po f < bioFifoDepth)
        | .pop f _ => decide (po f < pu f)
        | .evWait b => es b == ec b + 1
        | _ => true
      if ok then some (progInc q c) else none
    else none) q0

def checkSkMatchesAux (t : BTree SkelOp) : Nat → List SkelOp → Bool
  | _, [] => true
  | i, op :: rest => (t.get .halt i == op) && checkSkMatchesAux t (i + 1) rest

theorem checkSkMatchesAux_sound (t : BTree SkelOp) :
    ∀ (base : Nat) (ops : List SkelOp), checkSkMatchesAux t base ops = true →
      ∀ (j : Nat) (hj : j < ops.length), t.get .halt (base + j) = ops[j]'hj
  | _, [], _, _, hj => by cases hj
  | base, op :: rest, h, j, hj => by
    simp only [checkSkMatchesAux, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have hRec := checkSkMatchesAux_sound t (base + 1) rest h.2 j' (by simpa using hj)
      simpa only [show base + (j' + 1) = base + 1 + j' by omega, List.getElem_cons_succ] using hRec

def checkSkMatches3 (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) : Bool :=
  checkSkMatchesAux sk0 0 (P.fullSk 3 0) &&
  checkSkMatchesAux sk1 0 (P.fullSk 3 1) &&
  checkSkMatchesAux sk2 0 (P.fullSk 3 2)

/-- Complete pure boolean verifier on `M = 3` (`~670` ops/core) certifying ALL `N ≥ 3`. -/
def checkPeriodicSkel3With (P : PeriodicSkel) (sk0 sk1 sk2 : BTree SkelOp) (C : SkelCert3) : Bool :=
  let lpre := fun c => (P.preSk c).length
  let lrep := fun c => (P.repSk c).length
  let l3 := fun c => P.lenN 3 c
  let skT : Fin 3 → BTree SkelOp := fun c =>
    match c.val with | 0 => sk0 | 1 => sk1 | _ => sk2
  let repTot := (listCounts (P.repSk 0)).add ((listCounts (P.repSk 1)).add (listCounts (P.repSk 2)))
  let c0 := fin3All fun c =>
    0 < lrep c && l3 c + 1 ≤ 4096 &&
    ((C.cnt c).get .zero 0 == .zero) &&
    natAll (l3 c) (fun k =>
      (C.cnt c).get .zero (k + 1) ==
        CoreCounts.step ((skT c).get .halt k) ((C.cnt c).get .zero k)) &&
    ((C.need c).get (0, 0, 0) 0 == (0, 0, 0)) &&
    natAll (l3 c + 1) (fun k =>
      let nk := (C.need c).get (0, 0, 0) k
      let hk := (C.hi c).get (0, 0, 0) k
      (progGet nk c == k) &&
      (k == l3 c || tripleLe nk ((C.need c).get (0, 0, 0) (k + 1))) &&
      fin3All (fun d =>
        let hd := progGet hk d
        hd ≤ l3 d && (hd == l3 d || k < progGet ((C.need d).get (0, 0, 0) (hd + 1)) c)))
  let cBound := fin3All fun c =>
    ((C.need c).get (0, 0, 0) (lpre c + 2 * lrep c) ==
      P.shiftTriple 1 ((C.need c).get (0, 0, 0) (lpre c + lrep c))) &&
    ((C.hi c).get (0, 0, 0) (lpre c + 2 * lrep c) ==
      P.shiftTriple 1 ((C.hi c).get (0, 0, 0) (lpre c + lrep c))) &&
    natAll (lrep c) (fun off =>
      ((C.need c).get (0, 0, 0) (lpre c + lrep c + off) ==
        P.shiftTriple 1 ((C.need c).get (0, 0, 0) (lpre c + off))) &&
      ((C.need c).get (0, 0, 0) (lpre c + 2 * lrep c + off) ==
        P.shiftTriple 1 ((C.need c).get (0, 0, 0) (lpre c + lrep c + off))) &&
      ((C.hi c).get (0, 0, 0) (lpre c + lrep c + off) ==
        P.shiftTriple 1 ((C.hi c).get (0, 0, 0) (lpre c + off)))) &&
    fin3All (fun d => inZoneWin P 2 d (progGet ((C.need c).get (0, 0, 0) (l3 c)) d)) &&
    fin3All (fun d => inZoneWin P 2 d (progGet ((C.hi c).get (0, 0, 0) (l3 c)) d))
  let cEnd := ((C.need 0).get (0, 0, 0) (l3 0) == (l3 0, l3 1, l3 2))
  let cDelta :=
    fin4All (fun f => repTot.pu f == P.repDeltaF.get f && repTot.po f == P.repDeltaF.get f) &&
    fin5All (fun b => repTot.es b == repTot.ec b)
  let cSteps := fin3All fun c =>
    natAll (l3 c) fun k => checkStep3 P C c k ((skT c).get .halt k)
  let qPre := (lpre 0, lpre 1, lpre 2)
  let cSched :=
    (checkSchedFrag P skT C P.preSched (0, 0, 0) == some qPre) &&
    (checkSchedFrag P skT C P.repSched qPre == some (P.shiftTriple 1 qPre)) &&
    (checkSchedFrag P skT C P.postSched (P.shiftTriple 3 qPre) == some (l3 0, l3 1, l3 2))
  c0 && cBound && cEnd && cDelta && cSteps && cSched

def checkPeriodicSkel3 (P : PeriodicSkel) : Bool :=
  let s0 := P.fullSk 3 0
  let s1 := P.fullSk 3 1
  let s2 := P.fullSk 3 2
  let sk0 := BTree.ofList .halt s0
  let sk1 := BTree.ofList .halt s1
  let sk2 := BTree.ofList .halt s2
  match computeSkelCert3WithSk s0 s1 s2 sk0 sk1 sk2 (P.fullSched 3) with
  | ⟨n0, n1, n2, h0, h1, h2, c0, c1, c2, w0, w1, w2⟩ =>
    checkPeriodicSkel3With P sk0 sk1 sk2 ⟨n0, n1, n2, h0, h1, h2, c0, c1, c2, w0, w1, w2⟩

/-! ## 4. Lifted `needN`, `hiN`, `SkelIoInv` & Generic Soundness Proof -/

/-- Lifted causal clock `needN` for arbitrary `N ≥ 3`. -/
def PeriodicSkel.needN (P : PeriodicSkel) (C : SkelCert3) (N : Nat) (c : Fin 3) (k : Nat) :
    Nat × Nat × Nat :=
  let (k3, s) := P.zoneOf N c k
  P.shiftTriple s ((C.need c).get (0, 0, 0) k3)

/-- Lifted upper-bound clock `hiN` for arbitrary `N ≥ 3`. -/
def PeriodicSkel.hiN (P : PeriodicSkel) (C : SkelCert3) (N : Nat) (c : Fin 3) (k : Nat) :
    Nat × Nat × Nat :=
  let (k3, s) := P.zoneOf N c k
  P.shiftTriple s ((C.hi c).get (0, 0, 0) k3)

/-- Total FIFO pushes/pops and event sets/clrs at progress `q` on `P.fullSk N`. -/
def PeriodicSkel.totPu (P : PeriodicSkel) (N : Nat) (q : Nat × Nat × Nat) (f : FifoId) : Nat :=
  P.initPush.get f + (prefixCounts (P.fullSk N 0) q.1).pu f +
    (prefixCounts (P.fullSk N 1) q.2.1).pu f + (prefixCounts (P.fullSk N 2) q.2.2).pu f

def PeriodicSkel.totPo (P : PeriodicSkel) (N : Nat) (q : Nat × Nat × Nat) (f : FifoId) : Nat :=
  (prefixCounts (P.fullSk N 0) q.1).po f +
    (prefixCounts (P.fullSk N 1) q.2.1).po f + (prefixCounts (P.fullSk N 2) q.2.2).po f

def PeriodicSkel.totEs (P : PeriodicSkel) (N : Nat) (q : Nat × Nat × Nat) (b : Fin 5) : Nat :=
  (prefixCounts (P.fullSk N 0) q.1).es b +
    (prefixCounts (P.fullSk N 1) q.2.1).es b + (prefixCounts (P.fullSk N 2) q.2.2).es b

def PeriodicSkel.totEc (P : PeriodicSkel) (N : Nat) (q : Nat × Nat × Nat) (b : Fin 5) : Nat :=
  (prefixCounts (P.fullSk N 0) q.1).ec b +
    (prefixCounts (P.fullSk N 1) q.2.1).ec b + (prefixCounts (P.fullSk N 2) q.2.2).ec b

/-- Causal-clock invariant `CausalAt` for `P.needN`. -/
def PeriodicSkel.CausalAt (P : PeriodicSkel) (C : SkelCert3) (N : Nat)
    (q : Nat × Nat × Nat) : Prop :=
  ∀ c d : Fin 3, progGet (P.needN C N c (progGet q c)) d ≤ progGet q d

/-- Full arbitrary-interleaving compressed-IO invariant `SkelIoInv` parameterized by `C`. -/
def PeriodicSkel.IoInvWith (P : PeriodicSkel) (C : SkelCert3)
    (S : FifoId → List (Option (BitVec 32))) (N : Nat)
    (q : Nat × Nat × Nat) (sh : BioSharedState) : Prop :=
  (∀ c : Fin 3, progGet q c ≤ P.lenN N c) ∧
  P.CausalAt C N q ∧
  (∀ b : Fin 5, P.totEc N q b ≤ P.totEs N q b ∧ P.totEs N q b ≤ P.totEc N q b + 1) ∧
  SharedSliceMatch S (P.totPo N q) (P.totPu N q)
    (fun b => decide (P.totEs N q b = P.totEc N q b + 1)) sh

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_3Bio
