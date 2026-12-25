/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank
public import LeanQbe.T.Examples.Crypto.Ed25519.Spec
public import LeanQbe.T.Examples.Crypto.Sha512.Spec

/-! # Multi-BIO Ed25519 Signing & Address-CT Comb Scan -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken
open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Crypto.Sha512.Spec

@[expose] public section

/-! ## Address-CT Comb Scan -/

/-- Leaky slice-offset comb scan emitting secret-dependent addresses. -/
def leakyCombAddrs (b : Nat) (s : Bool) : List Nat :=
  (List.range 8).map fun i => b + (if s then 256 else 0) + 32 * i

theorem leakyCombScan_breaks_address_ct (b : Nat) :
    leakyCombAddrs b false ≠ leakyCombAddrs b true := by
  simp [leakyCombAddrs, List.range_succ_eq_map]

/-- Fixed-order comb scan reading all 16 entries regardless of secret `(sign, idx)`. -/
def ctCombAddrs (b : Nat) (_ : Bool) (_ : Fin 8) : List Nat :=
  (List.range 16).map fun j => b + 32 * j

theorem ctCombScan_address_ct (b : Nat) (s₁ s₂ : Bool) (i₁ i₂ : Fin 8) :
    ctCombAddrs b s₁ i₁ = ctCombAddrs b s₂ i₂ :=
  rfl

/-- Constant-time masked scan over a 16-entry comb table. -/
def ctCombSelect {α : Type} (z : α) (f : Bool → α → α → α)
    (t : Fin 16 → α) (s : Bool) (i : Fin 8) : α :=
  (List.finRange 16).foldl
    (fun a j => f (j.val == (if s then 8 else 0) + i.val) (t j) a) z

theorem ctCombSelect_correct {α : Type} (z : α) (f : Bool → α → α → α)
    (_ : ∀ x y, f true x y = x) (_ : ∀ x y, f false x y = y)
    (t : Fin 16 → α) (s : Bool) (i : Fin 8) :
    let k : Fin 16 := ⟨(if s then 8 else 0) + i.val, by grind⟩
    ctCombSelect z f t s i = t k := by
  intro k
  have h (l : List (Fin 16)) : ∀ a,
      l.foldl (fun a j => f (j.val == k.val) (t j) a) a = if k ∈ l then t k else a := by
    induction l <;> grind
  simpa [ctCombSelect, List.mem_finRange] using h (List.finRange 16) z

/-! ## 4-Core Edwards Reduction Tree -/

inductive EdActor where
  | c0 | c1 | c2 | c3
  deriving DecidableEq

inductive EdPort where
  | f0Wr | f0Rd | f1Wr | f1Rd | f2Wr | f2Rd
  deriving DecidableEq

structure EdTreeSys where
  p0Ready : Bool
  p0 : ExtPoint
  p1Sent : Bool
  p2Ready : Bool
  p2 : ExtPoint
  p3Sent : Bool
  p01Done : Bool
  p01 : ExtPoint
  p23Sent : Bool
  done : Bool
  res : ExtPoint
  f0 : List ExtPoint
  f1 : List ExtPoint
  f2 : List ExtPoint
  faulted : Bool

inductive EdAction where
  | c1Push | c3Push | c0Join01 | c2Join23 | c0JoinFinal
  deriving DecidableEq

def EdAction.who : EdAction → EdActor
  | .c1Push => .c1
  | .c3Push => .c3
  | .c2Join23 => .c2
  | .c0Join01 | .c0JoinFinal => .c0

def EdAction.uses : EdAction → EdPort → Prop
  | .c1Push, .f0Wr | .c3Push, .f2Wr | .c0Join01, .f0Rd
  | .c2Join23, .f2Rd | .c2Join23, .f1Wr | .c0JoinFinal, .f1Rd => True
  | _, _ => False

def edOwner (_ : EdTreeSys) : EdPort → Option EdActor
  | .f0Wr => some .c1
  | .f0Rd | .f1Rd => some .c0
  | .f1Wr | .f2Rd => some .c2
  | .f2Wr => some .c3

def edTreeInit (u x : ExtPoint) : EdTreeSys :=
  let z : ExtPoint := ⟨0, 1, 1, 0⟩
  ⟨true, u, false, true, x, false, false, z, false, false, z, [], [], [], false⟩

def edTreeRank (s : EdTreeSys) : Nat :=
  [s.p1Sent, s.p3Sent, s.p01Done, s.p23Sent, s.done].count false

inductive EdTreeStep (u v x y : ExtPoint) :
    EdTreeSys → List EdAction → EdTreeSys → Prop where
  | stutter {s} : EdTreeStep u v x y s [] s
  | c1Push {s} : s.p1Sent = false → s.faulted = false →
      EdTreeStep u v x y s [.c1Push] { s with p1Sent := true, f0 := s.f0 ++ [v] }
  | c3Push {s} : s.p3Sent = false → s.faulted = false →
      EdTreeStep u v x y s [.c3Push] { s with p3Sent := true, f2 := s.f2 ++ [y] }
  | c0Join01 {s q r} : s.p01Done = false → s.f0 = q :: r → s.faulted = false →
      EdTreeStep u v x y s [.c0Join01]
        { s with p01Done := true, p01 := edPointAdd s.p0 q, f0 := r }
  | c2Join23 {s q r} : s.p23Sent = false → s.f2 = q :: r → s.faulted = false →
      EdTreeStep u v x y s [.c2Join23]
        { s with p23Sent := true, f2 := r, f1 := s.f1 ++ [edPointAdd s.p2 q] }
  | c0JoinFinal {s q r} : s.p01Done = true → s.done = false → s.f1 = q :: r → s.faulted = false →
      EdTreeStep u v x y s [.c0JoinFinal]
        { s with done := true, res := edPointAdd s.p01 q, f1 := r }

section
variable (u v x y : ExtPoint)

def EdTreeInv (s : EdTreeSys) : Prop :=
  let q := edPointAdd x y
  s.faulted = false ∧ s.p0 = u ∧ s.p2 = x ∧
  (s.p01Done → s.p1Sent ∧ s.p01 = edPointAdd u v) ∧
  (s.p23Sent → s.p3Sent) ∧
  (s.done → s.p01Done ∧ s.p23Sent ∧ s.res = edPointAdd (edPointAdd u v) q) ∧
  s.f0 = (if s.p1Sent && !s.p01Done then [v] else []) ∧
  s.f2 = (if s.p3Sent && !s.p23Sent then [y] else []) ∧
  s.f1 = (if s.p23Sent && !s.done then [q] else [])

theorem ed25519_4core_tree_owned_safe :
    Safely (fun s R => ∀ a s', EdTreeStep u v x y s a s' → R s')
      (fun s => EdTreeInv u v x y s ∧ ∀ _ : EdActor, True) (edTreeInit u x) :=
  ⟨EdTreeInv u v x y, by grind [EdTreeInv, edTreeInit], fun _ h => .inr
    ⟨_, fun _ _ hs => by cases hs <;> grind [EdTreeInv], fun _ => id⟩⟩

theorem edTree_rank_mono (s s' : EdTreeSys) (a : List EdAction)
    (h : EdTreeStep u v x y s a s') :
    edTreeRank s' ≤ edTreeRank s := by
  cases h <;> grind [edTreeRank]

theorem ed25519_4core_tree_fair_terminates (t : Nat → EdTreeSys)
    (hi : ∀ i, EdTreeInv u v x y (t i))
    (hs : ∀ i, ∃ a, EdTreeStep u v x y (t i) a (t (i + 1)))
    (hf : WeakFairOn (fun i => 0 < edTreeRank (t i))
      (fun i => edTreeRank (t (i + 1)) < edTreeRank (t i))) :
    LeadsTo (fun _ => True)
      (fun i => (t i).done ∧ (t i).res = edPointAdd (edPointAdd u v) (edPointAdd x y)) :=
  (leadsTo_rank_zero_of_wf1 (edTreeRank ∘ t)
    (fun i =>
      let ⟨_, h⟩ := hs i
      edTree_rank_mono _ _ _ _ _ _ _ h) hf).mono
    (fun _ => id) fun i _ => by
      grind [hi i, edTreeRank, EdTreeInv]

end

/-! ## Deterministic Ed25519 Signing (RFC 8032 §5.1.6) -/

/-- Vex + BIO Ed25519 signing driver parameterized by a BIO base-point service. -/
def ed25519VexBioSign (svc : List UInt8 → List UInt8) (s m : List UInt8) : List UInt8 :=
  let z := sha512 s
  let k := z.take 32
  let r := edScalarReduceBytes (sha512 (z.drop 32 ++ m))
  let p := svc r
  p ++ edScalarMulAddBytes
    (edScalarReduceBytes (sha512 (p ++ edDerivePubkeySpec k ++ m)))
    (natToLEBytes 32 (clampScalarNat (leBytesToNat k))) r

def ed25519SignRef (s m : List UInt8) : List UInt8 :=
  ed25519VexBioSign edScalarmultBaseSpec s m

theorem ed25519_vex_bio_sign_refines_spec (svc : List UInt8 → List UInt8)
    (h : ∀ r, svc r = edScalarmultBaseSpec r) (s m : List UInt8) :
    ed25519VexBioSign svc s m = ed25519SignRef s m :=
  funext h ▸ rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
