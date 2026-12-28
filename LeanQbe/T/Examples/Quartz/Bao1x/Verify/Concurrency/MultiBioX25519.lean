/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.BioConcurrencyLitmus
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Curve25519Math

/-!
# Multi-BIO Curve25519 X25519 Verification

Refinement to `X25519.x25519Spec`, port-ownership safety, and fair termination for BIO core
masks `1`, `7`, and `15`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

open Kraken LeanQbe.T.Native LeanQbe.T.Examples.Crypto.X25519
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Field Inversion -/

def modP (x : Int) : Nat := (x % p25519).toNat

theorem modP_lt (x : Int) : modP x < p25519 := by
  simp [modP, p25519]
  omega

theorem modP_mul_eq_one_imp_eq_feInv {z v : Nat}
    (hv : v < p25519) (hm : (v * z) % p25519 = 1) (hf : (z * feInvChain z) % p25519 = 1) :
    v = feInvChain z := by
  rw [← Nat.mod_eq_of_lt hv, ← Nat.mul_one v, ← hf, Nat.mul_mod_mod, ← Nat.mul_assoc,
    ← Nat.mod_mul_mod, hm, Nat.one_mul]
  exact Nat.mod_mod _ _

def safeGcdInvGen (k i z : Nat) : Nat :=
  let (_, f, _, m) := divstep2Iter k 1 p25519 ↑(z % p25519)
  modP ((if f < 0 then -1 else 1) * m.v * i)

def safeGcdInv590 (z : Nat) : Nat := safeGcdInvGen safeGcdSteps590 inv2_590 z

private theorem feSqrN_zero : ∀ n, feSqrN 0 n = 0
  | 0 => rfl
  | n + 1 => by simp [feSqrN, feSqr, feSqrN_zero n]

theorem feInvChain_zero : feInvChain 0 = 0 := by
  simp [feInvChain, feSqr, feMul, feSqrN_zero]

theorem safeGcdInvGen_zero (k i : Nat) : safeGcdInvGen k i 0 = feInvChain 0 := by
  have := divstep2_zero_v_eq_zero k 1 p25519
  rcases h : divstep2Iter k 1 p25519 0 with ⟨_, _, _, _⟩
  simp_all [safeGcdInvGen, modP, feInvChain_zero]

theorem safeGcdInv590_zero : safeGcdInv590 0 = feInvChain 0 :=
  safeGcdInvGen_zero safeGcdSteps590 inv2_590

local macro "DivstepConv" k:term:max z:term:max : term =>
  `($z % p25519 ≠ 0 →
    ∀ dk fk gk m, divstep2Iter $k 1 p25519 ↑($z % p25519) = (dk, fk, gk, m) →
      (fk = 1 ∨ fk = -1) ∧ gk = 0)

local macro "FeFermat" z:term:max : term =>
  `($z % p25519 ≠ 0 → ($z * feInvChain $z) % p25519 = 1)

theorem safeGcdInvGen_eq_feInvChain (k i : Nat) (hi : (2 ^ k * i) % p25519 = 1) {z : Nat}
    (hc : DivstepConv k z) (hf : FeFermat z) :
    safeGcdInvGen k i z = feInvChain z := by
  by_cases hz : z % p25519 = 0
  · have h0 : z * z % p25519 = 0 := by simp [Nat.mul_mod, hz]
    refine (show safeGcdInvGen k i z = safeGcdInvGen k i 0 by
      unfold safeGcdInvGen
      rw [hz]
      rfl).trans ?_
    simp [safeGcdInvGen_zero, feInvChain, feSqr, feMul, h0, feSqrN_zero]
  · rcases h : divstep2Iter k 1 p25519 ↑(z % p25519) with ⟨_, f, _, m⟩
    have ⟨hs, _⟩ := hc hz _ _ _ _ h
    refine modP_mul_eq_one_imp_eq_feInv (modP_lt _) (Int.natCast_inj.mp ?_) (hf hz)
    simp only [safeGcdInvGen, h, modP, show (if f < 0 then -1 else 1) = f by omega]
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    simpa [Int.mul_emod, Int.natCast_emod, Int.emod_emod] using
      divstep2_modinv_gen k i hi hs h rfl

theorem safeGcdInv590_eq_feInvChain {z : Nat}
    (hc : DivstepConv safeGcdSteps590 z) (hf : FeFermat z) :
    safeGcdInv590 z = feInvChain z :=
  safeGcdInvGen_eq_feInvChain safeGcdSteps590 inv2_590 inv2_590_exact hc hf

structure SafeGcd590Assumptions : Prop where
  converges : ∀ z, DivstepConv safeGcdSteps590 z
  fermat : ∀ z, FeFermat z

/-! ## 2. 1-Core (`mask = 1`) -/

def x25519Round1Core := ladderArith

def x25519Bio1Core (s u : List UInt8) : List UInt8 :=
  let x := decodeUNat (littleEndian u)
  let t := ladderLoop (clampScalarNat (littleEndian s)) x 255 ⟨1, 0, x, 1, 0⟩
  encodeUCoordinate (feMul (cswapNat t.swap t.x2 t.x3).1
    (safeGcdInv590 (cswapNat t.swap t.z2 t.z3).1))

theorem x25519_1core_refines_spec (h : SafeGcd590Assumptions) (s u : List UInt8) :
    x25519Bio1Core s u = x25519Spec s u := by
  simp only [x25519Bio1Core, x25519Spec, x25519Nat, x25519Finish,
    safeGcdInv590_eq_feInvChain (h.1 _) (h.2 _)]

/-! ## 3. 3-Core (`mask = 7`) -/

def x25519Round3Core := ladderArith

section
variable (k x1 N : Nat)

theorem x25519_3core_round_eq_ladderArith (x2 z2 x3 z3 : Nat) :
    x25519Round3Core x1 x2 z2 x3 z3 = ladderArith x1 x2 z2 x3 z3 := rfl

inductive Core3Actor where | c0 | c1 | c2 deriving DecidableEq
inductive Core3Port where | f1Wr | f1Rd | f2Wr | f2Rd | f3Wr | f3Rd deriving DecidableEq

structure Core3LadderSys where
  round : Nat
  phase : Nat
  f1 : List Nat
  f2 : List Nat
  f3 : List Nat
  st : LadderState
  core3En : Bool
  faulted : Bool

inductive Core3Action where
  | c0SendAB | c1CompDA | c0SendEt2 | c1CompZ2 | c2CompX3Z3 | advanceRound
  deriving DecidableEq

def Core3Action.who : Core3Action → Core3Actor
  | .c0SendAB | .c0SendEt2 | .advanceRound => .c0
  | .c1CompDA | .c1CompZ2 => .c1
  | .c2CompX3Z3 => .c2

def Core3Action.uses (a : Core3Action) (p : Core3Port) : Prop :=
  p ∈ (match a with
    | .c0SendAB => [.f1Wr, .f2Wr]
    | .c1CompDA => [.f1Rd, .f2Wr]
    | .c0SendEt2 => [.f3Wr, .f1Wr]
    | .c1CompZ2 => [.f3Rd, .f1Rd]
    | .c2CompX3Z3 => [.f2Rd]
    | .advanceRound => [] : List _)

def core3Owner (s : Core3LadderSys) : Core3Port → Option Core3Actor
  | .f1Wr | .f3Wr => some .c0
  | .f1Rd | .f3Rd => some .c1
  | .f2Wr => some (if s.phase = 0 then .c0 else .c1)
  | .f2Rd => some .c2

def roundSwapped (r : Nat) (st : LadderState) : Nat × Nat × Nat × Nat :=
  let sw := if st.swap = (k / 2 ^ (N - 1 - r)) % 2 then 0 else 1
  let (x2, x3) := cswapNat sw st.x2 st.x3
  let (z2, z3) := cswapNat sw st.z2 st.z3
  (x2, x3, z2, z3)

inductive Core3Step : Core3LadderSys → List Core3Action → Core3LadderSys → Prop where
  | stutter {s} : Core3Step s [] s
  | c0SendAB {s} : s.round < N → s.phase = 0 → s.faulted = false →
      Core3Step s [.c0SendAB]
        (let (x, _, z, _) := roundSwapped k N s.round s.st
         { s with phase := 1, f1 := s.f1 ++ [feAdd x z], f2 := s.f2 ++ [feSub x z] })
  | c1CompDA {s A r1} : s.round < N → s.phase = 1 → s.f1 = A :: r1 → s.faulted = false →
      Core3Step s [.c1CompDA]
        (let (_, x, _, z) := roundSwapped k N s.round s.st
         { s with phase := 2, f1 := r1, f2 := s.f2 ++ [feMul (feSub x z) A] })
  | c0SendEt2 {s} : s.round < N → s.phase = 2 → s.faulted = false →
      Core3Step s [.c0SendEt2]
        (let (x, _, z, _) := roundSwapped k N s.round s.st
         let a := feSqr (feAdd x z)
         let e := feSub a (feSqr (feSub x z))
         { s with phase := 3, f3 := s.f3 ++ [e], f1 := s.f1 ++ [feAdd a (feMulA24 e)] })
  | c1CompZ2 {s e r3 t r1} : s.round < N → s.phase = 3 →
      s.f3 = e :: r3 → s.f1 = t :: r1 → s.faulted = false →
      Core3Step s [.c1CompZ2] { s with phase := 4, f3 := r3, f1 := r1 }
  | c2CompX3Z3 {s b d r2} : s.round < N → s.phase = 4 →
      s.f2 = b :: d :: r2 → s.faulted = false →
      Core3Step s [.c2CompX3Z3] { s with phase := 5, f2 := r2 }
  | advanceRound {s} : s.round < N → s.phase = 5 → s.faulted = false →
      Core3Step s [.advanceRound]
        { s with
          round := s.round + 1, phase := 0
          st := ladderBitStep x1 ((k / 2 ^ (N - 1 - s.round)) % 2) s.st }

def ladderLoopFwd : Nat → LadderState → LadderState
  | 0, st => st
  | r + 1, st =>
    ladderBitStep x1 ((k / 2 ^ (N - 1 - r)) % 2) (ladderLoopFwd r st)

theorem ladderLoopFwd_eq_ladderLoop :
    ∀ (N : Nat) (st : LadderState), ladderLoopFwd k x1 N N st = ladderLoop k x1 N st := by
  intro N st
  suffices ∀ r ≤ N, ladderLoop k x1 (N - r) (ladderLoopFwd k x1 N r st) = ladderLoop k x1 N st by
    simpa [ladderLoop] using this N (by omega)
  intro r
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro hr
    rw [← ih (by omega), show N - r = N - (r + 1) + 1 by omega]
    grind [ladderLoop, ladderLoopFwd]

def Core3Inv (s : Core3LadderSys) : Prop :=
  s.faulted = false ∧ s.core3En = false ∧ s.round ≤ N ∧ s.phase ≤ 5 ∧
  s.st = ladderLoopFwd k x1 N s.round ⟨1, 0, x1, 1, 0⟩ ∧
  (s.f1.length, s.f2.length, s.f3.length) = match s.phase with
    | 1 => (1, 1, 0)
    | 2 | 4 => (0, 2, 0)
    | 3 => (1, 2, 1)
    | _ => (0, 0, 0)

def core3Init : Core3LadderSys :=
  ⟨0, 0, [], [], [], ⟨1, 0, x1, 1, 0⟩, false, false⟩

theorem x25519_3core_owned_safe :
    Safely (fun s R => ∀ a s', Core3Step k x1 N s a s' → R s')
      (fun s => Core3Inv k x1 N s ∧ ∀ _ : Core3Actor, True) (core3Init x1) :=
  safely_of_owned_ports (init := (· = _)) (who := Core3Action.who) (uses := Core3Action.uses)
    (owner := core3Owner)
    ⟨by simp [Core3Inv, core3Init, ladderLoopFwd],
     fun _ _ _ h => by cases h <;> simp_all [Core3Action.uses, core3Owner, Core3Action.who],
     fun _ _ _ h => by cases h <;> simp,
     fun _ _ _ _ h => by cases h <;> simp_all [Core3Inv, ladderLoopFwd] <;> omega,
     by simp⟩ rfl

def core3Rank (s : Core3LadderSys) : Nat :=
  6 * (N - s.round) - s.phase

theorem core3_rank_mono (s s' : Core3LadderSys) (a : List Core3Action) :
    Core3Inv k x1 N s → Core3Step k x1 N s a s' → core3Rank N s' ≤ core3Rank N s := by
  intro _ h
  cases h <;> grind [Core3Inv, core3Rank]

theorem x25519_3core_fair_terminates (tr : Nat → Core3LadderSys)
    (hi : ∀ i, Core3Inv k x1 N (tr i))
    (hs : ∀ i, ∃ a, Core3Step k x1 N (tr i) a (tr (i + 1)))
    (hf : WeakFairOn
      (fun i => 0 < core3Rank N (tr i))
      (fun i => core3Rank N (tr (i + 1)) < core3Rank N (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => (tr i).round = N ∧ (tr i).st = ladderLoop k x1 N ⟨1, 0, x1, 1, 0⟩ ∧
        (tr i).core3En = false) :=
  (leadsTo_rank_zero_of_wf1 _
    (fun i => (hs i).elim fun _ => core3_rank_mono _ _ _ _ _ _ (hi i)) hf).mono
    (fun _ => id) fun i hr => by
      have := hi i
      rw [← ladderLoopFwd_eq_ladderLoop]
      grind [Core3Inv, core3Rank]

/-! ## 4. 4-Core (`mask = 15`) -/

def x25519Round4Core (x2 z2 x3 z3 : Nat) : Nat × Nat × Nat × Nat :=
  let (a, b, c, _) := ladderArith x1 x2 z2 x3 z3
  let t := feSqr (feSub (feMul (feSub x3 z3) (feAdd x2 z2)) (feMul (feAdd x3 z3) (feSub x2 z2)))
  (a, b, c,
    (x1 * (t % 2 ^ 64) + 2 ^ 64 * (x1 * ((t / 2 ^ 64) % 2 ^ 96)) +
      2 ^ 160 * (x1 * (t / 2 ^ 160))) % p25519)

theorem x25519_4core_split_merge_eq_ladderArith (x2 z2 x3 z3 : Nat) (hx1 : x1 < 2 ^ 256) :
    x25519Round4Core x1 x2 z2 x3 z3 = ladderArith x1 x2 z2 x3 z3 := by
  dsimp [x25519Round4Core, ladderArith]
  rw [split_product_exact x1 (feSqr _) _ _ _ hx1
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)) rfl rfl rfl]
  rfl

inductive Core4Actor where | c0 | c1 | c2 | c3 deriving DecidableEq
inductive Core4Port where | f1Wr | f1Rd | f3Wr | f3Rd | evSet | evClr deriving DecidableEq

structure Core4LadderSys where
  round : Nat
  f1Sent : Nat
  f1Rec : Nat
  f3Sent : Nat
  f3Rec : Nat
  barrier : AltBarrierState
  st : LadderState
  faulted : Bool

inductive Core4Action where
  | c2PushF1 | c3PopF1 | c0PushF3 | c3PopF3 | c3FireBarrier | workersJoin
  deriving DecidableEq

def Core4Action.who : Core4Action → Core4Actor
  | .c0PushF3 => .c0
  | .workersJoin => .c1
  | .c2PushF1 => .c2
  | .c3PopF1 | .c3PopF3 | .c3FireBarrier => .c3

def Core4Action.uses (a : Core4Action) (p : Core4Port) : Prop :=
  p ∈ (match a with
    | .c2PushF1 => [.f1Wr]
    | .c3PopF1 => [.f1Rd]
    | .c0PushF3 => [.f3Wr]
    | .c3PopF3 => [.f3Rd]
    | .c3FireBarrier => [.evSet, .evClr]
    | .workersJoin => [] : List _)

def core4Owner (_ : Core4LadderSys) : Core4Port → Option Core4Actor
  | .f1Wr => some .c2
  | .f3Wr => some .c0
  | .f1Rd | .f3Rd | .evSet | .evClr => some .c3

inductive Core4Step : Core4LadderSys → List Core4Action → Core4LadderSys → Prop where
  | stutter {s} : Core4Step s [] s
  | c2PushF1 {s} : s.round < N → s.barrier.cRound = s.barrier.wRound →
      s.f1Sent < 11 → s.f1Sent - s.f1Rec < bioFifoDepth → s.faulted = false →
      Core4Step s [.c2PushF1] { s with f1Sent := s.f1Sent + 1 }
  | c3PopF1 {s} : s.round < N → s.barrier.cRound = s.barrier.wRound →
      s.f1Rec < s.f1Sent → s.faulted = false →
      Core4Step s [.c3PopF1] { s with f1Rec := s.f1Rec + 1 }
  | c0PushF3 {s} : s.round < N → s.barrier.cRound = s.barrier.wRound →
      s.f3Sent < 11 → s.f3Sent - s.f3Rec < bioFifoDepth → s.faulted = false →
      Core4Step s [.c0PushF3] { s with f3Sent := s.f3Sent + 1 }
  | c3PopF3 {s} : s.round < N → s.barrier.cRound = s.barrier.wRound →
      s.f3Rec < s.f3Sent → s.faulted = false →
      Core4Step s [.c3PopF3] { s with f3Rec := s.f3Rec + 1 }
  | c3FireBarrier {s} : s.round < N → s.barrier.cRound = s.barrier.wRound →
      s.f1Sent = 11 ∧ s.f1Rec = 11 → s.f3Sent = 11 ∧ s.f3Rec = 11 → s.faulted = false →
      Core4Step s [.c3FireBarrier]
        (let b := s.barrier
         { s with
           round := s.round + 1, f1Sent := 0, f1Rec := 0, f3Sent := 0, f3Rec := 0
           barrier := { b with
             cRound := b.cRound + 1
             bit0 := if b.cRound % 2 = 0 then true else false
             bit1 := if b.cRound % 2 = 0 then false else true }
           st := ladderBitStep x1 ((k / 2 ^ (N - 1 - s.round)) % 2) s.st })
  | workersJoin {s} : s.barrier.wRound < N →
      (if s.barrier.wRound % 2 = 0 then s.barrier.bit0 = true else s.barrier.bit1 = true) →
      s.faulted = false →
      Core4Step s [.workersJoin]
        { s with barrier := { s.barrier with wRound := s.barrier.wRound + 1 } }

def Core4Inv (s : Core4LadderSys) : Prop :=
  let b := s.barrier
  s.faulted = false ∧ s.round = b.cRound ∧ AltBarrierInv N b ∧
  s.f1Rec ≤ s.f1Sent ∧ s.f1Sent ≤ 11 ∧ s.f1Sent - s.f1Rec ≤ bioFifoDepth ∧
  s.f3Rec ≤ s.f3Sent ∧ s.f3Sent ≤ 11 ∧ s.f3Sent - s.f3Rec ≤ bioFifoDepth ∧
  (b.cRound ≠ b.wRound → s.f1Sent = 0 ∧ s.f3Sent = 0) ∧
  s.st = ladderLoopFwd k x1 N s.round ⟨1, 0, x1, 1, 0⟩

def core4Init : Core4LadderSys :=
  ⟨0, 0, 0, 0, 0, ⟨0, 0, false, false⟩, ⟨1, 0, x1, 1, 0⟩, false⟩

theorem x25519_4core_owned_safe :
    Safely (fun s R => ∀ a s', Core4Step k x1 N s a s' → R s')
      (fun s => Core4Inv k x1 N s ∧ ∀ _ : Core4Actor, True) (core4Init x1) :=
  safely_of_owned_ports (init := (· = _)) (who := Core4Action.who) (uses := Core4Action.uses)
    (owner := core4Owner)
    ⟨by simp [Core4Inv, core4Init, AltBarrierInv, ladderLoopFwd],
     fun _ _ _ h => by cases h <;> simp_all [Core4Action.uses, core4Owner, Core4Action.who],
     fun _ _ _ h => by cases h <;> simp,
     fun _ _ _ _ h => by
       cases h <;> simp_all [Core4Inv, AltBarrierInv, ladderLoopFwd] <;> grind,
     by simp⟩ rfl

def core4Rank (s : Core4LadderSys) : Nat :=
  let b := s.barrier
  46 * (N - b.wRound) -
  (if b.cRound = b.wRound then s.f1Sent + s.f1Rec + s.f3Sent + s.f3Rec else 45)

theorem core4_rank_mono (s s' : Core4LadderSys) (a : List Core4Action) :
    Core4Inv k x1 N s → Core4Step k x1 N s a s' → core4Rank N s' ≤ core4Rank N s := by
  intro _ h
  cases h <;> grind [Core4Inv, AltBarrierInv, core4Rank]

theorem x25519_4core_fair_terminates (tr : Nat → Core4LadderSys)
    (hi : ∀ i, Core4Inv k x1 N (tr i))
    (hs : ∀ i, ∃ a, Core4Step k x1 N (tr i) a (tr (i + 1)))
    (hf : WeakFairOn
      (fun i => 0 < core4Rank N (tr i))
      (fun i => core4Rank N (tr (i + 1)) < core4Rank N (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => (tr i).round = N ∧ (tr i).barrier.wRound = N ∧
        (tr i).st = ladderLoop k x1 N ⟨1, 0, x1, 1, 0⟩) :=
  (leadsTo_rank_zero_of_wf1 _
    (fun i => (hs i).elim fun _ => core4_rank_mono _ _ _ _ _ _ (hi i)) hf).mono
    (fun _ => id) fun i hr => by
      have := hi i
      rw [← ladderLoopFwd_eq_ladderLoop]
      grind [Core4Inv, AltBarrierInv, core4Rank]

end

theorem x25519_4core_parallel_safegcd_batch (k₁ k₂ : Nat) (d0 f0 g0 : Int) :
    let (d1, f1, g1, m1) := divstep2Iter k₁ d0 f0 g0
    let (d2, f2, g2, m2) := divstep2Iter k₂ d1 f1 g1
    let (dt, ft, gt, mt) := divstep2Iter (k₁ + k₂) d0 f0 g0
    dt = d2 ∧ ft = f2 ∧ gt = g2 ∧ mt = DivstepMat.mul m2 m1 := by
  rcases h1 : divstep2Iter k₁ d0 f0 g0 with ⟨d1, f1, g1, _⟩
  induction k₂ with
  | zero => simp [divstep2Iter, h1, DivstepMat.mul, DivstepMat.id]
  | succ k₂ ih =>
    rcases h2 : divstep2Iter k₂ d1 f1 g1 with ⟨_, _, _, _⟩
    rcases ht : divstep2Iter (k₁ + k₂) d0 f0 g0 with ⟨_, _, _, _⟩
    simp_all [divstep2Iter, DivstepMat.mul]
    grind

/-! ## 5. Multi-Mask (`mask ∈ {1, 7, 15}`) -/

def bioLadderRound : W → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 1#32 => x25519Round1Core
  | 7#32 => x25519Round3Core
  | _ => x25519Round4Core

theorem ladderRound_all_masks (m : W) (x1 x2 z2 x3 z3 : Nat) (hx1 : x1 < 2 ^ 256)
    (hm : m = 1#32 ∨ m = 7#32 ∨ m = 15#32) :
    bioLadderRound m x1 x2 z2 x3 z3 = ladderArith x1 x2 z2 x3 z3 := by
  rcases hm with rfl | rfl | rfl
  · rfl
  · rfl
  · exact x25519_4core_split_merge_eq_ladderArith _ _ _ _ _ hx1

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
