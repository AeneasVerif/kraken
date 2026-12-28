/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StepEngine
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.Safely
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam

/-!
# Generic 4-Core Kahn Protocol Spec & Single-Core Transition (`MlDsa4Bio.KahnBase`)

Defines the reusable `Kahn4Run` / `Kahn4RunValid` / `Kahn4SysAt` / `kahn4ExpectedStepObs`
framework and proves `kahn4SysAt_coreStep`: exact advancing/blocking/trapped transition,
`NoQuantumAccess`, SRAM framing, and deterministic `(pc, memAccess, status)` observation for
every `.coreStep cid clk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `evalDsaTrace` Extraction Lemmas -/

/-- State at step `k` along trace `(sf, recs)`. -/
def traceStateAt (sf : DsaSymState) (recs : List (DsaSymState × DsaStepIo × BioObsStep))
    (k : Nat) : DsaSymState :=
  match recs[k]? with
  | some r => r.1
  | none => sf

/-- IO action at step `k` along trace `recs`. -/
def traceIoAt (recs : List (DsaSymState × DsaStepIo × BioObsStep)) (k : Nat) : DsaStepIo :=
  match recs[k]? with
  | some r => r.2.1
  | none => .pure

/-- Expected `(pc, memAccess, status)` observation at step `k` along trace `recs`. -/
def traceObsAt (recs : List (DsaSymState × DsaStepIo × BioObsStep)) (k : Nat) : BioObsStep :=
  match recs[k]? with
  | some r => r.2.2
  | none => { pc := 0#32, memAccess := none, status := none }

/-- Extract exact per-step `evalDsaStep` equations from `evalDsaTrace = some (sf, recs)`. -/
theorem evalDsaTrace_props {img : BioCryptoImage} {minWrW maxWrW : Nat} :
    ∀ {n : Nat} {s0 sf : DsaSymState} {pops : List (BitVec 32)}
      {recs : List (DsaSymState × DsaStepIo × BioObsStep)},
      evalDsaTrace img minWrW maxWrW n s0 pops = some (sf, recs) →
      recs.length = n ∧
      traceStateAt sf recs 0 = s0 ∧
      traceStateAt sf recs n = sf ∧
      ∀ k, k < n →
        ∃ pv, evalDsaStep img minWrW maxWrW (traceStateAt sf recs k) pv =
          some (traceStateAt sf recs (k + 1), traceIoAt recs k, traceObsAt recs k)
  | 0, s0, sf, pops, recs, h => by
    simp only [evalDsaTrace, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, s0, sf, pops, recs, h => by
    unfold evalDsaTrace at h
    dsimp only at h
    split at h
    · cases h
    · rename_i s1 io obs hs
      split at h
      · cases h
      · rename_i sf' rest hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hlen, h0, hlast, hstep⟩ := evalDsaTrace_props hr
        refine ⟨by simp [hlen], rfl, ?_, fun k hk => ?_⟩
        · unfold traceStateAt
          rw [List.getElem?_cons_succ]
          exact hlast
        · cases k with
          | zero =>
            refine ⟨pops.headD 0#32, ?_⟩
            unfold traceStateAt traceIoAt traceObsAt
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
            rw [show (match rest[0]? with | some r => r.1 | none => sf') = s1 from h0]
            exact hs
          | succ k' =>
            obtain ⟨pv, hpv⟩ := hstep k' (by omega)
            refine ⟨pv, ?_⟩
            unfold traceStateAt traceIoAt traceObsAt at hpv ⊢
            simpa only [List.getElem?_cons_succ] using hpv

/-! ## 2. Parameterized 4-Core Kahn Protocol Specification (`Kahn4Run`) -/

/-- Complete 4-core Kahn protocol instance over 4 SHA-256-pinned images. -/
structure Kahn4Run where
  imgs : CoreId → BioCryptoImage
  minWrW : CoreId → Nat
  maxWrW : CoreId → Nat
  initState : CoreId → DsaSymState
  pops : CoreId → List (BitVec 32)
  lens : CoreId → Nat
  prod : FifoId → Option CoreId
  initFifos : FifoId → List (BitVec 32)
  evBitsOf : Vec4 Nat → BitVec 24
  vecOk : Vec4 Nat → Prop

/-- Precomputed trace `(finalState, stepRecords)` for core `cid`. -/
def Kahn4Run.traceOf (R : Kahn4Run) (cid : CoreId) :
    DsaSymState × List (DsaSymState × DsaStepIo × BioObsStep) :=
  match evalDsaTrace (R.imgs cid) (R.minWrW cid) (R.maxWrW cid) (R.lens cid)
      (R.initState cid) (R.pops cid) with
  | some r => r
  | none => (R.initState cid, [])

def Kahn4Run.stateAt (R : Kahn4Run) (cid : CoreId) (k : Nat) : DsaSymState :=
  let t := R.traceOf cid
  traceStateAt t.1 t.2 k

def Kahn4Run.ioAt (R : Kahn4Run) (cid : CoreId) (k : Nat) : DsaStepIo :=
  traceIoAt (R.traceOf cid).2 k

def Kahn4Run.obsAt (R : Kahn4Run) (cid : CoreId) (k : Nat) : BioObsStep :=
  traceObsAt (R.traceOf cid).2 k

/-- Words pushed onto FIFO `fid` by its unique producer core in steps `0 .. p(prod) - 1`. -/
def Kahn4Run.pushedOn (R : Kahn4Run) (fid : FifoId) (p : Vec4 Nat) : List (BitVec 32) :=
  match R.prod fid with
  | none => []
  | some pc =>
    (List.range (p.get pc)).filterMap fun k =>
      match R.ioAt pc k with
      | .fifoPush f v => if f == fid then some v else none
      | _ => none

/-- Number of words popped from FIFO `fid` by its consumer core `fid` in steps `0 .. p(fid) - 1`. -/
def Kahn4Run.poppedOn (R : Kahn4Run) (fid : FifoId) (p : Vec4 Nat) : Nat :=
  (List.range (p.get fid)).countP fun k =>
    match R.ioAt fid k with
    | .fifoPop f _ => f == fid
    | _ => false

/-- Exact deterministic FIFO contents of channel `fid` at step-vector `p`. -/
def Kahn4Run.expectedFifo (R : Kahn4Run) (fid : FifoId) (p : Vec4 Nat) : List (BitVec 32) :=
  (R.initFifos fid ++ R.pushedOn fid p).drop (R.poppedOn fid p)

/-- Remaining total steps across all 4 cores at step-vector `p`. -/
def Kahn4Run.vecRem (R : Kahn4Run) (p : Vec4 Nat) : Nat :=
  (R.lens 0 - p.get 0) + (R.lens 1 - p.get 1) + (R.lens 2 - p.get 2) + (R.lens 3 - p.get 3)

/-- Pure enabledness predicate for core `cid` at step-vector `p`. -/
def Kahn4Run.coreCanAdvance (R : Kahn4Run) (cid : CoreId) (p : Vec4 Nat) : Prop :=
  p.get cid < R.lens cid ∧
  match R.ioAt cid (p.get cid) with
  | .fifoPop fid v => ∃ rest, R.expectedFifo fid p = v :: rest
  | .fifoPush fid _ => (R.expectedFifo fid p).length < bioFifoDepth
  | .evWait m32 => m32 = 0#32 ∨ (m32 &&& (0#8 ++ R.evBitsOf p)) ≠ 0#32
  | _ => True

/-- Core-step key distinguishing every step `k ≤ R.lens cid` using `(pc, trapped, x1, x10)`. -/
def symKeyCompat (s₁ s₂ : DsaSymState) : Bool :=
  let optCompat (a b : Option (BitVec 32)) : Bool :=
    match a, b with
    | some x, some y => x == y
    | _, _ => true
  s₁.pc == s₂.pc && s₁.trapped == s₂.trapped &&
    optCompat s₁.x1 s₂.x1 && optCompat s₁.x10 s₂.x10

/-- Decidable key-uniqueness check for core `cid` across all `k₁ ≠ k₂ ≤ R.lens cid`. -/
def Kahn4Run.checkKeyUnique (R : Kahn4Run) (cid : CoreId) : Bool :=
  let n := R.lens cid
  (List.range (n + 1)).all fun k₁ =>
    (List.range (n + 1)).all fun k₂ =>
      if k₁ == k₂ then true else !symKeyCompat (R.stateAt cid k₁) (R.stateAt cid k₂)

/-- Validation bundle for a `Kahn4Run` (discharged once per family!). -/
structure Kahn4RunValid (R : Kahn4Run) : Prop where
  bounds : ∀ c, (R.imgs c).imageBytes ≤ 4096 ∧ R.maxWrW c ≤ 1024
  traceSome : ∀ c, ∃ sf recs,
    evalDsaTrace (R.imgs c) (R.minWrW c) (R.maxWrW c) (R.lens c) (R.initState c) (R.pops c) =
      some (sf, recs)
  endTrapped : ∀ c, (R.stateAt c (R.lens c)).trapped = true
  fifoOwner : ∀ c k, k < R.lens c →
    (∀ fid v, R.ioAt c k = .fifoPop fid v → fid = c) ∧
    (∀ fid v, R.ioAt c k = .fifoPush fid v → R.prod fid = some c)
  popHead : ∀ p c fid v, R.vecOk p → p.get c < R.lens c → R.ioAt c (p.get c) = .fifoPop fid v →
    R.expectedFifo fid p = [] ∨ ∃ rest, R.expectedFifo fid p = v :: rest
  prodNeCons : ∀ fid, R.prod fid ≠ some fid
  vecOk0 : R.vecOk ⟨0, 0, 0, 0⟩
  vecOkStep : ∀ p c, R.vecOk p → R.coreCanAdvance c p → R.vecOk (p.set c (p.get c + 1))
  evStep : ∀ p c, R.vecOk p → R.coreCanAdvance c p →
    match R.ioAt c (p.get c) with
    | .evSet m24 => R.evBitsOf (p.set c (p.get c + 1)) = R.evBitsOf p ||| m24
    | .evClr m24 => R.evBitsOf (p.set c (p.get c + 1)) = R.evBitsOf p &&& ~~~m24
    | _ => R.evBitsOf (p.set c (p.get c + 1)) = R.evBitsOf p
  popLePush : ∀ p fid, R.vecOk p →
    R.poppedOn fid p ≤ (R.initFifos fid).length + (R.pushedOn fid p).length
  progress : ∀ p, R.vecOk p → 0 < R.vecRem p → ∃ c, R.coreCanAdvance c p
  keyUnique : ∀ c, R.checkKeyUnique c = true

/-! ## 3. System Invariant `Kahn4SysAt` & Exact Single-Core Step Theorem -/

/-- Exact 4-core system invariant at step-vector `p : Vec4 Nat`. -/
def Kahn4SysAt (R : Kahn4Run) (p : Vec4 Nat) (bio : BioSystem) : Prop :=
  R.vecOk p ∧
  (∀ c : CoreId, bio.coreEnabled.get c = true) ∧
  (∀ c : CoreId, p.get c ≤ R.lens c) ∧
  (∀ c : CoreId, DsaSymMatches (R.imgs c) (R.minWrW c) (R.maxWrW c)
    (R.stateAt c (p.get c)) (bio.cores.get c) (bio.shared.imems.get c)) ∧
  (∀ fid : FifoId, (bio.shared.fifos.get fid).entries = R.expectedFifo fid p) ∧
  bio.shared.eventBits = R.evBitsOf p ∧
  bio.shared.fifoEvents = {}

/-- Existential 4-core invariant `Kahn4SysInv`. -/
def Kahn4SysInv (R : Kahn4Run) (bio : BioSystem) : Prop :=
  ∃ p : Vec4 Nat, Kahn4SysAt R p bio

/-- Terminal 4-core completion predicate: `Kahn4SysAt R ⟨lens 0, lens 1, lens 2, lens 3⟩ bio`. -/
def Kahn4AllDone (R : Kahn4Run) (bio : BioSystem) : Prop :=
  Kahn4SysAt R ⟨R.lens 0, R.lens 1, R.lens 2, R.lens 3⟩ bio

theorem aggEvents_of_fifoEvents_empty (sh : BioSharedState) (h : sh.fifoEvents = {}) :
    sh.aggregatedEvents = 0#8 ++ sh.eventBits := by
  unfold BioSharedState.aggregatedEvents
  rw [h]
  have hz : evalFifoEventBits sh.fifos {} = 0#8 := by
    unfold evalFifoEventBits
    simp
  rw [hz]

private theorem pushedOn_set_eq (R : Kahn4Run) (fid cid : CoreId) (p : Vec4 Nat) :
    R.pushedOn fid (p.set cid (p.get cid + 1)) =
      if R.prod fid = some cid then
        R.pushedOn fid p ++
          match R.ioAt cid (p.get cid) with
          | .fifoPush f v => if f == fid then [v] else []
          | _ => []
      else R.pushedOn fid p := by
  unfold Kahn4Run.pushedOn
  cases hp : R.prod fid with
  | none => simp
  | some pc =>
    by_cases heq : pc = cid
    · subst heq
      simp only [↓reduceIte, Vec4.get_set_same, List.range_succ, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil]
      cases R.ioAt pc (p.get pc) with
      | fifoPush f v =>
        by_cases hf : f = fid
        · subst hf
          simp
        · simp [beq_false_of_ne hf]
      | _ => simp
    · have hne : (some pc = some cid) = false := by simp [heq]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Vec4.get_set_of_ne _ (Ne.symm heq)]

private theorem poppedOn_set_eq (R : Kahn4Run) (fid cid : CoreId) (p : Vec4 Nat) :
    R.poppedOn fid (p.set cid (p.get cid + 1)) =
      if fid = cid then
        R.poppedOn fid p +
          match R.ioAt cid (p.get cid) with
          | .fifoPop f _ => if f == fid then 1 else 0
          | _ => 0
      else R.poppedOn fid p := by
  unfold Kahn4Run.poppedOn
  by_cases heq : fid = cid
  · subst heq
    simp only [↓reduceIte, Vec4.get_set_same, List.range_succ, List.countP_append,
      List.countP_cons, List.countP_nil]
    cases R.ioAt fid (p.get fid) with
    | fifoPop f _ =>
      by_cases hf : f = fid
      · subst hf
        simp
      · simp [beq_false_of_ne hf]
    | _ => simp
  · simp only [heq, ↓reduceIte, Vec4.get_set_of_ne _ (Ne.symm heq)]

private theorem kahn4_step_eval_at {R : Kahn4Run} (hv : Kahn4RunValid R) (cid : CoreId)
    {k : Nat} (hk : k < R.lens cid) :
    ∃ pv, evalDsaStep (R.imgs cid) (R.minWrW cid) (R.maxWrW cid) (R.stateAt cid k) pv =
      some (R.stateAt cid (k + 1), R.ioAt cid k, R.obsAt cid k) := by
  obtain ⟨sf, recs, htr⟩ := hv.traceSome cid
  have hEq : R.traceOf cid = (sf, recs) := by
    unfold Kahn4Run.traceOf
    rw [htr]
  obtain ⟨_, _, _, hstep⟩ := evalDsaTrace_props htr
  simpa only [Kahn4Run.stateAt, Kahn4Run.ioAt, Kahn4Run.obsAt, hEq] using hstep k hk

private theorem evalDsaOp_blockIo_memNone {img : BioCryptoImage} {minWrW maxWrW : Nat}
    {s s' : DsaSymState} {ms : DsaMiniStep} {io : DsaStepIo} {obs : BioObsStep} {pv : BitVec 32}
    (heval : evalDsaOp img minWrW maxWrW s ms pv = some (s', io, obs))
    (hio : (∃ f v, io = .fifoPop f v) ∨ (∃ f v, io = .fifoPush f v) ∨ (∃ m, io = .evWait m)) :
    ms.op.expectedMemSpec = none ∧ obs.memAccess = none := by
  rcases ms with ⟨pc, sz, op⟩
  cases op with
  | fifoPop _ _ _ =>
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl⟩
  | fifoPush _ rs _ =>
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at heval
      cases heval
    | some _ =>
      rw [hgr] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨_, _, rfl⟩
      exact ⟨rfl, rfl⟩
  | evWait _ _ =>
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hm32 : s.x27 with
    | none =>
      rw [hm32] at heval
      cases heval
    | some _ =>
      rw [hm32] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨_, _, rfl⟩
      exact ⟨rfl, rfl⟩
  | lui _ _ | auipc _ _ | addi _ _ _ | andi _ _ _ | sltiu _ _ _
  | srli _ _ _ | slli _ _ _ | add _ _ _ | sub _ _ _ | jal _ _
  | clkRead _ _ | setEvMaskCmv _ | halt =>
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨_, rfl, _⟩
    rcases hio with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | lw _ base off =>
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgb : s.getReg base with
    | none =>
      rw [hgb] at heval
      cases heval
    | some bv =>
      rw [hgb] at heval
      by_cases hc : ((bv + off.toBitVec.setWidth 32).toNat % 4 == 0 &&
          decide ((bv + off.toBitVec.setWidth 32).toNat < 4096)) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨_, rfl, _⟩
        rcases hio with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      · simp only [hc] at heval
        cases heval
  | sw _ base off =>
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgb : s.getReg base with
    | none =>
      rw [hgb] at heval
      cases heval
    | some bv =>
      rw [hgb] at heval
      by_cases hc : ((bv + off.toBitVec.setWidth 32).toNat % 4 == 0 &&
          decide ((bv + off.toBitVec.setWidth 32).toNat < 4096) &&
          decide (minWrW ≤ (bv + off.toBitVec.setWidth 32).toNat / 4) &&
          decide ((bv + off.toBitVec.setWidth 32).toNat / 4 < maxWrW)) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨_, rfl, _⟩
        rcases hio with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      · simp only [hc] at heval
        cases heval
  | jalr rs | evSet rs _ | evClr rs _ =>
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at heval
      cases heval
    | some _ =>
      rw [hgr] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨_, rfl, _⟩
      rcases hio with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  | beq r1 r2 _ | bne r1 r2 _ =>
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hg1 : s.getReg r1 with
    | none =>
      rw [hg1] at heval
      cases heval
    | some _ =>
      cases hg2 : s.getReg r2 with
      | none =>
        rw [hg1, hg2] at heval
        cases heval
      | some _ =>
        rw [hg1, hg2] at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨_, rfl, _⟩
        rcases hio with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

private theorem evalDsaStep_memAccess_none_of_blockIo {img : BioCryptoImage}
    {minWrW maxWrW : Nat} {cid : CoreId} {s s' : DsaSymState} {io : DsaStepIo}
    {obs : BioObsStep} {pv : BitVec 32} {c : BioCoreState} {sh : BioSharedState}
    (hfit : img.imageBytes ≤ 4096)
    (heval : evalDsaStep img minWrW maxWrW s pv = some (s', io, obs))
    (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid))
    (hio : (∃ f v, io = .fifoPop f v) ∨ (∃ f v, io = .fifoPush f v) ∨ (∃ m, io = .evWait m)) :
    bioCoreMemAccess cid c sh = none ∧ obs.memAccess = none := by
  unfold evalDsaStep at heval
  cases htr : s.trapped with
  | true =>
    rw [htr] at heval
    cases heval
  | false =>
    rw [htr] at heval
    simp only [Bool.false_eq_true, ↓reduceIte] at heval
    cases hlu : (memLookup s.mem (s.pc / 4) != none ||
        memLookup s.mem ((s.pc + 2) / 4) != none) with
    | true =>
      rw [hlu] at heval
      cases heval
    | false =>
      rw [hlu] at heval
      simp only [Bool.false_eq_true, ↓reduceIte] at heval
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlu
      cases hms : decodeDsaMiniStep img s.pc with
      | none =>
        rw [hms] at heval
        cases heval
      | some ms =>
        rw [hms] at heval
        obtain ⟨hmsNone, hobsNone⟩ := evalDsaOp_blockIo_memNone heval hio
        unfold decodeDsaMiniStep at hms
        by_cases hbd : (s.pc % 2 == 0 && s.pc + 4 ≤ 4 * (img.imageBytes / 4)) = true
        · simp only [hbd, ↓reduceIte] at hms
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbd
          have hnt : c.trapped = false := hm.2.2.2.2.1.trans htr
          have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 s.pc := by
            rw [hm.2.2.1]
            exact pc32_of_even_nat s.pc hbd.1 hm.2.2.2.1
          have hw0 := hm.1 (s.pc / 4) (by omega) hlu.1
          have hw1 := hm.1 ((s.pc + 2) / 4) (by omega) hlu.2
          have hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc := by
            rw [hpcAl]
            exact bioFetchHalf_of_word hbd.1 (by omega) hw0
          have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc := by
            rw [hpcAl]
            exact bioFetchWord32_of_words hbd.1 (by omega) hw0 hw1
          refine ⟨?_, hobsNone⟩
          unfold bioCoreMemAccess
          simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw]
          cases hdec : bioDecode (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) with
          | none =>
            rw [hdec] at hms
            by_cases hma0 : (decodeMemAccessSpec (dsaImgHalfAt img s.pc)
                (dsaImgWord32At img s.pc) == none) = true
            · rw [beq_iff_eq.mp hma0]
            · simp only [Bool.eq_false_iff.mpr hma0, Bool.false_eq_true, ↓reduceIte] at hms
              cases hms
          | some d =>
            rw [hdec] at hms
            by_cases hwf : (bioWellFormedInstr d && decNoGpio d &&
                (d.size == 2 || d.size == 4)) = true
            · simp only [hwf, ↓reduceIte] at hms
              cases hcl : classifyBioOp d.instr.op with
              | none =>
                rw [hcl] at hms
                cases hms
              | some op =>
                rw [hcl] at hms
                by_cases hchk : (op.regsOk && decide (op.toBioOp? = some d.instr.op) &&
                    decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) ==
                      op.expectedMemSpec) = true
                · simp only [hchk, ↓reduceIte, Option.some.injEq] at hms
                  subst hms
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  rw [hchk.2, hmsNone]
                · simp only [Bool.eq_false_iff.mpr hchk, Bool.false_eq_true, ↓reduceIte] at hms
                  cases hms
            · simp only [Bool.eq_false_iff.mpr hwf, Bool.false_eq_true, ↓reduceIte] at hms
              cases hms
        · simp only [Bool.eq_false_iff.mpr hbd, Bool.false_eq_true, ↓reduceIte] at hms
          cases hms

/-- Deterministic expected observation emitted by core `o` when event `ev` fires at step-vector `p`.
Depends ONLY on `(R, p, o, ev)` (completely independent of secret SRAM and clock samples!). -/
noncomputable def kahn4ExpectedStepObs (R : Kahn4Run) (p : Vec4 Nat) (o : CoreId)
    (ev : BioEvent) : BioObsStep :=
  let s := R.stateAt o (p.get o)
  let pc32 := BitVec.ofNat 32 s.pc
  let ma : Option (Bool × BitVec 32 × Nat) :=
    if p.get o < R.lens o then (R.obsAt o (p.get o)).memAccess else none
  let st : Option StepStatus :=
    match ev with
    | .coreStep cid _ =>
      if cid = o then
        if p.get o < R.lens o then
          match R.ioAt o (p.get o) with
          | .fifoPop fid _ =>
            if (R.expectedFifo fid p).isEmpty then some (.blocked (.fifoEmpty fid))
            else (R.obsAt o (p.get o)).status
          | .fifoPush fid _ =>
            if (R.expectedFifo fid p).length < bioFifoDepth then (R.obsAt o (p.get o)).status
            else some (.blocked (.fifoFull fid))
          | .evWait m32 =>
            if m32 == 0#32 || (m32 &&& (0#8 ++ R.evBitsOf p)) != 0#32 then
              (R.obsAt o (p.get o)).status
            else some (.blocked .event)
          | _ => (R.obsAt o (p.get o)).status
        else some (.blocked .trapped)
      else none
    | _ => none
  { pc := pc32, memAccess := ma, status := st }

theorem memAccess_eq_at {R : Kahn4Run} (hv : Kahn4RunValid R) {p bio}
    (h : Kahn4SysAt R p bio) (cid : CoreId) :
    bioCoreMemAccess cid (bio.cores.get cid) bio.shared =
      if p.get cid < R.lens cid then (R.obsAt cid (p.get cid)).memAccess else none := by
  by_cases hlt : p.get cid < R.lens cid
  · simp only [hlt, ↓reduceIte]
    obtain ⟨pv, hpv⟩ := kahn4_step_eval_at hv cid hlt
    have hres := evalDsaStep_sound (hv.bounds cid).1 (hv.bounds cid).2 hpv (h.2.2.2.1 cid)
    have hma_of_step : ∀ {c' sh' ops},
        CoreObsExec cid (bio.cores.get cid) bio.shared [0#30] c' sh' ops
          [(bio.cores.get cid).pc] [R.obsAt cid (p.get cid)] →
        bioCoreMemAccess cid (bio.cores.get cid) bio.shared =
          (R.obsAt cid (p.get cid)).memAccess := fun hco => by
      have h1 := hco.obs_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreObsTrace,
        List.cons.injEq] at h1
      exact congrArg BioObsStep.memAccess h1.1
    cases hio : R.ioAt cid (p.get cid) with
    | pure =>
      rw [hio] at hres
      obtain ⟨_, _, hco, _, _, _, _, _⟩ := hres 0#30
      exact hma_of_step hco
    | clkRead | evSet _ | evClr _ | halt =>
      rw [hio] at hres
      obtain ⟨_, _, hco, _, _, _, _⟩ := hres 0#30
      exact hma_of_step hco
    | fifoPop f v =>
      rw [hio] at hpv
      have ⟨h1, h2⟩ := evalDsaStep_memAccess_none_of_blockIo (hv.bounds cid).1 hpv (h.2.2.2.1 cid)
        (Or.inl ⟨f, v, rfl⟩)
      rw [h1, h2]
    | fifoPush f v =>
      rw [hio] at hpv
      have ⟨h1, h2⟩ := evalDsaStep_memAccess_none_of_blockIo (hv.bounds cid).1 hpv (h.2.2.2.1 cid)
        (Or.inr (Or.inl ⟨f, v, rfl⟩))
      rw [h1, h2]
    | evWait m =>
      rw [hio] at hpv
      have ⟨h1, h2⟩ := evalDsaStep_memAccess_none_of_blockIo (hv.bounds cid).1 hpv (h.2.2.2.1 cid)
        (Or.inr (Or.inr ⟨m, rfl⟩))
      rw [h1, h2]
  · simp only [hlt, ↓reduceIte]
    have heq : p.get cid = R.lens cid := by
      have hle := h.2.2.1 cid
      omega
    have htr : (bio.cores.get cid).trapped = true := by
      have hm := (h.2.2.2.1 cid).2.2.2.2.1
      rw [heq, hv.endTrapped cid] at hm
      exact hm
    unfold bioCoreMemAccess
    simp [htr]

private theorem kahn4_bioSelf (bio : BioSystem) (cid : CoreId) (c : BioCoreState)
    (hc : bio.cores.get cid = c) : { bio with cores := bio.cores.set cid c } = bio := by
  cases bio with
  | mk cs en qe sh =>
    dsimp only at hc ⊢
    congr 1
    cases cs
    rcases coreId_cases4 cid with rfl | rfl | rfl | rfl <;> exact congrArg _ hc.symm

private theorem kahn4_advPack {R : Kahn4Run} (hv : Kahn4RunValid R) {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4SysAt R p bio) {cid : CoreId} {c' : BioCoreState}
    {sh' : BioSharedState} (hcan : R.coreCanAdvance cid p)
    (hm' : DsaSymMatches (R.imgs cid) (R.minWrW cid) (R.maxWrW cid)
      (R.stateAt cid (p.get cid + 1)) c' (sh'.imems.get cid))
    (hoth : ∀ o, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o)
    (hf' : ∀ fid, (sh'.fifos.get fid).entries = R.expectedFifo fid (p.set cid (p.get cid + 1)))
    (hev' : sh'.eventBits = R.evBitsOf (p.set cid (p.get cid + 1)))
    (hfe' : sh'.fifoEvents = {}) :
    Kahn4SysAt R (p.set cid (p.get cid + 1))
      { bio with cores := bio.cores.set cid c', shared := sh' } := by
  refine ⟨hv.vecOkStep p cid h.1 hcan, h.2.1, fun o => ?_, fun o => ?_, hf', hev', hfe'⟩
  · by_cases ho : o = cid
    · subst ho
      rw [Vec4.get_set_same]
      have := hcan.1
      omega
    · rw [Vec4.get_set_of_ne _ (Ne.symm ho)]
      exact h.2.2.1 o
  · by_cases ho : o = cid
    · subst ho
      rw [Vec4.get_set_same, Vec4.get_set_same]
      exact hm'
    · rw [Vec4.get_set_of_ne _ (Ne.symm ho), Vec4.get_set_of_ne _ (Ne.symm ho), hoth o ho]
      exact h.2.2.2.1 o

private theorem kahn4_fifoNoChange {R : Kahn4Run} {p : Vec4 Nat} {cid : CoreId} (fid : FifoId)
    (hnpu : ∀ f v, R.ioAt cid (p.get cid) ≠ .fifoPush f v)
    (hnpo : ∀ f v, R.ioAt cid (p.get cid) ≠ .fifoPop f v) :
    R.expectedFifo fid (p.set cid (p.get cid + 1)) = R.expectedFifo fid p := by
  unfold Kahn4Run.expectedFifo
  rw [pushedOn_set_eq, poppedOn_set_eq]
  have h1 : (match R.ioAt cid (p.get cid) with
      | .fifoPush f v => if f == fid then [v] else []
      | _ => []) = [] := by
    cases hio : R.ioAt cid (p.get cid) with
    | fifoPush f v => exact absurd hio (hnpu f v)
    | _ => rfl
  have h2 : (match R.ioAt cid (p.get cid) with
      | .fifoPop f _ => if f == fid then 1 else 0
      | _ => 0) = 0 := by
    cases hio : R.ioAt cid (p.get cid) with
    | fifoPop f v => exact absurd hio (hnpo f v)
    | _ => rfl
  rw [h1, h2]
  simp

private theorem kahn4_obsCommon {R : Kahn4Run} (hv : Kahn4RunValid R) {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4SysAt R p bio) {cid : CoreId} {clk : BitVec 30}
    {st : Option StepStatus}
    (hstEq : st = (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status) :
    ∀ o : CoreId,
      ({ pc := (bio.cores.get o).pc
         memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
         status := if cid = o then st else none } : BioObsStep) =
        kahn4ExpectedStepObs R p o (.coreStep cid clk) := by
  intro o
  unfold kahn4ExpectedStepObs
  dsimp only
  rw [(h.2.2.2.1 o).2.2.1, memAccess_eq_at hv h o]
  by_cases ho : cid = o
  · subst ho
    unfold kahn4ExpectedStepObs at hstEq
    dsimp only at hstEq
    simp only [↓reduceIte] at hstEq ⊢
    rw [hstEq]
  · simp [ho]

private theorem kahn4_fromCo {R : Kahn4Run} {p : Vec4 Nat} {bio : BioSystem}
    (h : Kahn4SysAt R p bio) {cid : CoreId} {clk : BitVec 30} {c' : BioCoreState}
    {sh' : BioSharedState} {ops : List BioIoOp}
    (hco : CoreObsExec cid (bio.cores.get cid) bio.shared [clk] c' sh' ops
      [(bio.cores.get cid).pc] [R.obsAt cid (p.get cid)]) :
    ∃ st', stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
      (c', sh', st') ∧ some st' = (R.obsAt cid (p.get cid)).status ∧
      NoQuantumAccess cid (bio.cores.get cid) bio.shared ∧
      sh'.fifoEvents = {} := by
  have hrun := hco.io.run_eq
  have hobs := hco.obs_eq
  simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps, bioCoreObsTrace,
    List.cons.injEq] at hrun hobs
  rcases hs : stepCore cid (bio.cores.get cid) bio.shared
      { quantum := false, clkCount := clk } with ⟨c1, sh1, st1⟩
  rw [hs] at hrun hobs
  have hc1 : c1 = c' := (Prod.mk.inj hrun).1
  have hsh1 : sh1 = sh' := (Prod.mk.inj hrun).2
  have hst : some st1 = (R.obsAt cid (p.get cid)).status := congrArg BioObsStep.status hobs.1
  have hnq : NoQuantumAccess cid (bio.cores.get cid) bio.shared :=
    (hco.io.prefix_safe 0 (by simp)).2.1
  have hfe : sh'.fifoEvents = {} := by
    have hcm := hco.io.comm_eq.2.2.1
    have heq : ∀ (sh : BioSharedState) (os : List BioIoOp),
        (applyBioIoOps sh os).fifoEvents = sh.fifoEvents := by
      intro sh os
      induction os generalizing sh with
      | nil => rfl
      | cons op rest ih =>
        dsimp only [applyBioIoOps, List.foldl]
        cases op <;> exact ih _
    rw [hcm, heq, h.2.2.2.2.2.2]
  exact ⟨st1, by rw [hc1, hsh1], hst, hnq, hfe⟩

/-- Exact 4-core step transition for `.coreStep cid clk`. -/
theorem kahn4SysAt_coreStep {R : Kahn4Run} (hv : Kahn4RunValid R) {p : Vec4 Nat}
    {bio : BioSystem} (h : Kahn4SysAt R p bio) (cid : CoreId) (clk : BitVec 30) :
    let (bio', st) := stepSystem bio (.coreStep cid clk)
    (R.coreCanAdvance cid p →
      Kahn4SysAt R (p.set cid (p.get cid + 1)) bio' ∧
      (∀ c w, (w < R.minWrW c ∨ R.maxWrW c ≤ w) → w < 1024 →
        (bio'.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio.shared.imems.get c).readWord (BitVec.ofNat 10 w)) ∧
      st = (R.obsAt cid (p.get cid)).status) ∧
    (¬ R.coreCanAdvance cid p → bio' = bio ∧
      st = (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status) ∧
    NoQuantumAccess cid (bio.cores.get cid) bio.shared ∧
    (∀ o : CoreId,
      ({ pc := (bio.cores.get o).pc
         memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
         status := if cid = o then st else none } : BioObsStep) =
        kahn4ExpectedStepObs R p o (.coreStep cid clk)) := by
  have hEn := h.2.1 cid
  have hAgg := aggEvents_of_fifoEvents_empty bio.shared h.2.2.2.2.2.2
  rw [h.2.2.2.2.2.1] at hAgg
  have hStepSys : ∀ {c' sh' st'},
      stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (c', sh', st') →
      stepSystem bio (.coreStep cid clk) =
        ({ bio with cores := bio.cores.set cid c', shared := sh' }, some st') := fun hs => by
    unfold stepSystem
    simp [hEn, hs]
  let G : Prop :=
    let (bio', st) := stepSystem bio (.coreStep cid clk)
    (R.coreCanAdvance cid p →
      Kahn4SysAt R (p.set cid (p.get cid + 1)) bio' ∧
      (∀ c w, (w < R.minWrW c ∨ R.maxWrW c ≤ w) → w < 1024 →
        (bio'.shared.imems.get c).readWord (BitVec.ofNat 10 w) =
          (bio.shared.imems.get c).readWord (BitVec.ofNat 10 w)) ∧
      st = (R.obsAt cid (p.get cid)).status) ∧
    (¬ R.coreCanAdvance cid p → bio' = bio ∧
      st = (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status) ∧
    NoQuantumAccess cid (bio.cores.get cid) bio.shared ∧
    (∀ o : CoreId,
      ({ pc := (bio.cores.get o).pc
         memAccess := bioCoreMemAccess o (bio.cores.get o) bio.shared
         status := if cid = o then st else none } : BioObsStep) =
        kahn4ExpectedStepObs R p o (.coreStep cid clk))
  change G
  have hNoFifo : ∀ {c' sh' ops} (hcan : R.coreCanAdvance cid p),
      (∀ f v, R.ioAt cid (p.get cid) ≠ .fifoPush f v) →
      (∀ f v, R.ioAt cid (p.get cid) ≠ .fifoPop f v) →
      CoreObsExec cid (bio.cores.get cid) bio.shared [clk] c' sh' ops
        [(bio.cores.get cid).pc] [R.obsAt cid (p.get cid)] →
      DsaSymMatches (R.imgs cid) (R.minWrW cid) (R.maxWrW cid)
        (R.stateAt cid (p.get cid + 1)) c' (sh'.imems.get cid) →
      (∀ w, (w < R.minWrW cid ∨ R.maxWrW cid ≤ w) → w < 1024 →
        (sh'.imems.get cid).readWord (BitVec.ofNat 10 w) =
          (bio.shared.imems.get cid).readWord (BitVec.ofNat 10 w)) →
      (∀ o, o ≠ cid → sh'.imems.get o = bio.shared.imems.get o) →
      sh'.fifos = bio.shared.fifos →
      sh'.eventBits = R.evBitsOf (p.set cid (p.get cid + 1)) →
      (R.obsAt cid (p.get cid)).status =
        (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status → G := by
    intro c' sh' ops hcan hnpu hnpo hco hm' hsram hoth hff hev' hobsEq
    obtain ⟨st', hs, hst, hnq, hfe⟩ := kahn4_fromCo h hco
    dsimp only [G]
    rw [hStepSys hs]
    refine ⟨fun _ => ⟨kahn4_advPack hv h hcan hm' hoth (fun fid => by
        rw [hff, h.2.2.2.2.1 fid, kahn4_fifoNoChange fid hnpu hnpo]) hev' hfe,
      fun o w hout hw1024 => by
        by_cases ho : o = cid
        · subst ho
          exact hsram w hout hw1024
        · rw [hoth o ho], hst⟩, fun hnc => absurd hcan hnc, hnq,
      kahn4_obsCommon hv h (hst.trans hobsEq)⟩
  have hBlk : ∀ {bs : BlockReason},
      stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (bio.cores.get cid, bio.shared, .blocked bs) →
      ¬ R.coreCanAdvance cid p → NoQuantumAccess cid (bio.cores.get cid) bio.shared →
      some (.blocked bs) = (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status → G := by
    intro bs hs hnc hnq hObsSt
    have hss := hStepSys hs
    rw [kahn4_bioSelf bio cid _ rfl] at hss
    dsimp only [G]
    rw [hss]
    exact ⟨fun hc => absurd hc hnc, fun _ => ⟨rfl, hObsSt⟩, hnq, kahn4_obsCommon hv h hObsSt⟩
  have hnqOfBlk : ∀ {bs : BlockReason}, bs ≠ .quantum →
      stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (bio.cores.get cid, bio.shared, .blocked bs) →
      NoQuantumAccess cid (bio.cores.get cid) bio.shared := fun hne hs =>
    noQuantumAccess_of_stepCore_nonQuantum cid _ _ clk
      (by simp [hs, hne]) (by simp [hs])
  by_cases hlt : p.get cid < R.lens cid
  · obtain ⟨pv, hpv⟩ := kahn4_step_eval_at hv cid hlt
    have hres := evalDsaStep_sound (hv.bounds cid).1 (hv.bounds cid).2 hpv (h.2.2.2.1 cid)
    cases hio : R.ioAt cid (p.get cid) with
    | pure =>
      rw [hio] at hres
      obtain ⟨c', sh', hco, hm', hsram, hoth, hff, hev⟩ := hres clk
      have hcan : R.coreCanAdvance cid p := ⟨hlt, by simp [hio]⟩
      have hevS := hv.evStep p cid h.1 hcan
      rw [hio] at hevS
      exact hNoFifo hcan (fun _ _ h' => by cases hio.symm.trans h')
        (fun _ _ h' => by cases hio.symm.trans h') hco hm' hsram hoth hff
        (by rw [hev, h.2.2.2.2.2.1, hevS])
        (by
          unfold kahn4ExpectedStepObs
          simp only [↓reduceIte, hlt, hio])
    | clkRead | evSet _ | evClr _ | halt =>
      rw [hio] at hres
      obtain ⟨c', sh', hco, hm', him, hff, hev⟩ := hres clk
      have hcan : R.coreCanAdvance cid p := ⟨hlt, by simp [hio]⟩
      have hevS := hv.evStep p cid h.1 hcan
      rw [hio] at hevS
      exact hNoFifo hcan (fun _ _ h' => by cases hio.symm.trans h')
        (fun _ _ h' => by cases hio.symm.trans h') hco hm'
        (fun _ _ _ => by rw [him]) (fun _ _ => by rw [him]) hff
        (by rw [hev, h.2.2.2.2.2.1, hevS])
        (by
          unfold kahn4ExpectedStepObs
          simp only [↓reduceIte, hlt, hio])
    | fifoPop fid v =>
      rw [hio] at hres
      have hfidEq : fid = cid := (hv.fifoOwner cid (p.get cid) hlt).1 fid v hio
      rcases hv.popHead p cid fid v h.1 hlt hio with hemp | ⟨rest, hcons⟩
      · have hs := hres.1 (by rw [h.2.2.2.2.1 fid, hemp]) { quantum := false, clkCount := clk }
        exact hBlk hs (fun hc => by
            have hc2 := hc.2
            rw [hio] at hc2
            obtain ⟨r, hr⟩ := hc2
            rw [hemp] at hr
            cases hr)
          (hnqOfBlk (fun h => by cases h) hs)
          (by
            unfold kahn4ExpectedStepObs
            simp [hlt, hio, hemp])
      · have hcan : R.coreCanAdvance cid p := ⟨hlt, by
            rw [hio]
            exact ⟨rest, hcons⟩⟩
        obtain ⟨c', sh', hco, hm', him, hev, hff⟩ := hres.2 rest
          (by rw [h.2.2.2.2.1 fid, hcons]) clk
        obtain ⟨st', hs, hst, hnq, hfe⟩ := kahn4_fromCo h hco
        dsimp only [G]
        rw [hStepSys hs]
        have hObsSt : some st' = (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status := by
          unfold kahn4ExpectedStepObs
          simp [hlt, hio, hcons, hst]
        have hff' : ∀ f : FifoId,
            (sh'.fifos.get f).entries = R.expectedFifo f (p.set cid (p.get cid + 1)) := by
          intro f
          rw [hff]
          unfold Kahn4Run.expectedFifo
          rw [pushedOn_set_eq, poppedOn_set_eq]
          have hpu : (match R.ioAt cid (p.get cid) with
              | .fifoPush f' v' => if f' == f then [v'] else []
              | _ => []) = [] := by rw [hio]
          rw [hpu]
          simp only [List.append_nil, ite_self]
          by_cases hf : f = fid
          · subst hf
            subst hfidEq
            rw [Vec4.get_set_same]
            simp only [↓reduceIte, hio, beq_self_eq_true]
            have hpopE : ((bio.shared.fifos.get f).pop.2).entries = rest := by
              cases hfi : bio.shared.fifos.get f with
              | mk es lr =>
                have he := h.2.2.2.2.1 f
                rw [hfi, hcons] at he
                dsimp only at he
                subst he
                rfl
            have hdropTail : ∀ (xs : List (BitVec 32)) (k : Nat),
                xs.drop (k + 1) = (xs.drop k).tail := fun xs k => by
              rw [← List.drop_one, List.drop_drop, Nat.add_comm]
            rw [hpopE, hdropTail]
            change rest = (R.expectedFifo f p).tail
            rw [hcons]
            rfl
          · rw [Vec4.get_set_of_ne _ (Ne.symm hf)]
            have hneC : f ≠ cid := by rwa [← hfidEq]
            simp only [hneC, ↓reduceIte]
            exact h.2.2.2.2.1 f
        refine ⟨fun _ => ⟨kahn4_advPack hv h hcan hm' (fun _ _ => by rw [him]) hff'
          (by
            have hevS := hv.evStep p cid h.1 hcan
            rw [hio] at hevS
            rw [hev, h.2.2.2.2.2.1, hevS]) hfe,
          fun _ _ _ _ => by rw [him], hst⟩, fun hnc => absurd hcan hnc, hnq,
          kahn4_obsCommon hv h hObsSt⟩
    | fifoPush fid v =>
      rw [hio] at hres
      have hprodEq : R.prod fid = some cid := (hv.fifoOwner cid (p.get cid) hlt).2 fid v hio
      by_cases hwr : (R.expectedFifo fid p).length < bioFifoDepth
      · have hcan : R.coreCanAdvance cid p := ⟨hlt, by
            rw [hio]
            exact hwr⟩
        have hwrB : (bio.shared.fifos.get fid).writable = true := by
          unfold BioFifo.writable
          rw [h.2.2.2.2.1 fid]
          exact decide_eq_true hwr
        obtain ⟨c', sh', hco, hm', him, hev, hff⟩ := hres.2 hwrB clk
        obtain ⟨st', hs, hst, hnq, hfe⟩ := kahn4_fromCo h hco
        dsimp only [G]
        rw [hStepSys hs]
        have hObsSt : some st' = (kahn4ExpectedStepObs R p cid (.coreStep cid clk)).status := by
          unfold kahn4ExpectedStepObs
          simp [hlt, hio, hwr, hst]
        have hff' : ∀ f : FifoId,
            (sh'.fifos.get f).entries = R.expectedFifo f (p.set cid (p.get cid + 1)) := by
          intro f
          rw [hff]
          unfold Kahn4Run.expectedFifo
          rw [pushedOn_set_eq, poppedOn_set_eq]
          have hpo : (match R.ioAt cid (p.get cid) with
              | .fifoPop f' _ => if f' == f then 1 else 0
              | _ => 0) = 0 := by rw [hio]
          rw [hpo]
          simp only [Nat.add_zero, ite_self]
          by_cases hf : f = fid
          · subst hf
            rw [Vec4.get_set_same, hprodEq]
            simp only [↓reduceIte, hio, beq_self_eq_true]
            have hpushE : ((bio.shared.fifos.get f).push v).entries =
                R.expectedFifo f p ++ [v] := by
              unfold BioFifo.push
              rw [hwrB]
              simp [h.2.2.2.2.1 f]
            rw [hpushE]
            unfold Kahn4Run.expectedFifo
            have hle := hv.popLePush p f h.1
            have hlenLe : R.poppedOn f p ≤ (R.initFifos f ++ R.pushedOn f p).length := by
              simp only [List.length_append]
              omega
            have hda := List.drop_append_of_le_length (l₁ := R.initFifos f ++ R.pushedOn f p)
              (l₂ := [v]) (i := R.poppedOn f p) hlenLe
            rw [← List.append_assoc]
            exact hda.symm
          · rw [Vec4.get_set_of_ne _ (Ne.symm hf)]
            have hbf : (fid == f) = false := beq_false_of_ne (Ne.symm hf)
            simp only [hio, hbf, Bool.false_eq_true, ↓reduceIte, List.append_nil, ite_self]
            exact h.2.2.2.2.1 f
        refine ⟨fun _ => ⟨kahn4_advPack hv h hcan hm' (fun _ _ => by rw [him]) hff'
          (by
            have hevS := hv.evStep p cid h.1 hcan
            rw [hio] at hevS
            rw [hev, h.2.2.2.2.2.1, hevS]) hfe,
          fun _ _ _ _ => by rw [him], hst⟩, fun hnc => absurd hcan hnc, hnq,
          kahn4_obsCommon hv h hObsSt⟩
      · have hwrF : (bio.shared.fifos.get fid).writable = false := by
          unfold BioFifo.writable
          rw [h.2.2.2.2.1 fid]
          exact decide_eq_false hwr
        have hs := hres.1 hwrF { quantum := false, clkCount := clk }
        exact hBlk hs (fun hc => by
            have hc2 := hc.2
            rw [hio] at hc2
            exact hwr hc2)
          (hnqOfBlk (fun h => by cases h) hs)
          (by
            unfold kahn4ExpectedStepObs
            simp [hlt, hio, hwr])
    | evWait m32 =>
      rw [hio] at hres
      by_cases hrdy : m32 = 0#32 ∨ (m32 &&& (0#8 ++ R.evBitsOf p)) ≠ 0#32
      · have hcan : R.coreCanAdvance cid p := ⟨hlt, by
            rw [hio]
            exact hrdy⟩
        have hrdy' : m32 = 0#32 ∨ (m32 &&& bio.shared.aggregatedEvents) ≠ 0#32 := by
          rwa [hAgg]
        obtain ⟨c', sh', hco, hm', him, hff, hev⟩ := hres.2 hrdy' clk
        have hevS := hv.evStep p cid h.1 hcan
        rw [hio] at hevS
        have hcond : (m32 == 0#32 || (m32 &&& (0#8 ++ R.evBitsOf p)) != 0#32) = true := by
          rcases hrdy with hz | hnz
          · simp [hz]
          · simp [hnz]
        exact hNoFifo hcan (fun _ _ h' => by cases hio.symm.trans h')
          (fun _ _ h' => by cases hio.symm.trans h') hco hm'
          (fun _ _ _ => by rw [him]) (fun _ _ => by rw [him]) hff
          (by rw [hev, h.2.2.2.2.2.1, hevS])
          (by
            unfold kahn4ExpectedStepObs
            simp [hlt, hio, hcond])
      · have hnz : m32 ≠ 0#32 := fun hz => hrdy (Or.inl hz)
        have hz : (m32 &&& (0#8 ++ R.evBitsOf p)) = 0#32 :=
          Classical.not_not.mp fun hne => hrdy (Or.inr hne)
        have hz' : (m32 &&& bio.shared.aggregatedEvents) = 0#32 := by
          rw [hAgg]
          exact hz
        have hs := hres.1 hnz hz' { quantum := false, clkCount := clk }
        exact hBlk hs (fun hc => by
            have hc2 := hc.2
            rw [hio] at hc2
            exact hrdy hc2)
          (hnqOfBlk (fun h => by cases h) hs)
          (by
            unfold kahn4ExpectedStepObs
            have h0 : (m32 == 0#32) = false := beq_false_of_ne hnz
            have hne : ((m32 &&& (0#8 ++ R.evBitsOf p)) != 0#32) = false := by
              rw [hz]
              rfl
            have hcond : (m32 == 0#32 || (m32 &&& (0#8 ++ R.evBitsOf p)) != 0#32) = false := by
              rw [h0, hne]
              rfl
            simp [hlt, hio, hcond])
  · have heq : p.get cid = R.lens cid := by
      have hle := h.2.2.1 cid
      omega
    have htr : (bio.cores.get cid).trapped = true := by
      have hm := (h.2.2.2.1 cid).2.2.2.2.1
      rw [heq, hv.endTrapped cid] at hm
      exact hm
    have hs : stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (bio.cores.get cid, bio.shared, .blocked .trapped) := by
      unfold stepCore
      simp [htr]
    exact hBlk hs (fun hc => hlt hc.1) (noQuantumAccess_of_trapped cid _ _ htr) (by
      unfold kahn4ExpectedStepObs
      simp [hlt])

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio
