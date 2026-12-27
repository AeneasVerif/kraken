/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

/-!
# General 3-Core Kahn Trace-Vector Composition (`X25519_3Bio.KahnCompose`)

Composes three completely independent per-core `CoreExec` proofs (`cid ∈ {0, 1, 2}`, plus
`CorePark` for `cid ∈ {1, 2}`) with a purely static, data-independent Kahn channel-order and
deadlock-freedom certificate (`StaticKahn3`), producing:

1. A complete zero-Kraken-TCB `MultiCoreExecSpec` (arbitrary-interleaving `KInv`, `KDone`,
   `coreStep_preserves`, `no_pre_done_traps`, `done_coreStep_mono`, `done_exact_output`,
   `.coreStep`-only `waveEvs`, `wave_reaches_done`, and uniform-PC `wave_pc_ct`).
2. Direct `BioCryptoOpContract` instantiation via `MultiCoreKahn.mkMultiCoreBioContract`.
3. `Safely` safety and `LiveRank` fair termination (`multiCore_fair_terminates`) via the
   `Nat.sInf` remaining-step rank `(N0 - p0) + (N1 - p1) + (N2 - p2)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open Kraken (WeakFairOn LeadsTo)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Static Communication Tags & Cumulative Channel Accounting -/

/-- Secret-independent communication tag of one retired BIO instruction. -/
inductive CommTag where
  | local
  | push (fid : FifoId)
  | pop (fid : FifoId)
  | setEv (bit : Fin 3)
  | clrEv (bit : Fin 3)
  | waitEv (bit : Fin 3)
  | readClk
  | halt
  deriving DecidableEq, Repr

/-- 24-bit event mask for bit `b ∈ {0, 1, 2}` (`1`, `2`, `4`). -/
def bitMask24 (b : Fin 3) : BitVec 24 :=
  match b.val with
  | 0 => 1#24
  | 1 => 2#24
  | _ => 4#24

/-- 32-bit event mask for bit `b ∈ {0, 1, 2}` (`1`, `2`, `4`). -/
def bitMask32 (b : Fin 3) : BitVec 32 :=
  (bitMask24 b).zeroExtend 32

def countPush (ts : List CommTag) (fid : FifoId) (p : Nat) : Nat :=
  (ts.take p).count (.push fid)

def countPop (ts : List CommTag) (fid : FifoId) (p : Nat) : Nat :=
  (ts.take p).count (.pop fid)

def countSetEv (ts : List CommTag) (b : Fin 3) (p : Nat) : Nat :=
  (ts.take p).count (.setEv b)

def countClrEv (ts : List CommTag) (b : Fin 3) (p : Nat) : Nat :=
  (ts.take p).count (.clrEv b)

/-- Initial host-pushed FIFO word counts for X25519 (`FIFO0 = 8, FIFO1 = 8, FIFO2 = 0, FIFO3 = 0`).
-/
def x25519InitFifoLen (fid : FifoId) : Nat :=
  match fid.val with
  | 0 | 1 => 8
  | _ => 0

/-- Slice `stream[lo .. hi)` as a `List (BitVec 32)` of length `hi - lo`. -/
def streamSlice (stream : Nat → BitVec 32) (lo hi : Nat) : List (BitVec 32) :=
  List.ofFn fun i : Fin (hi - lo) => stream (lo + i.val)

theorem streamSlice_length (stream : Nat → BitVec 32) (lo hi : Nat) :
    (streamSlice stream lo hi).length = hi - lo := by
  simp [streamSlice]

theorem streamSlice_empty (stream : Nat → BitVec 32) {lo hi : Nat} (h : hi ≤ lo) :
    streamSlice stream lo hi = [] := by
  simp [streamSlice, show hi - lo = 0 by omega]

theorem streamSlice_push (stream : Nat → BitVec 32) {lo hi : Nat} (hle : lo ≤ hi) :
    streamSlice stream lo hi ++ [stream hi] = streamSlice stream lo (hi + 1) := by
  apply List.ext_getElem
  · simp [streamSlice]; omega
  · intro i h1 h2
    simp only [streamSlice, List.length_append, List.length_ofFn, List.length_singleton] at h1
    by_cases hlt : i < hi - lo
    · rw [List.getElem_append_left (by simpa [streamSlice] using hlt)]
      simp [streamSlice]
    · have hiEq : i = hi - lo := by omega
      rw [List.getElem_append_right (by simpa [streamSlice] using Nat.le_of_not_lt hlt)]
      simp [streamSlice, hiEq, show lo + (hi - lo) = hi by omega]

theorem streamSlice_pop (stream : Nat → BitVec 32) {lo hi : Nat} (hlt : lo < hi) :
    streamSlice stream lo hi = stream lo :: streamSlice stream (lo + 1) hi := by
  apply List.ext_getElem
  · simp [streamSlice]; omega
  · intro i h1 h2
    cases i with
    | zero => simp [streamSlice]
    | succ k =>
      simp only [streamSlice, List.getElem_cons_succ, List.getElem_ofFn]
      congr 1; omega

theorem streamSlice_congr {s₁ s₂ : Nat → BitVec 32} {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → s₁ i = s₂ i) :
    streamSlice s₁ lo hi = streamSlice s₂ lo hi := by
  apply List.ext_getElem (by simp [streamSlice])
  intro i h1 h2
  simp only [streamSlice, List.getElem_ofFn]
  exact h (lo + i) (by omega) (by simp [streamSlice] at h1; omega)

/-- Convert 3 active event bit booleans into the 24-bit `eventBits` register. -/
def packEvBits (b0 b1 b2 : Bool) : BitVec 24 :=
  (if b0 then 1#24 else 0#24) ||| (if b1 then 2#24 else 0#24) ||| (if b2 then 4#24 else 0#24)

theorem packEvBits_set (b0 b1 b2 : Bool) (b : Fin 3) :
    packEvBits b0 b1 b2 ||| bitMask24 b =
      match b.val with
      | 0 => packEvBits true b1 b2
      | 1 => packEvBits b0 true b2
      | _ => packEvBits b0 b1 true := by
  rcases b with ⟨_ | _ | _ | _, hn⟩
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24]
  · omega

theorem packEvBits_clr (b0 b1 b2 : Bool) (b : Fin 3) :
    packEvBits b0 b1 b2 &&& ~~~(bitMask24 b) =
      match b.val with
      | 0 => packEvBits false b1 b2
      | 1 => packEvBits b0 false b2
      | _ => packEvBits b0 b1 false := by
  rcases b with ⟨_ | _ | _ | _, hn⟩
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24]
  · omega

theorem packEvBits_and_mask (b0 b1 b2 : Bool) (b : Fin 3) :
    ((bitMask32 b &&& (packEvBits b0 b1 b2).zeroExtend 32) == 0#32) =
      !(match b.val with | 0 => b0 | 1 => b1 | _ => b2) := by
  rcases b with ⟨_ | _ | _ | _, hn⟩
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask32, bitMask24]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask32, bitMask24]
  · cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask32, bitMask24]
  · omega

private theorem count_take_succ (ts : List CommTag) (x : CommTag) {p : Nat} (hp : p < ts.length) :
    (ts.take (p + 1)).count x = (ts.take p).count x + if ts[p] == x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hp, List.count_append, List.count_singleton]

/-- Static enabledness of one step on core `c` at progress `(p0, p1, p2)`. -/
def kahnTagEnabled (tags0 tags1 tags2 : List CommTag) (p0 p1 p2 : Nat) : CommTag → Prop
  | .push f =>
    x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2 <
      countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 + bioFifoDepth
  | .pop f =>
    countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 <
      x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2
  | .waitEv b =>
    countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2 <
      countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2
  | _ => True

/-- Compositional unblocked multi-core wave schedule advancing `(p0, p1, p2)` to `(q0, q1, q2)`. -/
inductive StaticWave (tags0 tags1 tags2 : List CommTag) :
    List (Fin 3) → Nat × Nat × Nat → Nat × Nat × Nat → Prop where
  | nil (s : Nat × Nat × Nat) : StaticWave tags0 tags1 tags2 [] s s
  | step0 {p0 p1 p2 : Nat} {sEnd : Nat × Nat × Nat} {rest : List (Fin 3)}
      (hp : p0 < tags0.length) (hen : kahnTagEnabled tags0 tags1 tags2 p0 p1 p2 (tags0[p0]'hp))
      (hrest : StaticWave tags0 tags1 tags2 rest (p0 + 1, p1, p2) sEnd) :
      StaticWave tags0 tags1 tags2 (0 :: rest) (p0, p1, p2) sEnd
  | step1 {p0 p1 p2 : Nat} {sEnd : Nat × Nat × Nat} {rest : List (Fin 3)}
      (hp : p1 < tags1.length) (hen : kahnTagEnabled tags0 tags1 tags2 p0 p1 p2 (tags1[p1]'hp))
      (hrest : StaticWave tags0 tags1 tags2 rest (p0, p1 + 1, p2) sEnd) :
      StaticWave tags0 tags1 tags2 (1 :: rest) (p0, p1, p2) sEnd
  | step2 {p0 p1 p2 : Nat} {sEnd : Nat × Nat × Nat} {rest : List (Fin 3)}
      (hp : p2 < tags2.length) (hen : kahnTagEnabled tags0 tags1 tags2 p0 p1 p2 (tags2[p2]'hp))
      (hrest : StaticWave tags0 tags1 tags2 rest (p0, p1, p2 + 1) sEnd) :
      StaticWave tags0 tags1 tags2 (2 :: rest) (p0, p1, p2) sEnd

theorem StaticWave.trans {t0 t1 t2 : List CommTag} {w1 w2 : List (Fin 3)}
    {s0 s1 s2 : Nat × Nat × Nat}
    (h1 : StaticWave t0 t1 t2 w1 s0 s1) (h2 : StaticWave t0 t1 t2 w2 s1 s2) :
    StaticWave t0 t1 t2 (w1 ++ w2) s0 s2 := by
  induction h1 with
  | nil _ => exact h2
  | step0 hp hen _ ih => exact .step0 hp hen (ih h2)
  | step1 hp hen _ ih => exact .step1 hp hen (ih h2)
  | step2 hp hen _ ih => exact .step2 hp hen (ih h2)

/-! ## 2. Static 3-Core Kahn Certificate (`StaticKahn3`) -/

/-- Purely static (data-independent) 3-core Kahn channel-order, event-discipline, and
deadlock-freedom certificate for `mask = 7#4` (cores `0, 1, 2` active, core `3` disabled). -/
structure StaticKahn3 where
  tags0 : List CommTag
  tags1 : List CommTag
  tags2 : List CommTag
  pcs0 : List (BitVec 32)
  pcs1 : List (BitVec 32)
  pcs2 : List (BitVec 32)
  hLen0 : pcs0.length = tags0.length
  hLen1 : pcs1.length = tags1.length
  hLen2 : pcs2.length = tags2.length
  /-- Static step indices of C0's two `x31` clock reads (`idxClk0 < idxClk1 < tags0.length`). -/
  idxClk0 : Nat
  idxClk1 : Nat
  hClkLt0 : idxClk0 < idxClk1
  hClkLt1 : idxClk1 < tags0.length
  hClk0Tag : tags0[idxClk0]'(by omega) = .readClk
  hClk1Tag : tags0[idxClk1]'(by omega) = .readClk
  hNoOtherClk0 : ∀ i (hi : i < tags0.length), tags0[i]'hi = .readClk → i = idxClk0 ∨ i = idxClk1
  hNoClk1 : ∀ i (hi : i < tags1.length), tags1[i]'hi ≠ .readClk
  hNoClk2 : ∀ i (hi : i < tags2.length), tags2[i]'hi ≠ .readClk
  /-- Halt occurs ONLY at C0's final step `tags0.length - 1` (never on C1 or C2). -/
  hPos0 : 0 < tags0.length
  hHalt0 : ∀ i (hi : i < tags0.length), tags0[i]'hi = .halt ↔ i + 1 = tags0.length
  hNoHalt1 : ∀ i (hi : i < tags1.length), tags1[i]'hi ≠ .halt
  hNoHalt2 : ∀ i (hi : i < tags2.length), tags2[i]'hi ≠ .halt
  /-- Static global stream index for every push and pop on each core, and expected event bits on
      every `waitEv`. -/
  pushIdx : Fin 3 → FifoId → Nat → Nat
  popIdx : Fin 3 → FifoId → Nat → Nat
  waitObs : Fin 3 → Nat → BitVec 24
  /-- Final FIFO2 output start index (8 words) and final FIFO3 cycle-count index (1 word). -/
  outF2Base : Nat
  lastF3Idx : Nat
  /-- Static inductive invariant on progress triples `(p0, p1, p2)`. -/
  SInv : Nat → Nat → Nat → Prop
  hInit : SInv 0 0 0
  hBounds : ∀ p0 p1 p2, SInv p0 p1 p2 →
    p0 ≤ tags0.length ∧ p1 ≤ tags1.length ∧ p2 ≤ tags2.length
  /-- FIFO depth bounds (`totPop ≤ totPush ≤ totPop + 8`) hold everywhere under `SInv`. -/
  hFifoBounds : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ f : FifoId,
    let w := x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 +
      countPush tags2 f p2
    let r := countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2
    r ≤ w ∧ w ≤ r + bioFifoDepth
  /-- Event bit count discipline (`0 ≤ sets - clrs ≤ 1` for each bit `b ∈ {0, 1, 2}`). -/
  hEvBounds : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ b : Fin 3,
    let s := countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2
    let c := countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2
    c ≤ s ∧ s ≤ c + 1
  /-- Push-order & pop-order exactness on all 3 cores. -/
  hPushIdx : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ (cid : Fin 3) (f : FifoId),
    let ts := match cid.val with | 0 => tags0 | 1 => tags1 | _ => tags2
    let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
    (hp : p < ts.length) → ts[p]'hp = .push f →
    x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2 =
      pushIdx cid f p
  hPopIdx : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ (cid : Fin 3) (f : FifoId),
    let ts := match cid.val with | 0 => tags0 | 1 => tags1 | _ => tags2
    let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
    (hp : p < ts.length) → ts[p]'hp = .pop f →
    countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 = popIdx cid f p
  /-- Event-bit set/clr/wait exactness on all 3 cores. -/
  hSetEv0 : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ (cid : Fin 3) (b : Fin 3),
    let ts := match cid.val with | 0 => tags0 | 1 => tags1 | _ => tags2
    let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
    (hp : p < ts.length) → ts[p]'hp = .setEv b →
    countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2 =
      countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2
  hClrEv1 : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ (cid : Fin 3) (b : Fin 3),
    let ts := match cid.val with | 0 => tags0 | 1 => tags1 | _ => tags2
    let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
    (hp : p < ts.length) → ts[p]'hp = .clrEv b →
    countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2 =
      countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2 + 1
  hWaitObs : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ (cid : Fin 3) (b : Fin 3),
    let ts := match cid.val with | 0 => tags0 | 1 => tags1 | _ => tags2
    let p := match cid.val with | 0 => p0 | 1 => p1 | _ => p2
    (hp : p < ts.length) → ts[p]'hp = .waitEv b →
    countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2 <
      countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2 →
    packEvBits
      (decide (countClrEv tags0 0 p0 + countClrEv tags1 0 p1 + countClrEv tags2 0 p2 <
               countSetEv tags0 0 p0 + countSetEv tags1 0 p1 + countSetEv tags2 0 p2))
      (decide (countClrEv tags0 1 p0 + countClrEv tags1 1 p1 + countClrEv tags2 1 p2 <
               countSetEv tags0 1 p0 + countSetEv tags1 1 p1 + countSetEv tags2 1 p2))
      (decide (countClrEv tags0 2 p0 + countClrEv tags1 2 p1 + countClrEv tags2 2 p2 <
               countSetEv tags0 2 p0 + countSetEv tags1 2 p1 + countSetEv tags2 2 p2)) =
      waitObs cid p
  /-- Before `idxClk1`, the final FIFO3 cycle count has not been pushed yet. -/
  hBeforeClk1 : ∀ p0 p1 p2, SInv p0 p1 p2 → p0 ≤ idxClk1 →
    x25519InitFifoLen 3 + countPush tags0 3 p0 + countPush tags1 3 p1 + countPush tags2 3 p2 ≤
      lastF3Idx
  /-- Once C0 has halted (`p0 = tags0.length`), FIFO2 holds exact `[outF2Base .. outF2Base + 8)`
      and FIFO3 holds exact `[lastF3Idx .. lastF3Idx + 1)`. -/
  hDoneFifos : ∀ p0 p1 p2, SInv p0 p1 p2 → p0 = tags0.length →
    (countPop tags0 2 p0 + countPop tags1 2 p1 + countPop tags2 2 p2 = outF2Base ∧
     x25519InitFifoLen 2 + countPush tags0 2 p0 + countPush tags1 2 p1 + countPush tags2 2 p2 =
       outF2Base + 8) ∧
    (countPop tags0 3 p0 + countPop tags1 3 p1 + countPop tags2 3 p2 = lastF3Idx ∧
     x25519InitFifoLen 3 + countPush tags0 3 p0 + countPush tags1 3 p1 + countPush tags2 3 p2 =
       lastF3Idx + 1)
  /-- `SInv` is preserved whenever an enabled core advances by 1 step. -/
  hStep0 : ∀ p0 p1 p2, SInv p0 p1 p2 → (hp : p0 < tags0.length) →
    (match tags0[p0]'hp with
      | .push f =>
        x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2 <
          countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 + bioFifoDepth
      | .pop f =>
        countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 <
          x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2
      | .waitEv b =>
        countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2 <
          countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2
      | _ => True) →
    SInv (p0 + 1) p1 p2
  hStep1 : ∀ p0 p1 p2, SInv p0 p1 p2 → (hp : p1 < tags1.length) →
    (match tags1[p1]'hp with
      | .push f =>
        x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2 <
          countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 + bioFifoDepth
      | .pop f =>
        countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 <
          x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2
      | .waitEv b =>
        countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2 <
          countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2
      | _ => True) →
    SInv p0 (p1 + 1) p2
  hStep2 : ∀ p0 p1 p2, SInv p0 p1 p2 → (hp : p2 < tags2.length) →
    (match tags2[p2]'hp with
      | .push f =>
        x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2 <
          countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 + bioFifoDepth
      | .pop f =>
        countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2 <
          x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 + countPush tags2 f p2
      | .waitEv b =>
        countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2 <
          countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2
      | _ => True) →
    SInv p0 p1 (p2 + 1)
  /-- Concrete `.coreStep`-only schedule advancing `(0, 0, 0)` to `(N0, N1, N2)` unblocked. -/
  waveSched : List (Fin 3)
  hWaveEnd : StaticWave tags0 tags1 tags2 waveSched (0, 0, 0)
    (tags0.length, tags1.length, tags2.length)

/-! ## 3. Binding `StaticKahn3` to Actual Per-Core `CoreExec` Proofs (`KahnRun3`) -/

def StaticKahn3.totPush (sk : StaticKahn3) (f : FifoId) (p0 p1 p2 : Nat) : Nat :=
  x25519InitFifoLen f + countPush sk.tags0 f p0 + countPush sk.tags1 f p1 + countPush sk.tags2 f p2

def StaticKahn3.totPop (sk : StaticKahn3) (f : FifoId) (p0 p1 p2 : Nat) : Nat :=
  countPop sk.tags0 f p0 + countPop sk.tags1 f p1 + countPop sk.tags2 f p2

def StaticKahn3.evBitOn (sk : StaticKahn3) (b : Fin 3) (p0 p1 p2 : Nat) : Bool :=
  decide (countClrEv sk.tags0 b p0 + countClrEv sk.tags1 b p1 + countClrEv sk.tags2 b p2 <
          countSetEv sk.tags0 b p0 + countSetEv sk.tags1 b p1 + countSetEv sk.tags2 b p2)

def StaticKahn3.evBits (sk : StaticKahn3) (p0 p1 p2 : Nat) : BitVec 24 :=
  packEvBits (sk.evBitOn 0 p0 p1 p2) (sk.evBitOn 1 p0 p1 p2) (sk.evBitOn 2 p0 p1 p2)

/-- Checks that one concrete `(pc, CommEvent)` matches static `(pcSpec, tag)` under `stream`. -/
def EventMatchesSpec (sk : StaticKahn3) (stream : FifoId → Nat → BitVec 32)
    (clk0 clk1 : BitVec 30) (cid : Fin 3) (idx : Nat) (pcSpec : BitVec 32) (tag : CommTag)
    (entry : BitVec 32 × CommEvent) : Prop :=
  entry.1 = pcSpec ∧
  match entry.2, tag with
  | .local, .local => True
  | .push f v, .push f' => f = f' ∧ v = stream f (sk.pushIdx cid f idx)
  | .pop f v, .pop f' => f = f' ∧ v = stream f (sk.popIdx cid f idx)
  | .setEv m, .setEv b => m = bitMask24 b
  | .clrEv m, .clrEv b => m = bitMask24 b
  | .waitEv m obs, .waitEv b => m = bitMask32 b ∧ obs = (sk.waitObs cid idx).zeroExtend 32
  | .readClk c, .readClk => c = if idx = sk.idxClk0 then clk0 else clk1
  | .halt, .halt => True
  | _, _ => False

/-- Checks that an entire concrete `CoreExec` event list matches static `pcs` and `tags`. -/
def TraceMatchesSpec (sk : StaticKahn3) (stream : FifoId → Nat → BitVec 32)
    (clk0 clk1 : BitVec 30) (cid : Fin 3) (pcs : List (BitVec 32)) (tags : List CommTag)
    (evs : List (BitVec 32 × CommEvent)) : Prop :=
  evs.length = tags.length ∧
  ∀ (i : Nat) (hi : i < tags.length) (hp : i < pcs.length) (he : i < evs.length),
    EventMatchesSpec sk stream clk0 clk1 cid i (pcs[i]'hp) (tags[i]'hi) (evs[i]'he)

/-- Complete 3-core X25519 Kahn execution bundle tying `StaticKahn3` to real `CoreExec` proofs
for Cores `0, 1, 2` and `CorePark` proofs for Cores `1, 2`. -/
structure KahnRun3 where
  sk : StaticKahn3
  /-- Global FIFO word stream for valid `(k, u)`, ready state `bio0`, and C0 clock samples. -/
  stream : List (BitVec 32) × List (BitVec 32) → BioSystem →
    BitVec 30 → BitVec 30 → FifoId → Nat → BitVec 32
  /-- Initial 8 words of FIFO0 = `k` and FIFO1 = `u`. -/
  hStreamInit0 : ∀ inp bio0 clk0 clk1, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    streamSlice (stream inp bio0 clk0 clk1 0) 0 8 = inp.1
  hStreamInit1 : ∀ inp bio0 clk0 clk1, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    streamSlice (stream inp bio0 clk0 clk1 1) 0 8 = inp.2
  /-- Only the final FIFO3 cycle word (`f = 3, i ≥ lastF3Idx`) may depend on `clk1`. -/
  hStreamClk1Indep : ∀ inp bio0 clk0 clk1 clk1' (f : FifoId) (i : Nat),
    (f = 3 → i < sk.lastF3Idx) →
    stream inp bio0 clk0 clk1 f i = stream inp bio0 clk0 clk1' f i
  /-- At Core 0's first clock read `idxClk0`, all 4 FIFOs are empty and Cores 1 & 2 are still
      within their `clk0`-independent startup prefixes. -/
  c1PreClk0Len : Nat
  c2PreClk0Len : Nat
  hAtClk0 : ∀ p1 p2, sk.SInv sk.idxClk0 p1 p2 →
    (∀ f : FifoId, sk.totPop f sk.idxClk0 p1 p2 = sk.totPush f sk.idxClk0 p1 p2) ∧
    p1 ≤ c1PreClk0Len ∧ p2 ≤ c2PreClk0Len
  /-- Final 8 words of FIFO2 equal `x25519SpecWords k u`. -/
  hStreamOut : ∀ inp bio0 clk0 clk1, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    streamSlice (stream inp bio0 clk0 clk1 2) sk.outF2Base (sk.outF2Base + 8) =
      x25519SpecWords inp.1 inp.2
  /-- Core 0 split at `idxClk0` and `idxClk1` so switching `clk0`/`clk1` at read sites is exact. -/
  core0_exec : ∀ inp bio0, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    ∃ (evsPre : List (BitVec 32 × CommEvent)) (cA : BioCoreState) (imA : Imem),
      evsPre.length = sk.idxClk0 ∧
      CoreExec c0Img 0 evsPre (bio0.cores.get 0) (bio0.shared.imems.get 0) cA imA ∧
      ∀ clk0 : BitVec 30,
        ∃ (evsMid : List (BitVec 32 × CommEvent)) (cB : BioCoreState) (imB : Imem),
          evsMid.length = sk.idxClk1 - sk.idxClk0 ∧
          CoreExec c0Img 0 evsMid cA imA cB imB ∧
          ∀ clk1 : BitVec 30,
            ∃ (evsPost : List (BitVec 32 × CommEvent)) (cEnd : BioCoreState) (imEnd : Imem),
              CoreExec c0Img 0 evsPost cB imB cEnd imEnd ∧
              c0Img.Loaded imEnd ∧ cEnd.trapped = true ∧
              TraceMatchesSpec sk (stream inp bio0 clk0 clk1) clk0 clk1 0 sk.pcs0 sk.tags0
                (evsPre ++ evsMid ++ evsPost)
  /-- Core 1 execution from reset to permanent park (`CorePark 1`), split at `c1PreClk0Len`. -/
  core1_exec : ∀ inp bio0, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    ∃ (evs1Pre : List (BitVec 32 × CommEvent)) (c1A : BioCoreState) (im1A : Imem),
      evs1Pre.length = c1PreClk0Len ∧
      CoreExec c1Img 1 evs1Pre (bio0.cores.get 1) (bio0.shared.imems.get 1) c1A im1A ∧
      ∀ clk0 : BitVec 30,
        ∃ (evs1Post : List (BitVec 32 × CommEvent)) (c1End : BioCoreState) (im1End : Imem),
          CoreExec c1Img 1 evs1Post c1A im1A c1End im1End ∧
          c1Img.Loaded im1End ∧ CorePark 1 c1End im1End ∧
          c1End.pc = 0x0f58#32 ∧
          ∀ clk1, TraceMatchesSpec sk (stream inp bio0 clk0 clk1) clk0 clk1 1 sk.pcs1 sk.tags1
            (evs1Pre ++ evs1Post)
  /-- Core 2 execution from reset to permanent park (`CorePark 2`), split at `c2PreClk0Len`. -/
  core2_exec : ∀ inp bio0, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    ∃ (evs2Pre : List (BitVec 32 × CommEvent)) (c2A : BioCoreState) (im2A : Imem),
      evs2Pre.length = c2PreClk0Len ∧
      CoreExec c2Img 2 evs2Pre (bio0.cores.get 2) (bio0.shared.imems.get 2) c2A im2A ∧
      ∀ clk0 : BitVec 30,
        ∃ (evs2Post : List (BitVec 32 × CommEvent)) (c2End : BioCoreState) (im2End : Imem),
          CoreExec c2Img 2 evs2Post c2A im2A c2End im2End ∧
          c2Img.Loaded im2End ∧ CorePark 2 c2End im2End ∧
          c2End.pc = 0x0e24#32 ∧
          ∀ clk1, TraceMatchesSpec sk (stream inp bio0 clk0 clk1) clk0 clk1 2 sk.pcs2 sk.tags2
            (evs2Pre ++ evs2Post)

/-! ## 4. Soundness of `KahnRun3` → `MultiCoreExecSpec`, Contract & Fair Termination -/

/-- Exact Core-0 state witness at progress `p0` respecting the 3-stage `clk0`/`clk1` split. -/
def Core0At (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32)) (bio0 : BioSystem)
    (clk0 clk1 : BitVec 30) (p0 : Nat) (c0 : BioCoreState) (im0 : Imem) : Prop :=
  ∃ (evsPre : List (BitVec 32 × CommEvent)) (cA : BioCoreState) (imA : Imem)
    (evsMid : List (BitVec 32 × CommEvent)) (cB : BioCoreState) (imB : Imem)
    (evsPost : List (BitVec 32 × CommEvent)) (cEnd : BioCoreState) (imEnd : Imem),
    evsPre.length = kr.sk.idxClk0 ∧
    CoreExec c0Img 0 evsPre (bio0.cores.get 0) (bio0.shared.imems.get 0) cA imA ∧
    evsMid.length = kr.sk.idxClk1 - kr.sk.idxClk0 ∧
    CoreExec c0Img 0 evsMid cA imA cB imB ∧
    CoreExec c0Img 0 evsPost cB imB cEnd imEnd ∧
    c0Img.Loaded imEnd ∧ cEnd.trapped = true ∧
    TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 kr.sk.pcs0 kr.sk.tags0
      (evsPre ++ evsMid ++ evsPost) ∧
    (p0 ≤ kr.sk.idxClk0 →
      CoreExec c0Img 0 (evsPre.take p0) (bio0.cores.get 0) (bio0.shared.imems.get 0) c0 im0 ∧
      CoreExec c0Img 0 (evsPre.drop p0) c0 im0 cA imA ∧
      ∀ clk0' : BitVec 30,
        ∃ (evsMid' : List (BitVec 32 × CommEvent)) (cB' : BioCoreState) (imB' : Imem),
          evsMid'.length = kr.sk.idxClk1 - kr.sk.idxClk0 ∧
          CoreExec c0Img 0 evsMid' cA imA cB' imB' ∧
          ∀ clk1' : BitVec 30,
            ∃ (evsPost' : List (BitVec 32 × CommEvent)) (cEnd' : BioCoreState) (imEnd' : Imem),
              CoreExec c0Img 0 evsPost' cB' imB' cEnd' imEnd' ∧
              c0Img.Loaded imEnd' ∧ cEnd'.trapped = true ∧
              TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1') clk0' clk1' 0 kr.sk.pcs0
                kr.sk.tags0
                (evsPre ++ evsMid' ++ evsPost')) ∧
    (kr.sk.idxClk0 < p0 → p0 ≤ kr.sk.idxClk1 →
      CoreExec c0Img 0 (evsMid.take (p0 - kr.sk.idxClk0)) cA imA c0 im0 ∧
      CoreExec c0Img 0 (evsMid.drop (p0 - kr.sk.idxClk0)) c0 im0 cB imB ∧
      ∀ clk1' : BitVec 30,
        ∃ (evsPost' : List (BitVec 32 × CommEvent)) (cEnd' : BioCoreState) (imEnd' : Imem),
          CoreExec c0Img 0 evsPost' cB imB cEnd' imEnd' ∧
          c0Img.Loaded imEnd' ∧ cEnd'.trapped = true ∧
          TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1') clk0 clk1' 0 kr.sk.pcs0 kr.sk.tags0
            (evsPre ++ evsMid ++ evsPost')) ∧
    (kr.sk.idxClk1 < p0 →
      CoreExec c0Img 0 (evsPost.take (p0 - kr.sk.idxClk1)) cB imB c0 im0 ∧
      CoreExec c0Img 0 (evsPost.drop (p0 - kr.sk.idxClk1)) c0 im0 cEnd imEnd)

/-- Exact Core-1 / Core-2 state witness at progress `p` respecting the `clk0` startup split. -/
def Core1At (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32)) (bio0 : BioSystem)
    (clk0 : BitVec 30) (p1 : Nat) (c1 : BioCoreState) (im1 : Imem) : Prop :=
  ∃ (evs1Pre : List (BitVec 32 × CommEvent)) (c1A : BioCoreState) (im1A : Imem)
    (evs1Post : List (BitVec 32 × CommEvent)) (c1End : BioCoreState) (im1End : Imem),
    evs1Pre.length = kr.c1PreClk0Len ∧
    CoreExec c1Img 1 evs1Pre (bio0.cores.get 1) (bio0.shared.imems.get 1) c1A im1A ∧
    CoreExec c1Img 1 evs1Post c1A im1A c1End im1End ∧
    c1Img.Loaded im1End ∧ CorePark 1 c1End im1End ∧ c1End.pc = 0x0f58#32 ∧
    (∀ clk1,
      TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 1 kr.sk.pcs1 kr.sk.tags1
      (evs1Pre ++ evs1Post)) ∧
    (p1 ≤ kr.c1PreClk0Len →
      CoreExec c1Img 1 (evs1Pre.take p1) (bio0.cores.get 1) (bio0.shared.imems.get 1) c1 im1 ∧
      CoreExec c1Img 1 (evs1Pre.drop p1) c1 im1 c1A im1A ∧
      ∀ clk0' : BitVec 30,
        ∃ (evs1Post' : List (BitVec 32 × CommEvent)) (c1End' : BioCoreState) (im1End' : Imem),
          CoreExec c1Img 1 evs1Post' c1A im1A c1End' im1End' ∧
          c1Img.Loaded im1End' ∧ CorePark 1 c1End' im1End' ∧ c1End'.pc = 0x0f58#32 ∧
          ∀ clk1, TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1) clk0' clk1 1 kr.sk.pcs1
            kr.sk.tags1 (evs1Pre ++ evs1Post')) ∧
    (kr.c1PreClk0Len < p1 →
      CoreExec c1Img 1 (evs1Post.take (p1 - kr.c1PreClk0Len)) c1A im1A c1 im1 ∧
      CoreExec c1Img 1 (evs1Post.drop (p1 - kr.c1PreClk0Len)) c1 im1 c1End im1End)

def Core2At (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32)) (bio0 : BioSystem)
    (clk0 : BitVec 30) (p2 : Nat) (c2 : BioCoreState) (im2 : Imem) : Prop :=
  ∃ (evs2Pre : List (BitVec 32 × CommEvent)) (c2A : BioCoreState) (im2A : Imem)
    (evs2Post : List (BitVec 32 × CommEvent)) (c2End : BioCoreState) (im2End : Imem),
    evs2Pre.length = kr.c2PreClk0Len ∧
    CoreExec c2Img 2 evs2Pre (bio0.cores.get 2) (bio0.shared.imems.get 2) c2A im2A ∧
    CoreExec c2Img 2 evs2Post c2A im2A c2End im2End ∧
    c2Img.Loaded im2End ∧ CorePark 2 c2End im2End ∧ c2End.pc = 0x0e24#32 ∧
    (∀ clk1,
      TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 2 kr.sk.pcs2 kr.sk.tags2
      (evs2Pre ++ evs2Post)) ∧
    (p2 ≤ kr.c2PreClk0Len →
      CoreExec c2Img 2 (evs2Pre.take p2) (bio0.cores.get 2) (bio0.shared.imems.get 2) c2 im2 ∧
      CoreExec c2Img 2 (evs2Pre.drop p2) c2 im2 c2A im2A ∧
      ∀ clk0' : BitVec 30,
        ∃ (evs2Post' : List (BitVec 32 × CommEvent)) (c2End' : BioCoreState) (im2End' : Imem),
          CoreExec c2Img 2 evs2Post' c2A im2A c2End' im2End' ∧
          c2Img.Loaded im2End' ∧ CorePark 2 c2End' im2End' ∧ c2End'.pc = 0x0e24#32 ∧
          ∀ clk1, TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1) clk0' clk1 2 kr.sk.pcs2
            kr.sk.tags2 (evs2Pre ++ evs2Post')) ∧
    (kr.c2PreClk0Len < p2 →
      CoreExec c2Img 2 (evs2Post.take (p2 - kr.c2PreClk0Len)) c2A im2A c2 im2 ∧
      CoreExec c2Img 2 (evs2Post.drop (p2 - kr.c2PreClk0Len)) c2 im2 c2End im2End)

/-- `bio` matches the Kahn product state at progress `(p0, p1, p2)` modulo `BioCryptoViewEq`. -/
def KahnMatches (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32)) (bio0 : BioSystem)
    (clk0 clk1 : BitVec 30) (p0 p1 p2 : Nat) (bio : BioSystem) : Prop :=
  inp.1.length = 8 ∧ inp.2.length = 8 ∧
  CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 ∧
  kr.sk.SInv p0 p1 p2 ∧
  Core0At kr inp bio0 clk0 clk1 p0 (bio.cores.get 0) (bio.shared.imems.get 0) ∧
  Core1At kr inp bio0 clk0 p1 (bio.cores.get 1) (bio.shared.imems.get 1) ∧
  Core2At kr inp bio0 clk0 p2 (bio.cores.get 2) (bio.shared.imems.get 2) ∧
  bio.cores.get 3 = bio0.cores.get 3 ∧
  bio.coreEnabled = bio0.coreEnabled ∧
  TargetImemsLoaded .x25519_3bio bio.shared.imems ∧
  (∀ f : FifoId,
    (bio.shared.fifos.get f).entries =
      streamSlice (kr.stream inp bio0 clk0 clk1 f) (kr.sk.totPop f p0 p1 p2) (kr.sk.totPush f p0 p1
        p2)) ∧
  bio.shared.eventBits = kr.sk.evBits p0 p1 p2 ∧
  bio.shared.fifoEvents = {} ∧
  bio.shared.extMem = bio0.shared.extMem ∧
  bio.shared.filter = bio0.shared.filter ∧
  bio.shared.irqCfg = bio0.shared.irqCfg

/-- Inductive system invariant `KInv` of `KahnRun3`. -/
def KahnRun3.Inv (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32))
    (bio : BioSystem) : Prop :=
  ∃ bio0 clk0 clk1 p0 p1 p2, KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio

/-- Completion predicate: Core 0 has halted (`trapped = true`). -/
def KahnDone3 (bio : BioSystem) : Prop :=
  (bio.cores.get 0).trapped = true

end

/-! ## 5. Arbitrary-Interleaving Preservation, Wave Schedule & Fair Termination -/

private theorem mask7_ne3 {c : CoreId} (h : (7#4 : BitVec 4).getLsbD c.val = true) :
    c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | _ | _, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · simp at h
  · omega

private theorem mask7_3_false : (7#4 : BitVec 4).getLsbD 3 = false := by decide

private theorem coreExec_nil_eq {ci : CoreImg} {cid : CoreId} {c₀ c₁ : BioCoreState}
    {im₀ im₁ : Imem} (h : CoreExec ci cid [] c₀ im₀ c₁ im₁) : c₀ = c₁ ∧ im₀ = im₁ := by
  cases h; exact ⟨rfl, rfl⟩

private theorem coreExec_first_pc_trapped {ci : CoreImg} {cid : CoreId}
    {evs : List (BitVec 32 × CommEvent)} {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem}
    (h : CoreExec ci cid evs c₀ im₀ c₁ im₁) (hne : evs ≠ []) :
    c₀.trapped = false ∧ c₀.pendingWb = none := by
  cases h with
  | nil _ _ => exact absurd rfl hne
  | cons hs _ => exact ⟨hs.2.2.1, hs.2.2.2.1⟩

private theorem coreExec_drop_step {ci : CoreImg} {cid : CoreId}
    {evs : List (BitVec 32 × CommEvent)} {p : Nat}
    {c₀ c cEnd : BioCoreState} {im₀ im imEnd : Imem}
    (hPre : CoreExec ci cid (evs.take p) c₀ im₀ c im)
    (hPost : CoreExec ci cid (evs.drop p) c im cEnd imEnd)
    (hp : p < evs.length) :
    c.pc = (evs[p]'hp).1 ∧
    ∃ c' im', StepMatchesComm ci cid c im c' im' (evs[p]'hp).2 ∧
      CoreExec ci cid (evs.take (p + 1)) c₀ im₀ c' im' ∧
      CoreExec ci cid (evs.drop (p + 1)) c' im' cEnd imEnd := by
  rw [List.drop_eq_getElem_cons hp] at hPost
  rcases hP : evs[p]'hp with ⟨pc, ev⟩
  rw [hP] at hPost
  cases hPost with
  | cons hStep hRest =>
    refine ⟨rfl, _, _, hStep, ?_, hRest⟩
    rw [List.take_succ_eq_append_getElem hp, hP]
    exact hPre.trans (.single hStep)

private theorem traceMatches_get {sk : StaticKahn3} {stream : FifoId → Nat → BitVec 32}
    {clk0 clk1 : BitVec 30} {cid : Fin 3} {pcs : List (BitVec 32)} {tags : List CommTag}
    {evs : List (BitVec 32 × CommEvent)}
    (hm : TraceMatchesSpec sk stream clk0 clk1 cid pcs tags evs)
    (hpLen : pcs.length = tags.length) {i : Nat} (hi : i < tags.length) :
    EventMatchesSpec sk stream clk0 clk1 cid i (pcs[i]'(hpLen ▸ hi)) (tags[i]'hi)
      (evs[i]'(hm.1 ▸ hi)) :=
  hm.2 i hi (hpLen ▸ hi) (hm.1 ▸ hi)

private theorem countPush_step_eq (ts : List CommTag) (f : FifoId) {p : Nat} (hp : p < ts.length)
    (t : CommTag) (ht : ts[p]'hp = t) :
    countPush ts f (p + 1) = countPush ts f p + if t == .push f then 1 else 0 := by
  unfold countPush; rw [count_take_succ ts (.push f) hp, ht]

private theorem countPop_step_eq (ts : List CommTag) (f : FifoId) {p : Nat} (hp : p < ts.length)
    (t : CommTag) (ht : ts[p]'hp = t) :
    countPop ts f (p + 1) = countPop ts f p + if t == .pop f then 1 else 0 := by
  unfold countPop; rw [count_take_succ ts (.pop f) hp, ht]

private theorem countSetEv_step_eq (ts : List CommTag) (b : Fin 3) {p : Nat} (hp : p < ts.length)
    (t : CommTag) (ht : ts[p]'hp = t) :
    countSetEv ts b (p + 1) = countSetEv ts b p + if t == .setEv b then 1 else 0 := by
  unfold countSetEv; rw [count_take_succ ts (.setEv b) hp, ht]

private theorem countClrEv_step_eq (ts : List CommTag) (b : Fin 3) {p : Nat} (hp : p < ts.length)
    (t : CommTag) (ht : ts[p]'hp = t) :
    countClrEv ts b (p + 1) = countClrEv ts b p + if t == .clrEv b then 1 else 0 := by
  unfold countClrEv; rw [count_take_succ ts (.clrEv b) hp, ht]

private theorem kahnMatches_viewEq {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 s₁) :
    KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 s₂ := by
  rcases hv with ⟨hc, hen, him, hf, hev, hfe, hex, hfl, hir⟩
  rcases hm with ⟨h1, h2, hr, hs, hc0, hc1, hc2, hc3, hce, htm, hfs, heb, hfev, hext, hflt, hirq⟩
  exact ⟨h1, h2, hr, hs, hc ▸ him ▸ hc0, hc ▸ him ▸ hc1, hc ▸ him ▸ hc2, hc ▸ hc3, hen ▸ hce,
    him ▸ htm, hf ▸ hfs, hev ▸ heb, hfe ▸ hfev, hex ▸ hext, hfl ▸ hflt, hir ▸ hirq⟩

private theorem kahnMatches_init (kr : KahnRun3) {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} (h1 : inp.1.length = 8) (h2 : inp.2.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0) :
    KahnMatches kr inp bio0 0#30 0#30 0 0 0 (feedX25519Inputs inp bio0) := by
  obtain ⟨evsPre, cA, imA, hPreLen, hPreEx, hMidAll⟩ := kr.core0_exec inp bio0 h1 h2 hReady
  obtain ⟨evsMid, cB, imB, hMidLen, hMidEx, hPostAll⟩ := hMidAll 0#30
  obtain ⟨evsPost, cEnd, imEnd, hPostEx, hEndLd, hEndTr, hTm0⟩ := hPostAll 0#30
  obtain ⟨evs1Pre, c1A, im1A, h1PreLen, h1PreEx, h1PostAll⟩ := kr.core1_exec inp bio0 h1 h2 hReady
  obtain ⟨evs1Post, c1End, im1End, h1PostEx, h1Ld, h1Pk, h1Pc, hTm1⟩ := h1PostAll 0#30
  obtain ⟨evs2Pre, c2A, im2A, h2PreLen, h2PreEx, h2PostAll⟩ := kr.core2_exec inp bio0 h1 h2 hReady
  obtain ⟨evs2Post, c2End, im2End, h2PostEx, h2Ld, h2Pk, h2Pc, hTm2⟩ := h2PostAll 0#30
  have hF0Cap : (bio0.shared.fifos.get 0).entries.length + inp.1.length ≤ bioFifoDepth := by
    rw [hReady.2.2.2.1 0, List.length_nil, h1]; decide
  obtain ⟨hF0E, hF0O, hC0, hEn0, hIm0⟩ := hostPushFifoWords_entries bio0 0 inp.1 hF0Cap
  let b1 := hostPushFifoWords bio0 0 inp.1
  have hF1Cap : (b1.shared.fifos.get 1).entries.length + inp.2.length ≤ bioFifoDepth := by
    rw [hF0O 1 (by decide), hReady.2.2.2.1 1, List.length_nil, h2]; decide
  obtain ⟨hF1E, hF1O, hC1, hEn1, hIm1⟩ := hostPushFifoWords_entries b1 1 inp.2 hF1Cap
  have hFifoInit : ∀ f : FifoId, ((feedX25519Inputs inp bio0).shared.fifos.get f).entries =
      streamSlice (kr.stream inp bio0 0#30 0#30 f) (kr.sk.totPop f 0 0 0) (kr.sk.totPush f 0 0
        0) := by
    intro f
    rcases f with ⟨_ | _ | _ | _ | _, hn⟩
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 0).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 0) (kr.sk.totPop 0 0 0 0) (kr.sk.totPush 0 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 0 = 8 from rfl, Nat.add_zero]
      rw [kr.hStreamInit0 inp bio0 0#30 0#30 h1 h2 hReady]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 0).entries = inp.1
      rw [hF1O 0 (by decide), hF0E, hReady.2.2.2.1 0, List.nil_append]
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 1).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 1) (kr.sk.totPop 1 0 0 0) (kr.sk.totPush 1 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 1 = 8 from rfl, Nat.add_zero]
      rw [kr.hStreamInit1 inp bio0 0#30 0#30 h1 h2 hReady]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 1).entries = inp.2
      rw [hF1E, hF0O 1 (by decide), hReady.2.2.2.1 1, List.nil_append]
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 2).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 2) (kr.sk.totPop 2 0 0 0) (kr.sk.totPush 2 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 2 = 0 from rfl, Nat.add_zero,
        streamSlice_empty _ (Nat.le_refl 0)]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 2).entries = []
      rw [hF1O 2 (by decide), hF0O 2 (by decide), hReady.2.2.2.1 2]
    · change ((feedX25519Inputs inp bio0).shared.fifos.get 3).entries =
        streamSlice (kr.stream inp bio0 0#30 0#30 3) (kr.sk.totPop 3 0 0 0) (kr.sk.totPush 3 0 0 0)
      simp only [StaticKahn3.totPop, StaticKahn3.totPush, countPop, countPush, List.take_zero,
        List.count_nil, show x25519InitFifoLen 3 = 0 from rfl, Nat.add_zero,
        streamSlice_empty _ (Nat.le_refl 0)]
      change ((hostPushFifoWords b1 1 inp.2).shared.fifos.get 3).entries = []
      rw [hF1O 3 (by decide), hF0O 3 (by decide), hReady.2.2.2.1 3]
    · omega
  have hPushFrame : ∀ (s : BioSystem) (fid : FifoId) (ws : List (BitVec 32)),
      (hostPushFifoWords s fid ws).shared.eventBits = s.shared.eventBits ∧
      (hostPushFifoWords s fid ws).shared.fifoEvents = s.shared.fifoEvents ∧
      (hostPushFifoWords s fid ws).shared.extMem = s.shared.extMem ∧
      (hostPushFifoWords s fid ws).shared.filter = s.shared.filter ∧
      (hostPushFifoWords s fid ws).shared.irqCfg = s.shared.irqCfg := by
    intro s fid ws
    induction ws generalizing s with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ ih => exact ih _
  have hFr0 := hPushFrame bio0 0 inp.1
  have hFr1 := hPushFrame b1 1 inp.2
  have hEv0 : kr.sk.evBits 0 0 0 = 0#24 := by
    simp [StaticKahn3.evBits, StaticKahn3.evBitOn, countClrEv, countSetEv, packEvBits]
  have hC : (feedX25519Inputs inp bio0).cores = bio0.cores := hC1.trans hC0
  have hEn : (feedX25519Inputs inp bio0).coreEnabled = bio0.coreEnabled := hEn1.trans hEn0
  have hIm : (feedX25519Inputs inp bio0).shared.imems = bio0.shared.imems := hIm1.trans hIm0
  refine ⟨h1, h2, hReady, kr.sk.hInit, ?_, ?_, ?_, by rw [hC], hEn, hIm ▸ hReady.2.2.2.2.2.2,
    hFifoInit,
    (hFr1.1.trans hFr0.1).trans (hReady.2.2.2.2.1.trans hEv0.symm),
    (hFr1.2.1.trans hFr0.2.1).trans hReady.2.2.2.2.2.1,
    hFr1.2.2.1.trans hFr0.2.2.1, hFr1.2.2.2.1.trans hFr0.2.2.2.1,
    hFr1.2.2.2.2.trans hFr0.2.2.2.2⟩
  · rw [hC, hIm]
    exact ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
      hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
      fun _ => ⟨.nil _ _, hPreEx, hMidAll⟩, fun h => absurd h (by omega), fun h =>
        absurd h (by omega)⟩
  · rw [hC, hIm]
    exact ⟨evs1Pre, c1A, im1A, evs1Post, c1End, im1End, h1PreLen, h1PreEx, h1PostEx, h1Ld, h1Pk,
      h1Pc, hTm1, fun _ => ⟨.nil _ _, h1PreEx, h1PostAll⟩, fun h => absurd h (by omega)⟩
  · rw [hC, hIm]
    exact ⟨evs2Pre, c2A, im2A, evs2Post, c2End, im2End, h2PreLen, h2PreEx, h2PostEx, h2Ld, h2Pk,
      h2Pc, hTm2, fun _ => ⟨.nil _ _, h2PreEx, h2PostAll⟩, fun h => absurd h (by omega)⟩


private theorem kahn_fifos_reclock1 {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {p0 p1 p2 : Nat} (hS : kr.sk.SInv p0 p1 p2) (hLe : p0 ≤ kr.sk.idxClk1)
    (clk0 clk1 clk1' : BitVec 30) (f : FifoId) :
    streamSlice (kr.stream inp bio0 clk0 clk1 f) (kr.sk.totPop f p0 p1 p2) (kr.sk.totPush f p0 p1
      p2) =
    streamSlice (kr.stream inp bio0 clk0 clk1' f) (kr.sk.totPop f p0 p1 p2) (kr.sk.totPush f p0 p1
      p2) :=
  streamSlice_congr fun i _ hi => kr.hStreamClk1Indep inp bio0 clk0 clk1 clk1' f i fun hf => by
    subst hf
    have hBef := kr.sk.hBeforeClk1 p0 p1 p2 hS hLe
    dsimp only [StaticKahn3.totPush] at hi
    omega

private theorem core0At_info {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 : Nat} {c0 : BioCoreState} {im0 : Imem}
    (hc0 : Core0At kr inp bio0 clk0 clk1 p0 c0 im0) (hle : p0 ≤ kr.sk.tags0.length) :
    (p0 = kr.sk.tags0.length → c0.trapped = true) ∧
    (∀ (hp : p0 < kr.sk.tags0.length) (clk : BitVec 30),
      c0.pc = kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp) ∧
      let clk0' := if p0 = kr.sk.idxClk0 then clk else clk0
      let clk1' := if p0 = kr.sk.idxClk0 then 0#30 else if p0 = kr.sk.idxClk1 then clk else clk1
      ∃ (ev : CommEvent) (c0' : BioCoreState) (im0' : Imem),
        EventMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1') clk0' clk1' 0 p0
          (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp) (c0.pc, ev) ∧
        StepMatchesComm c0Img 0 c0 im0 c0' im0' ev ∧
        Core0At kr inp bio0 clk0' clk1' (p0 + 1) c0' im0') := by
  rcases hc0 with ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
    hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0, hLe0, hMid0, hPost0⟩
  have hClkLt0 := kr.sk.hClkLt0; have hClkLt1 := kr.sk.hClkLt1
  have hTotLen : evsPre.length + evsMid.length + evsPost.length = kr.sk.tags0.length := by
    have h := hTm0.1; simp only [List.length_append] at h; omega
  constructor
  · intro heq
    obtain ⟨_, hDrop⟩ := hPost0 (by omega)
    have hNil : evsPost.drop (p0 - kr.sk.idxClk1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hNil] at hDrop
    exact (coreExec_nil_eq hDrop).1 ▸ hEndTr
  · intro hp clk
    by_cases hlt0 : p0 < kr.sk.idxClk0
    · have hne0 : p0 ≠ kr.sk.idxClk0 := by omega
      have hne1 : p0 ≠ kr.sk.idxClk1 := by omega
      obtain ⟨hPre, hDrop, hMidAll⟩ := hLe0 (by omega)
      obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ := coreExec_drop_step hPre hDrop (by omega)
      have hEvEq : (evsPre ++ evsMid ++ evsPost)[p0]'(hTm0.1 ▸ hp) = evsPre[p0]'(by omega) := by
        rw [List.getElem_append_left (by simp [List.length_append]; omega),
            List.getElem_append_left (by omega)]
      have hm : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 p0
          (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp) (evsPre[p0]'(by omega)) :=
        hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hp
      have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 p0
          (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp)
          (c0.pc, (evsPre[p0]'(by omega)).2) := by
        rw [hpc]; exact hm
      simp only [hne0, hne1, ↓reduceIte]
      refine ⟨hpc.trans hm.1, (evsPre[p0]'(by omega)).2, c0', im0', hmC, hSt, ?_⟩
      exact ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
        hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
        fun _ => ⟨hPre', hDrop', hMidAll⟩, fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
    · by_cases heq0 : p0 = kr.sk.idxClk0
      · subst heq0
        obtain ⟨_, hDropPre, hMidAll⟩ := hLe0 (Nat.le_refl _)
        have hNilPre : evsPre.drop kr.sk.idxClk0 = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hNilPre] at hDropPre
        rcases coreExec_nil_eq hDropPre with ⟨rfl, rfl⟩
        obtain ⟨evsMid', cB', imB', hMidLen', hMidEx', hPostAll'⟩ := hMidAll clk
        obtain ⟨evsPost', cEnd', imEnd', hPostEx', hEndLd', hEndTr', hTm0'⟩ := hPostAll' 0#30
        obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ :=
          coreExec_drop_step (.nil c0 im0) hMidEx' (p := 0) (by omega)
        have hEvEq : (evsPre ++ evsMid' ++ evsPost')[kr.sk.idxClk0]'(hTm0'.1 ▸ hp) =
            evsMid'[0]'(by omega) := by
          rw [List.getElem_append_left (by simp [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          simp [hPreLen]
        have hm : EventMatchesSpec kr.sk (kr.stream inp bio0 clk 0#30) clk 0#30 0 kr.sk.idxClk0
            (kr.sk.pcs0[kr.sk.idxClk0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[kr.sk.idxClk0]'hp)
            (evsMid'[0]'(by omega)) :=
          hEvEq ▸ traceMatches_get hTm0' kr.sk.hLen0 hp
        have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk 0#30) clk 0#30 0 kr.sk.idxClk0
            (kr.sk.pcs0[kr.sk.idxClk0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[kr.sk.idxClk0]'hp)
            (c0.pc, (evsMid'[0]'(by omega)).2) := by
          rw [hpc]; exact hm
        simp only [↓reduceIte]
        refine ⟨hpc.trans hm.1, (evsMid'[0]'(by omega)).2, c0', im0', hmC, hSt, ?_⟩
        refine ⟨evsPre, c0, im0, evsMid', cB', imB', evsPost', cEnd', imEnd',
          hPreLen, hPreEx, hMidLen', hMidEx', hPostEx', hEndLd', hEndTr', hTm0',
          fun h => absurd h (by omega), fun _ _ => ?_, fun h => absurd h (by omega)⟩
        rw [show kr.sk.idxClk0 + 1 - kr.sk.idxClk0 = 1 by omega]
        exact ⟨hPre', hDrop', hPostAll'⟩
      · by_cases hlt1 : p0 < kr.sk.idxClk1
        · have hne0 : p0 ≠ kr.sk.idxClk0 := heq0
          have hne1 : p0 ≠ kr.sk.idxClk1 := by omega
          obtain ⟨hPre, hDrop, hPostAll⟩ := hMid0 (by omega) (by omega)
          obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ := coreExec_drop_step hPre hDrop (by omega)
          have hEvEq : (evsPre ++ evsMid ++ evsPost)[p0]'(hTm0.1 ▸ hp) =
              evsMid[p0 - kr.sk.idxClk0]'(by omega) := by
            rw [List.getElem_append_left (by simp [List.length_append]; omega),
                List.getElem_append_right (by omega)]
            simp [hPreLen]
          have hm : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 p0
              (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp)
              (evsMid[p0 - kr.sk.idxClk0]'(by omega)) :=
            hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hp
          have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 p0
              (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp)
              (c0.pc, (evsMid[p0 - kr.sk.idxClk0]'(by omega)).2) := by
            rw [hpc]; exact hm
          simp only [hne0, hne1, ↓reduceIte]
          refine ⟨hpc.trans hm.1, (evsMid[p0 - kr.sk.idxClk0]'(by omega)).2, c0', im0',
            hmC, hSt, ?_⟩
          refine ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
            hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
            fun h => absurd h (by omega), fun _ _ => ?_, fun h => absurd h (by omega)⟩
          have hSub : p0 + 1 - kr.sk.idxClk0 = p0 - kr.sk.idxClk0 + 1 := by omega
          rw [hSub]; exact ⟨hPre', hDrop', hPostAll⟩
        · by_cases heq1 : p0 = kr.sk.idxClk1
          · subst heq1
            have hne0 : kr.sk.idxClk1 ≠ kr.sk.idxClk0 := by omega
            obtain ⟨_, hDropMid, hPostAll⟩ := hMid0 (by omega) (Nat.le_refl _)
            have hNilMid : evsMid.drop (kr.sk.idxClk1 - kr.sk.idxClk0) = [] := by
              rw [List.drop_eq_nil_iff]; omega
            rw [hNilMid] at hDropMid
            rcases coreExec_nil_eq hDropMid with ⟨rfl, rfl⟩
            obtain ⟨evsPost', cEnd', imEnd', hPostEx', hEndLd', hEndTr', hTm0'⟩ := hPostAll clk
            have hPostLen' : evsPre.length + evsMid.length + evsPost'.length =
              kr.sk.tags0.length := by
              have h := hTm0'.1; simp only [List.length_append] at h; omega
            obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ :=
              coreExec_drop_step (.nil c0 im0) hPostEx' (p := 0) (by omega)
            have hEvEq : (evsPre ++ evsMid ++ evsPost')[kr.sk.idxClk1]'(hTm0'.1 ▸ hp) =
                evsPost'[0]'(by omega) := by
              rw [List.getElem_append_right (by simp [List.length_append]; omega)]
              simp [List.length_append, hPreLen, hMidLen,
                show kr.sk.idxClk0 + (kr.sk.idxClk1 - kr.sk.idxClk0) = kr.sk.idxClk1 by omega]
            have hm : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk) clk0 clk 0 kr.sk.idxClk1
                (kr.sk.pcs0[kr.sk.idxClk1]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[kr.sk.idxClk1]'hp)
                (evsPost'[0]'(by omega)) :=
              hEvEq ▸ traceMatches_get hTm0' kr.sk.hLen0 hp
            have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk) clk0 clk 0 kr.sk.idxClk1
                (kr.sk.pcs0[kr.sk.idxClk1]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[kr.sk.idxClk1]'hp)
                (c0.pc, (evsPost'[0]'(by omega)).2) := by
              rw [hpc]; exact hm
            simp only [hne0, ↓reduceIte]
            refine ⟨hpc.trans hm.1, (evsPost'[0]'(by omega)).2, c0', im0', hmC, hSt, ?_⟩
            refine ⟨evsPre, cA, imA, evsMid, c0, im0, evsPost', cEnd', imEnd',
              hPreLen, hPreEx, hMidLen, hMidEx, hPostEx', hEndLd', hEndTr', hTm0',
              fun h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ => ?_⟩
            rw [show kr.sk.idxClk1 + 1 - kr.sk.idxClk1 = 1 by omega]
            exact ⟨hPre', hDrop'⟩
          · have hne0 : p0 ≠ kr.sk.idxClk0 := by omega
            have hne1 : p0 ≠ kr.sk.idxClk1 := heq1
            obtain ⟨hPre, hDrop⟩ := hPost0 (by omega)
            obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ := coreExec_drop_step hPre hDrop (by omega)
            have hEvEq : (evsPre ++ evsMid ++ evsPost)[p0]'(hTm0.1 ▸ hp) =
                evsPost[p0 - kr.sk.idxClk1]'(by omega) := by
              rw [List.getElem_append_right (by simp [List.length_append]; omega)]
              simp [List.length_append, hPreLen, hMidLen,
                show kr.sk.idxClk0 + (kr.sk.idxClk1 - kr.sk.idxClk0) = kr.sk.idxClk1 by omega]
            have hm : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 p0
                (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp)
                (evsPost[p0 - kr.sk.idxClk1]'(by omega)) :=
              hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hp
            have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 p0
                (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp)
                (c0.pc, (evsPost[p0 - kr.sk.idxClk1]'(by omega)).2) := by
              rw [hpc]; exact hm
            simp only [hne0, hne1, ↓reduceIte]
            refine ⟨hpc.trans hm.1, (evsPost[p0 - kr.sk.idxClk1]'(by omega)).2, c0', im0',
              hmC, hSt, ?_⟩
            refine ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
              hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
              fun h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ => ?_⟩
            have hSub : p0 + 1 - kr.sk.idxClk1 = p0 - kr.sk.idxClk1 + 1 := by omega
            rw [hSub]; exact ⟨hPre', hDrop'⟩

private theorem core1At_reclock {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk0' : BitVec 30} {p1 : Nat} {c1 : BioCoreState} {im1 : Imem}
    (hc1 : Core1At kr inp bio0 clk0 p1 c1 im1) (hle : p1 ≤ kr.c1PreClk0Len) :
    Core1At kr inp bio0 clk0' p1 c1 im1 := by
  rcases hc1 with ⟨evs1Pre, c1A, im1A, _, _, _, hPreL, hPreE, _, _, _, _, _, hLe, _⟩
  obtain ⟨hP, hD, hAll⟩ := hLe hle
  obtain ⟨evs1Post', c1End', im1End', hPostE', hLd', hPk', hPc', hTm'⟩ := hAll clk0'
  exact ⟨evs1Pre, c1A, im1A, evs1Post', c1End', im1End', hPreL, hPreE, hPostE', hLd', hPk', hPc',
    hTm', fun _ => ⟨hP, hD, hAll⟩, fun h => absurd h (by omega)⟩

private theorem core2At_reclock {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk0' : BitVec 30} {p2 : Nat} {c2 : BioCoreState} {im2 : Imem}
    (hc2 : Core2At kr inp bio0 clk0 p2 c2 im2) (hle : p2 ≤ kr.c2PreClk0Len) :
    Core2At kr inp bio0 clk0' p2 c2 im2 := by
  rcases hc2 with ⟨evs2Pre, c2A, im2A, _, _, _, hPreL, hPreE, _, _, _, _, _, hLe, _⟩
  obtain ⟨hP, hD, hAll⟩ := hLe hle
  obtain ⟨evs2Post', c2End', im2End', hPostE', hLd', hPk', hPc', hTm'⟩ := hAll clk0'
  exact ⟨evs2Pre, c2A, im2A, evs2Post', c2End', im2End', hPreL, hPreE, hPostE', hLd', hPk', hPc',
    hTm', fun _ => ⟨hP, hD, hAll⟩, fun h => absurd h (by omega)⟩

private theorem core1At_info {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 : BitVec 30} {p1 : Nat} {c1 : BioCoreState} {im1 : Imem}
    (hc1 : Core1At kr inp bio0 clk0 p1 c1 im1) :
    (p1 = kr.sk.tags1.length → CorePark 1 c1 im1 ∧ c1.pc = 0x0f58#32) ∧
    (∀ (hp : p1 < kr.sk.tags1.length) (clk1 : BitVec 30),
      c1.pc = kr.sk.pcs1[p1]'(kr.sk.hLen1 ▸ hp) ∧
      ∃ (ev : CommEvent) (c1' : BioCoreState) (im1' : Imem),
        EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 1 p1
          (kr.sk.pcs1[p1]'(kr.sk.hLen1 ▸ hp)) (kr.sk.tags1[p1]'hp) (c1.pc, ev) ∧
        StepMatchesComm c1Img 1 c1 im1 c1' im1' ev ∧
        Core1At kr inp bio0 clk0 (p1 + 1) c1' im1') := by
  rcases hc1 with ⟨evs1Pre, c1A, im1A, evs1Post, c1End, im1End,
    hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm1, hLe, hGt⟩
  have hTotLen : evs1Pre.length + evs1Post.length = kr.sk.tags1.length := by
    have h := (hTm1 0#30).1; simp only [List.length_append] at h; omega
  constructor
  · intro heq
    by_cases hle : p1 ≤ kr.c1PreClk0Len
    · obtain ⟨_, hD, _⟩ := hLe hle
      have hNil1 : evs1Pre.drop p1 = [] := by rw [List.drop_eq_nil_iff]; omega
      rw [hNil1] at hD
      rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
      have hNil2 : evs1Post = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hNil2] at hPostE
      rcases coreExec_nil_eq hPostE with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
    · obtain ⟨_, hD⟩ := hGt (by omega)
      have hNil : evs1Post.drop (p1 - kr.c1PreClk0Len) = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [hNil] at hD
      rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
  · intro hp clk1
    by_cases hlt : p1 < kr.c1PreClk0Len
    · obtain ⟨hP, hD, hAll⟩ := hLe (by omega)
      obtain ⟨hpc, c1', im1', hSt, hP', hD'⟩ := coreExec_drop_step hP hD (by omega)
      have hEvEq : (evs1Pre ++ evs1Post)[p1]'(by simp [List.length_append]; omega) =
          evs1Pre[p1]'(by omega) := List.getElem_append_left (by omega)
      have hm := hEvEq ▸ traceMatches_get (hTm1 clk1) kr.sk.hLen1 hp
      have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 1 p1
          (kr.sk.pcs1[p1]'(kr.sk.hLen1 ▸ hp)) (kr.sk.tags1[p1]'hp)
          (c1.pc, (evs1Pre[p1]'(by omega)).2) := by rw [hpc]; exact hm
      exact ⟨hpc.trans hm.1, (evs1Pre[p1]'(by omega)).2, c1', im1', hmC, hSt,
        ⟨evs1Pre, c1A, im1A, evs1Post, c1End, im1End, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm1,
          fun _ => ⟨hP', hD', hAll⟩, fun h => absurd h (by omega)⟩⟩
    · by_cases heq : p1 = kr.c1PreClk0Len
      · subst heq
        obtain ⟨_, hD, _⟩ := hLe (Nat.le_refl _)
        have hNil : evs1Pre.drop kr.c1PreClk0Len = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hNil] at hD
        rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
        obtain ⟨hpc, c1', im1', hSt, hP', hD'⟩ :=
          coreExec_drop_step (.nil c1 im1) hPostE (p := 0) (by omega)
        have hEvEq : (evs1Pre ++ evs1Post)[kr.c1PreClk0Len]'(by simp [List.length_append]; omega) =
            evs1Post[0]'(by omega) := by
          rw [List.getElem_append_right (by omega)]; simp [hPreL]
        have hm := hEvEq ▸ traceMatches_get (hTm1 clk1) kr.sk.hLen1 hp
        have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 1 kr.c1PreClk0Len
            (kr.sk.pcs1[kr.c1PreClk0Len]'(kr.sk.hLen1 ▸ hp)) (kr.sk.tags1[kr.c1PreClk0Len]'hp)
            (c1.pc, (evs1Post[0]'(by omega)).2) := by rw [hpc]; exact hm
        refine ⟨hpc.trans hm.1, (evs1Post[0]'(by omega)).2, c1', im1', hmC, hSt,
          ⟨evs1Pre, c1, im1, evs1Post, c1End, im1End, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm1,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show kr.c1PreClk0Len + 1 - kr.c1PreClk0Len = 1 by omega]
        exact ⟨hP', hD'⟩
      · obtain ⟨hP, hD⟩ := hGt (by omega)
        obtain ⟨hpc, c1', im1', hSt, hP', hD'⟩ := coreExec_drop_step hP hD (by omega)
        have hEvEq : (evs1Pre ++ evs1Post)[p1]'(by simp [List.length_append]; omega) =
            evs1Post[p1 - kr.c1PreClk0Len]'(by omega) := by
          rw [List.getElem_append_right (by omega)]; simp [hPreL]
        have hm := hEvEq ▸ traceMatches_get (hTm1 clk1) kr.sk.hLen1 hp
        have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 1 p1
            (kr.sk.pcs1[p1]'(kr.sk.hLen1 ▸ hp)) (kr.sk.tags1[p1]'hp)
            (c1.pc, (evs1Post[p1 - kr.c1PreClk0Len]'(by omega)).2) := by rw [hpc]; exact hm
        refine ⟨hpc.trans hm.1, (evs1Post[p1 - kr.c1PreClk0Len]'(by omega)).2, c1', im1',
          hmC, hSt,
          ⟨evs1Pre, c1A, im1A, evs1Post, c1End, im1End, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm1,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show p1 + 1 - kr.c1PreClk0Len = p1 - kr.c1PreClk0Len + 1 by omega]
        exact ⟨hP', hD'⟩

private theorem core2At_info {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 : BitVec 30} {p2 : Nat} {c2 : BioCoreState} {im2 : Imem}
    (hc2 : Core2At kr inp bio0 clk0 p2 c2 im2) :
    (p2 = kr.sk.tags2.length → CorePark 2 c2 im2 ∧ c2.pc = 0x0e24#32) ∧
    (∀ (hp : p2 < kr.sk.tags2.length) (clk1 : BitVec 30),
      c2.pc = kr.sk.pcs2[p2]'(kr.sk.hLen2 ▸ hp) ∧
      ∃ (ev : CommEvent) (c2' : BioCoreState) (im2' : Imem),
        EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 2 p2
          (kr.sk.pcs2[p2]'(kr.sk.hLen2 ▸ hp)) (kr.sk.tags2[p2]'hp) (c2.pc, ev) ∧
        StepMatchesComm c2Img 2 c2 im2 c2' im2' ev ∧
        Core2At kr inp bio0 clk0 (p2 + 1) c2' im2') := by
  rcases hc2 with ⟨evs2Pre, c2A, im2A, evs2Post, c2End, im2End,
    hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm2, hLe, hGt⟩
  have hTotLen : evs2Pre.length + evs2Post.length = kr.sk.tags2.length := by
    have h := (hTm2 0#30).1; simp only [List.length_append] at h; omega
  constructor
  · intro heq
    by_cases hle : p2 ≤ kr.c2PreClk0Len
    · obtain ⟨_, hD, _⟩ := hLe hle
      have hNil1 : evs2Pre.drop p2 = [] := by rw [List.drop_eq_nil_iff]; omega
      rw [hNil1] at hD
      rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
      have hNil2 : evs2Post = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hNil2] at hPostE
      rcases coreExec_nil_eq hPostE with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
    · obtain ⟨_, hD⟩ := hGt (by omega)
      have hNil : evs2Post.drop (p2 - kr.c2PreClk0Len) = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [hNil] at hD
      rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
  · intro hp clk1
    by_cases hlt : p2 < kr.c2PreClk0Len
    · obtain ⟨hP, hD, hAll⟩ := hLe (by omega)
      obtain ⟨hpc, c2', im2', hSt, hP', hD'⟩ := coreExec_drop_step hP hD (by omega)
      have hEvEq : (evs2Pre ++ evs2Post)[p2]'(by simp [List.length_append]; omega) =
          evs2Pre[p2]'(by omega) := List.getElem_append_left (by omega)
      have hm := hEvEq ▸ traceMatches_get (hTm2 clk1) kr.sk.hLen2 hp
      have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 2 p2
          (kr.sk.pcs2[p2]'(kr.sk.hLen2 ▸ hp)) (kr.sk.tags2[p2]'hp)
          (c2.pc, (evs2Pre[p2]'(by omega)).2) := by rw [hpc]; exact hm
      exact ⟨hpc.trans hm.1, (evs2Pre[p2]'(by omega)).2, c2', im2', hmC, hSt,
        ⟨evs2Pre, c2A, im2A, evs2Post, c2End, im2End, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm2,
          fun _ => ⟨hP', hD', hAll⟩, fun h => absurd h (by omega)⟩⟩
    · by_cases heq : p2 = kr.c2PreClk0Len
      · subst heq
        obtain ⟨_, hD, _⟩ := hLe (Nat.le_refl _)
        have hNil : evs2Pre.drop kr.c2PreClk0Len = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hNil] at hD
        rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
        obtain ⟨hpc, c2', im2', hSt, hP', hD'⟩ :=
          coreExec_drop_step (.nil c2 im2) hPostE (p := 0) (by omega)
        have hEvEq : (evs2Pre ++ evs2Post)[kr.c2PreClk0Len]'(by simp [List.length_append]; omega) =
            evs2Post[0]'(by omega) := by
          rw [List.getElem_append_right (by omega)]; simp [hPreL]
        have hm := hEvEq ▸ traceMatches_get (hTm2 clk1) kr.sk.hLen2 hp
        have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 2 kr.c2PreClk0Len
            (kr.sk.pcs2[kr.c2PreClk0Len]'(kr.sk.hLen2 ▸ hp)) (kr.sk.tags2[kr.c2PreClk0Len]'hp)
            (c2.pc, (evs2Post[0]'(by omega)).2) := by rw [hpc]; exact hm
        refine ⟨hpc.trans hm.1, (evs2Post[0]'(by omega)).2, c2', im2', hmC, hSt,
          ⟨evs2Pre, c2, im2, evs2Post, c2End, im2End, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm2,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show kr.c2PreClk0Len + 1 - kr.c2PreClk0Len = 1 by omega]
        exact ⟨hP', hD'⟩
      · obtain ⟨hP, hD⟩ := hGt (by omega)
        obtain ⟨hpc, c2', im2', hSt, hP', hD'⟩ := coreExec_drop_step hP hD (by omega)
        have hEvEq : (evs2Pre ++ evs2Post)[p2]'(by simp [List.length_append]; omega) =
            evs2Post[p2 - kr.c2PreClk0Len]'(by omega) := by
          rw [List.getElem_append_right (by omega)]; simp [hPreL]
        have hm := hEvEq ▸ traceMatches_get (hTm2 clk1) kr.sk.hLen2 hp
        have hmC : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 2 p2
            (kr.sk.pcs2[p2]'(kr.sk.hLen2 ▸ hp)) (kr.sk.tags2[p2]'hp)
            (c2.pc, (evs2Post[p2 - kr.c2PreClk0Len]'(by omega)).2) := by rw [hpc]; exact hm
        refine ⟨hpc.trans hm.1, (evs2Post[p2 - kr.c2PreClk0Len]'(by omega)).2, c2', im2',
          hmC, hSt,
          ⟨evs2Pre, c2A, im2A, evs2Post, c2End, im2End, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm2,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show p2 + 1 - kr.c2PreClk0Len = p2 - kr.c2PreClk0Len + 1 by omega]
        exact ⟨hP', hD'⟩

private theorem kahnMatches_no_quantum {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid : CoreId) (hen : bio.coreEnabled.get cid = true) :
    NoQuantumAccess cid (bio.cores.get cid) bio.shared := by
  have hMask : (7#4 : BitVec 4).getLsbD cid.val = true := by
    rw [← hm.2.2.1.1 cid, ← hm.2.2.2.2.2.2.2.2.1]; exact hen
  have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
  rcases mask7_ne3 hMask with rfl | rfl | rfl
  · by_cases hlt : p0 < kr.sk.tags0.length
    · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core0At_info hm.2.2.2.2.1 hBnd.1).2 hlt 0#30
      exact hSt.2.2.2.2.1 bio.shared rfl
    · exact noQuantumAccess_of_trapped 0 _ _
        ((core0At_info hm.2.2.2.2.1 hBnd.1).1 (by omega))
  · by_cases hlt : p1 < kr.sk.tags1.length
    · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core1At_info hm.2.2.2.2.2.1).2 hlt clk1
      exact hSt.2.2.2.2.1 bio.shared rfl
    · exact ((core1At_info hm.2.2.2.2.2.1).1 (by omega)).1.2.2 bio.shared 0#30 rfl |>.1
  · by_cases hlt : p2 < kr.sk.tags2.length
    · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hlt clk1
      exact hSt.2.2.2.2.1 bio.shared rfl
    · exact ((core2At_info hm.2.2.2.2.2.2.1).1 (by omega)).1.2.2 bio.shared 0#30 rfl |>.1

private theorem aggregatedEvents_of_empty_fifoEvents (s : BioSharedState)
    (hfe : s.fifoEvents = {}) : s.aggregatedEvents = s.eventBits.zeroExtend 32 := by
  unfold BioSharedState.aggregatedEvents
  rw [hfe]
  have hz : evalFifoEventBits s.fifos {} = 0#8 := by
    simp [evalFifoEventBits]
  rw [hz]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_zero]
  by_cases h24 : i < 24
  · simp [h24]
  · simp [h24, BitVec.getLsbD_of_ge s.eventBits i (by omega)]

private theorem stepSystem_coreStep_eq (bio : BioSystem) (cid : CoreId) (clk : BitVec 30)
    (hen : bio.coreEnabled.get cid = true) {c' : BioCoreState} {sh' : BioSharedState}
    {st : StepStatus}
    (hst : stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
      (c', sh', st)) :
    (stepSystem bio (.coreStep cid clk)).1 =
      { bio with cores := bio.cores.set cid c', shared := sh' } := by
  simp [stepSystem, hen, hst]

/-- Shared post-step shared-state bundle for `kahn_step_comm`. -/
private def KahnStepPost (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32))
    (bio0 : BioSystem) (clk0 clk1 : BitVec 30) (q0 q1 q2 : Nat)
    (bio : BioSystem) (cid : CoreId) (c' : BioCoreState) (im' : Imem) (bio' : BioSystem) : Prop :=
  bio'.cores = bio.cores.set cid c' ∧
  bio'.shared.imems = bio.shared.imems.set cid im' ∧
  bio'.coreEnabled = bio0.coreEnabled ∧
  TargetImemsLoaded .x25519_3bio bio'.shared.imems ∧
  (∀ f : FifoId, (bio'.shared.fifos.get f).entries =
    streamSlice (kr.stream inp bio0 clk0 clk1 f) (kr.sk.totPop f q0 q1 q2)
      (kr.sk.totPush f q0 q1 q2)) ∧
  bio'.shared.eventBits = kr.sk.evBits q0 q1 q2 ∧
  bio'.shared.fifoEvents = {} ∧
  bio'.shared.extMem = bio0.shared.extMem ∧
  bio'.shared.filter = bio0.shared.filter ∧
  bio'.shared.irqCfg = bio0.shared.irqCfg

private theorem kahn_step_push {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30) (ci : CoreImg) (cid : CoreId) (fid : FifoId)
    {p : Nat} {tags : List CommTag} {v : BitVec 32} {c' : BioCoreState} {im' : Imem}
    (hen : bio.coreEnabled.get cid = true)
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with | 0 => kr.sk.tags0 | 1 => kr.sk.tags1 | _ => kr.sk.tags2)
    (hpLt : p < tags.length) (ht : tags[p]'hpLt = .push fid)
    (hv : v = kr.stream inp bio0 clk0 clk1 fid (kr.sk.pushIdx cid3 fid p))
    (hStep : StepMatchesComm ci cid (bio.cores.get cid) (bio.shared.imems.get cid) c' im'
      (.push fid v))
    (hTotPushNext : ∀ f : FifoId,
      kr.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPush f p0 p1 p2 + if CommTag.push fid == .push f then 1 else 0)
    (hTotPopNext : ∀ f : FifoId,
      kr.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPop f p0 p1 p2 + if CommTag.push fid == .pop f then 1 else 0)
    (hEvSame : kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
      (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.evBits p0 p1 p2) :
    (¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (.push fid) →
      (stepSystem bio (.coreStep cid clk)).1 = bio) ∧
    (kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (.push fid) →
      KahnStepPost kr inp bio0 clk0 clk1
        (if cid3 = 0 then p0 + 1 else p0) (if cid3 = 1 then p1 + 1 else p1)
        (if cid3 = 2 then p2 + 1 else p2) bio cid c' im'
        (stepSystem bio (.coreStep cid clk)).1) := by
  subst hv
  have hS := hm.2.2.2.1
  have hFifos := hm.2.2.2.2.2.2.2.2.2.2.1
  have hFb := kr.sk.hFifoBounds p0 p1 p2 hS fid
  have hLenF : (bio.shared.fifos.get fid).entries.length =
      kr.sk.totPush fid p0 p1 p2 - kr.sk.totPop fid p0 p1 p2 := by
    rw [hFifos fid, streamSlice_length]
  rcases hStep with ⟨_, _, _, _, _, rfl, _, _, hPushSt⟩
  constructor
  · intro hNotEn
    have hFull : (bio.shared.fifos.get fid).writable = false := by
      simp only [BioFifo.writable, decide_eq_false_iff_not, hLenF]
      simp only [kahnTagEnabled] at hNotEn
      dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢; omega
    exact stepSystem_coreStep_blocked_eq bio cid clk (by rw [(hPushSt bio.shared clk rfl).1 hFull])
  · intro hEn
    simp only [kahnTagEnabled] at hEn
    have hWr : (bio.shared.fifos.get fid).writable = true := by
      simp only [BioFifo.writable, decide_eq_true_eq, hLenF]
      dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢; omega
    have hst := (hPushSt bio.shared clk rfl).2 hWr
    have hIdxEq : kr.sk.totPush fid p0 p1 p2 = kr.sk.pushIdx cid3 fid p := by
      have h := kr.sk.hPushIdx p0 p1 p2 hS cid3 fid
      dsimp only at h; subst hpEq; subst hTags; exact h hpLt ht
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hst]
    refine ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      fun f => ?_, hm.2.2.2.2.2.2.2.2.2.2.2.1.trans hEvSame.symm,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    rw [hTotPushNext f, hTotPopNext f]
    by_cases hf : f = fid
    · subst hf
      simp only [beq_self_eq_true, ↓reduceIte, show (CommTag.push f == .pop f) = false from rfl,
        Bool.false_eq_true, Nat.add_zero, Vec4.get_set_same, BioFifo.push, hWr]
      rw [hFifos f, ← hIdxEq]
      exact streamSlice_push _ (show kr.sk.totPop f p0 p1 p2 ≤ kr.sk.totPush f p0 p1 p2 from hFb.1)
    · simp only [Vec4.get_set_of_ne _ (Ne.symm hf),
        show (CommTag.push fid == .push f) = false by simp [Ne.symm hf],
        show (CommTag.push fid == .pop f) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, hFifos f]

private theorem kahn_step_pop {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30) (ci : CoreImg) (cid : CoreId) (fid : FifoId)
    {p : Nat} {tags : List CommTag} {v : BitVec 32} {c' : BioCoreState} {im' : Imem}
    (hen : bio.coreEnabled.get cid = true)
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with | 0 => kr.sk.tags0 | 1 => kr.sk.tags1 | _ => kr.sk.tags2)
    (hpLt : p < tags.length) (ht : tags[p]'hpLt = .pop fid)
    (hv : v = kr.stream inp bio0 clk0 clk1 fid (kr.sk.popIdx cid3 fid p))
    (hStep : StepMatchesComm ci cid (bio.cores.get cid) (bio.shared.imems.get cid) c' im'
      (.pop fid v))
    (hTotPushNext : ∀ f : FifoId,
      kr.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPush f p0 p1 p2 + if CommTag.pop fid == .push f then 1 else 0)
    (hTotPopNext : ∀ f : FifoId,
      kr.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPop f p0 p1 p2 + if CommTag.pop fid == .pop f then 1 else 0)
    (hEvSame : kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
      (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.evBits p0 p1 p2) :
    (¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (.pop fid) →
      (stepSystem bio (.coreStep cid clk)).1 = bio) ∧
    (kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (.pop fid) →
      KahnStepPost kr inp bio0 clk0 clk1
        (if cid3 = 0 then p0 + 1 else p0) (if cid3 = 1 then p1 + 1 else p1)
        (if cid3 = 2 then p2 + 1 else p2) bio cid c' im'
        (stepSystem bio (.coreStep cid clk)).1) := by
  subst hv
  have hS := hm.2.2.2.1
  have hFifos := hm.2.2.2.2.2.2.2.2.2.2.1
  have hFb := kr.sk.hFifoBounds p0 p1 p2 hS fid
  rcases hStep with ⟨_, _, _, _, _, rfl, _, _, hPopSt⟩
  constructor
  · intro hNotEn
    simp only [kahnTagEnabled] at hNotEn
    have hEmp : (bio.shared.fifos.get fid).readable = false := by
      have hLe : kr.sk.totPush fid p0 p1 p2 ≤ kr.sk.totPop fid p0 p1 p2 := by
        dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢; omega
      simp only [BioFifo.readable, hFifos fid, streamSlice_empty _ hLe]
      rfl
    exact stepSystem_coreStep_blocked_eq bio cid clk (by rw [(hPopSt bio.shared clk rfl).1 hEmp])
  · intro hEn
    simp only [kahnTagEnabled] at hEn
    have hIdxEq : kr.sk.totPop fid p0 p1 p2 = kr.sk.popIdx cid3 fid p := by
      have h := kr.sk.hPopIdx p0 p1 p2 hS cid3 fid
      dsimp only at h; subst hpEq; subst hTags; exact h hpLt ht
    have hLt : kr.sk.totPop fid p0 p1 p2 < kr.sk.totPush fid p0 p1 p2 := hEn
    have hEnt : (bio.shared.fifos.get fid).entries =
        kr.stream inp bio0 clk0 clk1 fid (kr.sk.popIdx cid3 fid p) ::
        streamSlice (kr.stream inp bio0 clk0 clk1 fid)
          (kr.sk.totPop fid p0 p1 p2 + 1) (kr.sk.totPush fid p0 p1 p2) := by
      rw [hFifos fid, ← hIdxEq, streamSlice_pop _ hLt]
    have hst := (hPopSt bio.shared clk rfl).2 _ hEnt
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hst]
    refine ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      fun f => ?_, hm.2.2.2.2.2.2.2.2.2.2.2.1.trans hEvSame.symm,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    rw [hTotPushNext f, hTotPopNext f]
    by_cases hf : f = fid
    · subst hf
      simp only [show (CommTag.pop f == .push f) = false from rfl, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Vec4.get_set_same, BioFifo.pop, hEnt]
    · simp only [Vec4.get_set_of_ne _ (Ne.symm hf),
        show (CommTag.pop fid == .push f) = false from rfl,
        show (CommTag.pop fid == .pop f) = false by simp [Ne.symm hf], Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, hFifos f]

private theorem staticKahn_waitObs_eq (sk : StaticKahn3) {p0 p1 p2 p : Nat}
    {cid3 b : Fin 3} {tags : List CommTag} (hS : sk.SInv p0 p1 p2)
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)
    (hpLt : p < tags.length) (ht : tags[p]'hpLt = .waitEv b)
    (hEn : countClrEv sk.tags0 b p0 + countClrEv sk.tags1 b p1 + countClrEv sk.tags2 b p2 <
           countSetEv sk.tags0 b p0 + countSetEv sk.tags1 b p1 + countSetEv sk.tags2 b p2) :
    sk.evBits p0 p1 p2 = sk.waitObs cid3 p := by
  have h := sk.hWaitObs p0 p1 p2 hS cid3 b
  dsimp only at h
  subst hpEq; subst hTags
  exact h hpLt ht hEn

private theorem kahn_step_wait {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30) (ci : CoreImg) (cid : CoreId) (b : Fin 3)
    {p : Nat} {tags : List CommTag} {c' : BioCoreState} {im' : Imem}
    (hen : bio.coreEnabled.get cid = true)
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with | 0 => kr.sk.tags0 | 1 => kr.sk.tags1 | _ => kr.sk.tags2)
    (hpLt : p < tags.length) (ht : tags[p]'hpLt = .waitEv b)
    (hStep : StepMatchesComm ci cid (bio.cores.get cid) (bio.shared.imems.get cid) c' im'
      (.waitEv (bitMask32 b) ((kr.sk.waitObs cid3 p).zeroExtend 32)))
    (hFifosSame : ∀ f : FifoId,
      streamSlice (kr.stream inp bio0 clk0 clk1 f)
        (kr.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
          (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2))
        (kr.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
          (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2)) =
      (bio.shared.fifos.get f).entries)
    (hEvSame : kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
      (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.evBits p0 p1 p2) :
    (¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (.waitEv b) →
      (stepSystem bio (.coreStep cid clk)).1 = bio) ∧
    (kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (.waitEv b) →
      KahnStepPost kr inp bio0 clk0 clk1
        (if cid3 = 0 then p0 + 1 else p0) (if cid3 = 1 then p1 + 1 else p1)
        (if cid3 = 2 then p2 + 1 else p2) bio cid c' im'
        (stepSystem bio (.coreStep cid clk)).1) := by
  have hS := hm.2.2.2.1
  have hEvB := hm.2.2.2.2.2.2.2.2.2.2.2.1
  have hFEv := hm.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hStep with ⟨_, _, _, _, _, rfl, _, _, _, hWaitSt⟩
  have hAgg : bio.shared.aggregatedEvents = (kr.sk.evBits p0 p1 p2).zeroExtend 32 := by
    rw [aggregatedEvents_of_empty_fifoEvents bio.shared hFEv, hEvB]
  have hMaskEq := packEvBits_and_mask (kr.sk.evBitOn 0 p0 p1 p2) (kr.sk.evBitOn 1 p0 p1 p2)
    (kr.sk.evBitOn 2 p0 p1 p2) b
  constructor
  · intro hNotEn
    simp only [kahnTagEnabled] at hNotEn
    have hbFalse :
        (match b.val with
         | 0 => kr.sk.evBitOn 0 p0 p1 p2
         | 1 => kr.sk.evBitOn 1 p0 p1 p2
         | _ => kr.sk.evBitOn 2 p0 p1 p2) = false := by
      rcases b with ⟨_ | _ | _ | _, hn⟩
      · simpa [StaticKahn3.evBitOn] using hNotEn
      · simpa [StaticKahn3.evBitOn] using hNotEn
      · simpa [StaticKahn3.evBitOn] using hNotEn
      · omega
    have hz : (bitMask32 b &&& bio.shared.aggregatedEvents) = 0#32 := by
      rw [hAgg]; exact beq_iff_eq.mp (by rw [StaticKahn3.evBits, hMaskEq, hbFalse]; rfl)
    exact stepSystem_coreStep_blocked_eq bio cid clk (by rw [(hWaitSt bio.shared clk rfl).1 hz])
  · intro hEn
    simp only [kahnTagEnabled] at hEn
    have hbTrue :
        (match b.val with
         | 0 => kr.sk.evBitOn 0 p0 p1 p2
         | 1 => kr.sk.evBitOn 1 p0 p1 p2
         | _ => kr.sk.evBitOn 2 p0 p1 p2) = true := by
      rcases b with ⟨_ | _ | _ | _, hn⟩
      · simpa [StaticKahn3.evBitOn] using hEn
      · simpa [StaticKahn3.evBitOn] using hEn
      · simpa [StaticKahn3.evBitOn] using hEn
      · omega
    have hnz : (bitMask32 b &&& bio.shared.aggregatedEvents) ≠ 0#32 := by
      rw [hAgg]
      intro hz
      have := beq_iff_eq.mpr hz
      rw [StaticKahn3.evBits, hMaskEq, hbTrue] at this; cases this
    have hObs : bio.shared.aggregatedEvents = (kr.sk.waitObs cid3 p).zeroExtend 32 := by
      rw [hAgg, staticKahn_waitObs_eq kr.sk hS hpEq hTags hpLt ht hEn]
    have hst := (hWaitSt bio.shared clk rfl).2 hnz hObs
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hst]
    exact ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      fun f => (hFifosSame f).symm, hEvB.trans hEvSame.symm, hFEv,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Core-generic communication-step transition helper for `KahnMatches`. -/
private theorem kahn_step_comm {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30)
    (ci : CoreImg) (cid : CoreId) (hCid : cid.val = cid3.val)
    (hCi : (cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img))
    {p : Nat} {tags : List CommTag} {pcSpec : BitVec 32} {ev : CommEvent}
    {c' : BioCoreState} {im' : Imem}
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with | 0 => kr.sk.tags0 | 1 => kr.sk.tags1 | _ => kr.sk.tags2)
    (hpLt : p < tags.length)
    (hEvSpec : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 cid3 p pcSpec
      (tags[p]'hpLt) ((bio.cores.get cid).pc, ev))
    (hStep : StepMatchesComm ci cid (bio.cores.get cid) (bio.shared.imems.get cid) c' im' ev)
    (hClkOk : tags[p]'hpLt = .readClk → clk = if p = kr.sk.idxClk0 then clk0 else clk1) :
    let q0 := if cid3 = 0 then p0 + 1 else p0
    let q1 := if cid3 = 1 then p1 + 1 else p1
    let q2 := if cid3 = 2 then p2 + 1 else p2
    let bio' := (stepSystem bio (.coreStep cid clk)).1
    (¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (tags[p]'hpLt) →
      bio' = bio) ∧
    (kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (tags[p]'hpLt) →
      KahnStepPost kr inp bio0 clk0 clk1 q0 q1 q2 bio cid c' im' bio') := by
  have hCid3 : cid3 = 0 ∨ cid3 = 1 ∨ cid3 = 2 := by
    rcases cid3 with ⟨_ | _ | _ | _, hn⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  have hen : bio.coreEnabled.get cid = true := by
    rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.1.1 cid, hCid]
    rcases hCid3 with rfl | rfl | rfl <;> decide
  have hS := hm.2.2.2.1
  have hFifos := hm.2.2.2.2.2.2.2.2.2.2.1
  have hEvB := hm.2.2.2.2.2.2.2.2.2.2.2.1
  have hFEv := hm.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hImLd : TargetImemsLoaded .x25519_3bio (bio.shared.imems.set cid im') := by
    rw [targetImemsLoaded_x25519_3bio_iff]
    have ⟨l0, l1, l2⟩ := (targetImemsLoaded_x25519_3bio_iff _).mp hm.2.2.2.2.2.2.2.2.2.1
    rcases hCid3 with rfl | rfl | rfl
    · have h0 : cid = 0 := Fin.ext hCid; subst h0
      have hci : ci = c0Img := hCi.1 rfl; subst hci
      exact ⟨by simpa [Vec4.get_set_same] using hStep.2.1,
        by simpa [Vec4.get_set_of_ne] using l1, by simpa [Vec4.get_set_of_ne] using l2⟩
    · have h1 : cid = 1 := Fin.ext hCid; subst h1
      have hci : ci = c1Img := hCi.2.1 rfl; subst hci
      exact ⟨by simpa [Vec4.get_set_of_ne] using l0,
        by simpa [Vec4.get_set_same] using hStep.2.1, by simpa [Vec4.get_set_of_ne] using l2⟩
    · have h2 : cid = 2 := Fin.ext hCid; subst h2
      have hci : ci = c2Img := hCi.2.2 rfl; subst hci
      exact ⟨by simpa [Vec4.get_set_of_ne] using l0,
        by simpa [Vec4.get_set_of_ne] using l1, by simpa [Vec4.get_set_same] using hStep.2.1⟩
  have hTotPushNext : ∀ (f : FifoId) (t : CommTag), tags[p]'hpLt = t →
      kr.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPush f p0 p1 p2 + if t == .push f then 1 else 0 := by
    intro f t ht
    unfold StaticKahn3.totPush
    rcases hCid3 with rfl | rfl | rfl <;> (
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
      subst hpEq; subst hTags
      simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
        show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
        show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide,
        countPush_step_eq _ f hpLt t ht]; omega)
  have hTotPopNext : ∀ (f : FifoId) (t : CommTag), tags[p]'hpLt = t →
      kr.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPop f p0 p1 p2 + if t == .pop f then 1 else 0 := by
    intro f t ht
    unfold StaticKahn3.totPop
    rcases hCid3 with rfl | rfl | rfl <;> (
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
      subst hpEq; subst hTags
      simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
        show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
        show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide,
        countPop_step_eq _ f hpLt t ht]; omega)
  have hSetEvNext : ∀ (b : Fin 3) (t : CommTag), tags[p]'hpLt = t →
      countSetEv kr.sk.tags0 b (if cid3 = 0 then p0 + 1 else p0) +
      countSetEv kr.sk.tags1 b (if cid3 = 1 then p1 + 1 else p1) +
      countSetEv kr.sk.tags2 b (if cid3 = 2 then p2 + 1 else p2) =
      countSetEv kr.sk.tags0 b p0 + countSetEv kr.sk.tags1 b p1 + countSetEv kr.sk.tags2 b p2 +
        if t == .setEv b then 1 else 0 := by
    intro b t ht
    rcases hCid3 with rfl | rfl | rfl <;> (
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
      subst hpEq; subst hTags
      simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
        show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
        show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide,
        countSetEv_step_eq _ b hpLt t ht]; omega)
  have hClrEvNext : ∀ (b : Fin 3) (t : CommTag), tags[p]'hpLt = t →
      countClrEv kr.sk.tags0 b (if cid3 = 0 then p0 + 1 else p0) +
      countClrEv kr.sk.tags1 b (if cid3 = 1 then p1 + 1 else p1) +
      countClrEv kr.sk.tags2 b (if cid3 = 2 then p2 + 1 else p2) =
      countClrEv kr.sk.tags0 b p0 + countClrEv kr.sk.tags1 b p1 + countClrEv kr.sk.tags2 b p2 +
        if t == .clrEv b then 1 else 0 := by
    intro b t ht
    rcases hCid3 with rfl | rfl | rfl <;> (
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
      subst hpEq; subst hTags
      simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
        show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
        show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide,
        countClrEv_step_eq _ b hpLt t ht]; omega)
  have hEvBitsSame : ∀ t, tags[p]'hpLt = t → (∀ b, t ≠ .setEv b ∧ t ≠ .clrEv b) →
      kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.evBits p0 p1 p2 := by
    intro t ht hno
    unfold StaticKahn3.evBits StaticKahn3.evBitOn
    congr 1 <;> (
      rw [hSetEvNext _ t ht, hClrEvNext _ t ht]
      simp [beq_false_of_ne (hno _).1, beq_false_of_ne (hno _).2])
  have hFifosSame : ∀ t, tags[p]'hpLt = t → (∀ f, t ≠ .push f ∧ t ≠ .pop f) →
      ∀ f : FifoId,
        streamSlice (kr.stream inp bio0 clk0 clk1 f)
          (kr.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
            (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2))
          (kr.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
            (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2)) =
        (bio.shared.fifos.get f).entries := by
    intro t ht hno f
    rw [hTotPushNext f t ht, hTotPopNext f t ht,
        beq_false_of_ne (hno f).1, beq_false_of_ne (hno f).2,
        hFifos f]; simp
  rcases hEvSpec with ⟨_, hEvM⟩
  cases ht : tags[p]'hpLt with
  | «local» =>
    rw [ht] at hEvM; cases ev <;> try exact hEvM.elim
    have hst := hStep.2.2.2.2.2.2.2 bio.shared clk rfl
    refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hst]
    exact ⟨rfl, rfl, hm.2.2.2.2.2.2.2.2.1, hImLd,
      fun f => (hFifosSame .local ht (fun _ => ⟨(fun h => nomatch h), (fun h =>
        nomatch h)⟩) f).symm,
      by rw [hEvB, hEvBitsSame .local ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)],
      hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | push fid =>
    rw [ht] at hEvM
    cases ev with
    | push f' v =>
      rcases hEvM with ⟨hfEq, hvEq⟩
      subst hfEq
      exact kahn_step_push hm cid3 clk ci cid f' hen hpEq hTags hpLt ht hvEq hStep
        (fun f => hTotPushNext f (.push f') ht) (fun f => hTotPopNext f (.push f') ht)
        (hEvBitsSame (.push f') ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
    | _ => exact hEvM.elim
  | pop fid =>
    rw [ht] at hEvM
    cases ev with
    | pop f' v =>
      rcases hEvM with ⟨hfEq, hvEq⟩
      subst hfEq
      exact kahn_step_pop hm cid3 clk ci cid f' hen hpEq hTags hpLt ht hvEq hStep
        (fun f => hTotPushNext f (.pop f') ht) (fun f => hTotPopNext f (.pop f') ht)
        (hEvBitsSame (.pop f') ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
    | _ => exact hEvM.elim
  | setEv b =>
    rw [ht] at hEvM
    cases ev with
    | setEv m =>
      subst hEvM
      rcases hStep with ⟨_, _, _, _, _, rfl, _, _, hSetSt⟩
      have hst := hSetSt bio.shared clk rfl
      refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
      unfold KahnStepPost
      rw [stepSystem_coreStep_eq bio cid clk hen hst]
      have hEq0 : countSetEv kr.sk.tags0 b p0 + countSetEv kr.sk.tags1 b p1 +
          countSetEv kr.sk.tags2 b p2 =
          countClrEv kr.sk.tags0 b p0 + countClrEv kr.sk.tags1 b p1 +
          countClrEv kr.sk.tags2 b p2 := by
        have h := kr.sk.hSetEv0 p0 p1 p2 hS cid3 b
        dsimp only at h; subst hpEq; subst hTags; exact h hpLt ht
      have hEvUpd : bio.shared.eventBits ||| bitMask24 b =
          kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
            (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) := by
        rw [hEvB]; unfold StaticKahn3.evBits; rw [packEvBits_set]
        have hOn : ∀ b' : Fin 3,
            kr.sk.evBitOn b' (if cid3 = 0 then p0 + 1 else p0)
              (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
            if b' = b then true else kr.sk.evBitOn b' p0 p1 p2 := fun b' => by
          unfold StaticKahn3.evBitOn
          rw [hSetEvNext b' (.setEv b) ht, hClrEvNext b' (.setEv b) ht]
          by_cases hbb : b' = b
          · subst hbb
            simp only [beq_self_eq_true, ↓reduceIte,
              show (CommTag.setEv b' == .clrEv b') = false from rfl, Bool.false_eq_true,
              Nat.add_zero, hEq0, Nat.lt_succ_self, decide_true]
          · simp only [show (CommTag.setEv b == .setEv b') = false by simp [Ne.symm hbb],
              show (CommTag.setEv b == .clrEv b') = false from rfl, Bool.false_eq_true,
              ↓reduceIte, Nat.add_zero, hbb]
        rcases b with ⟨_ | _ | _ | _, hn⟩
        · simp [hOn 0, hOn 1, hOn 2]
        · simp [hOn 0, hOn 1, hOn 2]
        · simp [hOn 0, hOn 1, hOn 2]
        · omega
      exact ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
        fun f => (hFifosSame (.setEv b) ht
          (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) f).symm,
        hEvUpd, hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | _ => exact hEvM.elim
  | clrEv b =>
    rw [ht] at hEvM
    cases ev with
    | clrEv m =>
      subst hEvM
      rcases hStep with ⟨_, _, _, _, _, rfl, _, _, hClrSt⟩
      have hst := hClrSt bio.shared clk rfl
      refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
      unfold KahnStepPost
      rw [stepSystem_coreStep_eq bio cid clk hen hst]
      have hEq1 : countSetEv kr.sk.tags0 b p0 + countSetEv kr.sk.tags1 b p1 +
          countSetEv kr.sk.tags2 b p2 =
          countClrEv kr.sk.tags0 b p0 + countClrEv kr.sk.tags1 b p1 +
          countClrEv kr.sk.tags2 b p2 + 1 := by
        have h := kr.sk.hClrEv1 p0 p1 p2 hS cid3 b
        dsimp only at h; subst hpEq; subst hTags; exact h hpLt ht
      have hEvUpd : bio.shared.eventBits &&& ~~~(bitMask24 b) =
          kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
            (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) := by
        rw [hEvB]; unfold StaticKahn3.evBits; rw [packEvBits_clr]
        have hOn : ∀ b' : Fin 3,
            kr.sk.evBitOn b' (if cid3 = 0 then p0 + 1 else p0)
              (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
            if b' = b then false else kr.sk.evBitOn b' p0 p1 p2 := fun b' => by
          unfold StaticKahn3.evBitOn
          rw [hSetEvNext b' (.clrEv b) ht, hClrEvNext b' (.clrEv b) ht]
          by_cases hbb : b' = b
          · subst hbb
            simp only [show (CommTag.clrEv b' == .setEv b') = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hEq1,
              Nat.lt_irrefl, decide_false]
          · simp only [show (CommTag.clrEv b == .setEv b') = false from rfl,
              show (CommTag.clrEv b == .clrEv b') = false by simp [Ne.symm hbb],
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hbb]
        rcases b with ⟨_ | _ | _ | _, hn⟩
        · simp [hOn 0, hOn 1, hOn 2]
        · simp [hOn 0, hOn 1, hOn 2]
        · simp [hOn 0, hOn 1, hOn 2]
        · omega
      exact ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
        fun f => (hFifosSame (.clrEv b) ht
          (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) f).symm,
        hEvUpd, hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | _ => exact hEvM.elim
  | waitEv b =>
    rw [ht] at hEvM
    cases ev with
    | waitEv m obs =>
      rcases hEvM with ⟨hmEq, hoEq⟩
      subst hmEq; subst hoEq
      exact kahn_step_wait hm cid3 clk ci cid b hen hpEq hTags hpLt ht hStep
        (hFifosSame (.waitEv b) ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
        (hEvBitsSame (.waitEv b) ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
    | _ => exact hEvM.elim
  | readClk =>
    rw [ht] at hEvM
    cases ev with
    | readClk obs =>
      subst hEvM
      rcases hStep with ⟨_, _, _, _, _, rfl, _, _, hClkSt⟩
      have hst := (hClkOk ht) ▸ hClkSt bio.shared rfl
      refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
      unfold KahnStepPost
      rw [stepSystem_coreStep_eq bio cid clk hen hst]
      exact ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
        fun f => (hFifosSame .readClk ht
          (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) f).symm,
        by rw [hEvB, hEvBitsSame .readClk ht
          (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)],
        hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | _ => exact hEvM.elim
  | halt =>
    rw [ht] at hEvM
    cases ev with
    | halt =>
      rcases hStep with ⟨_, _, _, _, _, rfl, _, hHaltSt⟩
      have hst := hHaltSt bio.shared clk rfl
      refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
      unfold KahnStepPost
      rw [stepSystem_coreStep_eq bio cid clk hen hst]
      exact ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
        fun f => (hFifosSame .halt ht
          (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) f).symm,
        by rw [hEvB, hEvBitsSame .halt ht
          (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)],
        hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    | _ => exact hEvM.elim

private theorem kahnMatches_coreStep {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid : CoreId) (clk : BitVec 30) (hen : bio.coreEnabled.get cid = true) :
    ∃ clk0' clk1' p0' p1' p2',
      KahnMatches kr inp bio0 clk0' clk1' p0' p1' p2' (stepSystem bio (.coreStep cid clk)).1 ∧
      p0 ≤ p0' ∧ p1 ≤ p1' ∧ p2 ≤ p2' := by
  have hMask : (7#4 : BitVec 4).getLsbD cid.val = true := by
    rw [← hm.2.2.1.1 cid, ← hm.2.2.2.2.2.2.2.2.1]; exact hen
  have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
  rcases mask7_ne3 hMask with rfl | rfl | rfl
  · by_cases hp : p0 < kr.sk.tags0.length
    · obtain ⟨_, ev, c0', im0', hEvSp, hSt, hc0'⟩ := (core0At_info hm.2.2.2.2.1 hBnd.1).2 hp clk
      let clk0' := if p0 = kr.sk.idxClk0 then clk else clk0
      let clk1' := if p0 = kr.sk.idxClk0 then 0#30 else if p0 = kr.sk.idxClk1 then clk else clk1
      have hFifoRe : ∀ f, (bio.shared.fifos.get f).entries =
          streamSlice (kr.stream inp bio0 clk0' clk1' f) (kr.sk.totPop f p0 p1 p2)
            (kr.sk.totPush f p0 p1 p2) := fun f => by
        by_cases h0 : p0 = kr.sk.idxClk0
        · rw [hm.2.2.2.2.2.2.2.2.2.2.1 f]
          have hEqF := (kr.hAtClk0 p1 p2 (h0 ▸ hm.2.2.2.1)).1 f
          rw [h0, hEqF, streamSlice_empty _ (Nat.le_refl _), streamSlice_empty _ (Nat.le_refl _)]
        · by_cases h1 : p0 = kr.sk.idxClk1
          · rw [hm.2.2.2.2.2.2.2.2.2.2.1 f]
            have hc0Eq : clk0' = clk0 := by simp [clk0', h0]
            rw [hc0Eq]
            exact kahn_fifos_reclock1 hm.2.2.2.1 (by omega) _ _ _ f
          · simp only [clk0', clk1', h0, h1, ↓reduceIte]; exact hm.2.2.2.2.2.2.2.2.2.2.1 f
      have hc1Re : Core1At kr inp bio0 clk0' p1 (bio.cores.get 1) (bio.shared.imems.get 1) := by
        by_cases h0 : p0 = kr.sk.idxClk0
        · exact core1At_reclock hm.2.2.2.2.2.1 (kr.hAtClk0 p1 p2 (h0 ▸ hm.2.2.2.1)).2.1
        · simp only [clk0', h0, ↓reduceIte]; exact hm.2.2.2.2.2.1
      have hc2Re : Core2At kr inp bio0 clk0' p2 (bio.cores.get 2) (bio.shared.imems.get 2) := by
        by_cases h0 : p0 = kr.sk.idxClk0
        · exact core2At_reclock hm.2.2.2.2.2.2.1 (kr.hAtClk0 p1 p2 (h0 ▸ hm.2.2.2.1)).2.2
        · simp only [clk0', h0, ↓reduceIte]; exact hm.2.2.2.2.2.2.1
      have hmRe : KahnMatches kr inp bio0 clk0' clk1' p0 p1 p2 bio := by
        refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, ?_, hc1Re, hc2Re,
          hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hFifoRe,
          hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        -- Core0At at p0 is only needed for kahn_step_comm? No, kahn_step_comm doesn't use Core0At!
        exact hm.2.2.2.2.1 |> fun h => by
          by_cases h0 : p0 = kr.sk.idxClk0
          · rcases h with ⟨evsPre, cA, imA, _, _, _, _, _, _, hPreL, hPreE, _, _, _, _, _, _, hLe,
              _, _⟩
            obtain ⟨hP, hD, hMAll⟩ := hLe (by omega)
            obtain ⟨evsMid', cB', imB', hML', hME', hPAll'⟩ := hMAll clk0'
            obtain ⟨evsPost', cEnd', imEnd', hPE', hEL', hET', hT'⟩ := hPAll' clk1'
            exact ⟨evsPre, cA, imA, evsMid', cB', imB', evsPost', cEnd', imEnd',
              hPreL, hPreE, hML', hME', hPE', hEL', hET', hT',
              fun _ => ⟨hP, hD, hMAll⟩, fun h => absurd h (by omega),
              fun h => absurd h (by
                have := kr.sk.hClkLt0
                omega)⟩
          · by_cases h1 : p0 = kr.sk.idxClk1
            · rcases h with ⟨evsPre, cA, imA, evsMid, cB, imB, _, _, _, hPreL, hPreE, hML, hME, _,
                _, _, _, _, hM, _⟩
              obtain ⟨hP, hD, hPAll⟩ := hM (by have := kr.sk.hClkLt0; omega) (by omega)
              obtain ⟨evsPost', cEnd', imEnd', hPE', hEL', hET', hT'⟩ := hPAll clk1'
              have hc0Eq : clk0' = clk0 := by simp [clk0', h0]
              rw [hc0Eq]
              exact ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost', cEnd', imEnd',
                hPreL, hPreE, hML, hME, hPE', hEL', hET', hT',
                fun h => absurd h (by have := kr.sk.hClkLt0; omega),
                fun _ _ => ⟨hP, hD, hPAll⟩, fun h => absurd h (by omega)⟩
            · simp only [clk0', clk1', h0, h1, ↓reduceIte]; exact h
      have hClkOk : kr.sk.tags0[p0]'hp = .readClk → clk = if p0 = kr.sk.idxClk0 then clk0' else
        clk1' := by
        intro hrc
        rcases kr.sk.hNoOtherClk0 p0 hp hrc with rfl | rfl
        · simp [clk0']
        · have hne : kr.sk.idxClk1 ≠ kr.sk.idxClk0 := by have := kr.sk.hClkLt0; omega
          simp [clk1', hne]
      have ⟨hBlk, hUnblk⟩ := kahn_step_comm hmRe 0 clk c0Img 0 rfl
        ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rfl rfl hp hEvSp hSt hClkOk
      by_cases hEn0 : kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2
        (kr.sk.tags0[p0]'hp)
      · obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hUnblk hEn0
        refine ⟨clk0', clk1', p0 + 1, p1, p2,
          ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep0 p0 p1 p2 hm.2.2.2.1 hp hEn0,
           by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc0',
           by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
              exact hc1Re,
           by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
              exact hc2Re,
           by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
           hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩, by omega, Nat.le_refl _, Nat.le_refl _⟩
      · rw [hBlk hEn0]
        exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · have hTrap := (core0At_info hm.2.2.2.2.1 hBnd.1).1 (by omega)
      rw [stepSystem_coreStep_trapped_eq bio 0 clk hTrap]
      exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · by_cases hp : p1 < kr.sk.tags1.length
    · obtain ⟨_, ev, c1', im1', hEvSp, hSt, hc1'⟩ := (core1At_info hm.2.2.2.2.2.1).2 hp clk1
      have ⟨hBlk, hUnblk⟩ := kahn_step_comm hm 1 clk c1Img 1 rfl
        ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
        rfl rfl hp hEvSp hSt
        (fun hrc => absurd hrc (kr.sk.hNoClk1 p1 hp))
      by_cases hEn1 : kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2
        (kr.sk.tags1[p1]'hp)
      · obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hUnblk hEn1
        refine ⟨clk0, clk1, p0, p1 + 1, p2,
          ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep1 p0 p1 p2 hm.2.2.2.1 hp hEn1,
           by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
              exact hm.2.2.2.2.1,
           by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc1',
           by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
              exact hm.2.2.2.2.2.2.1,
           by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
           hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩, Nat.le_refl _, by omega, Nat.le_refl _⟩
      · rw [hBlk hEn1]
        exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · have hPk := ((core1At_info hm.2.2.2.2.2.1).1 (by omega)).1.2.2 bio.shared clk rfl |>.2
      have hNoOp : (stepSystem bio (.coreStep 1 clk)).1 = bio := by
        simp [stepSystem, hen, hPk, vec4_set_get_same]
      rw [hNoOp]; exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · by_cases hp : p2 < kr.sk.tags2.length
    · obtain ⟨_, ev, c2', im2', hEvSp, hSt, hc2'⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hp clk1
      have ⟨hBlk, hUnblk⟩ := kahn_step_comm hm 2 clk c2Img 2 rfl
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
        rfl rfl hp hEvSp hSt
        (fun hrc => absurd hrc (kr.sk.hNoClk2 p2 hp))
      by_cases hEn2 : kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2
        (kr.sk.tags2[p2]'hp)
      · obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hUnblk hEn2
        refine ⟨clk0, clk1, p0, p1, p2 + 1,
          ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep2 p0 p1 p2 hm.2.2.2.1 hp hEn2,
           by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
              exact hm.2.2.2.2.1,
           by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
              exact hm.2.2.2.2.2.1,
           by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc2',
           by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
           hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩, Nat.le_refl _, Nat.le_refl _, by omega⟩
      · rw [hBlk hEn2]
        exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · have hPk := ((core2At_info hm.2.2.2.2.2.2.1).1 (by omega)).1.2.2 bio.shared clk rfl |>.2
      have hNoOp : (stepSystem bio (.coreStep 2 clk)).1 = bio := by
        simp [stepSystem, hen, hPk, vec4_set_get_same]
      rw [hNoOp]; exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- Exact static PC of core `cid` at progress `(p0, p1, p2)` (for `cid = 3`, stays at `c3Pc`). -/
private def staticPcAt (sk : StaticKahn3) (c3Pc : BitVec 32) (cid : CoreId) (p0 p1 p2 : Nat) :
    BitVec 32 :=
  match cid.val with
  | 0 => sk.pcs0.getD p0 0x0ef8#32
  | 1 => sk.pcs1.getD p1 0x0f58#32
  | 2 => sk.pcs2.getD p2 0x0e24#32
  | _ => c3Pc

private theorem kahnMatches_pc_eq {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (hp0 : p0 < kr.sk.tags0.length ∨ (bio.cores.get 0).pc = 0x0ef8#32)
    (cid : CoreId) :
    (bio.cores.get cid).pc = staticPcAt kr.sk (bio0.cores.get 3).pc cid p0 p1 p2 := by
  have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
  rcases cid with ⟨_ | _ | _ | _ | _, hn⟩
  · simp only [staticPcAt]
    by_cases hlt : p0 < kr.sk.tags0.length
    · have hlt' : p0 < kr.sk.pcs0.length := kr.sk.hLen0 ▸ hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact ((core0At_info hm.2.2.2.2.1 hBnd.1).2 hlt 0#30).1
    · rcases hp0 with h | hpc0
      · exact absurd h hlt
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [kr.sk.hLen0]; omega),
            Option.getD_none]; exact hpc0
  · simp only [staticPcAt]
    by_cases hlt : p1 < kr.sk.tags1.length
    · have hlt' : p1 < kr.sk.pcs1.length := kr.sk.hLen1 ▸ hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact ((core1At_info hm.2.2.2.2.2.1).2 hlt clk1).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [kr.sk.hLen1]; omega),
          Option.getD_none]
      exact ((core1At_info hm.2.2.2.2.2.1).1 (by omega)).2
  · simp only [staticPcAt]
    by_cases hlt : p2 < kr.sk.tags2.length
    · have hlt' : p2 < kr.sk.pcs2.length := kr.sk.hLen2 ▸ hlt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact ((core2At_info hm.2.2.2.2.2.2.1).2 hlt clk1).1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [kr.sk.hLen2]; omega),
          Option.getD_none]
      exact ((core2At_info hm.2.2.2.2.2.2.1).1 (by omega)).2
  · simpa [staticPcAt] using congrArg BioCoreState.pc hm.2.2.2.2.2.2.2.1
  · omega

/-- Static PC trace along a `StaticWave` schedule (completely independent of secret `inp`!). -/
private def staticWavePcTrace (sk : StaticKahn3) (c3Pc : BitVec 32) (cid : CoreId) :
    List (Fin 3) → Nat → Nat → Nat → List (BitVec 32)
  | [], p0, p1, p2 => [staticPcAt sk c3Pc cid p0 p1 p2]
  | c :: rest, p0, p1, p2 =>
    staticPcAt sk c3Pc cid p0 p1 p2 ::
      match c.val with
      | 0 => staticWavePcTrace sk c3Pc cid rest (p0 + 1) p1 p2
      | 1 => staticWavePcTrace sk c3Pc cid rest p0 (p1 + 1) p2
      | _ => staticWavePcTrace sk c3Pc cid rest p0 p1 (p2 + 1)

private def fin3ToCoreId (c : Fin 3) : CoreId :=
  match c.val with
  | 0 => 0
  | 1 => 1
  | _ => 2

private def waveBioEvents (sched : List (Fin 3)) : List BioEvent :=
  sched.map fun c => .coreStep (fin3ToCoreId c) 0#30

private theorem waveBioEvents_cons (c : Fin 3) (rest : List (Fin 3)) :
    waveBioEvents (c :: rest) = .coreStep (fin3ToCoreId c) 0#30 :: waveBioEvents rest := rfl

private theorem staticWave_exec {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {w : List (Fin 3)} {s0 s1 : Nat × Nat × Nat}
    (hw : StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w s0 s1)
    {bio : BioSystem} (hm : KahnMatches kr inp bio0 0#30 0#30 s0.1 s0.2.1 s0.2.2 bio)
    (hEndPc : s1.1 = kr.sk.tags0.length →
      ∀ bioEnd, KahnMatches kr inp bio0 0#30 0#30 s1.1 s1.2.1 s1.2.2 bioEnd →
        (bioEnd.cores.get 0).pc = 0x0ef8#32) :
    KahnMatches kr inp bio0 0#30 0#30 s1.1 s1.2.1 s1.2.2 (runTrace bio (waveBioEvents w)) ∧
    ∀ cid : CoreId,
      corePcTrace cid bio (waveBioEvents w) =
        staticWavePcTrace kr.sk (bio0.cores.get 3).pc cid w s0.1 s0.2.1 s0.2.2 := by
  induction hw generalizing bio with
  | nil s =>
    refine ⟨hm, fun cid => ?_⟩
    simp only [waveBioEvents, List.map_nil, corePcTrace, staticWavePcTrace]
    have hBnd := kr.sk.hBounds s.1 s.2.1 s.2.2 hm.2.2.2.1
    by_cases hlt : s.1 < kr.sk.tags0.length
    · rw [kahnMatches_pc_eq hm (Or.inl hlt) cid]
    · rw [kahnMatches_pc_eq hm (Or.inr (hEndPc (by omega) bio hm)) cid]
  | step0 hp hen hrest ih =>
    rename_i p0 p1 p2 sEnd rest
    have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
    obtain ⟨_, ev, c0', im0', hEvSp, hSt, hc0'⟩ := (core0At_info hm.2.2.2.2.1 hBnd.1).2 hp 0#30
    simp only [ite_self] at hEvSp hc0'
    have hClkOk : kr.sk.tags0[p0]'hp = .readClk → (0#30 : BitVec 30) =
        if p0 = kr.sk.idxClk0 then 0#30 else 0#30 := by intro _; simp
    have hStep0 := (kahn_step_comm hm 0 0#30 c0Img 0 rfl
      ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      rfl rfl hp hEvSp hSt hClkOk).2 hen
    obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hStep0
    have hm1 : KahnMatches kr inp bio0 0#30 0#30 (p0 + 1) p1 p2
        (stepSystem bio (.coreStep 0 0#30)).1 :=
      ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep0 p0 p1 p2 hm.2.2.2.1 hp hen,
       by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc0',
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.2.1,
       by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
       hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩
    obtain ⟨hFin, hPcs⟩ := ih hm1 hEndPc
    refine ⟨hFin, fun cid => ?_⟩
    simp only [waveBioEvents_cons, corePcTrace, staticWavePcTrace, Fin.val_zero,
      show fin3ToCoreId 0 = 0 from rfl]
    rw [kahnMatches_pc_eq hm (Or.inl hp) cid, hPcs cid]
  | step1 hp hen hrest ih =>
    rename_i p0 p1 p2 sEnd rest
    obtain ⟨_, ev, c1', im1', hEvSp, hSt, hc1'⟩ := (core1At_info hm.2.2.2.2.2.1).2 hp 0#30
    have hStep1 := (kahn_step_comm hm 1 0#30 c1Img 1 rfl
      ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
      rfl rfl hp hEvSp hSt
      (fun hrc => absurd hrc (kr.sk.hNoClk1 p1 hp))).2 hen
    obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hStep1
    have hm1 : KahnMatches kr inp bio0 0#30 0#30 p0 (p1 + 1) p2
        (stepSystem bio (.coreStep 1 0#30)).1 :=
      ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep1 p0 p1 p2 hm.2.2.2.1 hp hen,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc1',
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.2.1,
       by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
       hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩
    obtain ⟨hFin, hPcs⟩ := ih hm1 hEndPc
    refine ⟨hFin, fun cid => ?_⟩
    simp only [waveBioEvents_cons, corePcTrace, staticWavePcTrace, Fin.val_one,
      show fin3ToCoreId 1 = 1 from rfl]
    have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
    by_cases hlt0 : p0 < kr.sk.tags0.length
    · rw [kahnMatches_pc_eq hm (Or.inl hlt0) cid, hPcs cid]
    · have h0End : p0 = kr.sk.tags0.length := by omega
      have hPc0 : (bio.cores.get 0).pc = 0x0ef8#32 := by
        have hEnd0 : sEnd.1 = kr.sk.tags0.length := by
          have := kr.sk.hBounds sEnd.1 sEnd.2.1 sEnd.2.2 hFin.2.2.2.1
          -- wait: p0 only increases along StaticWave, so if p0 = N0, sEnd.1 = N0!
          have hMono : ∀ {w' a b}, StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w' a b → a.1 ≤
            b.1 := by
            intro w' a b h; induction h <;> omega
          have := hMono hrest; omega
        -- Actually if p0 = N0, bio.cores.get 0 = cEnd whose pc = 0x0ef8#32!
        have hTr := (core0At_info hm.2.2.2.2.1 hBnd.1).1 h0End
        -- We can also get c0.pc = 0x0ef8#32 from hEndPc if we prove c0 unchanged when p0 = N0!
        have hRun0 : ((runTrace bio (waveBioEvents (1 :: rest))).cores.get 0).pc =
          (bio.cores.get 0).pc := by
          have hSt : ∀ {w' a b} (hw' : StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w' a b)
              (s : BioSystem), (s.cores.get 0).trapped = true →
              ((runTrace s (waveBioEvents w')).cores.get 0).pc = (s.cores.get 0).pc := by
            intro w' a b hw' s htr
            induction hw' generalizing s with
            | nil _ => rfl
            | step0 _ _ _ ih0 =>
              simp only [waveBioEvents_cons, runTrace, List.foldl_cons,
                show fin3ToCoreId 0 = 0 from rfl]
              rw [stepSystem_coreStep_trapped_eq s 0 0#30 htr]; exact ih0 s htr
            | step1 _ _ _ ih1 =>
              simp only [waveBioEvents_cons, runTrace, List.foldl_cons,
                show fin3ToCoreId 1 = 1 from rfl]
              have h1 : ((stepSystem s (.coreStep 1 0#30)).1.cores.get 0) = s.cores.get 0 := by
                unfold stepSystem; cases hEn : s.coreEnabled.get 1
                · simp [hEn]
                · simp [hEn, Vec4.get_set_of_ne]
              exact (ih1 _ (by rw [h1]; exact htr)).trans (congrArg BioCoreState.pc h1)
            | step2 _ _ _ ih2 =>
              simp only [waveBioEvents_cons, runTrace, List.foldl_cons,
                show fin3ToCoreId 2 = 2 from rfl]
              have h2 : ((stepSystem s (.coreStep 2 0#30)).1.cores.get 0) = s.cores.get 0 := by
                unfold stepSystem; cases hEn : s.coreEnabled.get 2
                · simp [hEn]
                · simp [hEn, Vec4.get_set_of_ne]
              exact (ih2 _ (by rw [h2]; exact htr)).trans (congrArg BioCoreState.pc h2)
          exact hSt (.step1 hp hen hrest) bio hTr
        rw [← hRun0]; exact hEndPc hEnd0 _ hFin
      rw [kahnMatches_pc_eq hm (Or.inr hPc0) cid, hPcs cid]
  | step2 hp hen hrest ih =>
    rename_i p0 p1 p2 sEnd rest
    obtain ⟨_, ev, c2', im2', hEvSp, hSt, hc2'⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hp 0#30
    have hStep2 := (kahn_step_comm hm 2 0#30 c2Img 2 rfl
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
      rfl rfl hp hEvSp hSt
      (fun hrc => absurd hrc (kr.sk.hNoClk2 p2 hp))).2 hen
    obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hStep2
    have hm1 : KahnMatches kr inp bio0 0#30 0#30 p0 p1 (p2 + 1)
        (stepSystem bio (.coreStep 2 0#30)).1 :=
      ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep2 p0 p1 p2 hm.2.2.2.1 hp hen,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc2',
       by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
       hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩
    obtain ⟨hFin, hPcs⟩ := ih hm1 hEndPc
    refine ⟨hFin, fun cid => ?_⟩
    simp only [waveBioEvents_cons, corePcTrace, staticWavePcTrace, Fin.val_two,
      show fin3ToCoreId 2 = 2 from rfl]
    have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
    by_cases hlt0 : p0 < kr.sk.tags0.length
    · rw [kahnMatches_pc_eq hm (Or.inl hlt0) cid, hPcs cid]
    · have h0End : p0 = kr.sk.tags0.length := by omega
      have hPc0 : (bio.cores.get 0).pc = 0x0ef8#32 := by
        have hEnd0 : sEnd.1 = kr.sk.tags0.length := by
          have := kr.sk.hBounds sEnd.1 sEnd.2.1 sEnd.2.2 hFin.2.2.2.1
          have hMono : ∀ {w' a b}, StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w' a b → a.1 ≤
            b.1 := by
            intro w' a b h; induction h <;> omega
          have := hMono hrest; omega
        have hTr := (core0At_info hm.2.2.2.2.1 hBnd.1).1 h0End
        have hRun0 : ((runTrace bio (waveBioEvents (2 :: rest))).cores.get 0).pc =
          (bio.cores.get 0).pc := by
          have hSt : ∀ {w' a b} (hw' : StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w' a b)
              (s : BioSystem), (s.cores.get 0).trapped = true →
              ((runTrace s (waveBioEvents w')).cores.get 0).pc = (s.cores.get 0).pc := by
            intro w' a b hw' s htr
            induction hw' generalizing s with
            | nil _ => rfl
            | step0 _ _ _ ih0 =>
              simp only [waveBioEvents_cons, runTrace, List.foldl_cons,
                show fin3ToCoreId 0 = 0 from rfl]
              rw [stepSystem_coreStep_trapped_eq s 0 0#30 htr]; exact ih0 s htr
            | step1 _ _ _ ih1 =>
              simp only [waveBioEvents_cons, runTrace, List.foldl_cons,
                show fin3ToCoreId 1 = 1 from rfl]
              have h1 : ((stepSystem s (.coreStep 1 0#30)).1.cores.get 0) = s.cores.get 0 := by
                unfold stepSystem; cases hEn : s.coreEnabled.get 1
                · simp [hEn]
                · simp [hEn, Vec4.get_set_of_ne]
              exact (ih1 _ (by rw [h1]; exact htr)).trans (congrArg BioCoreState.pc h1)
            | step2 _ _ _ ih2 =>
              simp only [waveBioEvents_cons, runTrace, List.foldl_cons,
                show fin3ToCoreId 2 = 2 from rfl]
              have h2 : ((stepSystem s (.coreStep 2 0#30)).1.cores.get 0) = s.cores.get 0 := by
                unfold stepSystem; cases hEn : s.coreEnabled.get 2
                · simp [hEn]
                · simp [hEn, Vec4.get_set_of_ne]
              exact (ih2 _ (by rw [h2]; exact htr)).trans (congrArg BioCoreState.pc h2)
          exact hSt (.step2 hp hen hrest) bio hTr
        rw [← hRun0]; exact hEndPc hEnd0 _ hFin
      rw [kahnMatches_pc_eq hm (Or.inr hPc0) cid, hPcs cid]

private theorem core0At_end_pc {kr : KahnRun3} {inp : List (BitVec 32) × List (BitVec 32)}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {c0 : BioCoreState} {im0 : Imem}
    (hc0 : Core0At kr inp bio0 clk0 clk1 kr.sk.tags0.length c0 im0)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) : c0.pc = 0x0ef8#32 := by
  have hPos := kr.sk.hPos0
  have hPrev : kr.sk.tags0.length - 1 < kr.sk.tags0.length := by omega
  rcases hc0 with ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
    hPreL, _, hMidL, _, hPostE, _, _, hTm0, _, _, hPost0⟩
  have hClkLt0 := kr.sk.hClkLt0; have hClkLt1 := kr.sk.hClkLt1
  have hTotLen : evsPre.length + evsMid.length + evsPost.length = kr.sk.tags0.length := by
    have h := hTm0.1; simp only [List.length_append] at h; omega
  obtain ⟨_, hDrop⟩ := hPost0 (by omega)
  have hNil : evsPost.drop (kr.sk.tags0.length - kr.sk.idxClk1) = [] := by
    rw [List.drop_eq_nil_iff]; omega
  rw [hNil] at hDrop
  rcases coreExec_nil_eq hDrop with ⟨rfl, rfl⟩
  have hPostPos : 0 < evsPost.length := by omega
  obtain ⟨cPrev, imPrev, _, hLast⟩ := hPostE.atStep (evsPost.length - 1) (by omega)
  have hDrop1 : evsPost.drop (evsPost.length - 1) = [evsPost[evsPost.length - 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_iff.mpr (by omega)]
  rw [hDrop1] at hLast
  have hStep := hLast.single_inv
  have hPcPrev : cPrev.pc = (evsPost[evsPost.length - 1]'(by omega)).1 := hLast.first_pc
  have hEvEq : (evsPre ++ evsMid ++ evsPost)[kr.sk.tags0.length - 1]'(hTm0.1 ▸ hPrev) =
      evsPost[evsPost.length - 1]'(by omega) := by
    rw [List.getElem_append_right (by simp [List.length_append]; omega)]
    congr 1; simp [List.length_append]; omega
  have hm : EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 0 (kr.sk.tags0.length -
    1)
      (kr.sk.pcs0[kr.sk.tags0.length - 1]'(kr.sk.hLen0 ▸ hPrev))
      (kr.sk.tags0[kr.sk.tags0.length - 1]'hPrev) (evsPost[evsPost.length - 1]'(by omega)) :=
    hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hPrev
  have hTagHalt : kr.sk.tags0[kr.sk.tags0.length - 1]'hPrev = .halt :=
    (kr.sk.hHalt0 (kr.sk.tags0.length - 1) hPrev).mpr (by omega)
  rw [hTagHalt] at hm
  simp only [List.get_eq_getElem] at hStep
  rcases hLastPair : evsPost[evsPost.length - 1]'(by omega) with ⟨pcLast, evLast⟩
  rw [hLastPair] at hm hPcPrev hStep
  cases evLast with
  | halt =>
    let shTest : BioSharedState :=
      { BioSystem.init.shared with imems := BioSystem.init.shared.imems.set 0 imPrev }
    have hst := hStep.2.2.2.2.2.2.2 shTest 0#30 (by simp [shTest, Vec4.get_set_same])
    have hpc0 : cPrev.pc = 0x0ef8#32 := (hPcPrev.trans hm.1).trans hLastPc
    have hTr : cPrev.trapped = false := hStep.2.2.1
    have hPw : cPrev.pendingWb = none := hStep.2.2.2.1
    unfold stepCore at hst
    simp only [hTr, Bool.false_eq_true, ↓reduceIte, hPw] at hst
    split at hst
    · cases hst; exact hpc0
    · split at hst
      · cases hst
      · split at hst
        · cases hst; exact hpc0
        · split at hst
          · split at hst
            · have h3 := congrArg (fun t => t.2.2) hst; cases h3
            · split at hst <;> (have h3 := congrArg (fun t => t.2.2) hst; cases h3)
          · have h3 := congrArg (fun t => t.2.2) hst; cases h3
  | _ => exact hm.2.elim

public section

/-- Lower any `KahnRun3` (whose final C0 instruction is at `0x0ef8#32`) into a complete
zero-Kraken-TCB `MultiCoreExecSpec` for `.x25519_3bio` (`mask = 7#4`). -/
def KahnRun3.toMultiCoreSpec (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) :
    MultiCoreExecSpec (List (BitVec 32) × List (BitVec 32)) 7#4
      (TargetImemsLoaded .x25519_3bio) (fun inp => inp.1.length = 8 ∧ inp.2.length = 8)
      feedX25519Inputs (fun inp => x25519SpecWords inp.1 inp.2) where
  KInv := kr.Inv
  KDone := KahnDone3
  inv_viewEq := fun _ _ _ hv ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩ =>
    ⟨bio0, clk0, clk1, p0, p1, p2, kahnMatches_viewEq hv hm⟩
  done_viewEq := fun _ _ hv hd => by simpa [KahnDone3, ← hv.1] using hd
  no_quantum := fun _ _ ⟨_, _, _, _, _, _, hm⟩ cid hen => kahnMatches_no_quantum hm cid hen
  init_ok := fun _ bio0 ⟨h1, h2⟩ hR => ⟨bio0, 0#30, 0#30, 0, 0, 0, kahnMatches_init kr h1 h2 hR⟩
  coreStep_preserves := fun _ _ cid clk ⟨bio0, _, _, _, _, _, hm⟩ hen =>
    let ⟨c0', c1', q0, q1, q2, hm', _, _, _⟩ := kahnMatches_coreStep hm cid clk hen
    ⟨bio0, c0', c1', q0, q1, q2, hm'⟩
  imem_preserved := fun _ _ ⟨_, _, _, _, _, _, hm⟩ => hm.2.2.2.2.2.2.2.2.2.1
  no_pre_done_traps := fun _ bio ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩ hNotDone cid => by
    have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
    rcases cid with ⟨_ | _ | _ | _ | _, hn⟩
    · exact Bool.eq_false_iff.mpr hNotDone
    · by_cases hp : p1 < kr.sk.tags1.length
      · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core1At_info hm.2.2.2.2.2.1).2 hp clk1
        exact hSt.2.2.1
      · exact ((core1At_info hm.2.2.2.2.2.1).1 (by omega)).1.1
    · by_cases hp : p2 < kr.sk.tags2.length
      · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hp clk1
        exact hSt.2.2.1
      · exact ((core2At_info hm.2.2.2.2.2.2.1).1 (by omega)).1.1
    · change (bio.cores.get 3).trapped = false
      rw [hm.2.2.2.2.2.2.2.1]; exact hm.2.2.1.2.2.1 3 mask7_3_false
    · omega
  done_coreStep_mono := fun _ bio cid clk ⟨_, _, _, _, _, _, hm⟩ hd hen => by
    have hMask : (7#4 : BitVec 4).getLsbD cid.val = true := by
      rw [← hm.2.2.1.1 cid, ← hm.2.2.2.2.2.2.2.2.1]; exact hen
    rcases mask7_ne3 hMask with rfl | rfl | rfl
    · simpa [stepSystem_coreStep_trapped_eq bio 0 clk hd] using hd
    · unfold KahnDone3 stepSystem; simp [hen, Vec4.get_set_of_ne]; exact hd
    · unfold KahnDone3 stepSystem; simp [hen, Vec4.get_set_of_ne]; exact hd
  done_exact_output := fun inp bio ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩ hd => by
    have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
    have hp0Eq : p0 = kr.sk.tags0.length := Classical.byContradiction fun hne => by
      have hlt : p0 < kr.sk.tags0.length := by omega
      obtain ⟨_, _, _, _, _, hSt, _⟩ := (core0At_info hm.2.2.2.2.1 hBnd.1).2 hlt 0#30
      have hnt := hSt.2.2.1
      simp [KahnDone3, hnt] at hd
    obtain ⟨⟨hF2Pop, hF2Push⟩, ⟨hF3Pop, hF3Push⟩⟩ := kr.sk.hDoneFifos p0 p1 p2 hm.2.2.2.1 hp0Eq
    refine ⟨?_, x25519SpecWords_length inp.1 inp.2, ?_⟩
    · change (bio.shared.fifos.get 2).entries = x25519SpecWords inp.1 inp.2
      rw [hm.2.2.2.2.2.2.2.2.2.2.1 2]
      dsimp only [StaticKahn3.totPop, StaticKahn3.totPush]
      rw [hF2Pop, hF2Push, kr.hStreamOut inp bio0 clk0 clk1 hm.1 hm.2.1 hm.2.2.1]
    · change (bio.shared.fifos.get 3).entries.length = 1
      rw [hm.2.2.2.2.2.2.2.2.2.2.1 3, streamSlice_length]
      dsimp only [StaticKahn3.totPop, StaticKahn3.totPush]
      rw [hF3Pop, hF3Push]; omega
  waveEvs := waveBioEvents kr.sk.waveSched
  wave_only_coreStep := fun _ h => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
    exact ⟨fin3ToCoreId c, 0#30, rfl⟩
  wave_reaches_done := fun inp bio0 ⟨h1, h2⟩ hR => by
    have hm0 := kahnMatches_init kr h1 h2 hR
    have hRun := (staticWave_exec kr.sk.hWaveEnd hm0 fun _ bioEnd hmEnd =>
      core0At_end_pc hmEnd.2.2.2.2.1 hLastPc).1
    exact (core0At_info hRun.2.2.2.2.1 (Nat.le_refl _)).1 rfl
  wave_pc_ct := fun inp₁ inp₂ bio0 ⟨h1a, h2a⟩ ⟨h1b, h2b⟩ hR cid => by
    have h1 :=
      (staticWave_exec kr.sk.hWaveEnd (kahnMatches_init kr h1a h2a hR) fun _ bioEnd hmEnd =>
      core0At_end_pc hmEnd.2.2.2.2.1 hLastPc).2 cid
    have h2 :=
      (staticWave_exec kr.sk.hWaveEnd (kahnMatches_init kr h1b h2b hR) fun _ bioEnd hmEnd =>
      core0At_end_pc hmEnd.2.2.2.2.1 hLastPc).2 cid
    exact h1.trans h2.symm

/-- Construct the complete zero-Kraken-TCB `BioSystemX25519Contract .x25519_3bio` from
`KahnRun3`. -/
def KahnRun3.toContract (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) : BioSystemX25519Contract .x25519_3bio :=
  mkMultiCoreBioContract (kr.toMultiCoreSpec hLastPc)

theorem KahnRun3.toMultiCoreSpec_KDone (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) :
    (kr.toMultiCoreSpec hLastPc).KDone = KahnDone3 := by
  rfl

theorem KahnRun3.toContract_Done (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) :
    (kr.toContract hLastPc).Done = KahnDone3 := by
  rfl

/-- Pure classical least-witness finder on `Nat` (zero external dependencies). -/
private noncomputable def leastNatAux (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    letI := Classical.propDecidable
    if P (leastNatAux P n) then leastNatAux P n else n + 1

private theorem leastNatAux_le (P : Nat → Prop) (n : Nat) : leastNatAux P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold leastNatAux
    split <;> omega

private theorem leastNatAux_spec_le (P : Nat → Prop) :
    ∀ n m, m ≤ n → P m → P (leastNatAux P n)
  | 0, m, hm, hPm => by
    have : m = 0 := by omega
    subst this; exact hPm
  | n + 1, m, hm, hPm => by
    unfold leastNatAux
    split
    · assumption
    · rename_i hNot
      by_cases hle : m ≤ n
      · exact absurd (leastNatAux_spec_le P n m hle hPm) hNot
      · have : m = n + 1 := by omega
        subst this; exact hPm

private theorem leastNatAux_min (P : Nat → Prop) :
    ∀ n m, m ≤ n → P m → leastNatAux P n ≤ m
  | 0, m, hm, _ => by simp [leastNatAux]
  | n + 1, m, hm, hPm => by
    unfold leastNatAux
    by_cases hlt : m ≤ n
    · have hSat := leastNatAux_spec_le P n m hlt hPm
      simp only [hSat, ↓reduceIte]
      exact leastNatAux_min P n m hlt hPm
    · split
      · have := leastNatAux_le P n; omega
      · omega

private noncomputable def leastNat (P : Nat → Prop) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ n, P n then leastNatAux P (Classical.choose h) else 0

private theorem leastNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (leastNat P) := by
  unfold leastNat; simp only [h, ↓reduceDIte]
  exact leastNatAux_spec_le P _ _ (Nat.le_refl _) (Classical.choose_spec h)

private theorem leastNat_min {P : Nat → Prop} {m : Nat} (hm : P m) : leastNat P ≤ m := by
  have h : ∃ n, P n := ⟨m, hm⟩
  unfold leastNat; simp only [h, ↓reduceDIte]
  by_cases hle : m ≤ Classical.choose h
  · exact leastNatAux_min P _ m hle hm
  · exact Nat.le_trans (leastNatAux_le P _) (by omega)

/-- Predicate: `r` is a valid remaining-step count for `bio` under `kr`. -/
private def KahnRankPred (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32))
    (bio : BioSystem) (r : Nat) : Prop :=
  ∃ bio0 clk0 clk1 p0 p1 p2,
    KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio ∧
    r = (kr.sk.tags0.length - p0) + (kr.sk.tags1.length - p1) + (kr.sk.tags2.length - p2)

/-- `BioCryptoViewEq`-invariant remaining-step rank for `LiveRank` fair termination. -/
noncomputable def KahnRun3.rank (kr : KahnRun3) (inp : List (BitVec 32) × List (BitVec 32))
    (bio : BioSystem) : Nat :=
  leastNat (KahnRankPred kr inp bio)

/-- **Fair Termination (`LiveRank`) for `KahnRun3`:**
Under weak fairness on rank-decreasing steps, every infinite `IsCryptoEnvBioEvent` trace reaches
`KahnDone3` with exact 8-word `x25519SpecWords` in `FIFO2` and 1-word cycle count in `FIFO3`. -/
theorem KahnRun3.fair_terminates (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32)
    {inp : List (BitVec 32) × List (BitVec 32)} {bio0 : BioSystem}
    (hInp : inp.1.length = 8 ∧ inp.2.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : WeakFairOn (fun i => 0 < kr.rank inp (tr i))
      (fun i => kr.rank inp (tr (i + 1)) < kr.rank inp (tr i))) :
    LeadsTo (fun _ => True)
      (fun i => KahnDone3 (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords inp.1 inp.2 ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  refine multiCore_fair_terminates (kr.toMultiCoreSpec hLastPc) hInp hReady (kr.rank inp)
    (fun s₁ s₂ hv => by
      have hEq : KahnRankPred kr inp s₁ = KahnRankPred kr inp s₂ := by
        funext r; exact propext
          ⟨fun ⟨b0, c0, c1, p0, p1, p2, hm, hr⟩ =>
            ⟨b0, c0, c1, p0, p1, p2, kahnMatches_viewEq hv hm, hr⟩,
           fun ⟨b0, c0, c1, p0, p1, p2, hm, hr⟩ =>
            ⟨b0, c0, c1, p0, p1, p2, kahnMatches_viewEq hv.symm hm, hr⟩⟩
      simp [KahnRun3.rank, hEq])
    (fun bio cid clk hInv hen => by
      rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
      have h1 : ∃ r, KahnRankPred kr inp bio r := ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
      obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ := leastNat_spec h1
      obtain ⟨c0'', c1'', r0, r1, r2, hm'', hle0, hle1, hle2⟩ :=
        kahnMatches_coreStep hm' cid clk hen
      have hLe : leastNat (KahnRankPred kr inp (stepSystem bio (.coreStep cid clk)).1) ≤
          (kr.sk.tags0.length - r0) + (kr.sk.tags1.length - r1) + (kr.sk.tags2.length - r2) :=
        leastNat_min ⟨b0', c0'', c1'', r0, r1, r2, hm'', rfl⟩
      change leastNat _ ≤ leastNat _
      omega)
    (fun bio hInv hz => by
      rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
      have h1 : ∃ r, KahnRankPred kr inp bio r := ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
      obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ := leastNat_spec h1
      have hBnd := kr.sk.hBounds q0 q1 q2 hm'.2.2.2.1
      change leastNat _ = 0 at hz
      have hq0 : q0 = kr.sk.tags0.length := by omega
      exact (core0At_info hm'.2.2.2.2.1 hBnd.1).1 hq0)
    tr evs h0 hEv hStep hFair

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
