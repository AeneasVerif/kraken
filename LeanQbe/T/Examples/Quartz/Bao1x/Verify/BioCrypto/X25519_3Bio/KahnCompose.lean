/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Common
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.MultiCoreKahn
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency.LiveRank

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open Kraken (WeakFairOn LeadsTo)
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Static Communication Tags & Cumulative Channel Accounting -/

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

def bitMask24 (b : Fin 3) : BitVec 24 :=
  match b.val with
  | 0 => 1#24
  | 1 => 2#24
  | _ => 4#24

def bitMask32 (b : Fin 3) : W32 :=
  (bitMask24 b).zeroExtend 32

def countPush (ts : List CommTag) (fid : FifoId) (p : Nat) : Nat :=
  (ts.take p).count (.push fid)

def countPop (ts : List CommTag) (fid : FifoId) (p : Nat) : Nat :=
  (ts.take p).count (.pop fid)

def countSetEv (ts : List CommTag) (b : Fin 3) (p : Nat) : Nat :=
  (ts.take p).count (.setEv b)

def countClrEv (ts : List CommTag) (b : Fin 3) (p : Nat) : Nat :=
  (ts.take p).count (.clrEv b)

def x25519InitFifoLen (fid : FifoId) : Nat :=
  match fid.val with
  | 0 | 1 => 8
  | _ => 0

def streamSlice (stream : Nat → W32) (lo hi : Nat) : List W32 :=
  List.ofFn fun i : Fin (hi - lo) => stream (lo + i.val)

theorem streamSlice_length (stream : Nat → W32) (lo hi : Nat) :
    (streamSlice stream lo hi).length = hi - lo := by
  simp [streamSlice]

theorem streamSlice_empty (stream : Nat → W32) {lo hi : Nat} (h : hi ≤ lo) :
    streamSlice stream lo hi = [] := by
  simp [streamSlice, show hi - lo = 0 by omega]

theorem streamSlice_push (stream : Nat → W32) {lo hi : Nat} (hle : lo ≤ hi) :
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

theorem streamSlice_pop (stream : Nat → W32) {lo hi : Nat} (hlt : lo < hi) :
    streamSlice stream lo hi = stream lo :: streamSlice stream (lo + 1) hi := by
  apply List.ext_getElem
  · simp [streamSlice]; omega
  · intro i h1 h2
    cases i with
    | zero => simp [streamSlice]
    | succ k =>
      simp only [streamSlice, List.getElem_cons_succ, List.getElem_ofFn]
      congr 1
      omega

theorem streamSlice_congr {s₁ s₂ : Nat → W32} {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → s₁ i = s₂ i) :
    streamSlice s₁ lo hi = streamSlice s₂ lo hi := by
  apply List.ext_getElem (by simp [streamSlice])
  intro i h1 h2
  simp only [streamSlice, List.getElem_ofFn]
  exact h (lo + i) (by omega) (by simp [streamSlice] at h1; omega)

def packEvBits (b0 b1 b2 : Bool) : BitVec 24 :=
  (if b0 then 1#24 else 0#24) ||| (if b1 then 2#24 else 0#24) ||| (if b2 then 4#24 else 0#24)

theorem packEvBits_set (b0 b1 b2 : Bool) (b : Fin 3) :
    packEvBits b0 b1 b2 ||| bitMask24 b =
      match b.val with
      | 0 => packEvBits true b1 b2
      | 1 => packEvBits b0 true b2
      | _ => packEvBits b0 b1 true := by
  rcases b with ⟨_ | _ | _ | _, hn⟩ <;>
    first | omega | (cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24])

theorem packEvBits_clr (b0 b1 b2 : Bool) (b : Fin 3) :
    packEvBits b0 b1 b2 &&& ~~~(bitMask24 b) =
      match b.val with
      | 0 => packEvBits false b1 b2
      | 1 => packEvBits b0 false b2
      | _ => packEvBits b0 b1 false := by
  rcases b with ⟨_ | _ | _ | _, hn⟩ <;>
    first | omega | (cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask24])

theorem packEvBits_and_mask (b0 b1 b2 : Bool) (b : Fin 3) :
    ((bitMask32 b &&& (packEvBits b0 b1 b2).zeroExtend 32) == 0#32) =
      !(match b.val with | 0 => b0 | 1 => b1 | _ => b2) := by
  rcases b with ⟨_ | _ | _ | _, hn⟩ <;>
    first | omega | (cases b0 <;> cases b1 <;> cases b2 <;> simp [packEvBits, bitMask32, bitMask24])

private theorem count_take_succ (ts : List CommTag) (x : CommTag) {p : Nat} (hp : p < ts.length) :
    (ts.take (p + 1)).count x = (ts.take p).count x + if ts[p] == x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hp, List.count_append, List.count_singleton]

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

structure StaticKahn3 where
  tags0 : List CommTag
  tags1 : List CommTag
  tags2 : List CommTag
  pcs0 : List W32
  pcs1 : List W32
  pcs2 : List W32
  hLen0 : pcs0.length = tags0.length
  hLen1 : pcs1.length = tags1.length
  hLen2 : pcs2.length = tags2.length
  idxClk0 : Nat
  idxClk1 : Nat
  hClkLt0 : idxClk0 < idxClk1
  hClkLt1 : idxClk1 < tags0.length
  hClk0Tag : tags0[idxClk0]'(by omega) = .readClk
  hClk1Tag : tags0[idxClk1]'(by omega) = .readClk
  hNoOtherClk0 : ∀ i (hi : i < tags0.length), tags0[i]'hi = .readClk → i = idxClk0 ∨ i = idxClk1
  hNoClk1 : ∀ i (hi : i < tags1.length), tags1[i]'hi ≠ .readClk
  hNoClk2 : ∀ i (hi : i < tags2.length), tags2[i]'hi ≠ .readClk
  hPos0 : 0 < tags0.length
  hHalt0 : ∀ i (hi : i < tags0.length), tags0[i]'hi = .halt ↔ i + 1 = tags0.length
  hNoHalt1 : ∀ i (hi : i < tags1.length), tags1[i]'hi ≠ .halt
  hNoHalt2 : ∀ i (hi : i < tags2.length), tags2[i]'hi ≠ .halt
  pushIdx : Fin 3 → FifoId → Nat → Nat
  popIdx : Fin 3 → FifoId → Nat → Nat
  waitObs : Fin 3 → Nat → BitVec 24
  outF2Base : Nat
  lastF3Idx : Nat
  SInv : Nat → Nat → Nat → Prop
  hInit : SInv 0 0 0
  hBounds : ∀ p0 p1 p2, SInv p0 p1 p2 →
    p0 ≤ tags0.length ∧ p1 ≤ tags1.length ∧ p2 ≤ tags2.length
  hFifoBounds : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ f : FifoId,
    let w := x25519InitFifoLen f + countPush tags0 f p0 + countPush tags1 f p1 +
      countPush tags2 f p2
    let r := countPop tags0 f p0 + countPop tags1 f p1 + countPop tags2 f p2
    r ≤ w ∧ w ≤ r + bioFifoDepth
  hEvBounds : ∀ p0 p1 p2, SInv p0 p1 p2 → ∀ b : Fin 3,
    let s := countSetEv tags0 b p0 + countSetEv tags1 b p1 + countSetEv tags2 b p2
    let c := countClrEv tags0 b p0 + countClrEv tags1 b p1 + countClrEv tags2 b p2
    c ≤ s ∧ s ≤ c + 1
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
  hBeforeClk1 : ∀ p0 p1 p2, SInv p0 p1 p2 → p0 ≤ idxClk1 →
    x25519InitFifoLen 3 + countPush tags0 3 p0 + countPush tags1 3 p1 + countPush tags2 3 p2 ≤
      lastF3Idx
  hDoneFifos : ∀ p0 p1 p2, SInv p0 p1 p2 → p0 = tags0.length →
    (countPop tags0 2 p0 + countPop tags1 2 p1 + countPop tags2 2 p2 = outF2Base ∧
     x25519InitFifoLen 2 + countPush tags0 2 p0 + countPush tags1 2 p1 + countPush tags2 2 p2 =
       outF2Base + 8) ∧
    (countPop tags0 3 p0 + countPop tags1 3 p1 + countPop tags2 3 p2 = lastF3Idx ∧
     x25519InitFifoLen 3 + countPush tags0 3 p0 + countPush tags1 3 p1 + countPush tags2 3 p2 =
       lastF3Idx + 1)
  hStep0 : ∀ p0 p1 p2, SInv p0 p1 p2 → (hp : p0 < tags0.length) →
    kahnTagEnabled tags0 tags1 tags2 p0 p1 p2 (tags0[p0]'hp) → SInv (p0 + 1) p1 p2
  hStep1 : ∀ p0 p1 p2, SInv p0 p1 p2 → (hp : p1 < tags1.length) →
    kahnTagEnabled tags0 tags1 tags2 p0 p1 p2 (tags1[p1]'hp) → SInv p0 (p1 + 1) p2
  hStep2 : ∀ p0 p1 p2, SInv p0 p1 p2 → (hp : p2 < tags2.length) →
    kahnTagEnabled tags0 tags1 tags2 p0 p1 p2 (tags2[p2]'hp) → SInv p0 p1 (p2 + 1)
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

def EventMatchesSpec (sk : StaticKahn3) (stream : FifoId → Nat → W32)
    (clk0 clk1 : BitVec 30) (cid : Fin 3) (idx : Nat) (pcSpec : W32) (tag : CommTag)
    (entry : W32 × CommEvent) : Prop :=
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

def TraceMatchesSpec (sk : StaticKahn3) (stream : FifoId → Nat → W32)
    (clk0 clk1 : BitVec 30) (cid : Fin 3) (pcs : List W32) (tags : List CommTag)
    (evs : List (W32 × CommEvent)) : Prop :=
  evs.length = tags.length ∧
  ∀ (i : Nat) (hi : i < tags.length) (hp : i < pcs.length) (he : i < evs.length),
    EventMatchesSpec sk stream clk0 clk1 cid i (pcs[i]'hp) (tags[i]'hi) (evs[i]'he)

structure KahnRun3 where
  sk : StaticKahn3
  stream : List W32 × List W32 → BioSystem →
    BitVec 30 → BitVec 30 → FifoId → Nat → W32
  hStreamInit0 : ∀ inp bio0 clk0 clk1, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    streamSlice (stream inp bio0 clk0 clk1 0) 0 8 = inp.1
  hStreamInit1 : ∀ inp bio0 clk0 clk1, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    streamSlice (stream inp bio0 clk0 clk1 1) 0 8 = inp.2
  hStreamClk1Indep : ∀ inp bio0 clk0 clk1 clk1' (f : FifoId) (i : Nat),
    (f = 3 → i < sk.lastF3Idx) →
    stream inp bio0 clk0 clk1 f i = stream inp bio0 clk0 clk1' f i
  c1PreClk0Len : Nat
  c2PreClk0Len : Nat
  hAtClk0 : ∀ p1 p2, sk.SInv sk.idxClk0 p1 p2 →
    (∀ f : FifoId, sk.totPop f sk.idxClk0 p1 p2 = sk.totPush f sk.idxClk0 p1 p2) ∧
    p1 ≤ c1PreClk0Len ∧ p2 ≤ c2PreClk0Len
  hStreamOut : ∀ inp bio0 clk0 clk1, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    streamSlice (stream inp bio0 clk0 clk1 2) sk.outF2Base (sk.outF2Base + 8) =
      x25519SpecWords inp.1 inp.2
  core0_exec : ∀ inp bio0, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    ∃ (evsPre : List (W32 × CommEvent)) (cA : BioCoreState) (imA : Imem),
      evsPre.length = sk.idxClk0 ∧
      CoreExec c0Img 0 evsPre (bio0.cores.get 0) (bio0.shared.imems.get 0) cA imA ∧
      ∀ clk0 : BitVec 30,
        ∃ (evsMid : List (W32 × CommEvent)) (cB : BioCoreState) (imB : Imem),
          evsMid.length = sk.idxClk1 - sk.idxClk0 ∧
          CoreExec c0Img 0 evsMid cA imA cB imB ∧
          ∀ clk1 : BitVec 30,
            ∃ (evsPost : List (W32 × CommEvent)) (cEnd : BioCoreState) (imEnd : Imem),
              CoreExec c0Img 0 evsPost cB imB cEnd imEnd ∧
              c0Img.Loaded imEnd ∧ cEnd.trapped = true ∧
              TraceMatchesSpec sk (stream inp bio0 clk0 clk1) clk0 clk1 0 sk.pcs0 sk.tags0
                (evsPre ++ evsMid ++ evsPost)
  core1_exec : ∀ inp bio0, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    ∃ (evs1Pre : List (W32 × CommEvent)) (c1A : BioCoreState) (im1A : Imem),
      evs1Pre.length = c1PreClk0Len ∧
      CoreExec c1Img 1 evs1Pre (bio0.cores.get 1) (bio0.shared.imems.get 1) c1A im1A ∧
      ∀ clk0 : BitVec 30,
        ∃ (evs1Post : List (W32 × CommEvent)) (c1End : BioCoreState) (im1End : Imem),
          CoreExec c1Img 1 evs1Post c1A im1A c1End im1End ∧
          c1Img.Loaded im1End ∧ CorePark 1 c1End im1End ∧
          c1End.pc = 0x0f58#32 ∧
          ∀ clk1, TraceMatchesSpec sk (stream inp bio0 clk0 clk1) clk0 clk1 1 sk.pcs1 sk.tags1
            (evs1Pre ++ evs1Post)
  core2_exec : ∀ inp bio0, inp.1.length = 8 → inp.2.length = 8 →
    CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0 →
    ∃ (evs2Pre : List (W32 × CommEvent)) (c2A : BioCoreState) (im2A : Imem),
      evs2Pre.length = c2PreClk0Len ∧
      CoreExec c2Img 2 evs2Pre (bio0.cores.get 2) (bio0.shared.imems.get 2) c2A im2A ∧
      ∀ clk0 : BitVec 30,
        ∃ (evs2Post : List (W32 × CommEvent)) (c2End : BioCoreState) (im2End : Imem),
          CoreExec c2Img 2 evs2Post c2A im2A c2End im2End ∧
          c2Img.Loaded im2End ∧ CorePark 2 c2End im2End ∧
          c2End.pc = 0x0e24#32 ∧
          ∀ clk1, TraceMatchesSpec sk (stream inp bio0 clk0 clk1) clk0 clk1 2 sk.pcs2 sk.tags2
            (evs2Pre ++ evs2Post)

/-! ## 4. Soundness of `KahnRun3` → `MultiCoreExecSpec`, Contract & Fair Termination -/

def Core0At (kr : KahnRun3) (inp : List W32 × List W32) (bio0 : BioSystem)
    (clk0 clk1 : BitVec 30) (p0 : Nat) (c0 : BioCoreState) (im0 : Imem) : Prop :=
  ∃ (evsPre : List (W32 × CommEvent)) (cA : BioCoreState) (imA : Imem)
    (evsMid : List (W32 × CommEvent)) (cB : BioCoreState) (imB : Imem)
    (evsPost : List (W32 × CommEvent)) (cEnd : BioCoreState) (imEnd : Imem),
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
        ∃ (evsMid' : List (W32 × CommEvent)) (cB' : BioCoreState) (imB' : Imem),
          evsMid'.length = kr.sk.idxClk1 - kr.sk.idxClk0 ∧
          CoreExec c0Img 0 evsMid' cA imA cB' imB' ∧
          ∀ clk1' : BitVec 30,
            ∃ (evsPost' : List (W32 × CommEvent)) (cEnd' : BioCoreState) (imEnd' : Imem),
              CoreExec c0Img 0 evsPost' cB' imB' cEnd' imEnd' ∧
              c0Img.Loaded imEnd' ∧ cEnd'.trapped = true ∧
              TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1') clk0' clk1' 0 kr.sk.pcs0
                kr.sk.tags0
                (evsPre ++ evsMid' ++ evsPost')) ∧
    (kr.sk.idxClk0 < p0 → p0 ≤ kr.sk.idxClk1 →
      CoreExec c0Img 0 (evsMid.take (p0 - kr.sk.idxClk0)) cA imA c0 im0 ∧
      CoreExec c0Img 0 (evsMid.drop (p0 - kr.sk.idxClk0)) c0 im0 cB imB ∧
      ∀ clk1' : BitVec 30,
        ∃ (evsPost' : List (W32 × CommEvent)) (cEnd' : BioCoreState) (imEnd' : Imem),
          CoreExec c0Img 0 evsPost' cB imB cEnd' imEnd' ∧
          c0Img.Loaded imEnd' ∧ cEnd'.trapped = true ∧
          TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1') clk0 clk1' 0 kr.sk.pcs0 kr.sk.tags0
            (evsPre ++ evsMid ++ evsPost')) ∧
    (kr.sk.idxClk1 < p0 →
      CoreExec c0Img 0 (evsPost.take (p0 - kr.sk.idxClk1)) cB imB c0 im0 ∧
      CoreExec c0Img 0 (evsPost.drop (p0 - kr.sk.idxClk1)) c0 im0 cEnd imEnd)

def WorkerAt (kr : KahnRun3) (ci : CoreImg) (cid : CoreId) (cid3 : Fin 3)
    (pcs : List W32) (tags : List CommTag) (preLen : Nat) (parkPc : W32)
    (inp : List W32 × List W32) (bio0 : BioSystem) (clk0 : BitVec 30)
    (pw : Nat) (cw : BioCoreState) (imw : Imem) : Prop :=
  ∃ (evsPre : List (W32 × CommEvent)) (cA : BioCoreState) (imA : Imem)
    (evsPost : List (W32 × CommEvent)) (cEnd : BioCoreState) (imEnd : Imem),
    evsPre.length = preLen ∧
    CoreExec ci cid evsPre (bio0.cores.get cid) (bio0.shared.imems.get cid) cA imA ∧
    CoreExec ci cid evsPost cA imA cEnd imEnd ∧
    ci.Loaded imEnd ∧ CorePark cid cEnd imEnd ∧ cEnd.pc = parkPc ∧
    (∀ clk1,
      TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 cid3 pcs tags
        (evsPre ++ evsPost)) ∧
    (pw ≤ preLen →
      CoreExec ci cid (evsPre.take pw) (bio0.cores.get cid) (bio0.shared.imems.get cid) cw imw ∧
      CoreExec ci cid (evsPre.drop pw) cw imw cA imA ∧
      ∀ clk0' : BitVec 30,
        ∃ (evsPost' : List (W32 × CommEvent)) (cEnd' : BioCoreState) (imEnd' : Imem),
          CoreExec ci cid evsPost' cA imA cEnd' imEnd' ∧
          ci.Loaded imEnd' ∧ CorePark cid cEnd' imEnd' ∧ cEnd'.pc = parkPc ∧
          ∀ clk1, TraceMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1) clk0' clk1 cid3 pcs
            tags (evsPre ++ evsPost')) ∧
    (preLen < pw →
      CoreExec ci cid (evsPost.take (pw - preLen)) cA imA cw imw ∧
      CoreExec ci cid (evsPost.drop (pw - preLen)) cw imw cEnd imEnd)

def Core1At (kr : KahnRun3) (inp : List W32 × List W32) (bio0 : BioSystem)
    (clk0 : BitVec 30) (p1 : Nat) (c1 : BioCoreState) (im1 : Imem) : Prop :=
  WorkerAt kr c1Img 1 1 kr.sk.pcs1 kr.sk.tags1 kr.c1PreClk0Len 0x0f58#32 inp bio0 clk0 p1 c1 im1

def Core2At (kr : KahnRun3) (inp : List W32 × List W32) (bio0 : BioSystem)
    (clk0 : BitVec 30) (p2 : Nat) (c2 : BioCoreState) (im2 : Imem) : Prop :=
  WorkerAt kr c2Img 2 2 kr.sk.pcs2 kr.sk.tags2 kr.c2PreClk0Len 0x0e24#32 inp bio0 clk0 p2 c2 im2

def KahnMatches (kr : KahnRun3) (inp : List W32 × List W32) (bio0 : BioSystem)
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

def KahnRun3.Inv (kr : KahnRun3) (inp : List W32 × List W32)
    (bio : BioSystem) : Prop :=
  ∃ bio0 clk0 clk1 p0 p1 p2, KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio

def KahnDone3 (bio : BioSystem) : Prop :=
  (bio.cores.get 0).trapped = true

end

/-! ## 5. Arbitrary-Interleaving Preservation, Wave Schedule & Fair Termination -/

private theorem mask7_ne3 {c : CoreId} (h : (7#4 : BitVec 4).getLsbD c.val = true) :
    c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨_ | _ | _ | _ | _, hn⟩ <;> first | omega | simp at h ⊢

private theorem mask7_3_false : (7#4 : BitVec 4).getLsbD 3 = false := by decide

private theorem coreExec_nil_eq {ci : CoreImg} {cid : CoreId} {c₀ c₁ : BioCoreState}
    {im₀ im₁ : Imem} (h : CoreExec ci cid [] c₀ im₀ c₁ im₁) : c₀ = c₁ ∧ im₀ = im₁ := by
  cases h; exact ⟨rfl, rfl⟩

private theorem coreExec_first_pc_trapped {ci : CoreImg} {cid : CoreId}
    {evs : List (W32 × CommEvent)} {c₀ c₁ : BioCoreState} {im₀ im₁ : Imem}
    (h : CoreExec ci cid evs c₀ im₀ c₁ im₁) (hne : evs ≠ []) :
    c₀.trapped = false ∧ c₀.pendingWb = none := by
  cases h with
  | nil _ _ => exact absurd rfl hne
  | cons hs _ => exact ⟨hs.2.2.1, hs.2.2.2.1⟩

private theorem coreExec_drop_step {ci : CoreImg} {cid : CoreId}
    {evs : List (W32 × CommEvent)} {p : Nat}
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

private theorem traceMatches_get {sk : StaticKahn3} {stream : FifoId → Nat → W32}
    {clk0 clk1 : BitVec 30} {cid : Fin 3} {pcs : List W32} {tags : List CommTag}
    {evs : List (W32 × CommEvent)}
    (hm : TraceMatchesSpec sk stream clk0 clk1 cid pcs tags evs)
    (hpLen : pcs.length = tags.length) {i : Nat} (hi : i < tags.length) :
    EventMatchesSpec sk stream clk0 clk1 cid i (pcs[i]'(hpLen ▸ hi)) (tags[i]'hi)
      (evs[i]'(hm.1 ▸ hi)) :=
  hm.2 i hi (hpLen ▸ hi) (hm.1 ▸ hi)

private theorem kahnMatches_viewEq {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 s₁) :
    KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 s₂ := by
  rcases hv with ⟨hc, hen, him, hf, hev, hfe, hex, hfl, hir⟩
  rcases hm with ⟨h1, h2, hr, hs, hc0, hc1, hc2, hc3, hce, htm, hfs, heb, hfev, hext, hflt, hirq⟩
  exact ⟨h1, h2, hr, hs, hc ▸ him ▸ hc0, hc ▸ him ▸ hc1, hc ▸ him ▸ hc2, hc ▸ hc3, hen ▸ hce,
    him ▸ htm, hf ▸ hfs, hev ▸ heb, hfe ▸ hfev, hex ▸ hext, hfl ▸ hflt, hir ▸ hirq⟩

private theorem kahnMatches_init (kr : KahnRun3) {inp : List W32 × List W32}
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
      streamSlice (kr.stream inp bio0 0#30 0#30 f) (kr.sk.totPop f 0 0 0)
        (kr.sk.totPush f 0 0 0) := by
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
  have hPushFrame : ∀ (s : BioSystem) (fid : FifoId) (ws : List W32),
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

private theorem kahn_fifos_reclock1 {kr : KahnRun3} {inp : List W32 × List W32}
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

private theorem core0At_info {kr : KahnRun3} {inp : List W32 × List W32}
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
      rw [List.drop_eq_nil_iff]
      omega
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
      have hm := hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hp
      simp only [hne0, hne1, ↓reduceIte]
      exact ⟨hpc.trans hm.1, (evsPre[p0]'(by omega)).2, c0', im0', by rwa [hpc], hSt,
        ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
          hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
          fun _ => ⟨hPre', hDrop', hMidAll⟩, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩⟩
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
        have hm := hEvEq ▸ traceMatches_get hTm0' kr.sk.hLen0 hp
        simp only [↓reduceIte]
        refine ⟨hpc.trans hm.1, (evsMid'[0]'(by omega)).2, c0', im0', by rwa [hpc], hSt,
          ⟨evsPre, c0, im0, evsMid', cB', imB', evsPost', cEnd', imEnd',
            hPreLen, hPreEx, hMidLen', hMidEx', hPostEx', hEndLd', hEndTr', hTm0',
            fun h => absurd h (by omega), fun _ _ => ?_, fun h => absurd h (by omega)⟩⟩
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
          have hm := hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hp
          simp only [hne0, hne1, ↓reduceIte]
          refine ⟨hpc.trans hm.1, (evsMid[p0 - kr.sk.idxClk0]'(by omega)).2, c0', im0',
            by rwa [hpc], hSt,
            ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
              hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
              fun h => absurd h (by omega), fun _ _ => ?_, fun h => absurd h (by omega)⟩⟩
          rw [show p0 + 1 - kr.sk.idxClk0 = p0 - kr.sk.idxClk0 + 1 by omega]
          exact ⟨hPre', hDrop', hPostAll⟩
        · by_cases heq1 : p0 = kr.sk.idxClk1
          · subst heq1
            have hne0 : kr.sk.idxClk1 ≠ kr.sk.idxClk0 := by omega
            obtain ⟨_, hDropMid, hPostAll⟩ := hMid0 (by omega) (Nat.le_refl _)
            have hNilMid : evsMid.drop (kr.sk.idxClk1 - kr.sk.idxClk0) = [] :=
              List.drop_eq_nil_iff.mpr (by omega)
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
            have hm := hEvEq ▸ traceMatches_get hTm0' kr.sk.hLen0 hp
            simp only [hne0, ↓reduceIte]
            refine ⟨hpc.trans hm.1, (evsPost'[0]'(by omega)).2, c0', im0', by rwa [hpc], hSt,
              ⟨evsPre, cA, imA, evsMid, c0, im0, evsPost', cEnd', imEnd',
                hPreLen, hPreEx, hMidLen, hMidEx, hPostEx', hEndLd', hEndTr', hTm0',
                fun h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ => ?_⟩⟩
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
            have hm := hEvEq ▸ traceMatches_get hTm0 kr.sk.hLen0 hp
            simp only [hne0, hne1, ↓reduceIte]
            refine ⟨hpc.trans hm.1, (evsPost[p0 - kr.sk.idxClk1]'(by omega)).2, c0', im0',
              by rwa [hpc], hSt, ?_⟩
            refine ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
              hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
              fun h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ => ?_⟩
            have hSub : p0 + 1 - kr.sk.idxClk1 = p0 - kr.sk.idxClk1 + 1 := by omega
            rw [hSub]; exact ⟨hPre', hDrop'⟩

private theorem workerAt_reclock {kr : KahnRun3} {ci : CoreImg} {cid : CoreId} {cid3 : Fin 3}
    {pcs : List W32} {tags : List CommTag} {preLen : Nat} {parkPc : W32}
    {inp : List W32 × List W32} {bio0 : BioSystem} {clk0 clk0' : BitVec 30}
    {pw : Nat} {cw : BioCoreState} {imw : Imem}
    (hc : WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 pw cw imw)
    (hle : pw ≤ preLen) :
    WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0' pw cw imw := by
  rcases hc with ⟨evsPre, cA, imA, _, _, _, hPreL, hPreE, _, _, _, _, _, hLe, _⟩
  obtain ⟨hP, hD, hAll⟩ := hLe hle
  obtain ⟨evsPost', cEnd', imEnd', hPostE', hLd', hPk', hPc', hTm'⟩ := hAll clk0'
  exact ⟨evsPre, cA, imA, evsPost', cEnd', imEnd', hPreL, hPreE, hPostE', hLd', hPk', hPc',
    hTm', fun _ => ⟨hP, hD, hAll⟩, fun h => absurd h (by omega)⟩

private theorem core1At_reclock {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk0' : BitVec 30} {p1 : Nat} {c1 : BioCoreState} {im1 : Imem}
    (hc1 : Core1At kr inp bio0 clk0 p1 c1 im1) (hle : p1 ≤ kr.c1PreClk0Len) :
    Core1At kr inp bio0 clk0' p1 c1 im1 :=
  workerAt_reclock hc1 hle

private theorem core2At_reclock {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk0' : BitVec 30} {p2 : Nat} {c2 : BioCoreState} {im2 : Imem}
    (hc2 : Core2At kr inp bio0 clk0 p2 c2 im2) (hle : p2 ≤ kr.c2PreClk0Len) :
    Core2At kr inp bio0 clk0' p2 c2 im2 :=
  workerAt_reclock hc2 hle

private theorem workerAt_info {kr : KahnRun3} {ci : CoreImg} {cid : CoreId} {cid3 : Fin 3}
    {pcs : List W32} {tags : List CommTag} {preLen : Nat} {parkPc : W32}
    (hLen : pcs.length = tags.length)
    {inp : List W32 × List W32} {bio0 : BioSystem} {clk0 : BitVec 30}
    {pw : Nat} {cw : BioCoreState} {imw : Imem}
    (hc : WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 pw cw imw) :
    (pw = tags.length → CorePark cid cw imw ∧ cw.pc = parkPc) ∧
    (∀ (hp : pw < tags.length) (clk1 : BitVec 30),
      cw.pc = pcs[pw]'(hLen ▸ hp) ∧
      ∃ (ev : CommEvent) (cw' : BioCoreState) (imw' : Imem),
        EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 cid3 pw
          (pcs[pw]'(hLen ▸ hp)) (tags[pw]'hp) (cw.pc, ev) ∧
        StepMatchesComm ci cid cw imw cw' imw' ev ∧
        WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 (pw + 1) cw' imw') := by
  rcases hc with ⟨evsPre, cA, imA, evsPost, cEnd, imEnd,
    hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm, hLe, hGt⟩
  have hTotLen : evsPre.length + evsPost.length = tags.length := by
    have h := (hTm 0#30).1
    simp only [List.length_append] at h
    omega
  constructor
  · intro heq
    by_cases hle : pw ≤ preLen
    · obtain ⟨_, hD, _⟩ := hLe hle
      have hNil1 : evsPre.drop pw = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hNil1] at hD
      rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
      have hNil2 : evsPost = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hNil2] at hPostE
      rcases coreExec_nil_eq hPostE with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
    · obtain ⟨_, hD⟩ := hGt (by omega)
      have hNil : evsPost.drop (pw - preLen) = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hNil] at hD
      rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
  · intro hp clk1
    by_cases hlt : pw < preLen
    · obtain ⟨hP, hD, hAll⟩ := hLe (by omega)
      obtain ⟨hpc, cw', imw', hSt, hP', hD'⟩ := coreExec_drop_step hP hD (by omega)
      have hEvEq : (evsPre ++ evsPost)[pw]'(by simp [List.length_append]; omega) =
          evsPre[pw]'(by omega) := List.getElem_append_left (by omega)
      have hm := hEvEq ▸ traceMatches_get (hTm clk1) hLen hp
      exact ⟨hpc.trans hm.1, (evsPre[pw]'(by omega)).2, cw', imw', by rwa [hpc], hSt,
        ⟨evsPre, cA, imA, evsPost, cEnd, imEnd, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm,
          fun _ => ⟨hP', hD', hAll⟩, fun h => absurd h (by omega)⟩⟩
    · by_cases heq : pw = preLen
      · rcases heq with rfl
        obtain ⟨_, hD, _⟩ := hLe (Nat.le_refl _)
        have hNil : evsPre.drop pw = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hNil] at hD
        rcases coreExec_nil_eq hD with ⟨rfl, rfl⟩
        obtain ⟨hpc, cw', imw', hSt, hP', hD'⟩ :=
          coreExec_drop_step (.nil cw imw) hPostE (p := 0) (by omega)
        have hEvEq : (evsPre ++ evsPost)[pw]'(by simp [List.length_append]; omega) =
            evsPost[0]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          simp [hPreL]
        have hm := hEvEq ▸ traceMatches_get (hTm clk1) hLen hp
        refine ⟨hpc.trans hm.1, (evsPost[0]'(by omega)).2, cw', imw', by rwa [hpc], hSt,
          ⟨evsPre, cw, imw, evsPost, cEnd, imEnd, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show pw + 1 - pw = 1 by omega]
        exact ⟨hP', hD'⟩
      · obtain ⟨hP, hD⟩ := hGt (by omega)
        obtain ⟨hpc, cw', imw', hSt, hP', hD'⟩ := coreExec_drop_step hP hD (by omega)
        have hEvEq : (evsPre ++ evsPost)[pw]'(by simp [List.length_append]; omega) =
            evsPost[pw - preLen]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          simp [hPreL]
        have hm := hEvEq ▸ traceMatches_get (hTm clk1) hLen hp
        refine ⟨hpc.trans hm.1, (evsPost[pw - preLen]'(by omega)).2, cw', imw', by rwa [hpc], hSt,
          ⟨evsPre, cA, imA, evsPost, cEnd, imEnd, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show pw + 1 - preLen = pw - preLen + 1 by omega]
        exact ⟨hP', hD'⟩

private abbrev core1At_info {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 : BitVec 30} {p1 : Nat} {c1 : BioCoreState} {im1 : Imem}
    (hc1 : Core1At kr inp bio0 clk0 p1 c1 im1) :=
  workerAt_info kr.sk.hLen1 hc1

private abbrev core2At_info {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 : BitVec 30} {p2 : Nat} {c2 : BioCoreState} {im2 : Imem}
    (hc2 : Core2At kr inp bio0 clk0 p2 c2 im2) :=
  workerAt_info kr.sk.hLen2 hc2

private theorem kahnMatches_no_quantum {kr : KahnRun3} {inp : List W32 × List W32}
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
  rw [hfe, show evalFifoEventBits s.fifos {} = 0#8 by simp [evalFifoEventBits]]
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

private def KahnStepPost (kr : KahnRun3) (inp : List W32 × List W32)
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

private theorem kahn_step_push {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30) (ci : CoreImg) (cid : CoreId) (fid : FifoId)
    {p : Nat} {tags : List CommTag} {v : W32} {c' : BioCoreState} {im' : Imem}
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
      dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢
      omega
    exact stepSystem_coreStep_blocked_eq bio cid clk (by rw [(hPushSt bio.shared clk rfl).1 hFull])
  · intro hEn
    simp only [kahnTagEnabled] at hEn
    have hWr : (bio.shared.fifos.get fid).writable = true := by
      simp only [BioFifo.writable, decide_eq_true_eq, hLenF]
      dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢
      omega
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
      simp_ite [beq_self_eq_true, show (CommTag.push f == .pop f) = false from rfl, Nat.add_zero,
        Vec4.get_set_same, BioFifo.push, hWr]
      rw [hFifos f, ← hIdxEq]
      exact streamSlice_push _ (show kr.sk.totPop f p0 p1 p2 ≤ kr.sk.totPush f p0 p1 p2 from hFb.1)
    · simp only [Vec4.get_set_of_ne _ (Ne.symm hf),
        show (CommTag.push fid == .push f) = false by simp [Ne.symm hf],
        show (CommTag.push fid == .pop f) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, hFifos f]

private theorem kahn_step_pop {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30) (ci : CoreImg) (cid : CoreId) (fid : FifoId)
    {p : Nat} {tags : List CommTag} {v : W32} {c' : BioCoreState} {im' : Imem}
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
        dsimp only [StaticKahn3.totPush, StaticKahn3.totPop] at hFb ⊢
        omega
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
      simp_ite [show (CommTag.pop f == .push f) = false from rfl, beq_self_eq_true, Nat.add_zero,
        Vec4.get_set_same, BioFifo.pop, hEnt]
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
  subst hpEq
  subst hTags
  exact h hpLt ht hEn

private theorem kahn_step_wait {kr : KahnRun3} {inp : List W32 × List W32}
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
      rcases b with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simpa [StaticKahn3.evBitOn] using hNotEn
    have hz : (bitMask32 b &&& bio.shared.aggregatedEvents) = 0#32 := by
      rw [hAgg]
      exact beq_iff_eq.mp (by rw [StaticKahn3.evBits, hMaskEq, hbFalse]; rfl)
    exact stepSystem_coreStep_blocked_eq bio cid clk (by rw [(hWaitSt bio.shared clk rfl).1 hz])
  · intro hEn
    simp only [kahnTagEnabled] at hEn
    have hbTrue :
        (match b.val with
         | 0 => kr.sk.evBitOn 0 p0 p1 p2
         | 1 => kr.sk.evBitOn 1 p0 p1 p2
         | _ => kr.sk.evBitOn 2 p0 p1 p2) = true := by
      rcases b with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simpa [StaticKahn3.evBitOn] using hEn
    have hnz : (bitMask32 b &&& bio.shared.aggregatedEvents) ≠ 0#32 := by
      rw [hAgg]
      intro hz
      have := beq_iff_eq.mpr hz
      rw [StaticKahn3.evBits, hMaskEq, hbTrue] at this
      cases this
    have hObs : bio.shared.aggregatedEvents = (kr.sk.waitObs cid3 p).zeroExtend 32 := by
      rw [hAgg, staticKahn_waitObs_eq kr.sk hS hpEq hTags hpLt ht hEn]
    have hst := (hWaitSt bio.shared clk rfl).2 hnz hObs
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hst]
    exact ⟨rfl, by rw [vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      fun f => (hFifosSame f).symm, hEvB.trans hEvSame.symm, hFEv,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem kahn_step_comm {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid3 : Fin 3) (clk : BitVec 30)
    (ci : CoreImg) (cid : CoreId) (hCid : cid.val = cid3.val)
    (hCi : (cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img))
    {p : Nat} {tags : List CommTag} {pcSpec : W32} {ev : CommEvent}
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
    rcases cid3 with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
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
    · have h0 : cid = 0 := Fin.ext hCid
      subst h0
      have hci : ci = c0Img := hCi.1 rfl
      subst hci
      exact ⟨by simpa [Vec4.get_set_same] using hStep.2.1,
        by simpa [Vec4.get_set_of_ne] using l1, by simpa [Vec4.get_set_of_ne] using l2⟩
    · have h1 : cid = 1 := Fin.ext hCid
      subst h1
      have hci : ci = c1Img := hCi.2.1 rfl
      subst hci
      exact ⟨by simpa [Vec4.get_set_of_ne] using l0,
        by simpa [Vec4.get_set_same] using hStep.2.1, by simpa [Vec4.get_set_of_ne] using l2⟩
    · have h2 : cid = 2 := Fin.ext hCid
      subst h2
      have hci : ci = c2Img := hCi.2.2 rfl
      subst hci
      exact ⟨by simpa [Vec4.get_set_of_ne] using l0,
        by simpa [Vec4.get_set_of_ne] using l1, by simpa [Vec4.get_set_same] using hStep.2.1⟩
  have hCntStep (x : CommTag) (t : CommTag) (ht : tags[p]'hpLt = t) :
      ((kr.sk.tags0.take (if cid3 = 0 then p0 + 1 else p0)).count x) +
      ((kr.sk.tags1.take (if cid3 = 1 then p1 + 1 else p1)).count x) +
      ((kr.sk.tags2.take (if cid3 = 2 then p2 + 1 else p2)).count x) =
      (kr.sk.tags0.take p0).count x + (kr.sk.tags1.take p1).count x +
      (kr.sk.tags2.take p2).count x + if t == x then 1 else 0 := by
    rcases hCid3 with rfl | rfl | rfl <;> (
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hpEq hTags
      subst hpEq
      subst hTags
      have hne := count_take_succ _ x hpLt
      rw [ht] at hne
      simp only [↓reduceIte, show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
        show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
        show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide, hne]
      omega)
  have hTotPushNext (f : FifoId) (t : CommTag) (ht : tags[p]'hpLt = t) :
      kr.sk.totPush f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPush f p0 p1 p2 + if t == .push f then 1 else 0 := by
    have h := hCntStep (.push f) t ht
    unfold StaticKahn3.totPush countPush
    omega
  have hTotPopNext (f : FifoId) (t : CommTag) (ht : tags[p]'hpLt = t) :
      kr.sk.totPop f (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.totPop f p0 p1 p2 + if t == .pop f then 1 else 0 :=
    hCntStep (.pop f) t ht
  have hSetEvNext (b : Fin 3) (t : CommTag) (ht : tags[p]'hpLt = t) :
      countSetEv kr.sk.tags0 b (if cid3 = 0 then p0 + 1 else p0) +
      countSetEv kr.sk.tags1 b (if cid3 = 1 then p1 + 1 else p1) +
      countSetEv kr.sk.tags2 b (if cid3 = 2 then p2 + 1 else p2) =
      countSetEv kr.sk.tags0 b p0 + countSetEv kr.sk.tags1 b p1 + countSetEv kr.sk.tags2 b p2 +
        if t == .setEv b then 1 else 0 := hCntStep (.setEv b) t ht
  have hClrEvNext (b : Fin 3) (t : CommTag) (ht : tags[p]'hpLt = t) :
      countClrEv kr.sk.tags0 b (if cid3 = 0 then p0 + 1 else p0) +
      countClrEv kr.sk.tags1 b (if cid3 = 1 then p1 + 1 else p1) +
      countClrEv kr.sk.tags2 b (if cid3 = 2 then p2 + 1 else p2) =
      countClrEv kr.sk.tags0 b p0 + countClrEv kr.sk.tags1 b p1 + countClrEv kr.sk.tags2 b p2 +
        if t == .clrEv b then 1 else 0 := hCntStep (.clrEv b) t ht
  have hEvBitsSame : ∀ t, tags[p]'hpLt = t → (∀ b, t ≠ .setEv b ∧ t ≠ .clrEv b) →
      kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
        (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
      kr.sk.evBits p0 p1 p2 := fun t ht hno => by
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
        (bio.shared.fifos.get f).entries := fun t ht hno f => by
    rw [hTotPushNext f t ht, hTotPopNext f t ht,
        beq_false_of_ne (hno f).1, beq_false_of_ne (hno f).2, hFifos f]
    simp
  have hPostUnch {t} {st : StepStatus} (ht : tags[p]'hpLt = t)
      (hnoF : ∀ f, t ≠ .push f ∧ t ≠ .pop f) (hnoE : ∀ b, t ≠ .setEv b ∧ t ≠ .clrEv b)
      (hNoBlk : kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 t)
      (hSt : stepCore cid (bio.cores.get cid) bio.shared { quantum := false, clkCount := clk } =
        (c', bio.shared, st)) (hImEq : im' = bio.shared.imems.get cid) :
      (¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 t →
        (stepSystem bio (.coreStep cid clk)).1 = bio) ∧
      (kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 t →
        KahnStepPost kr inp bio0 clk0 clk1 (if cid3 = 0 then p0 + 1 else p0)
          (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2)
          bio cid c' im' (stepSystem bio (.coreStep cid clk)).1) := by
    refine ⟨fun h => absurd hNoBlk h, fun _ => ?_⟩
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hSt]
    exact ⟨rfl, by rw [hImEq, vec4_set_get_same], hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
      fun f => (hFifosSame t ht hnoF f).symm, by rw [hEvB, hEvBitsSame t ht hnoE],
      hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  rcases hEvSpec with ⟨_, hEvM⟩
  cases ht : tags[p]'hpLt with
  | «local» =>
    rw [ht] at hEvM
    cases ev <;> try exact hEvM.elim
    have hst := hStep.2.2.2.2.2.2.2 bio.shared clk rfl
    refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
    unfold KahnStepPost
    rw [stepSystem_coreStep_eq bio cid clk hen hst]
    exact ⟨rfl, rfl, hm.2.2.2.2.2.2.2.2.1, hImLd,
      fun f => (hFifosSame CommTag.local ht
        (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) f).symm,
      by rw [hEvB, hEvBitsSame CommTag.local ht
        (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)],
      hFEv, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | push fid =>
    rw [ht] at hEvM
    cases ev with
    | push f' v =>
      rcases hEvM with ⟨rfl, hvEq⟩
      exact kahn_step_push hm cid3 clk ci cid f' hen hpEq hTags hpLt ht hvEq hStep
        (fun f => hTotPushNext f (.push f') ht) (fun f => hTotPopNext f (.push f') ht)
        (hEvBitsSame (.push f') ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
    | _ => exact hEvM.elim
  | pop fid =>
    rw [ht] at hEvM
    cases ev with
    | pop f' v =>
      rcases hEvM with ⟨rfl, hvEq⟩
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
      refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
      unfold KahnStepPost
      rw [stepSystem_coreStep_eq bio cid clk hen (hSetSt bio.shared clk rfl)]
      have hEq0 : countSetEv kr.sk.tags0 b p0 + countSetEv kr.sk.tags1 b p1 +
          countSetEv kr.sk.tags2 b p2 =
          countClrEv kr.sk.tags0 b p0 + countClrEv kr.sk.tags1 b p1 +
          countClrEv kr.sk.tags2 b p2 := by
        have h := kr.sk.hSetEv0 p0 p1 p2 hS cid3 b
        dsimp only at h
        subst hpEq
        subst hTags
        exact h hpLt ht
      have hEvUpd : bio.shared.eventBits ||| bitMask24 b =
          kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
            (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) := by
        rw [hEvB]
        unfold StaticKahn3.evBits
        rw [packEvBits_set]
        have hOn (b' : Fin 3) :
            kr.sk.evBitOn b' (if cid3 = 0 then p0 + 1 else p0)
              (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
            if b' = b then true else kr.sk.evBitOn b' p0 p1 p2 := by
          unfold StaticKahn3.evBitOn
          rw [hSetEvNext b' (.setEv b) ht, hClrEvNext b' (.setEv b) ht]
          by_cases hbb : b' = b
          · subst hbb
            simp_ite [beq_self_eq_true, show (CommTag.setEv b' == .clrEv b') = false from rfl,
              Nat.add_zero, hEq0, Nat.lt_succ_self, decide_true]
          · simp only [show (CommTag.setEv b == .setEv b') = false by simp [Ne.symm hbb],
              show (CommTag.setEv b == .clrEv b') = false from rfl, Bool.false_eq_true,
              ↓reduceIte, Nat.add_zero, hbb]
        rcases b with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp [hOn 0, hOn 1, hOn 2]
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
      refine ⟨fun h => absurd trivial (by simp [kahnTagEnabled] at h), fun _ => ?_⟩
      unfold KahnStepPost
      rw [stepSystem_coreStep_eq bio cid clk hen (hClrSt bio.shared clk rfl)]
      have hEq1 : countSetEv kr.sk.tags0 b p0 + countSetEv kr.sk.tags1 b p1 +
          countSetEv kr.sk.tags2 b p2 =
          countClrEv kr.sk.tags0 b p0 + countClrEv kr.sk.tags1 b p1 +
          countClrEv kr.sk.tags2 b p2 + 1 := by
        have h := kr.sk.hClrEv1 p0 p1 p2 hS cid3 b
        dsimp only at h
        subst hpEq
        subst hTags
        exact h hpLt ht
      have hEvUpd : bio.shared.eventBits &&& ~~~(bitMask24 b) =
          kr.sk.evBits (if cid3 = 0 then p0 + 1 else p0)
            (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) := by
        rw [hEvB]
        unfold StaticKahn3.evBits
        rw [packEvBits_clr]
        have hOn (b' : Fin 3) :
            kr.sk.evBitOn b' (if cid3 = 0 then p0 + 1 else p0)
              (if cid3 = 1 then p1 + 1 else p1) (if cid3 = 2 then p2 + 1 else p2) =
            if b' = b then false else kr.sk.evBitOn b' p0 p1 p2 := by
          unfold StaticKahn3.evBitOn
          rw [hSetEvNext b' (.clrEv b) ht, hClrEvNext b' (.clrEv b) ht]
          by_cases hbb : b' = b
          · subst hbb
            simp_ite [show (CommTag.clrEv b' == .setEv b') = false from rfl, beq_self_eq_true,
              Nat.add_zero, hEq1, Nat.lt_irrefl, decide_false]
          · simp only [show (CommTag.clrEv b == .setEv b') = false from rfl,
              show (CommTag.clrEv b == .clrEv b') = false by simp [Ne.symm hbb],
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hbb]
        rcases b with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp [hOn 0, hOn 1, hOn 2]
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
      rcases hEvM with ⟨rfl, rfl⟩
      exact kahn_step_wait hm cid3 clk ci cid b hen hpEq hTags hpLt ht hStep
        (hFifosSame (.waitEv b) ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
        (hEvBitsSame (.waitEv b) ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩))
    | _ => exact hEvM.elim
  | readClk =>
    rw [ht] at hEvM
    cases ev with
    | readClk obs =>
      subst hEvM
      rcases hStep with ⟨_, _, _, _, _, hImEq, _, _, hClkSt⟩
      exact hPostUnch ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)
        (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) trivial
        ((hClkOk ht) ▸ hClkSt bio.shared rfl) hImEq
    | _ => exact hEvM.elim
  | halt =>
    rw [ht] at hEvM
    cases ev with
    | halt =>
      rcases hStep with ⟨_, _, _, _, _, hImEq, _, hHaltSt⟩
      exact hPostUnch ht (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)
        (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) trivial
        (hHaltSt bio.shared clk rfl) hImEq
    | _ => exact hEvM.elim

private theorem kahnMatches_coreStep_unblocked {kr : KahnRun3}
    {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid : CoreId) (clk : BitVec 30) :
    ((stepSystem bio (.coreStep cid clk)).1 = bio ∧
      (cid = 0 → ∀ hp : p0 < kr.sk.tags0.length,
        ¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (kr.sk.tags0[p0]'hp)) ∧
      (cid = 1 → ∀ hp : p1 < kr.sk.tags1.length,
        ¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (kr.sk.tags1[p1]'hp)) ∧
      (cid = 2 → ∀ hp : p2 < kr.sk.tags2.length,
        ¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2 (kr.sk.tags2[p2]'hp))) ∨
    (∃ clk0' clk1' p0' p1' p2',
      KahnMatches kr inp bio0 clk0' clk1' p0' p1' p2' (stepSystem bio (.coreStep cid clk)).1 ∧
      p0 ≤ p0' ∧ p1 ≤ p1' ∧ p2 ≤ p2' ∧ p0 + p1 + p2 < p0' + p1' + p2') := by
  by_cases hen : bio.coreEnabled.get cid = true
  · have hMask : (7#4 : BitVec 4).getLsbD cid.val = true := by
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
          exact hm.2.2.2.2.1 |> fun h => by
            by_cases h0 : p0 = kr.sk.idxClk0
            · rcases h with ⟨evsPre, cA, imA, _, _, _, _, _, _, hPreL, hPreE, _, _, _, _, _, _,
                hLe, _, _⟩
              obtain ⟨hP, hD, hMAll⟩ := hLe (by omega)
              obtain ⟨evsMid', cB', imB', hML', hME', hPAll'⟩ := hMAll clk0'
              obtain ⟨evsPost', cEnd', imEnd', hPE', hEL', hET', hT'⟩ := hPAll' clk1'
              exact ⟨evsPre, cA, imA, evsMid', cB', imB', evsPost', cEnd', imEnd',
                hPreL, hPreE, hML', hME', hPE', hEL', hET', hT',
                fun _ => ⟨hP, hD, hMAll⟩, fun h => absurd h (by omega),
                fun h => absurd h (by have := kr.sk.hClkLt0; omega)⟩
            · by_cases h1 : p0 = kr.sk.idxClk1
              · rcases h with ⟨evsPre, cA, imA, evsMid, cB, imB, _, _, _, hPreL, hPreE, hML, hME,
                  _, _, _, _, _, hM, _⟩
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
          exact .inr ⟨clk0', clk1', p0 + 1, p1, p2,
            ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep0 p0 p1 p2 hm.2.2.2.1 hp hEn0,
             by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc0',
             by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
                exact hc1Re,
             by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
                exact hc2Re,
             by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
             hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩,
            by omega, Nat.le_refl _, Nat.le_refl _, by omega⟩
        · exact .inl ⟨hBlk hEn0, fun _ _ => hEn0,
            fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have hTrap := (core0At_info hm.2.2.2.2.1 hBnd.1).1 (by omega)
        exact .inl ⟨stepSystem_coreStep_trapped_eq bio 0 clk hTrap, fun _ h => absurd h hp,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · by_cases hp : p1 < kr.sk.tags1.length
      · obtain ⟨_, ev, c1', im1', hEvSp, hSt, hc1'⟩ := (core1At_info hm.2.2.2.2.2.1).2 hp clk1
        have ⟨hBlk, hUnblk⟩ := kahn_step_comm hm 1 clk c1Img 1 rfl
          ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
          rfl rfl hp hEvSp hSt (fun hrc => absurd hrc (kr.sk.hNoClk1 p1 hp))
        by_cases hEn1 : kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2
          (kr.sk.tags1[p1]'hp)
        · obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hUnblk hEn1
          exact .inr ⟨clk0, clk1, p0, p1 + 1, p2,
            ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep1 p0 p1 p2 hm.2.2.2.1 hp hEn1,
             by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
                exact hm.2.2.2.2.1,
             by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc1',
             by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
                exact hm.2.2.2.2.2.2.1,
             by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
             hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩,
            Nat.le_refl _, by omega, Nat.le_refl _, by omega⟩
        · exact .inl ⟨hBlk hEn1, fun h => absurd h (by decide),
            fun _ _ => hEn1, fun h => absurd h (by decide)⟩
      · have hPk := ((core1At_info hm.2.2.2.2.2.1).1 (by omega)).1.2.2 bio.shared clk rfl |>.2
        exact .inl ⟨by simp [stepSystem, hen, hPk, vec4_set_get_same],
          fun h => absurd h (by decide), fun _ h => absurd h hp, fun h => absurd h (by decide)⟩
    · by_cases hp : p2 < kr.sk.tags2.length
      · obtain ⟨_, ev, c2', im2', hEvSp, hSt, hc2'⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hp clk1
        have ⟨hBlk, hUnblk⟩ := kahn_step_comm hm 2 clk c2Img 2 rfl
          ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
          rfl rfl hp hEvSp hSt (fun hrc => absurd hrc (kr.sk.hNoClk2 p2 hp))
        by_cases hEn2 : kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 p0 p1 p2
          (kr.sk.tags2[p2]'hp)
        · obtain ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ := hUnblk hEn2
          exact .inr ⟨clk0, clk1, p0, p1, p2 + 1,
            ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep2 p0 p1 p2 hm.2.2.2.1 hp hEn2,
             by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
                exact hm.2.2.2.2.1,
             by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
                exact hm.2.2.2.2.2.1,
             by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc2',
             by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
             hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩,
            Nat.le_refl _, Nat.le_refl _, by omega, by omega⟩
        · exact .inl ⟨hBlk hEn2, fun h => absurd h (by decide),
            fun h => absurd h (by decide), fun _ _ => hEn2⟩
      · have hPk := ((core2At_info hm.2.2.2.2.2.2.1).1 (by omega)).1.2.2 bio.shared clk rfl |>.2
        exact .inl ⟨by simp [stepSystem, hen, hPk, vec4_set_get_same],
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ h => absurd h hp⟩
  · have hDis : bio.coreEnabled.get cid = false := Bool.eq_false_iff.mpr hen
    have hMask : (7#4 : BitVec 4).getLsbD cid.val = false := by
      rw [← hm.2.2.1.1 cid, ← hm.2.2.2.2.2.2.2.2.1]; exact hDis
    exact .inl ⟨by simp [stepSystem, hDis],
      (fun h => by rw [h] at hMask; cases hMask),
      (fun h => by rw [h] at hMask; cases hMask),
      (fun h => by rw [h] at hMask; cases hMask)⟩

private theorem kahnMatches_coreStep {kr : KahnRun3} {inp : List W32 × List W32}
    {bio0 : BioSystem} {clk0 clk1 : BitVec 30} {p0 p1 p2 : Nat} {bio : BioSystem}
    (hm : KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio)
    (cid : CoreId) (clk : BitVec 30) (_hen : bio.coreEnabled.get cid = true) :
    ∃ clk0' clk1' p0' p1' p2',
      KahnMatches kr inp bio0 clk0' clk1' p0' p1' p2' (stepSystem bio (.coreStep cid clk)).1 ∧
      p0 ≤ p0' ∧ p1 ≤ p1' ∧ p2 ≤ p2' := by
  rcases kahnMatches_coreStep_unblocked hm cid clk with
    ⟨hNoOp, _⟩ | ⟨c0', c1', q0', q1', q2', hm', h0, h1, h2, _⟩
  · rw [hNoOp]; exact ⟨clk0, clk1, p0, p1, p2, hm, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨c0', c1', q0', q1', q2', hm', h0, h1, h2⟩

private def staticPcAt (sk : StaticKahn3) (c3Pc : W32) (cid : CoreId) (p0 p1 p2 : Nat) :
    BitVec 32 :=
  match cid.val with
  | 0 => sk.pcs0.getD p0 0x0ef8#32
  | 1 => sk.pcs1.getD p1 0x0f58#32
  | 2 => sk.pcs2.getD p2 0x0e24#32
  | _ => c3Pc

private theorem kahnMatches_pc_eq {kr : KahnRun3} {inp : List W32 × List W32}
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

private def staticWavePcTrace (sk : StaticKahn3) (c3Pc : W32) (cid : CoreId) :
    List (Fin 3) → Nat → Nat → Nat → List W32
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

private theorem staticWave_c0_trapped_pc {kr : KahnRun3}
    {w : List (Fin 3)} {a b : Nat × Nat × Nat}
    (hw : StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w a b)
    (s : BioSystem) (htr : (s.cores.get 0).trapped = true) :
    ((runTrace s (waveBioEvents w)).cores.get 0).pc = (s.cores.get 0).pc := by
  induction hw generalizing s with
  | nil _ => rfl
  | step0 _ _ _ ih0 =>
    simp only [waveBioEvents_cons, runTrace, List.foldl_cons, show fin3ToCoreId 0 = 0 from rfl]
    rw [stepSystem_coreStep_trapped_eq s 0 0#30 htr]; exact ih0 s htr
  | step1 _ _ _ ih1 =>
    simp only [waveBioEvents_cons, runTrace, List.foldl_cons, show fin3ToCoreId 1 = 1 from rfl]
    have h1 : ((stepSystem s (.coreStep 1 0#30)).1.cores.get 0) = s.cores.get 0 := by
      unfold stepSystem; cases hEn : s.coreEnabled.get 1 <;> simp [hEn, Vec4.get_set_of_ne]
    exact (ih1 _ (by rw [h1]; exact htr)).trans (congrArg BioCoreState.pc h1)
  | step2 _ _ _ ih2 =>
    simp only [waveBioEvents_cons, runTrace, List.foldl_cons, show fin3ToCoreId 2 = 2 from rfl]
    have h2 : ((stepSystem s (.coreStep 2 0#30)).1.cores.get 0) = s.cores.get 0 := by
      unfold stepSystem; cases hEn : s.coreEnabled.get 2 <;> simp [hEn, Vec4.get_set_of_ne]
    exact (ih2 _ (by rw [h2]; exact htr)).trans (congrArg BioCoreState.pc h2)

private theorem staticWave_mono0 {t0 t1 t2 : List CommTag} {w : List (Fin 3)}
    {a b : Nat × Nat × Nat} (h : StaticWave t0 t1 t2 w a b) : a.1 ≤ b.1 := by
  induction h <;> omega

private theorem staticWave_exec {kr : KahnRun3} {inp : List W32 × List W32}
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
  have hStepPc {w : List (Fin 3)} {p0 p1 p2 : Nat} {sEnd : Nat × Nat × Nat} {bio : BioSystem}
      (hw : StaticWave kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 w (p0, p1, p2) sEnd)
      (hm : KahnMatches kr inp bio0 0#30 0#30 p0 p1 p2 bio)
      (hFin : KahnMatches kr inp bio0 0#30 0#30 sEnd.1 sEnd.2.1 sEnd.2.2
        (runTrace bio (waveBioEvents w)))
      (hEndPc : sEnd.1 = kr.sk.tags0.length →
        ∀ bioEnd, KahnMatches kr inp bio0 0#30 0#30 sEnd.1 sEnd.2.1 sEnd.2.2 bioEnd →
          (bioEnd.cores.get 0).pc = 0x0ef8#32) :
      p0 < kr.sk.tags0.length ∨ (bio.cores.get 0).pc = 0x0ef8#32 := by
    have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
    by_cases hlt0 : p0 < kr.sk.tags0.length
    · exact .inl hlt0
    · right
      have hEnd0 : sEnd.1 = kr.sk.tags0.length := by
        have := kr.sk.hBounds sEnd.1 sEnd.2.1 sEnd.2.2 hFin.2.2.2.1
        have := staticWave_mono0 hw
        omega
      rw [← staticWave_c0_trapped_pc hw bio ((core0At_info hm.2.2.2.2.1 hBnd.1).1 (by omega))]
      exact hEndPc hEnd0 _ hFin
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
    have ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ :=
      (kahn_step_comm hm 0 0#30 c0Img 0 rfl
        ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rfl rfl hp hEvSp hSt (fun _ => by simp)).2 hen
    obtain ⟨hFin, hPcs⟩ := ih
      ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep0 p0 p1 p2 hm.2.2.2.1 hp hen,
       by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc0',
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.2.1,
       by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
       hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ hEndPc
    refine ⟨hFin, fun cid => ?_⟩
    simp only [waveBioEvents_cons, corePcTrace, staticWavePcTrace, Fin.val_zero,
      show fin3ToCoreId 0 = 0 from rfl]
    rw [kahnMatches_pc_eq hm (Or.inl hp) cid, hPcs cid]
  | step1 hp hen hrest ih =>
    rename_i p0 p1 p2 sEnd rest
    obtain ⟨_, ev, c1', im1', hEvSp, hSt, hc1'⟩ := (core1At_info hm.2.2.2.2.2.1).2 hp 0#30
    have ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ :=
      (kahn_step_comm hm 1 0#30 c1Img 1 rfl
        ⟨fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
        rfl rfl hp hEvSp hSt (fun hrc => absurd hrc (kr.sk.hNoClk1 p1 hp))).2 hen
    obtain ⟨hFin, hPcs⟩ := ih
      ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep1 p0 p1 p2 hm.2.2.2.1 hp hen,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc1',
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.2.1,
       by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
       hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ hEndPc
    refine ⟨hFin, fun cid => ?_⟩
    simp only [waveBioEvents_cons, corePcTrace, staticWavePcTrace, Fin.val_one,
      show fin3ToCoreId 1 = 1 from rfl]
    rw [kahnMatches_pc_eq hm (hStepPc (.step1 hp hen hrest) hm hFin hEndPc) cid, hPcs cid]
  | step2 hp hen hrest ih =>
    rename_i p0 p1 p2 sEnd rest
    obtain ⟨_, ev, c2', im2', hEvSp, hSt, hc2'⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hp 0#30
    have ⟨hC', hIm', hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ :=
      (kahn_step_comm hm 2 0#30 c2Img 2 rfl
        ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => rfl⟩
        rfl rfl hp hEvSp hSt (fun hrc => absurd hrc (kr.sk.hNoClk2 p2 hp))).2 hen
    obtain ⟨hFin, hPcs⟩ := ih
      ⟨hm.1, hm.2.1, hm.2.2.1, kr.sk.hStep2 p0 p1 p2 hm.2.2.2.1 hp hen,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_of_ne _ (by decide), Vec4.get_set_of_ne _ (by decide)]
          exact hm.2.2.2.2.2.1,
       by rw [hC', hIm', Vec4.get_set_same, Vec4.get_set_same]; exact hc2',
       by rw [hC', Vec4.get_set_of_ne _ (by decide)]; exact hm.2.2.2.2.2.2.2.1,
       hEn', hLd', hF', hEv', hFE', hEx', hFl', hIr'⟩ hEndPc
    refine ⟨hFin, fun cid => ?_⟩
    simp only [waveBioEvents_cons, corePcTrace, staticWavePcTrace, Fin.val_two,
      show fin3ToCoreId 2 = 2 from rfl]
    rw [kahnMatches_pc_eq hm (hStepPc (.step2 hp hen hrest) hm hFin hEndPc) cid, hPcs cid]

private theorem core0At_end_pc {kr : KahnRun3} {inp : List W32 × List W32}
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
    rw [List.drop_eq_nil_iff]
    omega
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
    congr 1
    simp [List.length_append]
    omega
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
    simp_ite [hTr, hPw] at hst
    split at hst
    · cases hst; exact hpc0
    · split at hst
      · cases hst
      · split at hst
        · cases hst; exact hpc0
        · split at hst
          · split at hst
            · cases congrArg (fun t => t.2.2) hst
            · split at hst <;> cases congrArg (fun t => t.2.2) hst
          · cases congrArg (fun t => t.2.2) hst
  | _ => exact hm.2.elim

public section

def KahnRun3.toMultiCoreSpec (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) :
    MultiCoreExecSpec (List W32 × List W32) 7#4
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
      rw [hF3Pop, hF3Push]
      omega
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

def KahnRun3.toContract (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32) : BioSystemX25519Contract .x25519_3bio :=
  mkMultiCoreBioContract (kr.toMultiCoreSpec hLastPc)

theorem KahnRun3.toMultiCoreSpec_KDone (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by rw [kr.sk.hLen0]; have := kr.sk.hPos0; omega)
      = 0x0ef8#32) : (kr.toMultiCoreSpec hLastPc).KDone = KahnDone3 := by rfl

theorem KahnRun3.toContract_Done (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by rw [kr.sk.hLen0]; have := kr.sk.hPos0; omega)
      = 0x0ef8#32) : (kr.toContract hLastPc).Done = KahnDone3 := by rfl

theorem KahnRun3.toMultiCoreSpec_KInv (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by rw [kr.sk.hLen0]; have := kr.sk.hPos0; omega)
      = 0x0ef8#32) : (kr.toMultiCoreSpec hLastPc).KInv = kr.Inv := by rfl

theorem KahnRun3.toContract_Inv (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by rw [kr.sk.hLen0]; have := kr.sk.hPos0; omega)
      = 0x0ef8#32) : (kr.toContract hLastPc).Inv = kr.Inv := by rfl

private noncomputable def leastNatAux (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    letI := Classical.propDecidable
    if P (leastNatAux P n) then leastNatAux P n else n + 1

private theorem leastNatAux_le (P : Nat → Prop) : ∀ n, leastNatAux P n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by unfold leastNatAux; have := leastNatAux_le P n; split <;> omega

private theorem leastNatAux_spec (P : Nat → Prop) :
    ∀ n m, m ≤ n → P m → P (leastNatAux P n) ∧ leastNatAux P n ≤ m
  | 0, m, hm, hPm => by
    have rflm : m = 0 := by omega
    subst rflm
    exact ⟨hPm, Nat.le_refl 0⟩
  | n + 1, m, hm, hPm => by
    unfold leastNatAux
    by_cases hlt : m ≤ n
    · have ⟨hs, hle⟩ := leastNatAux_spec P n m hlt hPm
      split
      · exact ⟨hs, hle⟩
      · exact absurd hs ‹_›
    · have rflm : m = n + 1 := by omega
      subst rflm
      split
      · rename_i hsat
        exact ⟨hsat, Nat.le_trans (leastNatAux_le P n) (by omega)⟩
      · exact ⟨hPm, Nat.le_refl _⟩

private noncomputable def leastNat (P : Nat → Prop) : Nat :=
  letI := Classical.propDecidable
  if h : ∃ n, P n then leastNatAux P (Classical.choose h) else 0

private theorem leastNat_spec {P : Nat → Prop} (h : ∃ n, P n) : P (leastNat P) := by
  unfold leastNat
  simp only [h, ↓reduceDIte]
  exact (leastNatAux_spec P _ _ (Nat.le_refl _) (Classical.choose_spec h)).1

private theorem leastNat_min {P : Nat → Prop} {m : Nat} (hm : P m) : leastNat P ≤ m := by
  have h : ∃ n, P n := ⟨m, hm⟩
  unfold leastNat
  simp only [h, ↓reduceDIte]
  by_cases hle : m ≤ Classical.choose h
  · exact (leastNatAux_spec P _ m hle hm).2
  · exact Nat.le_trans (leastNatAux_le P _) (by omega)

private def KahnRankPred (kr : KahnRun3) (inp : List W32 × List W32)
    (bio : BioSystem) (r : Nat) : Prop :=
  ∃ bio0 clk0 clk1 p0 p1 p2,
    KahnMatches kr inp bio0 clk0 clk1 p0 p1 p2 bio ∧
    r = (kr.sk.tags0.length - p0) + (kr.sk.tags1.length - p1) + (kr.sk.tags2.length - p2)

noncomputable def KahnRun3.rank (kr : KahnRun3) (inp : List W32 × List W32)
    (bio : BioSystem) : Nat :=
  leastNat (KahnRankPred kr inp bio)

private theorem rank_viewEq (kr : KahnRun3) (inp : List W32 × List W32) {s₁ s₂ : BioSystem}
    (hv : BioCryptoViewEq s₁ s₂) : kr.rank inp s₁ = kr.rank inp s₂ := by
  have hEq : KahnRankPred kr inp s₁ = KahnRankPred kr inp s₂ := by
    funext r
    exact propext
      ⟨fun ⟨b0, c0, c1, p0, p1, p2, hm, hr⟩ =>
        ⟨b0, c0, c1, p0, p1, p2, kahnMatches_viewEq hv hm, hr⟩,
       fun ⟨b0, c0, c1, p0, p1, p2, hm, hr⟩ =>
        ⟨b0, c0, c1, p0, p1, p2, kahnMatches_viewEq hv.symm hm, hr⟩⟩
  simp [KahnRun3.rank, hEq]

theorem KahnRun3.fair_terminates (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32)
    {inp : List W32 × List W32} {bio0 : BioSystem}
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
    (fun _ _ hv => rank_viewEq kr inp hv)
    (fun bio cid clk hInv hen => by
      rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
      obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
        leastNat_spec (P := KahnRankPred kr inp bio) ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
      obtain ⟨c0'', c1'', r0, r1, r2, hm'', hle0, hle1, hle2⟩ :=
        kahnMatches_coreStep hm' cid clk hen
      have hLe := leastNat_min (P := KahnRankPred kr inp (stepSystem bio (.coreStep cid clk)).1)
        ⟨b0', c0'', c1'', r0, r1, r2, hm'', rfl⟩
      change leastNat _ ≤ leastNat _
      omega)
    (fun bio hInv hz => by
      rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
      obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
        leastNat_spec (P := KahnRankPred kr inp bio) ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
      have hBnd := kr.sk.hBounds q0 q1 q2 hm'.2.2.2.1
      change leastNat _ = 0 at hz
      exact (core0At_info hm'.2.2.2.2.1 hBnd.1).1 (by omega))
    tr evs h0 hEv hStep hFair

/-! ## 4. Deadlock-Freedom (`StaticKahn3.kahn_progress`), `CoreFair` Liveness & `stepCore` Lift -/

private theorem count_take_mono (ts : List CommTag) (x : CommTag) {a b : Nat} (hab : a ≤ b) :
    (ts.take a).count x ≤ (ts.take b).count x := by
  have h1 : (ts.take b).count x = ((ts.take b).take a ++ (ts.take b).drop a).count x :=
    congrArg (List.count x) (List.take_append_drop a (ts.take b)).symm
  rw [List.count_append, List.take_take, Nat.min_eq_left hab] at h1
  omega

private theorem staticWave_find_frontier (sk : StaticKahn3) {w : List (Fin 3)}
    {a b : Nat × Nat × Nat} (hw : StaticWave sk.tags0 sk.tags1 sk.tags2 w a b)
    {p0 p1 p2 : Nat} (hSa : sk.SInv a.1 a.2.1 a.2.2)
    (hle0 : a.1 ≤ p0) (hle1 : a.2.1 ≤ p1) (hle2 : a.2.2 ≤ p2)
    (hNotAll : ¬ (b.1 ≤ p0 ∧ b.2.1 ≤ p1 ∧ b.2.2 ≤ p2)) :
    ∃ w0 w1 w2, sk.SInv w0 w1 w2 ∧ w0 ≤ p0 ∧ w1 ≤ p1 ∧ w2 ≤ p2 ∧
      ((∃ h0 : p0 < sk.tags0.length, w0 = p0 ∧
          kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 w0 w1 w2 (sk.tags0[p0]'h0)) ∨
       (∃ h1 : p1 < sk.tags1.length, w1 = p1 ∧
          kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 w0 w1 w2 (sk.tags1[p1]'h1)) ∨
       (∃ h2 : p2 < sk.tags2.length, w2 = p2 ∧
          kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 w0 w1 w2 (sk.tags2[p2]'h2))) := by
  induction hw with
  | nil s => exact absurd ⟨hle0, hle1, hle2⟩ hNotAll
  | step0 hp hen hrest ih =>
    rename_i a0 a1 a2 _ _
    by_cases heq : a0 = p0
    · exact ⟨a0, a1, a2, hSa, hle0, hle1, hle2, .inl ⟨heq ▸ hp, heq, heq ▸ hen⟩⟩
    · exact ih (sk.hStep0 a0 a1 a2 hSa hp hen) (by dsimp only at hle0 ⊢; omega) hle1 hle2 hNotAll
  | step1 hp hen hrest ih =>
    rename_i a0 a1 a2 _ _
    by_cases heq : a1 = p1
    · exact ⟨a0, a1, a2, hSa, hle0, hle1, hle2, .inr (.inl ⟨heq ▸ hp, heq, heq ▸ hen⟩)⟩
    · exact ih (sk.hStep1 a0 a1 a2 hSa hp hen) hle0 (by dsimp only at hle1 ⊢; omega) hle2 hNotAll
  | step2 hp hen hrest ih =>
    rename_i a0 a1 a2 _ _
    by_cases heq : a2 = p2
    · exact ⟨a0, a1, a2, hSa, hle0, hle1, hle2, .inr (.inr ⟨heq ▸ hp, heq, heq ▸ hen⟩)⟩
    · exact ih (sk.hStep2 a0 a1 a2 hSa hp hen) hle0 hle1 (by dsimp only at hle2 ⊢; omega) hNotAll

private theorem tagEnabled_lift_of_frontier (sk : StaticKahn3)
    {w0 w1 w2 p0 p1 p2 : Nat} (hSw : sk.SInv w0 w1 w2) (hSp : sk.SInv p0 p1 p2)
    (hle0 : w0 ≤ p0) (hle1 : w1 ≤ p1) (hle2 : w2 ≤ p2)
    (hWaitClr : ∀ q0 q1 q2, sk.SInv q0 q1 q2 → ∀ (cid : Fin 3) (b : Fin 3),
      let ts := match cid.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2
      let q := match cid.val with | 0 => q0 | 1 => q1 | _ => q2
      (hq : q < ts.length) → ts[q]'hq = .waitEv b →
      (cid.val ≠ 0 → countClrEv sk.tags0 b q0 = 0) ∧
      (cid.val ≠ 1 → countClrEv sk.tags1 b q1 = 0) ∧
      (cid.val ≠ 2 → countClrEv sk.tags2 b q2 = 0))
    (cid : Fin 3)
    (heq : (match cid.val with | 0 => w0 | 1 => w1 | _ => w2) =
      (match cid.val with | 0 => p0 | 1 => p1 | _ => p2))
    (hp : (match cid.val with | 0 => p0 | 1 => p1 | _ => p2) <
      (match cid.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2).length)
    (hen : kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 w0 w1 w2
      ((match cid.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
        match cid.val with | 0 => p0 | 1 => p1 | _ => p2]'hp)) :
    kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2
      ((match cid.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
        match cid.val with | 0 => p0 | 1 => p1 | _ => p2]'hp) := by
  generalize htg :
    (match cid.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2)[
      match cid.val with | 0 => p0 | 1 => p1 | _ => p2]'hp = tag
  rw [htg] at hen
  cases tag with
  | push f =>
    simp only [kahnTagEnabled] at hen ⊢
    have hpP := sk.hPushIdx p0 p1 p2 hSp cid f hp htg
    have hpW := sk.hPushIdx w0 w1 w2 hSw cid f (heq.symm ▸ hp) (by
      simpa [heq] using htg)
    have hEqP : x25519InitFifoLen f + countPush sk.tags0 f p0 + countPush sk.tags1 f p1 +
        countPush sk.tags2 f p2 =
        x25519InitFifoLen f + countPush sk.tags0 f w0 + countPush sk.tags1 f w1 +
        countPush sk.tags2 f w2 := by
      rw [hpP, hpW, heq]
    have := count_take_mono sk.tags0 (.pop f) hle0
    have := count_take_mono sk.tags1 (.pop f) hle1
    have := count_take_mono sk.tags2 (.pop f) hle2
    unfold countPop at hen ⊢
    omega
  | pop f =>
    simp only [kahnTagEnabled] at hen ⊢
    have hrP := sk.hPopIdx p0 p1 p2 hSp cid f hp htg
    have hrW := sk.hPopIdx w0 w1 w2 hSw cid f (heq.symm ▸ hp) (by simpa [heq] using htg)
    have hEqR : countPop sk.tags0 f p0 + countPop sk.tags1 f p1 + countPop sk.tags2 f p2 =
        countPop sk.tags0 f w0 + countPop sk.tags1 f w1 + countPop sk.tags2 f w2 := by
      rw [hrP, hrW, heq]
    have := count_take_mono sk.tags0 (.push f) hle0
    have := count_take_mono sk.tags1 (.push f) hle1
    have := count_take_mono sk.tags2 (.push f) hle2
    unfold countPush at hen ⊢
    omega
  | waitEv b =>
    simp only [kahnTagEnabled] at hen ⊢
    have ⟨hc0p, hc1p, hc2p⟩ := hWaitClr p0 p1 p2 hSp cid b hp htg
    have ⟨hc0w, hc1w, hc2w⟩ :=
      hWaitClr w0 w1 w2 hSw cid b (heq.symm ▸ hp) (by simpa [heq] using htg)
    have hEqC : countClrEv sk.tags0 b p0 + countClrEv sk.tags1 b p1 + countClrEv sk.tags2 b p2 =
        countClrEv sk.tags0 b w0 + countClrEv sk.tags1 b w1 + countClrEv sk.tags2 b w2 := by
      match cid with
      | ⟨0, _⟩ =>
        change w0 = p0 at heq
        rw [hc1p (by simp), hc2p (by simp), hc1w (by simp), hc2w (by simp), heq]
      | ⟨1, _⟩ =>
        change w1 = p1 at heq
        rw [hc0p (by simp), hc2p (by simp), hc0w (by simp), hc2w (by simp), heq]
      | ⟨2, _⟩ =>
        change w2 = p2 at heq
        rw [hc0p (by simp), hc1p (by simp), hc0w (by simp), hc1w (by simp), heq]
    have := count_take_mono sk.tags0 (.setEv b) hle0
    have := count_take_mono sk.tags1 (.setEv b) hle1
    have := count_take_mono sk.tags2 (.setEv b) hle2
    unfold countSetEv at hen ⊢
    omega
  | _ => trivial

theorem StaticKahn3.kahn_progress (sk : StaticKahn3)
    (hWaitClr : ∀ q0 q1 q2, sk.SInv q0 q1 q2 → ∀ (cid : Fin 3) (b : Fin 3),
      let ts := match cid.val with | 0 => sk.tags0 | 1 => sk.tags1 | _ => sk.tags2
      let q := match cid.val with | 0 => q0 | 1 => q1 | _ => q2
      (hq : q < ts.length) → ts[q]'hq = .waitEv b →
      (cid.val ≠ 0 → countClrEv sk.tags0 b q0 = 0) ∧
      (cid.val ≠ 1 → countClrEv sk.tags1 b q1 = 0) ∧
      (cid.val ≠ 2 → countClrEv sk.tags2 b q2 = 0))
    {p0 p1 p2 : Nat} (hS : sk.SInv p0 p1 p2)
    (hRem : p0 < sk.tags0.length ∨ p1 < sk.tags1.length ∨ p2 < sk.tags2.length) :
    (∃ h0 : p0 < sk.tags0.length,
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags0[p0]'h0)) ∨
    (∃ h1 : p1 < sk.tags1.length,
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags1[p1]'h1)) ∨
    (∃ h2 : p2 < sk.tags2.length,
        kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags2[p2]'h2)) := by
  have hNotAll : ¬ (sk.tags0.length ≤ p0 ∧ sk.tags1.length ≤ p1 ∧ sk.tags2.length ≤ p2) := by
    omega
  obtain ⟨w0, w1, w2, hSw, hle0, hle1, hle2, hFront⟩ :=
    staticWave_find_frontier sk sk.hWaveEnd sk.hInit (Nat.zero_le p0) (Nat.zero_le p1)
      (Nat.zero_le p2) hNotAll
  rcases hFront with ⟨h0, heq0, hen0⟩ | ⟨h1, heq1, hen1⟩ | ⟨h2, heq2, hen2⟩
  · exact .inl ⟨h0, tagEnabled_lift_of_frontier sk hSw hS hle0 hle1 hle2 hWaitClr 0 heq0 h0 hen0⟩
  · exact .inr (.inl ⟨h1,
      tagEnabled_lift_of_frontier sk hSw hS hle0 hle1 hle2 hWaitClr 1 heq1 h1 hen1⟩)
  · exact .inr (.inr ⟨h2,
      tagEnabled_lift_of_frontier sk hSw hS hle0 hle1 hle2 hWaitClr 2 heq2 h2 hen2⟩)

theorem KahnRun3.fair_terminates_of_coreFair (kr : KahnRun3)
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32)
    (hWaitClr : ∀ q0 q1 q2, kr.sk.SInv q0 q1 q2 → ∀ (cid : Fin 3) (b : Fin 3),
      let ts := match cid.val with | 0 => kr.sk.tags0 | 1 => kr.sk.tags1 | _ => kr.sk.tags2
      let q := match cid.val with | 0 => q0 | 1 => q1 | _ => q2
      (hq : q < ts.length) → ts[q]'hq = .waitEv b →
      (cid.val ≠ 0 → countClrEv kr.sk.tags0 b q0 = 0) ∧
      (cid.val ≠ 1 → countClrEv kr.sk.tags1 b q1 = 0) ∧
      (cid.val ≠ 2 → countClrEv kr.sk.tags2 b q2 = 0))
    {inp : List W32 × List W32} {bio0 : BioSystem}
    (hInp : inp.1.length = 8 ∧ inp.2.length = 8)
    (hReady : CryptoBioReadyState 7#4 (TargetImemsLoaded .x25519_3bio) bio0)
    (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (h0 : tr 0 = feedX25519Inputs inp bio0) (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : KrakenKit.ActiveCoresFair evs 7#4) :
    LeadsTo (fun _ => True)
      (fun i => KahnDone3 (tr i) ∧
        ((tr i).shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords inp.1 inp.2 ∧
        ((tr i).shared.fifos.get ⟨3, by decide⟩).entries.length = 1) := by
  let spec := kr.toMultiCoreSpec hLastPc
  have hRankView (s₁ s₂ : BioSystem) (hv : BioCryptoViewEq s₁ s₂) := rank_viewEq kr inp hv
  have hInv0 : kr.Inv inp (tr 0) :=
    h0 ▸ ⟨bio0, 0#30, 0#30, 0, 0, 0, kahnMatches_init kr hInp.1 hInp.2 hReady⟩
  have hInvPres (s : BioSystem) (ev : BioEvent) (hInv : kr.Inv inp s)
      (hE : IsCryptoEnvBioEvent ev) : kr.Inv inp (stepSystem s ev).1 := by
    cases ev with
    | pinChange p => exact spec.inv_viewEq inp _ _ (stepSystem_pinChange_viewEq s p) hInv
    | quantumTick m clks =>
      exact spec.inv_viewEq inp _ _
        (stepSystem_quantumTick_viewEq s m clks (spec.no_quantum inp s hInv)) hInv
    | coreStep cid clk =>
      by_cases hen : s.coreEnabled.get cid = true
      · exact spec.coreStep_preserves inp s cid clk hInv hen
      · simpa [stepSystem, Bool.eq_false_iff.mpr hen] using hInv
    | dmaReqSet _ | host _ => cases hE
  have hMono (s : BioSystem) (ev : BioEvent) (hInv : kr.Inv inp s)
      (hE : IsCryptoEnvBioEvent ev) : kr.rank inp (stepSystem s ev).1 ≤ kr.rank inp s := by
    cases ev with
    | pinChange p =>
      rw [← hRankView _ _ (stepSystem_pinChange_viewEq s p)]
      exact Nat.le_refl _
    | quantumTick m clks =>
      rw [← hRankView _ _ (stepSystem_quantumTick_viewEq s m clks (spec.no_quantum inp s hInv))]
      exact Nat.le_refl _
    | coreStep cid clk =>
      rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
      obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
        leastNat_spec (P := KahnRankPred kr inp s) ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
      rcases kahnMatches_coreStep_unblocked hm' cid clk with ⟨hNoOp, _⟩ |
        ⟨c0'', c1'', r0, r1, r2, hm'', h0', h1', h2', _⟩
      · rw [hNoOp]
        exact Nat.le_refl _
      · have hLe := leastNat_min (P := KahnRankPred kr inp (stepSystem s (.coreStep cid clk)).1)
          ⟨b0', c0'', c1'', r0, r1, r2, hm'', rfl⟩
        change leastNat _ ≤ leastNat _
        omega
    | dmaReqSet _ | host _ => cases hE
  refine KrakenKit.fair_terminates_of_enabled_coreFair_post
    (Inv := kr.Inv inp)
    (Post := fun s => KahnDone3 s ∧
      (s.shared.fifos.get ⟨2, by decide⟩).entries = x25519SpecWords inp.1 inp.2 ∧
      (s.shared.fifos.get ⟨3, by decide⟩).entries.length = 1)
    (Enabled := fun s cid =>
      ∀ s', BioCryptoViewEq s s' → ∀ clk, kr.rank inp (stepSystem s' (.coreStep cid clk)).1 <
        kr.rank inp s')
    (rank := kr.rank inp) (EvOk := IsCryptoEnvBioEvent) (activeMask := 7#4)
    hInv0 hEv hStep hInvPres hMono ?_ ?_ (fun s _ clk _ hEn => hEn s (BioCryptoViewEq.refl s) clk)
    hFair ?_
  · intro s hInv hPos
    rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
    obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
      leastNat_spec (P := KahnRankPred kr inp s) ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
    have hBnd := kr.sk.hBounds q0 q1 q2 hm'.2.2.2.1
    have hRem : q0 < kr.sk.tags0.length ∨ q1 < kr.sk.tags1.length ∨ q2 < kr.sk.tags2.length := by
      change 0 < leastNat _ at hPos
      omega
    have hMkEn (cid : CoreId) (hAct : (7#4 : BitVec 4).getLsbD cid.val = true)
        (hNotBlk : ∀ s' clk, ¬((stepSystem s' (.coreStep cid clk)).1 = s' ∧
          (cid = 0 → ∀ hp, ¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 q0 q1 q2
            (kr.sk.tags0[q0]'hp)) ∧
          (cid = 1 → ∀ hp, ¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 q0 q1 q2
            (kr.sk.tags1[q1]'hp)) ∧
          (cid = 2 → ∀ hp, ¬ kahnTagEnabled kr.sk.tags0 kr.sk.tags1 kr.sk.tags2 q0 q1 q2
            (kr.sk.tags2[q2]'hp)))) :
        ∃ c : CoreId, (7#4 : BitVec 4).getLsbD c.val = true ∧
          ∀ s', BioCryptoViewEq s s' → ∀ clk,
            kr.rank inp (stepSystem s' (.coreStep c clk)).1 < kr.rank inp s' := by
      refine ⟨cid, hAct, fun s' hv clk => ?_⟩
      rw [← hRankView s s' hv]
      rcases kahnMatches_coreStep_unblocked (kahnMatches_viewEq hv hm') cid clk with
        hB | ⟨c0'', c1'', r0, r1, r2, hm'', h0', h1', h2', hlt⟩
      · exact absurd hB (hNotBlk s' clk)
      · have hBnd' := kr.sk.hBounds r0 r1 r2 hm''.2.2.2.1
        have hLe := leastNat_min (P := KahnRankPred kr inp (stepSystem s' (.coreStep cid clk)).1)
          ⟨b0', c0'', c1'', r0, r1, r2, hm'', rfl⟩
        change leastNat _ < leastNat _
        omega
    rcases kr.sk.kahn_progress hWaitClr hm'.2.2.2.1 hRem with
      ⟨hq0, hEn0⟩ | ⟨hq1, hEn1⟩ | ⟨hq2, hEn2⟩
    · exact hMkEn 0 (by decide) fun _ _ h => absurd hEn0 (h.2.1 rfl hq0)
    · exact hMkEn 1 (by decide) fun _ _ h => absurd hEn1 (h.2.2.1 rfl hq1)
    · exact hMkEn 2 (by decide) fun _ _ h => absurd hEn2 (h.2.2.2 rfl hq2)
  · intro s ev cid hInv hE hEn hSame
    have hv : BioCryptoViewEq s (stepSystem s ev).1 := by
      cases ev with
      | pinChange p => exact stepSystem_pinChange_viewEq s p
      | quantumTick m clks =>
        exact stepSystem_quantumTick_viewEq s m clks (spec.no_quantum inp s hInv)
      | coreStep c' clk' =>
        rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
        obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
          leastNat_spec (P := KahnRankPred kr inp s) ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
        rcases kahnMatches_coreStep_unblocked hm' c' clk' with
          ⟨hNoOp, _⟩ | ⟨c0'', c1'', r0, r1, r2, hm'', h0', h1', h2', hlt⟩
        · rw [hNoOp]; exact BioCryptoViewEq.refl s
        · exfalso
          have hBnd' := kr.sk.hBounds r0 r1 r2 hm''.2.2.2.1
          have hLe := leastNat_min (P := KahnRankPred kr inp (stepSystem s (.coreStep c' clk')).1)
            ⟨b0', c0'', c1'', r0, r1, r2, hm'', rfl⟩
          change leastNat _ = leastNat _ at hSame
          omega
      | dmaReqSet _ | host _ => cases hE
    exact fun s' hv' => hEn s' (hv.trans hv')
  · intro s hInv hz
    rcases hInv with ⟨b0, c0, c1, p0, p1, p2, hm⟩
    obtain ⟨b0', c0', c1', q0, q1, q2, hm', hrEq⟩ :=
      leastNat_spec (P := KahnRankPred kr inp s) ⟨_, b0, c0, c1, p0, p1, p2, hm, rfl⟩
    have hBnd := kr.sk.hBounds q0 q1 q2 hm'.2.2.2.1
    change leastNat _ = 0 at hz
    have hq0 : q0 = kr.sk.tags0.length := by omega
    have hDone : KahnDone3 s := (core0At_info hm'.2.2.2.2.1 hBnd.1).1 hq0
    have hOut := spec.done_exact_output inp s ⟨b0', c0', c1', q0, q1, q2, hm'⟩ hDone
    exact ⟨hDone, hOut.1, hOut.2.2⟩

private theorem stepCore_eq_quantum_false (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv)
    (h1 : (stepCore cid c sh { quantum := false, clkCount := env.clkCount }).2.2 ≠
      .blocked .quantum)
    (h2 : (stepCore cid c sh { quantum := false, clkCount := env.clkCount }).2.2 ≠
      .blockedWriteback .quantum) :
    stepCore cid c sh env = stepCore cid c sh { quantum := false, clkCount := env.clkCount } := by
  rcases env with ⟨q, clk⟩
  cases q
  · rfl
  · dsimp only at h1 h2 ⊢
    unfold stepCore at h1 h2 ⊢
    cases ht : c.trapped
    · simp_ite [ht] at h1 h2 ⊢
      cases hpw : c.pendingWb with
      | some wb =>
        simp only [hpw] at h1 h2 ⊢
        cases hrd : wb.rd <;> simp only [checkWriteBlock, hrd] at h1 ⊢
        exact absurd rfl h1
      | none =>
        simp only [hpw] at h1 h2 ⊢
        cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
            (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
        | none => rfl
        | some d =>
          simp only [hdec] at h1 h2 ⊢
          have hqr : bioQuantaRd d = false := by
            cases hq : bioQuantaRd d
            · rfl
            · simp [checkReadBlock, hq] at h1
          rw [show checkReadBlock c sh { quantum := true, clkCount := clk } d =
              checkReadBlock c sh { quantum := false, clkCount := clk } d by
            simp [checkReadBlock, hqr]]
          cases hrb : checkReadBlock c sh { quantum := false, clkCount := clk } d with
          | some _ => rfl
          | none =>
            simp only [hrb] at h1 h2 ⊢
            rw [show buildKrakenEvalRegs cid c sh { quantum := true, clkCount := clk } d =
                buildKrakenEvalRegs cid c sh { quantum := false, clkCount := clk } d by
              unfold buildKrakenEvalRegs
              have hr : ∀ r, readBioReg cid c sh { quantum := true, clkCount := clk } r =
                  readBioReg cid c sh { quantum := false, clkCount := clk } r := fun r => by
                cases r <;> rfl
              simp [hr]]
            cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
                (buildKrakenEvalRegs cid c sh { quantum := false, clkCount := clk } d)
                (c.pc &&& ~~~1#32) d with
            | none => rfl
            | some res =>
              rcases res with ⟨nextPc, wbVal?, shM⟩
              simp only [hdp] at h1 h2 ⊢
              cases hrd : d.rd with
              | none => rfl
              | some rd =>
                cases hwb : wbVal? with
                | none => rfl
                | some wdata =>
                  simp only [hrd, hwb] at h1 h2 ⊢
                  cases rd <;> simp only [checkWriteBlock] at h1 h2 ⊢
                  cases hs : hasSideEffectOrVolatileRead d <;> simp [hs] at h1 h2
    · rfl

theorem KahnRun3.stepCore_preserves (kr : KahnRun3)
    {inp : List W32 × List W32} {bio : BioSystem}
    (hInv : kr.Inv inp bio) (cid : CoreId) (hAct : (7#4 : BitVec 4).getLsbD cid.val = true)
    (env : BioCoreEnv) :
    let (c', sh', _) := stepCore cid (bio.cores.get cid) bio.shared env
    kr.Inv inp { bio with cores := bio.cores.set cid c', shared := sh' } := by
  rcases hInv with ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩
  have hen : bio.coreEnabled.get cid = true := by
    rw [hm.2.2.2.2.2.2.2.2.1, hm.2.2.1.1 cid]
    exact hAct
  have hNoQ := kahnMatches_no_quantum hm cid hen
  have hNoQClk :
      (stepCore cid (bio.cores.get cid) bio.shared
        { quantum := false, clkCount := env.clkCount }).2.2 ≠ .blocked .quantum ∧
      (stepCore cid (bio.cores.get cid) bio.shared
        { quantum := false, clkCount := env.clkCount }).2.2 ≠ .blockedWriteback .quantum := by
    have hEq := stepCore_status_gpio_clk_irrel cid (bio.cores.get cid) bio.shared false 0#30
      env.clkCount bio.shared.gpio
    rw [show ({ bio.shared with gpio := bio.shared.gpio } : BioSharedState) = bio.shared from rfl]
      at hEq
    rw [hEq]
    unfold NoQuantumAccess isWaitingQuantum at hNoQ
    constructor <;> intro h <;> simp [h] at hNoQ
  have hEqQ := stepCore_eq_quantum_false cid (bio.cores.get cid) bio.shared env hNoQClk.1 hNoQClk.2
  obtain ⟨c0', c1', q0', q1', q2', hm', _, _, _⟩ := kahnMatches_coreStep hm cid env.clkCount hen
  rcases hsc : stepCore cid (bio.cores.get cid) bio.shared env with ⟨c', sh', st⟩
  rw [show (stepSystem bio (.coreStep cid env.clkCount)).1 =
      { bio with cores := bio.cores.set cid c', shared := sh' } by
    simp [stepSystem, hen, hEqQ.symm.trans hsc]] at hm'
  exact ⟨bio0, c0', c1', q0', q1', q2', hm'⟩

theorem KahnRun3.nonCore0_untrapped (kr : KahnRun3)
    {inp : List W32 × List W32} {bio : BioSystem}
    (hInv : kr.Inv inp bio) {cid : CoreId} (hne : cid ≠ 0) :
    (bio.cores.get cid).trapped = false := by
  rcases hInv with ⟨bio0, clk0, clk1, p0, p1, p2, hm⟩
  have hBnd := kr.sk.hBounds p0 p1 p2 hm.2.2.2.1
  match cid with
  | ⟨0, _⟩ => exact absurd rfl hne
  | ⟨1, _⟩ =>
    by_cases hlt : p1 < kr.sk.tags1.length
    · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core1At_info hm.2.2.2.2.2.1).2 hlt clk1
      exact hSt.2.2.1
    · exact ((core1At_info hm.2.2.2.2.2.1).1 (by omega)).1.1
  | ⟨2, _⟩ =>
    by_cases hlt : p2 < kr.sk.tags2.length
    · obtain ⟨_, _, _, _, _, hSt, _⟩ := (core2At_info hm.2.2.2.2.2.2.1).2 hlt clk1
      exact hSt.2.2.1
    · exact ((core2At_info hm.2.2.2.2.2.2.1).1 (by omega)).1.1
  | ⟨3, _⟩ =>
    change (bio.cores.get 3).trapped = false
    rw [hm.2.2.2.2.2.2.2.1]; exact hm.2.2.1.2.2.1 3 mask7_3_false

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
