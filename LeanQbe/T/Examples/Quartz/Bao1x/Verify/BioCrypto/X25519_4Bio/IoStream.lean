/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.KahnExec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.SharedSubs

/-!
# Generic IO-Stream Compression & Token-Slice Kahn Engine (`X25519_4Bio.IoStream`)

Factors all payload-independent Kahn FIFO/event plumbing out of `ProtocolComm`:
1. Pure IO-op compression (`isIoOp`, `ioOps`, `ioPos`, `ioFlags`), eliminating all `.pure` and
   `.readClk` instructions from the shared-state invariant.
2. Secret-independent tagged IO tokens (`IoTok`), payload-stream matching (`TokMatch`), and the
   exact FIFO slice invariant (`SliceInv`), reducing `Kahn4CoreSpec.comm_step` to a pure
   shape-level invariant `OrderEvInv : Vec4 Nat → BitVec 24 → Prop` (zero `BitVec 32` payloads).
3. Automatic pure-gap schedule expansion (`expandWave`), lifting any IO-level unblocked wave
   schedule `ioWave : List CoreId` directly to `SchedUnblocked` over full instruction traces.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective

@[expose] public section

/-! ## 1. Pure IO-Op Compression (`isIoOp`, `ioOps`, `ioPos`, `ioFlags`) -/

/-- True iff `op` interacts with shared FIFOs, event bits, or halts (excludes `.pure`/`.readClk`).
    -/
def isIoOp : BioIoOp → Bool
  | .pure | .readClk => false
  | _ => true

/-- Compressed sequence of non-pure IO ops in a full core trace. -/
def ioOps (tr : List (BitVec 32 × BioIoOp)) : List BioIoOp :=
  (tr.map Prod.snd).filter isIoOp

/-- Number of non-pure IO ops retired in the first `k` instructions of `tr`. -/
def ioPos (tr : List (BitVec 32 × BioIoOp)) (k : Nat) : Nat :=
  ((tr.take k).map Prod.snd).countP isIoOp

/-- Boolean mask marking non-pure IO ops in `tr` (secret-independent for CT traces). -/
def ioFlags (tr : List (BitVec 32 × BioIoOp)) : List Bool :=
  tr.map fun x => isIoOp x.2

/-- Vector of retired IO-op counts across all 4 cores. -/
def ioPosVec (tr : CoreId → List (BitVec 32 × BioIoOp)) (p : Vec4 Nat) : Vec4 Nat :=
  ⟨ioPos (tr 0) (p.get 0), ioPos (tr 1) (p.get 1),
   ioPos (tr 2) (p.get 2), ioPos (tr 3) (p.get 3)⟩

theorem ioOps_append (a b : List (BitVec 32 × BioIoOp)) :
    ioOps (a ++ b) = ioOps a ++ ioOps b := by
  simp [ioOps, List.map_append, List.filter_append]

theorem ioOps_purePcs (pcs : List (BitVec 32)) : ioOps (purePcs pcs) = [] := by
  induction pcs with
  | nil => rfl
  | cons _ rest ih => simp [purePcs, ioOps, isIoOp]

theorem ioFlags_append (a b : List (BitVec 32 × BioIoOp)) :
    ioFlags (a ++ b) = ioFlags a ++ ioFlags b := by
  simp [ioFlags, List.map_append]

theorem ioFlags_purePcs (pcs : List (BitVec 32)) :
    ioFlags (purePcs pcs) = List.replicate pcs.length false := by
  induction pcs with
  | nil => rfl
  | cons _ rest ih =>
    simpa only [purePcs, ioFlags, List.map_cons, isIoOp, List.length_cons,
      List.replicate_succ] using congrArg (false :: ·) ih

theorem ioPos_zero (tr : List (BitVec 32 × BioIoOp)) : ioPos tr 0 = 0 := rfl

theorem ioPos_length (tr : List (BitVec 32 × BioIoOp)) :
    ioPos tr tr.length = (ioOps tr).length := by
  simp [ioPos, ioOps, List.take_length, List.countP_eq_length_filter]

theorem ioPos_le (tr : List (BitVec 32 × BioIoOp)) (k : Nat) :
    ioPos tr k ≤ (ioOps tr).length := by
  unfold ioPos ioOps
  rw [List.countP_eq_length_filter]
  have h : (List.filter isIoOp (List.map Prod.snd tr)).length =
      (List.filter isIoOp (List.map Prod.snd (tr.take k))).length +
      (List.filter isIoOp (List.map Prod.snd (tr.drop k))).length := by
    rw [← List.length_append, ← List.filter_append, ← List.map_append, List.take_append_drop]
  omega

theorem ioPos_eq_of_flags_eq {tr1 tr2 : List (BitVec 32 × BioIoOp)}
    (h : ioFlags tr1 = ioFlags tr2) (k : Nat) : ioPos tr1 k = ioPos tr2 k := by
  have h1 : ∀ (l : List (BitVec 32 × BioIoOp)),
      ((l.map Prod.snd).countP isIoOp) = (ioFlags l).countP id := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp [ioFlags, List.countP_cons, ih]
  unfold ioPos
  rw [h1 (tr1.take k), h1 (tr2.take k)]
  have ht : ∀ (l : List (BitVec 32 × BioIoOp)), ioFlags (l.take k) = (ioFlags l).take k :=
    fun l => by
    simp [ioFlags, List.map_take]
  rw [ht tr1, ht tr2, h]

theorem ioPos_succ_pure (tr : List (BitVec 32 × BioIoOp)) (k : Nat) (hk : k < tr.length)
    (hp : isIoOp (tr[k]'hk).2 = false) :
    ioPos tr (k + 1) = ioPos tr k := by
  unfold ioPos
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.countP_append]
  simp [hp]

theorem ioPos_succ_io (tr : List (BitVec 32 × BioIoOp)) (k : Nat) (hk : k < tr.length)
    (hio : isIoOp (tr[k]'hk).2 = true) :
    ∃ hlt : ioPos tr k < (ioOps tr).length,
      (ioOps tr)[ioPos tr k]'hlt = (tr[k]'hk).2 ∧
      ioPos tr (k + 1) = ioPos tr k + 1 := by
  have hsucc : ioPos tr (k + 1) = ioPos tr k + 1 := by
    unfold ioPos
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.countP_append]
    simp [hio]
  have hsplit : tr = tr.take k ++ [tr[k]'hk] ++ tr.drop (k + 1) := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  have hfilt : ioOps tr = ioOps (tr.take k) ++ [(tr[k]'hk).2] ++ ioOps (tr.drop (k + 1)) := by
    have h1 : ioOps tr = ioOps (tr.take k ++ [tr[k]'hk] ++ tr.drop (k + 1)) :=
      congrArg ioOps hsplit
    rw [h1, ioOps_append, ioOps_append]
    simp [ioOps, hio]
  have hlenPref : (ioOps (tr.take k)).length = ioPos tr k := by
    simp [ioOps, ioPos, List.countP_eq_length_filter]
  have hlt : ioPos tr k < (ioOps tr).length := by
    rw [hfilt]
    simp only [List.length_append, List.length_cons, List.length_nil, hlenPref]
    omega
  refine ⟨hlt, ?_, hsucc⟩
  have hlt2 : ioPos tr k <
      (ioOps (tr.take k) ++ [(tr[k]'hk).2] ++ ioOps (tr.drop (k + 1))).length := hfilt ▸ hlt
  have hget : (ioOps (tr.take k) ++ [(tr[k]'hk).2] ++ ioOps (tr.drop (k + 1)))[ioPos tr k]'hlt2 =
      (tr[k]'hk).2 := by
    rw [List.getElem_append_left (by simp [hlenPref]), List.getElem_append_right (by omega)]
    simp [hlenPref]
  have hidxEq : ∀ (a b : List BioIoOp) (heq : a = b) (i : Nat)
      (ha : i < a.length) (hb : i < b.length), a[i]'ha = b[i]'hb := by
    rintro _ _ rfl _ _ _
    rfl
  exact (hidxEq _ _ hfilt (ioPos tr k) hlt hlt2).trans hget

theorem ioPosVec_get (tr : CoreId → List (BitVec 32 × BioIoOp)) (p : Vec4 Nat) (cid : CoreId) :
    (ioPosVec tr p).get cid = ioPos (tr cid) (p.get cid) := by
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem ioPosVec_set_same (tr : CoreId → List (BitVec 32 × BioIoOp)) (p : Vec4 Nat) (cid : CoreId)
    (v : Nat) :
    ioPosVec tr (p.set cid v) = (ioPosVec tr p).set cid (ioPos (tr cid) v) := by
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-! ## 2. Secret-Independent Tagged IO Tokens & FIFO Slice Invariant -/

/-- Secret-independent IO token: tags each FIFO push/pop with its global stream index. -/
inductive IoTok where
  | push (fid : FifoId) (idx : Nat)
  | pushAny (fid : FifoId) (idx : Nat)
  | pop (fid : FifoId) (idx : Nat)
  | evSet (mask : BitVec 24)
  | evClr (mask : BitVec 24)
  | evWait (mask : BitVec 32)
  | halt
  deriving DecidableEq, Repr

/-- Exact match between a secret-independent `IoTok` and a concrete `BioIoOp` under global
    FIFO word streams `S : FifoId → List (Option (BitVec 32))`. -/
def TokMatch (S : FifoId → List (Option (BitVec 32))) : IoTok → BioIoOp → Prop
  | .push fid idx, .fifoPush fid' v => fid = fid' ∧ (S fid).getD idx none = some v
  | .pushAny fid idx, .fifoPushAny fid' =>
      fid = fid' ∧ idx < (S fid).length ∧ (S fid).getD idx none = none
  | .pop fid idx, .fifoPop fid' v => fid = fid' ∧ (S fid).getD idx none = some v
  | .evSet m, .evSet m' => m = m'
  | .evClr m, .evClr m' => m = m'
  | .evWait m, .evWait m' => m = m'
  | .halt, .halt => True
  | _, _ => False

/-- Elementwise token match between a token list `ts` and an IO-op list `ops`. -/
def TokListMatch (S : FifoId → List (Option (BitVec 32)))
    (ts : List IoTok) (ops : List BioIoOp) : Prop :=
  ts.length = ops.length ∧
  ∀ (i : Nat) (h1 : i < ts.length) (h2 : i < ops.length), TokMatch S (ts[i]'h1) (ops[i]'h2)

theorem tokListMatch_nil (S : FifoId → List (Option (BitVec 32))) :
    TokListMatch S [] [] := ⟨rfl, fun _ h1 _ => absurd h1 (Nat.not_lt_zero _)⟩

theorem tokListMatch_cons {S : FifoId → List (Option (BitVec 32))} {t : IoTok} {op : BioIoOp}
    {ts : List IoTok} {ops : List BioIoOp}
    (h1 : TokMatch S t op) (h2 : TokListMatch S ts ops) :
    TokListMatch S (t :: ts) (op :: ops) := by
  refine ⟨by simp [h2.1], fun i hi1 hi2 => ?_⟩
  cases i with
  | zero => exact h1
  | succ j => exact h2.2 j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

theorem tokListMatch_append {S : FifoId → List (Option (BitVec 32))}
    {ts1 ts2 : List IoTok} {ops1 ops2 : List BioIoOp}
    (h1 : TokListMatch S ts1 ops1) (h2 : TokListMatch S ts2 ops2) :
    TokListMatch S (ts1 ++ ts2) (ops1 ++ ops2) := by
  refine ⟨by simp [h1.1, h2.1], fun i hi1 hi2 => ?_⟩
  by_cases hlt : i < ts1.length
  · have hlt' : i < ops1.length := h1.1 ▸ hlt
    rw [List.getElem_append_left hlt, List.getElem_append_left hlt']
    exact h1.2 i hlt hlt'
  · have hge1 : ts1.length ≤ i := Nat.le_of_not_lt hlt
    have hge2 : ops1.length ≤ i := h1.1 ▸ hge1
    rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
    have hidx : i - ts1.length = i - ops1.length := by rw [h1.1]
    have hlt2 : i - ts1.length < ts2.length := by
      simp only [List.length_append] at hi1
      omega
    simpa only [hidx] using h2.2 (i - ts1.length) hlt2 (h2.1 ▸ hlt2)

/-- Count pushes to `fid` in a token list. -/
def countTokPush (fid : FifoId) : List IoTok → Nat
  | [] => 0
  | .push f _ :: rest => (if f = fid then 1 else 0) + countTokPush fid rest
  | .pushAny f _ :: rest => (if f = fid then 1 else 0) + countTokPush fid rest
  | _ :: rest => countTokPush fid rest

/-- Count pops from `fid` in a token list. -/
def countTokPop (fid : FifoId) : List IoTok → Nat
  | [] => 0
  | .pop f _ :: rest => (if f = fid then 1 else 0) + countTokPop fid rest
  | _ :: rest => countTokPop fid rest

theorem countTokPush_append (fid : FifoId) (a b : List IoTok) :
    countTokPush fid (a ++ b) = countTokPush fid a + countTokPush fid b := by
  induction a with
  | nil => simp [countTokPush]
  | cons x xs ih => cases x <;> simp [countTokPush, ih, Nat.add_assoc]

theorem countTokPop_append (fid : FifoId) (a b : List IoTok) :
    countTokPop fid (a ++ b) = countTokPop fid a + countTokPop fid b := by
  induction a with
  | nil => simp [countTokPop]
  | cons x xs ih => cases x <;> simp [countTokPop, ih, Nat.add_assoc]

theorem countTokPush_take_succ (fid : FifoId) (ts : List IoTok) (k : Nat) (hk : k < ts.length) :
    countTokPush fid (ts.take (k + 1)) =
      countTokPush fid (ts.take k) +
        match ts[k]'hk with
        | .push f _ | .pushAny f _ => if f = fid then 1 else 0
        | _ => 0 := by
  rw [List.take_succ_eq_append_getElem hk, countTokPush_append]
  cases ts[k]'hk <;> simp [countTokPush]

theorem countTokPop_take_succ (fid : FifoId) (ts : List IoTok) (k : Nat) (hk : k < ts.length) :
    countTokPop fid (ts.take (k + 1)) =
      countTokPop fid (ts.take k) +
        match ts[k]'hk with
        | .pop f _ => if f = fid then 1 else 0
        | _ => 0 := by
  rw [List.take_succ_eq_append_getElem hk, countTokPop_append]
  cases ts[k]'hk <;> simp [countTokPop]

/-- Total words pushed into `fid` across initial preload `initLen` and all 4 cores at IO progress
    `q`. -/
def totPush (initLen : Vec4 Nat) (toks : CoreId → List IoTok) (q : Vec4 Nat) (fid : FifoId) : Nat :=
  initLen.get fid +
  countTokPush fid ((toks 0).take (q.get 0)) +
  countTokPush fid ((toks 1).take (q.get 1)) +
  countTokPush fid ((toks 2).take (q.get 2)) +
  countTokPush fid ((toks 3).take (q.get 3))

/-- Total words popped from `fid` across all 4 cores at IO progress `q`. -/
def totPop (toks : CoreId → List IoTok) (q : Vec4 Nat) (fid : FifoId) : Nat :=
  countTokPop fid ((toks 0).take (q.get 0)) +
  countTokPop fid ((toks 1).take (q.get 1)) +
  countTokPop fid ((toks 2).take (q.get 2)) +
  countTokPop fid ((toks 3).take (q.get 3))

theorem totPush_set_succ (initLen : Vec4 Nat) (toks : CoreId → List IoTok) (q : Vec4 Nat)
    (cid : CoreId) (hk : q.get cid < (toks cid).length) (fid : FifoId) :
    totPush initLen toks (q.set cid (q.get cid + 1)) fid =
      totPush initLen toks q fid +
        match (toks cid)[q.get cid]'hk with
        | .push f _ | .pushAny f _ => if f = fid then 1 else 0
        | _ => 0 := by
  have hcid : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl))
    | 3, _ => exact .inr (.inr (.inr rfl))
  rcases q with ⟨q0, q1, q2, q3⟩
  have h0v : (0 : CoreId).val = 0 := rfl
  have h1v : (1 : CoreId).val = 1 := rfl
  have h2v : (2 : CoreId).val = 2 := rfl
  have h3v : (3 : CoreId).val = 3 := rfl
  rcases hcid with rfl | rfl | rfl | rfl
  · simp only [totPush, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPush_take_succ fid (toks 0) q0 hk]
    omega
  · simp only [totPush, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPush_take_succ fid (toks 1) q1 hk]
    omega
  · simp only [totPush, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPush_take_succ fid (toks 2) q2 hk]
    omega
  · simp only [totPush, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPush_take_succ fid (toks 3) q3 hk]
    omega

theorem totPop_set_succ (toks : CoreId → List IoTok) (q : Vec4 Nat)
    (cid : CoreId) (hk : q.get cid < (toks cid).length) (fid : FifoId) :
    totPop toks (q.set cid (q.get cid + 1)) fid =
      totPop toks q fid +
        match (toks cid)[q.get cid]'hk with
        | .pop f _ => if f = fid then 1 else 0
        | _ => 0 := by
  have hcid : cid = 0 ∨ cid = 1 ∨ cid = 2 ∨ cid = 3 := by
    rcases cid with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr (.inl rfl)
    | 2, _ => exact .inr (.inr (.inl rfl))
    | 3, _ => exact .inr (.inr (.inr rfl))
  rcases q with ⟨q0, q1, q2, q3⟩
  have h0v : (0 : CoreId).val = 0 := rfl
  have h1v : (1 : CoreId).val = 1 := rfl
  have h2v : (2 : CoreId).val = 2 := rfl
  have h3v : (3 : CoreId).val = 3 := rfl
  rcases hcid with rfl | rfl | rfl | rfl
  · simp only [totPop, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPop_take_succ fid (toks 0) q0 hk]
    omega
  · simp only [totPop, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPop_take_succ fid (toks 1) q1 hk]
    omega
  · simp only [totPop, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPop_take_succ fid (toks 2) q2 hk]
    omega
  · simp only [totPop, Vec4.get, Vec4.set, h0v, h1v, h2v, h3v] at hk ⊢
    rw [countTokPop_take_succ fid (toks 3) q3 hk]
    omega

/-- Exact FIFO slice invariant: every FIFO `fid` holds the slice of `S fid` from `totPop` to
    `totPush`, with occupancy bounded by `bioFifoDepth` (`8`). -/
def SliceInv (S : FifoId → List (Option (BitVec 32))) (initLen : Vec4 Nat)
    (toks : CoreId → List IoTok) (q : Vec4 Nat) (fifos : Vec4 BioFifo) : Prop :=
  ∀ fid : FifoId,
    totPop toks q fid ≤ totPush initLen toks q fid ∧
    (fifos.get fid).entries.length = totPush initLen toks q fid - totPop toks q fid ∧
    (fifos.get fid).entries.length ≤ bioFifoDepth ∧
    ∀ (i : Nat) (hi : i < (fifos.get fid).entries.length),
      match (S fid).getD (totPop toks q fid + i) none with
      | some v => (fifos.get fid).entries[i]'hi = v
      | none => True

/-- Pure shape-level step contract on `(q, ev)` (ZERO `BitVec 32` payloads!). -/
structure TokOrderSpec (initLen : Vec4 Nat) (toks : CoreId → List IoTok) where
  ordInv : Vec4 Nat → BitVec 24 → Prop
  ord_init : ordInv ⟨0, 0, 0, 0⟩ 0#24
  ord_step : ∀ (q : Vec4 Nat) (ev : BitVec 24) (cid : CoreId) (hk : q.get cid < (toks cid).length),
    ordInv q ev →
    (∀ fid, totPop toks q fid ≤ totPush initLen toks q fid ∧
      totPush initLen toks q fid - totPop toks q fid ≤ bioFifoDepth) →
    let q' := q.set cid (q.get cid + 1)
    match (toks cid)[q.get cid]'hk with
    | .push fid idx | .pushAny fid idx =>
        totPush initLen toks q fid - totPop toks q fid < bioFifoDepth →
        totPush initLen toks q fid = idx ∧ ordInv q' ev
    | .pop fid idx =>
        totPop toks q fid < totPush initLen toks q fid →
        totPop toks q fid = idx ∧ ordInv q' ev
    | .evSet mask => ordInv q' (ev ||| mask)
    | .evClr mask => ordInv q' (ev &&& ~~~mask)
    | .evWait mask => (mask &&& ev.zeroExtend 32) ≠ 0#32 → ordInv q' ev
    | .halt => cid = 0 ∧ q.get 0 + 1 = (toks 0).length ∧ ordInv q' ev

/-- Combined communication invariant over full trace progress `p : Vec4 Nat` and `BioSharedState`.
    -/
def TokCommInv (S : FifoId → List (Option (BitVec 32))) (initLen : Vec4 Nat)
    (toks : CoreId → List IoTok) (ord : TokOrderSpec initLen toks)
    (tr : CoreId → List (BitVec 32 × BioIoOp))
    (p : Vec4 Nat) (sh : BioSharedState) : Prop :=
  let q := ioPosVec tr p
  SliceInv S initLen toks q sh.fifos ∧ ord.ordInv q sh.eventBits ∧ sh.fifoEvents = {}

theorem tokCommInv_eq (S : FifoId → List (Option (BitVec 32))) (initLen : Vec4 Nat)
    (toks : CoreId → List IoTok) (ord : TokOrderSpec initLen toks)
    (tr : CoreId → List (BitVec 32 × BioIoOp))
    (p : Vec4 Nat) (sh₁ sh₂ : BioSharedState)
    (heq : SharedCommStateEq sh₁ sh₂) (h : TokCommInv S initLen toks ord tr p sh₁) :
    TokCommInv S initLen toks ord tr p sh₂ := by
  unfold TokCommInv at h ⊢
  rw [← heq.1, ← heq.2.1, ← heq.2.2.1]
  exact h

theorem aggregatedEvents_of_fifoEvents_empty (sh : BioSharedState) (h : sh.fifoEvents = {}) :
    sh.aggregatedEvents = sh.eventBits.zeroExtend 32 := by
  unfold BioSharedState.aggregatedEvents
  rw [h]
  have hev : evalFifoEventBits sh.fifos {} = 0#8 := by
    unfold evalFifoEventBits
    simp only [BitVec.getLsbD_zero, Bool.false_and,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    decide
  rw [hev]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  have hlt : sh.eventBits.toNat < 4294967296 := Nat.lt_trans sh.eventBits.isLt (by decide)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

theorem ioPos_last_io_eq {tr : List (BitVec 32 × BioIoOp)}
    (hlast : ∃ pc op, isIoOp op = true ∧ tr = tr.dropLast ++ [(pc, op)])
    {k : Nat} (hk : k < tr.length) (hio : isIoOp (tr[k]'hk).2 = true)
    (hcnt : ioPos tr k + 1 = (ioOps tr).length) : k + 1 = tr.length := by
  rcases hlast with ⟨pc, op, hop, htr⟩
  by_cases hEq : k + 1 = tr.length
  · exact hEq
  · have hlt : k + 1 < tr.length := by omega
    have hle : k + 1 ≤ tr.dropLast.length := by
      rw [List.length_dropLast]
      omega
    have htake : tr.take (k + 1) = tr.dropLast.take (k + 1) := by
      have h1 : tr.take (k + 1) = (tr.dropLast ++ [(pc, op)]).take (k + 1) :=
        congrArg (List.take (k + 1)) htr
      rw [h1, List.take_append_of_le_length hle]
    have h1 : ioPos tr (k + 1) ≤ (ioOps tr.dropLast).length := by
      unfold ioPos
      rw [htake]
      have := ioPos_le tr.dropLast (k + 1)
      simpa [ioPos] using this
    have h2 : (ioOps tr).length = (ioOps tr.dropLast).length + 1 := by
      have h2' : ioOps tr = ioOps (tr.dropLast ++ [(pc, op)]) := congrArg ioOps htr
      rw [h2', ioOps_append]
      simp [ioOps, hop]
    have h3 := (ioPos_succ_io tr k hk hio).2.2
    omega

private theorem sliceInv_unchanged_step {S : FifoId → List (Option (BitVec 32))}
    {initLen : Vec4 Nat} {toks : CoreId → List IoTok} {q : Vec4 Nat} {fifos : Vec4 BioFifo}
    {cid : CoreId}
    (hs : SliceInv S initLen toks q fifos)
    (hnp : ∀ fid, totPush initLen toks (q.set cid (q.get cid + 1)) fid = totPush initLen toks q fid)
    (hng : ∀ fid, totPop toks (q.set cid (q.get cid + 1)) fid = totPop toks q fid) :
    SliceInv S initLen toks (q.set cid (q.get cid + 1)) fifos := by
  intro fid
  rw [hnp fid, hng fid]
  exact hs fid

private theorem sliceInv_push_step {S : FifoId → List (Option (BitVec 32))}
    {initLen : Vec4 Nat} {toks : CoreId → List IoTok} {q : Vec4 Nat} {fifos : Vec4 BioFifo}
    {cid : CoreId} {fid : FifoId} {val : BitVec 32}
    (hs : SliceInv S initLen toks q fifos)
    (hw : (fifos.get fid).writable = true)
    (hnp : ∀ f, totPush initLen toks (q.set cid (q.get cid + 1)) f =
      totPush initLen toks q f + if fid = f then 1 else 0)
    (hng : ∀ f, totPop toks (q.set cid (q.get cid + 1)) f = totPop toks q f)
    (hval : match (S fid).getD (totPush initLen toks q fid) none with
      | some v => val = v
      | none => True) :
    SliceInv S initLen toks (q.set cid (q.get cid + 1))
      (fifos.set fid ((fifos.get fid).push val)) := by
  intro f
  rw [hnp f, hng f]
  by_cases hfeq : f = fid
  · subst hfeq
    obtain ⟨hle, hlen, hcap, hent⟩ := hs f
    have hlt : (fifos.get f).entries.length < bioFifoDepth := by
      simpa [BioFifo.writable] using hw
    have hpe : ((fifos.set f ((fifos.get f).push val)).get f).entries =
        (fifos.get f).entries ++ [val] := by
      simp [Vec4.get_set_same, BioFifo.push, hw]
    refine ⟨by omega, by rw [hpe, List.length_append]; simp [hlen]; omega,
      by rw [hpe, List.length_append]; simp; omega, fun i hi => ?_⟩
    rw [hpe] at hi
    by_cases hlti : i < (fifos.get f).entries.length
    · have hget : ((fifos.set f ((fifos.get f).push val)).get f).entries[i]'(by rw [hpe]; exact hi)
        =
          (fifos.get f).entries[i]'hlti := by
        simp only [hpe, List.getElem_append_left hlti]
      have h0 := hent i hlti
      cases hm : (S f).getD (totPop toks q f + i) none with
      | none => trivial
      | some v => rw [hm] at h0; rw [hget, h0]
    · have hieq : i = (fifos.get f).entries.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega
      have hidx : totPop toks q f + i = totPush initLen toks q f := by omega
      have hget : ((fifos.set f ((fifos.get f).push val)).get f).entries[i]'(by rw [hpe]; exact hi)
        =
          val := by
        simp only [hpe, hieq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      rw [hidx]
      cases hm : (S f).getD (totPush initLen toks q f) none with
      | none => trivial
      | some v => rw [hm] at hval; rw [hget, hval]
  · have hne : fid ≠ f := Ne.symm hfeq
    simp only [hne, ↓reduceIte, Nat.add_zero, Vec4.get_set_of_ne _ hne]
    exact hs f

private theorem sliceInv_pop_step {S : FifoId → List (Option (BitVec 32))}
    {initLen : Vec4 Nat} {toks : CoreId → List IoTok} {q : Vec4 Nat} {fifos : Vec4 BioFifo}
    {cid : CoreId} {fid : FifoId} {val : BitVec 32}
    (hs : SliceInv S initLen toks q fifos)
    (hr : (fifos.get fid).readable = true)
    (hnp : ∀ f, totPush initLen toks (q.set cid (q.get cid + 1)) f = totPush initLen toks q f)
    (hng : ∀ f, totPop toks (q.set cid (q.get cid + 1)) f =
      totPop toks q f + if fid = f then 1 else 0)
    (hval : (S fid).getD (totPop toks q fid) none = some val) :
    (∃ rest, (fifos.get fid).entries = val :: rest) ∧
    SliceInv S initLen toks (q.set cid (q.get cid + 1))
      (fifos.set fid (fifos.get fid).pop.2) := by
  obtain ⟨hle0, hlen0, hcap0, hent0⟩ := hs fid
  have hpos : 0 < (fifos.get fid).entries.length := by
    cases hne : (fifos.get fid).entries with
    | nil => simp [BioFifo.readable, hne] at hr
    | cons _ _ => simp
  cases hcons : (fifos.get fid).entries with
  | nil => rw [hcons] at hpos; simp at hpos
  | cons w rest =>
    have hw : w = val := by
      have h0 := hent0 0 hpos
      rw [Nat.add_zero, hval] at h0
      simpa [hcons] using h0
    subst hw
    refine ⟨⟨rest, rfl⟩, fun f => ?_⟩
    rw [hnp f, hng f]
    by_cases hfeq : f = fid
    · subst hfeq
      have hpop : ((fifos.set f (fifos.get f).pop.2).get f).entries = rest := by
        simp [Vec4.get_set_same, BioFifo.pop, hcons]
      rw [hcons, List.length_cons] at hlen0 hcap0
      simp only [↓reduceIte]
      refine ⟨by omega, by rw [hpop]; omega, by rw [hpop]; omega, fun i hi => ?_⟩
      rw [hpop] at hi
      have hi1 : i + 1 < (fifos.get f).entries.length := by
        rw [hcons, List.length_cons]
        omega
      have h1 := hent0 (i + 1) hi1
      have hidx : totPop toks q f + 1 + i = totPop toks q f + (i + 1) := by omega
      rw [hidx]
      have hget : ((fifos.set f (fifos.get f).pop.2).get f).entries[i]'(by rw [hpop]; exact hi) =
          (fifos.get f).entries[i + 1]'hi1 := by
        simp [hpop, hcons]
      cases hm : (S f).getD (totPop toks q f + (i + 1)) none with
      | none => trivial
      | some v =>
        rw [hm] at h1
        rw [hget, h1]
    · have hne : fid ≠ f := Ne.symm hfeq
      simp only [hne, ↓reduceIte, Nat.add_zero, Vec4.get_set_of_ne _ hne]
      exact hs f

/-- Generic single-step soundness of `TokCommInv` for ANY trace matching `toks` under `TokMatch`. -/
theorem tokCommInv_step (S : FifoId → List (Option (BitVec 32))) (initLen : Vec4 Nat)
    (toks : CoreId → List IoTok) (ord : TokOrderSpec initLen toks)
    (tr : CoreId → List (BitVec 32 × BioIoOp))
    (hmatch : ∀ cid, TokListMatch S (toks cid) (ioOps (tr cid)))
    (hlast0 : ∃ pc op, isIoOp op = true ∧ tr 0 = (tr 0).dropLast ++ [(pc, op)])
    (p : Vec4 Nat) (sh : BioSharedState) (cid : CoreId) (hk : p.get cid < (tr cid).length)
    (hinv : TokCommInv S initLen toks ord tr p sh) :
    let p' := p.set cid (p.get cid + 1)
    match ((tr cid)[p.get cid]'hk).2 with
    | .pure | .readClk => TokCommInv S initLen toks ord tr p' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      TokCommInv S initLen toks ord tr p'
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, TokCommInv S initLen toks ord tr p'
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      TokCommInv S initLen toks ord tr p'
        { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask => TokCommInv S initLen toks ord tr p' { sh with eventBits :=
        sh.eventBits ||| mask }
    | .evClr mask => TokCommInv S initLen toks ord tr p' { sh with eventBits :=
        sh.eventBits &&& ~~~mask }
    | .evWait mask => (mask &&& sh.aggregatedEvents) ≠ 0#32 → TokCommInv S initLen toks ord tr p' sh
    | .halt => cid = 0 ∧ p.get 0 + 1 = (tr 0).length ∧ TokCommInv S initLen toks ord tr p' sh := by
  have hpureStep : isIoOp ((tr cid)[p.get cid]'hk).2 = false →
      ioPosVec tr (p.set cid (p.get cid + 1)) = ioPosVec tr p := fun hp => by
    rw [ioPosVec_set_same, ioPos_succ_pure (tr cid) (p.get cid) hk hp]
    rcases p with ⟨p0, p1, p2, p3⟩
    rcases cid with ⟨n, hn⟩
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rcases hinv with ⟨hSl, hOrd, hFe⟩
  have hCap : ∀ fid, totPop toks (ioPosVec tr p) fid ≤ totPush initLen toks (ioPosVec tr p) fid ∧
      totPush initLen toks (ioPosVec tr p) fid - totPop toks (ioPosVec tr p) fid ≤ bioFifoDepth :=
    fun fid => let ⟨h1, h2, h3, _⟩ := hSl fid; ⟨h1, h2 ▸ h3⟩
  have hioCore : isIoOp ((tr cid)[p.get cid]'hk).2 = true →
      ∃ hlt' : (ioPosVec tr p).get cid < (toks cid).length,
        TokMatch S ((toks cid)[(ioPosVec tr p).get cid]'hlt') ((tr cid)[p.get cid]'hk).2 ∧
        ioPosVec tr (p.set cid (p.get cid + 1)) =
          (ioPosVec tr p).set cid ((ioPosVec tr p).get cid + 1) := fun hio => by
    obtain ⟨hlt, hget, hsucc⟩ := ioPos_succ_io (tr cid) (p.get cid) hk hio
    have hlt' : (ioPosVec tr p).get cid < (toks cid).length := by
      rw [ioPosVec_get, (hmatch cid).1]
      exact hlt
    have htm : TokMatch S ((toks cid)[(ioPosVec tr p).get cid]'hlt') ((tr cid)[p.get
      cid]'hk).2 := by
      have h1 := (hmatch cid).2 (ioPos (tr cid) (p.get cid))
        (by rw [← ioPosVec_get]; exact hlt') hlt
      rw [hget] at h1
      simpa only [ioPosVec_get] using h1
    have hq' : ioPosVec tr (p.set cid (p.get cid + 1)) =
        (ioPosVec tr p).set cid ((ioPosVec tr p).get cid + 1) := by
      rw [ioPosVec_set_same, hsucc, ioPosVec_get]
    exact ⟨hlt', htm, hq'⟩
  dsimp only
  cases hop : ((tr cid)[p.get cid]'hk).2 with
  | pure =>
    dsimp only [TokCommInv]
    rw [hpureStep (by rw [hop]; rfl)]
    exact ⟨hSl, hOrd, hFe⟩
  | readClk =>
    dsimp only [TokCommInv]
    rw [hpureStep (by rw [hop]; rfl)]
    exact ⟨hSl, hOrd, hFe⟩
  | fifoPush fid val =>
    intro hw
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | push f idx =>
      rw [htk] at htm hstep
      rcases htm with ⟨rfl, hSv⟩
      have hltCap :
          totPush initLen toks (ioPosVec tr p) f - totPop toks (ioPosVec tr p) f <
            bioFifoDepth := by
        obtain ⟨_, hlen, _, _⟩ := hSl f
        rw [← hlen]
        simpa [BioFifo.writable] using hw
      obtain ⟨hidx, hOrd'⟩ := hstep hltCap
      dsimp only [TokCommInv]
      rw [hq']
      refine ⟨sliceInv_push_step hSl hw
        (fun f' => by rw [totPush_set_succ initLen toks _ cid hlt' f', htk])
        (fun f' => by rw [totPop_set_succ toks _ cid hlt' f', htk]; simp)
        (by rw [hidx, hSv]), hOrd', hFe⟩
    | pushAny _ _ | pop _ _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [htk] at htm
      exact False.elim htm
  | fifoPushAny fid =>
    intro hw val
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | pushAny f idx =>
      rw [htk] at htm hstep
      rcases htm with ⟨rfl, _, hSn⟩
      have hltCap :
          totPush initLen toks (ioPosVec tr p) f - totPop toks (ioPosVec tr p) f <
            bioFifoDepth := by
        obtain ⟨_, hlen, _, _⟩ := hSl f
        rw [← hlen]
        simpa [BioFifo.writable] using hw
      obtain ⟨hidx, hOrd'⟩ := hstep hltCap
      dsimp only [TokCommInv]
      rw [hq']
      refine ⟨sliceInv_push_step hSl hw
        (fun f' => by rw [totPush_set_succ initLen toks _ cid hlt' f', htk])
        (fun f' => by rw [totPop_set_succ toks _ cid hlt' f', htk]; simp)
        (by rw [hidx, hSn]; trivial), hOrd', hFe⟩
    | push _ _ | pop _ _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [htk] at htm
      exact False.elim htm
  | fifoPop fid val =>
    intro hr
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | pop f idx =>
      rw [htk] at htm hstep
      rcases htm with ⟨rfl, hSv⟩
      have hltPop : totPop toks (ioPosVec tr p) f < totPush initLen toks (ioPosVec tr p) f := by
        obtain ⟨hle, hlen, _, _⟩ := hSl f
        have hpos : 0 < (sh.fifos.get f).entries.length := by
          cases hne : (sh.fifos.get f).entries with
          | nil => simp [BioFifo.readable, hne] at hr
          | cons _ _ => simp
        omega
      obtain ⟨hidx, hOrd'⟩ := hstep hltPop
      have ⟨hrest, hSl'⟩ := sliceInv_pop_step (cid := cid) (val := val) hSl hr
        (fun f' => by rw [totPush_set_succ initLen toks _ cid hlt' f', htk]; simp)
        (fun f' => by rw [totPop_set_succ toks _ cid hlt' f', htk])
        (by rw [hidx, hSv])
      exact ⟨hrest, by dsimp only [TokCommInv]; rw [hq']; exact ⟨hSl', hOrd', hFe⟩⟩
    | push _ _ | pushAny _ _ | evSet _ | evClr _ | evWait _ | halt =>
      rw [htk] at htm
      exact False.elim htm
  | evSet mask =>
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | evSet m =>
      rw [htk] at htm hstep
      subst htm
      dsimp only [TokCommInv]
      rw [hq']
      exact ⟨sliceInv_unchanged_step hSl
        (fun f' => by rw [totPush_set_succ initLen toks _ cid hlt' f', htk]; simp)
        (fun f' => by rw [totPop_set_succ toks _ cid hlt' f', htk]; simp), hstep, hFe⟩
    | push _ _ | pushAny _ _ | pop _ _ | evClr _ | evWait _ | halt =>
      rw [htk] at htm
      exact False.elim htm
  | evClr mask =>
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | evClr m =>
      rw [htk] at htm hstep
      subst htm
      dsimp only [TokCommInv]
      rw [hq']
      exact ⟨sliceInv_unchanged_step hSl
        (fun f' => by rw [totPush_set_succ initLen toks _ cid hlt' f', htk]; simp)
        (fun f' => by rw [totPop_set_succ toks _ cid hlt' f', htk]; simp), hstep, hFe⟩
    | push _ _ | pushAny _ _ | pop _ _ | evSet _ | evWait _ | halt =>
      rw [htk] at htm
      exact False.elim htm
  | evWait mask =>
    intro hnz
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | evWait m =>
      rw [htk] at htm hstep
      subst htm
      rw [aggregatedEvents_of_fifoEvents_empty sh hFe] at hnz
      dsimp only [TokCommInv]
      rw [hq']
      exact ⟨sliceInv_unchanged_step hSl
        (fun f' => by rw [totPush_set_succ initLen toks _ cid hlt' f', htk]; simp)
        (fun f' => by rw [totPop_set_succ toks _ cid hlt' f', htk]; simp), hstep hnz, hFe⟩
    | push _ _ | pushAny _ _ | pop _ _ | evSet _ | evClr _ | halt =>
      rw [htk] at htm
      exact False.elim htm
  | halt =>
    obtain ⟨hlt', htm, hq'⟩ := hioCore (by rw [hop]; rfl)
    rw [hop] at htm
    have hstep := ord.ord_step (ioPosVec tr p) sh.eventBits cid hlt' hOrd hCap
    cases htk : (toks cid)[(ioPosVec tr p).get cid]'hlt' with
    | halt =>
      rw [htk] at htm hstep
      obtain ⟨rfl, hlast, hOrd'⟩ := hstep
      have hcnt : ioPos (tr 0) (p.get 0) + 1 = (ioOps (tr 0)).length := by
        rw [← (hmatch 0).1]
        simpa [ioPosVec_get] using hlast
      have hfin := ioPos_last_io_eq hlast0 hk (by rw [hop]; rfl) hcnt
      refine ⟨rfl, hfin, ?_⟩
      dsimp only [TokCommInv]
      rw [hq']
      exact ⟨sliceInv_unchanged_step hSl
        (fun f' => by rw [totPush_set_succ initLen toks _ 0 hlt' f', htk]; simp)
        (fun f' => by rw [totPop_set_succ toks _ 0 hlt' f', htk]; simp), hOrd', hFe⟩
    | push _ _ | pushAny _ _ | pop _ _ | evSet _ | evClr _ | evWait _ =>
      rw [htk] at htm
      exact False.elim htm

/-! ## 3. Automatic Pure-Gap Schedule Expansion (`expandWave`) -/

/-- Count consecutive leading `false` entries in a `List Bool`. -/
def leadingFalse : List Bool → Nat
  | false :: rest => 1 + leadingFalse rest
  | _ => 0

/-- Number of consecutive pure/readClk instructions starting at index `k` in `fs = ioFlags tr`. -/
def pureGap (fs : List Bool) (k : Nat) : Nat :=
  leadingFalse (fs.drop k)

/-- Expand an IO-level wave schedule `ioWave : List CoreId` into a full instruction-level
    schedule by inserting `pureGap` pure steps before each IO step. Secret-independent! -/
def expandWave (flags : CoreId → List Bool) : List CoreId → Vec4 Nat → List CoreId
  | [], _ => []
  | cid :: rest, p =>
    let g := pureGap (flags cid) (p.get cid)
    List.replicate (g + 1) cid ++ expandWave flags rest (p.set cid (p.get cid + g + 1))

/-- Shape-only unblocked predicate for an IO-level wave schedule `ioWave`. -/
def TokWaveUnblocked (initLen : Vec4 Nat) (toks : CoreId → List IoTok)
    (ord : TokOrderSpec initLen toks) : List CoreId → Vec4 Nat → Prop
  | [], _ => True
  | cid :: rest, q =>
    ∃ hk : q.get cid < (toks cid).length,
      (∀ ev, ord.ordInv q ev →
        match (toks cid)[q.get cid]'hk with
        | .push fid _ | .pushAny fid _ =>
            totPush initLen toks q fid - totPop toks q fid < bioFifoDepth
        | .pop fid _ =>
            totPop toks q fid < totPush initLen toks q fid
        | .evWait mask => (mask &&& ev.zeroExtend 32) ≠ 0#32
        | _ => True) ∧
      TokWaveUnblocked initLen toks ord rest (q.set cid (q.get cid + 1))

private theorem vec4_set_set_same (p : Vec4 Nat) (cid : CoreId) (a b : Nat) :
    (p.set cid a).set cid b = p.set cid b := by
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases cid with ⟨n, hn⟩
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem schedProgress_append (a b : List CoreId) (p : Vec4 Nat) :
    schedProgress (a ++ b) p = schedProgress b (schedProgress a p) := by
  induction a generalizing p with
  | nil => rfl
  | cons cid rest ih => exact ih _

private theorem schedProgress_replicate (n : Nat) (cid : CoreId) (p : Vec4 Nat) :
    schedProgress (List.replicate n cid) p = p.set cid (p.get cid + n) := by
  induction n generalizing p with
  | zero =>
    rcases p with ⟨p0, p1, p2, p3⟩
    rcases cid with ⟨c, hc⟩
    match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | succ m ih =>
    simp only [List.replicate_succ, schedProgress]
    rw [ih, Vec4.get_set_same, vec4_set_set_same]
    congr 1
    omega

private theorem schedUnblocked_append (tr : CoreId → List (BitVec 32 × BioIoOp))
    (C : Vec4 Nat → BioSharedState → Prop) (a b : List CoreId) (p : Vec4 Nat)
    (ha : SchedUnblocked tr C a p) (hb : SchedUnblocked tr C b (schedProgress a p)) :
    SchedUnblocked tr C (a ++ b) p := by
  induction a generalizing p with
  | nil => exact hb
  | cons cid rest ih =>
    rcases ha with ⟨hk, hg, hr⟩
    exact ⟨hk, hg, ih _ hr hb⟩

private theorem leadingFalse_le (l : List Bool) : leadingFalse l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons b bs ih => cases b <;> simp [leadingFalse] <;> omega

private theorem leadingFalse_spec (l : List Bool) :
    leadingFalse l ≤ l.length ∧
    (∀ j (hj : j < leadingFalse l), l[j]'(Nat.lt_of_lt_of_le hj (leadingFalse_le l)) = false) ∧
    (∀ hlt : leadingFalse l < l.length, l[leadingFalse l]'hlt = true) := by
  induction l with
  | nil => exact ⟨Nat.le_refl 0, fun _ h => absurd h (Nat.not_lt_zero _), fun h =>
      absurd h (Nat.not_lt_zero _)⟩
  | cons b bs ih =>
    cases b with
    | true =>
      refine ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
    | false =>
      rcases ih with ⟨hle, hf, ht⟩
      refine ⟨by simp [leadingFalse]; omega, fun j hj => ?_, fun hlt => ?_⟩
      · cases j with
        | zero => rfl
        | succ m =>
          simp only [leadingFalse] at hj
          exact hf m (by omega)
      · have hlt' : leadingFalse bs < bs.length := by
          simp only [leadingFalse, List.length_cons] at hlt
          omega
        have hidx : leadingFalse (false :: bs) = (leadingFalse bs).succ := by
          simp [leadingFalse, Nat.add_comm]
        have hget : (false :: bs)[leadingFalse (false :: bs)]'hlt =
            bs[leadingFalse bs]'hlt' := by
          simp only [hidx, List.getElem_cons_succ]
        exact hget.trans (ht hlt')

private theorem pureGap_spec (tr : List (BitVec 32 × BioIoOp)) (k : Nat)
    (hlt : ioPos tr k < (ioOps tr).length) :
    let g := pureGap (ioFlags tr) k
    k + g < tr.length ∧
    (∀ j < g, ∃ hj : k + j < tr.length, isIoOp (tr[k + j]'hj).2 = false) ∧
    ∀ hg : k + g < tr.length, isIoOp (tr[k + g]'hg).2 = true := by
  dsimp only [pureGap]
  have hlenF : (ioFlags tr).length = tr.length := by simp [ioFlags]
  have ⟨hleL, hFalseL, hTrueL⟩ := leadingFalse_spec ((ioFlags tr).drop k)
  have hfalse : ∀ j (hj : j < leadingFalse ((ioFlags tr).drop k)),
      ∃ hkj : k + j < tr.length, isIoOp (tr[k + j]'hkj).2 = false := by
    intro j hj
    have hjD : j < ((ioFlags tr).drop k).length := Nat.lt_of_lt_of_le hj hleL
    have hkj : k + j < tr.length := by
      rw [List.length_drop, hlenF] at hjD
      omega
    refine ⟨hkj, ?_⟩
    have hmem := hFalseL j hj
    rw [List.getElem_drop] at hmem
    simpa [ioFlags] using hmem
  have hltDrop : leadingFalse ((ioFlags tr).drop k) < ((ioFlags tr).drop k).length := by
    by_cases hltD : leadingFalse ((ioFlags tr).drop k) < ((ioFlags tr).drop k).length
    · exact hltD
    · have hEqLen : leadingFalse ((ioFlags tr).drop k) = ((ioFlags tr).drop k).length := by omega
      have hDropZero : (ioOps (tr.drop k)).length = 0 := by
        have hAllFalse : ∀ x ∈ tr.drop k, isIoOp x.2 = false := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          have hj' : j < leadingFalse ((ioFlags tr).drop k) := by
            rw [hEqLen, List.length_drop, hlenF]
            rw [List.length_drop] at hj
            exact hj
          obtain ⟨hkj, hval⟩ := hfalse j hj'
          simpa [List.getElem_drop] using hval
        unfold ioOps
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro op hop
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hop
        simp [hAllFalse x hx]
      have htot : (ioOps tr).length = ioPos tr k + (ioOps (tr.drop k)).length := by
        have hsp : ioOps tr = ioOps (tr.take k) ++ ioOps (tr.drop k) := by
          rw [← ioOps_append, List.take_append_drop]
        rw [hsp, List.length_append]
        simp [ioOps, ioPos, List.countP_eq_length_filter]
      omega
  have hltEnd : k + leadingFalse ((ioFlags tr).drop k) < tr.length := by
    rw [List.length_drop, hlenF] at hltDrop
    omega
  refine ⟨hltEnd, hfalse, fun hg => ?_⟩
  have htr := hTrueL hltDrop
  rw [List.getElem_drop] at htr
  simpa [ioFlags] using htr

private theorem ioPos_add_pureRun (tr : List (BitVec 32 × BioIoOp)) (k g : Nat)
    (hp : ∀ j < g, ∃ hj : k + j < tr.length, isIoOp (tr[k + j]'hj).2 = false) :
    ioPos tr (k + g) = ioPos tr k := by
  induction g with
  | zero => simp
  | succ m ih =>
    obtain ⟨hm, hfm⟩ := hp m (Nat.lt_succ_self m)
    have h1 := ioPos_succ_pure tr (k + m) hm hfm
    have h2 := ih fun j hj => hp j (Nat.lt_trans hj (Nat.lt_succ_self m))
    simpa [Nat.add_assoc] using h1.trans h2

private theorem schedUnblocked_pureReplicate (tr : CoreId → List (BitVec 32 × BioIoOp))
    (C : Vec4 Nat → BioSharedState → Prop) (cid : CoreId) (g : Nat) (p : Vec4 Nat)
    (hp : ∀ j < g, ∃ hj : p.get cid + j < (tr cid).length,
      isIoOp ((tr cid)[p.get cid + j]'hj).2 = false) :
    SchedUnblocked tr C (List.replicate g cid) p := by
  induction g generalizing p with
  | zero => trivial
  | succ m ih =>
    obtain ⟨h0, hf0⟩ := hp 0 (Nat.zero_lt_succ m)
    have h0' : p.get cid < (tr cid).length := by simpa using h0
    have hf0' : isIoOp ((tr cid)[p.get cid]'h0').2 = false := by simpa using hf0
    refine ⟨h0', fun _ _ => ?_, ?_⟩
    · cases hop : ((tr cid)[p.get cid]'h0').2 <;> simp [isIoOp, hop] at hf0' ⊢
    · refine ih (p.set cid (p.get cid + 1)) fun j hj => ?_
      obtain ⟨h1, hf1⟩ := hp (j + 1) (Nat.succ_lt_succ hj)
      have hidx : (p.set cid (p.get cid + 1)).get cid + j = p.get cid + (j + 1) := by
        rw [Vec4.get_set_same]
        omega
      exact ⟨hidx ▸ h1, by simpa [hidx] using hf1⟩

/-- Lift any shape-only `TokWaveUnblocked` witness to full `SchedUnblocked` + exact IO progress. -/
theorem expandWave_spec (S : FifoId → List (Option (BitVec 32))) (initLen : Vec4 Nat)
    (toks : CoreId → List IoTok) (ord : TokOrderSpec initLen toks)
    (tr : CoreId → List (BitVec 32 × BioIoOp)) (flags : CoreId → List Bool)
    (hflags : ∀ cid, ioFlags (tr cid) = flags cid)
    (hmatch : ∀ cid, TokListMatch S (toks cid) (ioOps (tr cid)))
    (ioWave : List CoreId) (p : Vec4 Nat)
    (hle : ∀ cid, p.get cid ≤ (tr cid).length)
    (hw : TokWaveUnblocked initLen toks ord ioWave (ioPosVec tr p)) :
    SchedUnblocked tr (TokCommInv S initLen toks ord tr) (expandWave flags ioWave p) p ∧
    (∀ cid, (schedProgress (expandWave flags ioWave p) p).get cid ≤ (tr cid).length) ∧
    ioPosVec tr (schedProgress (expandWave flags ioWave p) p) =
      schedProgress ioWave (ioPosVec tr p) := by
  induction ioWave generalizing p with
  | nil => exact ⟨trivial, hle, rfl⟩
  | cons cid rest ih =>
    rcases hw with ⟨hkTok, hGuardTok, hRestTok⟩
    have hlenEq := (hmatch cid).1
    have hltIo : ioPos (tr cid) (p.get cid) < (ioOps (tr cid)).length := by
      rw [← hlenEq]
      simpa [ioPosVec_get] using hkTok
    have hgap := pureGap_spec (tr cid) (p.get cid) hltIo
    let g := pureGap (flags cid) (p.get cid)
    have hgEq : g = pureGap (ioFlags (tr cid)) (p.get cid) := by rw [hflags cid]
    have hltG : p.get cid + g < (tr cid).length := hgEq ▸ hgap.1
    have hPure : ∀ j < g, ∃ hj : p.get cid + j < (tr cid).length,
        isIoOp ((tr cid)[p.get cid + j]'hj).2 = false := hgEq ▸ hgap.2.1
    have hIoAtG : isIoOp ((tr cid)[p.get cid + g]'hltG).2 = true := by
      have h1 := hgap.2.2 (hgEq ▸ hltG)
      simpa only [hgEq] using h1
    let pMid := p.set cid (p.get cid + g)
    let pNext := p.set cid (p.get cid + g + 1)
    have hPosMid : ioPosVec tr pMid = ioPosVec tr p := by
      have h1 : ioPos (tr cid) (p.get cid + g) = ioPos (tr cid) (p.get cid) :=
        ioPos_add_pureRun (tr cid) (p.get cid) g hPure
      rw [ioPosVec_set_same, h1]
      rcases p with ⟨p0, p1, p2, p3⟩
      rcases cid with ⟨c, hc⟩
      match c, hc with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    have hPosNext : ioPosVec tr pNext = (ioPosVec tr p).set cid ((ioPosVec tr p).get cid + 1) := by
      have h1 := (ioPos_succ_io (tr cid) (p.get cid + g) hltG hIoAtG).2.2
      have h2 := ioPos_add_pureRun (tr cid) (p.get cid) g hPure
      rw [ioPosVec_set_same, h1, h2, ioPosVec_get]
    have hleNext : ∀ c, pNext.get c ≤ (tr c).length := fun c => by
      by_cases hc : c = cid
      · subst hc
        rw [Vec4.get_set_same]
        omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
        exact hle c
    have hih := ih pNext hleNext (hPosNext ▸ hRestTok)
    have hStepUnb : SchedUnblocked tr (TokCommInv S initLen toks ord tr) [cid] pMid := by
      have hltM : pMid.get cid < (tr cid).length := by simpa [pMid, Vec4.get_set_same] using hltG
      refine ⟨hltM, fun sh hinv => ?_, trivial⟩
      rcases hinv with ⟨hSl, hOrd, hFe⟩
      rw [hPosMid] at hSl hOrd
      have hG := hGuardTok sh.eventBits hOrd
      obtain ⟨hltOp, hGetOp, _⟩ := ioPos_succ_io (tr cid) (p.get cid + g) hltG hIoAtG
      have hPosEq : ioPos (tr cid) (p.get cid + g) = (ioPosVec tr p).get cid := by
        rw [ioPos_add_pureRun (tr cid) (p.get cid) g hPure, ioPosVec_get]
      have htm := (hmatch cid).2 ((ioPosVec tr p).get cid) hkTok
        (by rw [← hPosEq]; exact hltOp)
      have hOpEq : (ioOps (tr cid))[(ioPosVec tr p).get cid]'(by rw [← hPosEq]; exact hltOp) =
          ((tr cid)[pMid.get cid]'hltM).2 := by
        have h1 : (ioOps (tr cid))[ioPos (tr cid) (p.get cid + g)]'hltOp =
            ((tr cid)[p.get cid + g]'hltG).2 := hGetOp
        simpa [hPosEq, pMid, Vec4.get_set_same] using h1
      rw [hOpEq] at htm
      cases htk : (toks cid)[(ioPosVec tr p).get cid]'hkTok with
      | push f idx =>
        rw [htk] at htm hG
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm
        · exact False.elim htm
        · exact False.elim htm
        · rcases htm with ⟨rfl, _⟩
          obtain ⟨_, hlen, _, _⟩ := hSl f
          simpa [BioFifo.writable, hlen] using hG
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
      | pushAny f idx =>
        rw [htk] at htm hG
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · rcases htm with ⟨rfl, _, _⟩
          obtain ⟨_, hlen, _, _⟩ := hSl f
          simpa [BioFifo.writable, hlen] using hG
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
      | pop f idx =>
        rw [htk] at htm hG
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · rcases htm with ⟨rfl, _⟩
          obtain ⟨_, hlen, _, _⟩ := hSl f
          have hpos : 0 < (sh.fifos.get f).entries.length := by omega
          cases hne : (sh.fifos.get f).entries with
          | nil => simp [hne] at hpos
          | cons _ _ => simp [BioFifo.readable, hne]
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
      | evWait m =>
        rw [htk] at htm hG
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · exact False.elim htm
        · subst htm
          rwa [aggregatedEvents_of_fifoEvents_empty sh hFe]
        · exact False.elim htm
      | evSet _ =>
        rw [htk] at htm
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm <;>
          first | exact False.elim htm | trivial
      | evClr _ =>
        rw [htk] at htm
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm <;>
          first | exact False.elim htm | trivial
      | halt =>
        rw [htk] at htm
        cases hop : ((tr cid)[pMid.get cid]'hltM).2 <;> rw [hop] at htm <;>
          first | exact False.elim htm | trivial
    have hRepSplit : List.replicate (g + 1) cid = List.replicate g cid ++ [cid] :=
      List.replicate_succ'
    have hProgG : schedProgress (List.replicate g cid) p = pMid :=
      schedProgress_replicate g cid p
    have hProg1 : schedProgress (List.replicate (g + 1) cid) p = pNext :=
      schedProgress_replicate (g + 1) cid p
    have hRepUnb : SchedUnblocked tr (TokCommInv S initLen toks ord tr)
        (List.replicate (g + 1) cid) p := by
      rw [hRepSplit]
      exact schedUnblocked_append tr _ _ _ p
        (schedUnblocked_pureReplicate tr _ cid g p hPure) (hProgG ▸ hStepUnb)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [expandWave]
      exact schedUnblocked_append tr _ _ _ p hRepUnb (hProg1 ▸ hih.1)
    · dsimp only [expandWave]
      rw [schedProgress_append, hProg1]
      exact hih.2.1
    · dsimp only [expandWave]
      rw [schedProgress_append, hProg1, hih.2.2, hPosNext]
      rfl

theorem eq_length_of_ioPos_full {tr : List (BitVec 32 × BioIoOp)}
    (hlast : ∃ pc op, isIoOp op = true ∧ tr = tr.dropLast ++ [(pc, op)])
    {k : Nat} (hle : k ≤ tr.length) (hfull : ioPos tr k = (ioOps tr).length) :
    k = tr.length := by
  rcases hlast with ⟨pc, op, hop, htr⟩
  by_cases hEq : k = tr.length
  · exact hEq
  · have hlt : k < tr.length := by omega
    have hleD : k ≤ tr.dropLast.length := by
      rw [List.length_dropLast]
      omega
    have htake : tr.take k = tr.dropLast.take k := by
      have h1 : tr.take k = (tr.dropLast ++ [(pc, op)]).take k := congrArg (List.take k) htr
      rw [h1, List.take_append_of_le_length hleD]
    have h1 : ioPos tr k ≤ (ioOps tr.dropLast).length := by
      unfold ioPos
      rw [htake]
      exact ioPos_le tr.dropLast k
    have h2 : (ioOps tr).length = (ioOps tr.dropLast).length + 1 := by
      have h2' : ioOps tr = ioOps (tr.dropLast ++ [(pc, op)]) := congrArg ioOps htr
      rw [h2', ioOps_append]
      simp [ioOps, hop]
    omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
