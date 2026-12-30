/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.EpochKahn4Sound

/-!
# Sequential Epoch-Block Chaining & Pure-Step Padding (`Ecdh4Bio.EpochChain4`)

Zero-Kraken-TCB compositional builder that chains an arbitrary list of certified `EpochBlock4`s
(with strict 4-core barriers on `barrierBit`) and lifts through arbitrary per-core `.pure` /
`.readClk` padding to satisfy ALL `Kahn4ObsSpec` communication obligations (`commInv`, `comm_eq`,
`comm_init`, `comm_step`, `comm_progress`, `waveSched`, `wave_unblocked`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 1. `EpochChain4` Structure & Pure-Step Stripping -/

/-- One certified block entry in a 4-core Kahn epoch chain: a static `EpochBlock4` paired with
its input-dependent token-value oracle `tokVal`. -/
abbrev ChainEntry := EpochBlock4 × (FifoId → Nat → BitVec 32)

/-- Predicate distinguishing genuine communication/halt ops from pure/readClk steps. -/
def isIoStep : BioIoOp → Bool
  | .pure | .readClk => false
  | _ => true

/-- Count genuine IO/halt ops in a `List CoreStepSpec`. -/
def ioCountOf : List CoreStepSpec → Nat
  | [] => 0
  | s :: rest => (if isIoStep s.2.2 then 1 else 0) + ioCountOf rest

/-- Strip `.pure` and `.readClk` steps from a `List CoreStepSpec`, leaving only IO/halt ops. -/
def stripPureOps : List CoreStepSpec → List BioIoOp
  | [] => []
  | s :: rest => if isIoStep s.2.2 then s.2.2 :: stripPureOps rest else stripPureOps rest

/-- Concatenated `BioIoOp` stream of core `cid` across a chain of blocks. -/
def chainIoOps (chain : List ChainEntry) (cid : CoreId) : List BioIoOp :=
  (chain.map fun e => (e.1.ops cid).map (·.toBioIoOp e.2)).flatten

/-- Total IO-op length of core `cid` across a prefix of `chain`. -/
def chainPrefixLen (chain : List ChainEntry) (idx : Nat) (cid : CoreId) : Nat :=
  ((chain.take idx).map fun e => (e.1.ops cid).length).sum

/-- Vector of per-core prefix IO lengths before block `idx`. -/
def chainPrefixVec (chain : List ChainEntry) (idx : Nat) : Vec4 Nat :=
  ⟨chainPrefixLen chain idx 0, chainPrefixLen chain idx 1,
   chainPrefixLen chain idx 2, chainPrefixLen chain idx 3⟩

/-- Componentwise `a - b` on `Vec4 Nat`. -/
def vec4Sub (a b : Vec4 Nat) : Vec4 Nat :=
  ⟨a.e0 - b.e0, a.e1 - b.e1, a.e2 - b.e2, a.e3 - b.e3⟩

/-- IO progress vector of full per-core step counts `p` over traces `tr`. -/
def ioProgOf (tr : CoreId → List CoreStepSpec) (p : Vec4 Nat) : Vec4 Nat :=
  ⟨ioCountOf ((tr 0).take p.e0), ioCountOf ((tr 1).take p.e1),
   ioCountOf ((tr 2).take p.e2), ioCountOf ((tr 3).take p.e3)⟩

/-- All blocks in `chain` pass `checkEpochBlock4`, and every consecutive pair `(e₁, e₂)` satisfies
strict 4-core barrier handoff (`e₁.1.barrierBit = some b`, FIFO token shift, event-bit handoff,
and every core `c ≠ 3` either has zero remaining IO ops in `rest` or starts `rest` with
`.evWait (1#32 <<< b.val)`). -/
def ChainValid : List ChainEntry → Prop
  | [] => False
  | [e] =>
    checkEpochBlock4 e.1 = true ∧
    (∀ (c : CoreId) (k : Nat) (f : FifoId) (t : Nat),
      (e.1.ops c)[k]? = some (BlockOp.push f t true) →
      ∀ (c' : CoreId) (k' : Nat), (e.1.ops c')[k']? ≠ some (BlockOp.pop f t))
  | e₁ :: e₂ :: rest =>
    checkEpochBlock4 e₁.1 = true ∧
    (∀ (c : CoreId) (k : Nat) (f : FifoId) (t : Nat),
      (e₁.1.ops c)[k]? ≠ some (BlockOp.push f t true)) ∧
    (∀ (c : CoreId) (k : Nat), (e₁.1.ops c)[k]? ≠ some BlockOp.halt) ∧
    (∃ b : Fin 24,
      e₁.1.barrierBit = some b ∧
      (∀ fid : FifoId, e₂.1.initTok fid = e₁.1.endTok fid) ∧
      (∀ fid i, i < e₂.1.initTok fid →
        e₂.2 fid i = e₁.2 fid (blockPops e₁.1 fid e₁.1.endProg + i)) ∧
      (∀ bit : Fin 24, e₂.1.initEv1.getLsbD bit.val = true →
        e₁.1.endEv1.getLsbD bit.val = true) ∧
      (∀ bit : Fin 24, e₂.1.initEv0.getLsbD bit.val = true →
        e₁.1.endEv0.getLsbD bit.val = true) ∧
      (∀ c : CoreId, c ≠ 3 →
        chainIoOps (e₂ :: rest) c = [] ∨
        (chainIoOps (e₂ :: rest) c)[0]? = some (.evWait (1#32 <<< b.val)))) ∧
    ChainValid (e₂ :: rest)

/-- Reachable chain communication invariant at IO-progress vector `q_io` and shared state `sh`:
there exists a unique active block index `idx < chain.length` (with all prior blocks finished
and all future blocks untouched) whose `BlockInv` holds at local progress `q_io - prefix(idx)`.
Note: for `fifoPushAny` tokens, we allow existential replacement `tok'` agreeing with `e.2` on
every non-`isAny` push/pop! -/
def ChainIoInv (chain : List ChainEntry) (q_io : Vec4 Nat) (sh : BioSharedState) : Prop :=
  ∃ (idx : Nat) (hidx : idx < chain.length) (tok' : FifoId → Nat → BitVec 32),
    (∀ (cid : CoreId) (fid : FifoId) (tok : Nat),
      (∃ k : Nat, (chain[idx].1.ops cid)[k]? = some (BlockOp.push fid tok false)) ∨
      (∃ k : Nat, (chain[idx].1.ops cid)[k]? = some (BlockOp.pop fid tok)) →
      tok' fid tok = chain[idx].2 fid tok) ∧
    (∀ (fid : FifoId) (i : Nat), i < chain[idx].1.initTok fid → tok' fid i = chain[idx].2 fid i) ∧
    (∀ (fid : FifoId) (i : Nat), blockPops chain[idx].1 fid chain[idx].1.endProg ≤ i →
      i < blockPushes chain[idx].1 fid chain[idx].1.endProg →
      (∃ (c : CoreId) (k : Nat), (chain[idx].1.ops c)[k]? = some (BlockOp.push fid i true)) ∨
      tok' fid i = chain[idx].2 fid i) ∧
    vec4Le (chainPrefixVec chain idx) q_io = true ∧
    BlockInv chain[idx].1 tok' (vec4Sub q_io (chainPrefixVec chain idx)) sh ∧
    (idx + 1 < chain.length → vec4Sub q_io (chainPrefixVec chain idx) ≠ chain[idx].1.endProg)

/-- Full-trace communication invariant (wraps `ChainIoInv` on `ioProgOf tr p`). -/
def ChainFullInv (chain : List ChainEntry) (tr : CoreId → List CoreStepSpec)
    (p : Vec4 Nat) (sh : BioSharedState) : Prop :=
  ChainIoInv chain (ioProgOf tr p) sh

/-! ## 2. Basic Pure-Strip & Indexing Lemmas -/

theorem ioCountOf_append (xs ys : List CoreStepSpec) :
    ioCountOf (xs ++ ys) = ioCountOf xs + ioCountOf ys := by
  induction xs with
  | nil => simp [ioCountOf]
  | cons x rest ih => simp [ioCountOf, ih, Nat.add_assoc]

private theorem stripPureOps_append (xs ys : List CoreStepSpec) :
    stripPureOps (xs ++ ys) = stripPureOps xs ++ stripPureOps ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hb : isIoStep x.2.2 <;> simp [stripPureOps, hb, ih]

theorem stripPureOps_length (xs : List CoreStepSpec) :
    (stripPureOps xs).length = ioCountOf xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hb : isIoStep x.2.2 <;> simp [stripPureOps, ioCountOf, hb, ih]
    omega

theorem list_take_succ_core {xs : List CoreStepSpec} {k : Nat} {s : CoreStepSpec}
    (hk : xs[k]? = some s) : xs.take (k + 1) = xs.take k ++ [s] := by
  induction xs generalizing k with
  | nil => cases hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rfl
    | succ k' =>
      have h := ih (by simpa using hk)
      simp [h]

theorem ioProgOf_set_succ (tr : CoreId → List CoreStepSpec) (p : Vec4 Nat) (cid : CoreId)
    {s : CoreStepSpec} (hk : (tr cid)[p.get cid]? = some s) :
    ioProgOf tr (p.set cid (p.get cid + 1)) =
      if isIoStep s.2.2 then (ioProgOf tr p).set cid ((ioProgOf tr p).get cid + 1)
      else ioProgOf tr p := by
  have hget : ∀ (c : CoreId) (v : Vec4 Nat),
      (ioProgOf tr v).get c = ioCountOf ((tr c).take (v.get c)) := fun c v => by
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
  apply vec4_ext
  intro c
  by_cases hc : c = cid
  · subst hc
    rw [hget, vec4_set_get_same, list_take_succ_core hk, ioCountOf_append]
    cases hb : isIoStep s.2.2 <;> simp [ioCountOf, hb, vec4_set_get_same, hget]
  · rw [hget, vec4_set_get_ne _ hc]
    cases hb : isIoStep s.2.2 <;> simp [vec4_set_get_ne _ hc, hget]

theorem stripPureOps_get_of_io {xs : List CoreStepSpec} {k : Nat} {s : CoreStepSpec}
    (hk : xs[k]? = some s) (hio : isIoStep s.2.2 = true) :
    (stripPureOps xs)[ioCountOf (xs.take k)]? = some s.2.2 := by
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hk).1
  have hsplit : xs = xs.take k ++ s :: xs.drop (k + 1) := by
    have h1 := (List.take_append_drop k xs).symm
    have h2 : xs.drop k = s :: xs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      exact (List.getElem?_eq_some_iff.mp hk).2
    rw [h2] at h1
    exact h1
  have hst : stripPureOps xs = stripPureOps (xs.take k) ++
    s.2.2 :: stripPureOps (xs.drop (k + 1)) := by
    rw [congrArg stripPureOps hsplit, stripPureOps_append]
    simp [stripPureOps, hio]
  rw [hst, List.getElem?_append_right (by rw [stripPureOps_length]; exact Nat.le_refl _)]
  simp [stripPureOps_length]

theorem chainPrefixVec_get (chain : List ChainEntry) (idx : Nat) (cid : CoreId) :
    (chainPrefixVec chain idx).get cid = chainPrefixLen chain idx cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl

theorem vec4Sub_get (a b : Vec4 Nat) (cid : CoreId) :
    (vec4Sub a b).get cid = a.get cid - b.get cid := by
  cases a
  cases b
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl

theorem list_take_succ_entry {chain : List ChainEntry} {idx : Nat} (hidx : idx < chain.length) :
    chain.take (idx + 1) = chain.take idx ++ [chain[idx]] := by
  induction chain generalizing idx with
  | nil => cases hidx
  | cons a rest ih =>
    cases idx with
    | zero => rfl
    | succ j =>
      have hj : j < rest.length := by simp at hidx; omega
      have h := ih hj
      simp only [List.take_succ_cons, List.getElem_cons_succ, h]
      rfl

theorem chainPrefixLen_succ {chain : List ChainEntry} {idx : Nat} (hidx : idx < chain.length)
    (cid : CoreId) :
    chainPrefixLen chain (idx + 1) cid =
      chainPrefixLen chain idx cid + (chain[idx].1.ops cid).length := by
  unfold chainPrefixLen
  rw [list_take_succ_entry hidx, List.map_append, List.sum_append]
  simp

theorem chainIoOps_split {chain : List ChainEntry} {idx : Nat} (hidx : idx < chain.length)
    (cid : CoreId) :
    chainIoOps chain cid =
      chainIoOps (chain.take idx) cid ++
      (chain[idx].1.ops cid).map (·.toBioIoOp chain[idx].2) ++
      chainIoOps (chain.drop (idx + 1)) cid := by
  have hsplit : chain = chain.take idx ++ chain[idx] :: chain.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx chain).symm
    rw [List.drop_eq_getElem_cons hidx] at h1
    exact h1
  have h := congrArg (fun l => chainIoOps l cid) hsplit
  rw [h]
  simp only [chainIoOps, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.append_assoc]

theorem chainIoOps_length_eq_prefixLen (chain : List ChainEntry) (idx : Nat) (cid : CoreId) :
    (chainIoOps (chain.take idx) cid).length = chainPrefixLen chain idx cid := by
  unfold chainIoOps chainPrefixLen
  induction (chain.take idx) with
  | nil => rfl
  | cons e rest ih => simp [ih]

/-! ## 3. Shared-State Equivalence & Initial/Step/Progress Theorems -/

theorem chainFullInv_comm_eq {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    {p : Vec4 Nat} {sh₁ sh₂ : BioSharedState}
    (heq : SharedCommStateEq sh₁ sh₂) (hinv : ChainFullInv chain tr p sh₁) :
    ChainFullInv chain tr p sh₂ := by
  rcases hinv with ⟨idx, hidx, tok', h1, h2, h3, hle, hbi, hne⟩
  refine ⟨idx, hidx, tok', h1, h2, h3, hle, ?_, hne⟩
  refine ⟨hbi.1, hbi.2.1, heq.2.2.1.symm.trans hbi.2.2.1, fun fid => ?_, fun b => ?_⟩
  · have hfeq : sh₂.fifos.get fid = sh₁.fifos.get fid := by rw [heq.1]
    rw [hfeq]
    exact hbi.2.2.2.1 fid
  · rw [← heq.2.1]
    exact hbi.2.2.2.2 b

theorem chainFullInv_init {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    {sh : BioSharedState} (hval : ChainValid chain) (hne : chain ≠ [])
    (hfe : sh.fifoEvents = {})
    (hfif : ∀ fid : FifoId,
      (sh.fifos.get fid).entries =
        (List.range ((chain.head hne).1.initTok fid)).map ((chain.head hne).2 fid))
    (hev1 : ∀ b : Fin 24, (chain.head hne).1.initEv1.getLsbD b.val = true →
      sh.eventBits.getLsbD b.val = true)
    (hev0 : ∀ b : Fin 24, (chain.head hne).1.initEv0.getLsbD b.val = true →
      sh.eventBits.getLsbD b.val = false) :
    ChainFullInv chain tr ⟨0, 0, 0, 0⟩ sh := by
  cases chain with
  | nil => exact absurd rfl hne
  | cons e0 rest =>
    have hchk0 : checkEpochBlock4 e0.1 = true := by
      cases rest with
      | nil => exact hval.1
      | cons e1 r => exact hval.1
    have hq0 : ioProgOf tr ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by simp [ioProgOf, ioCountOf]
    have hp0 : chainPrefixVec (e0 :: rest) 0 = ⟨0, 0, 0, 0⟩ := by
      simp [chainPrefixVec, chainPrefixLen]
    refine ⟨0, Nat.zero_lt_succ _, e0.2, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => .inr rfl, by rw [hq0, hp0]; exact (vec4Le_iff _ _).mpr fun _ => Nat.le_refl _,
      ?_, fun hlt => ?_⟩
    · rw [hq0, hp0]
      exact blockInv_init hchk0 e0.2 hfe hfif hev1 hev0
    · cases rest with
      | nil => simp at hlt
      | cons e1 r =>
        rcases hval.2.2.2.1 with ⟨b, hbar, _⟩
        have hbc := (block_extract_checks hchk0).2.2.2.1
        unfold checkBarrier at hbc
        rw [hbar] at hbc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbc
        have hpos := hbc.1.1.1.2
        intro heq
        have h3 := congrArg (fun v : Vec4 Nat => v.get 3) heq
        rw [hq0, hp0, endProg_get] at h3
        change 0 = (e0.1.ops 3).length at h3
        omega

/-! ## 4. Chain Indexing & Arbitrary-Interleaving Step Preservation -/

theorem chainValid_at {chain : List ChainEntry} (hval : ChainValid chain)
    {idx : Nat} (hidx : idx < chain.length) :
    checkEpochBlock4 chain[idx].1 = true ∧
    (∀ (c : CoreId) (k : Nat) (f : FifoId) (t : Nat),
      (chain[idx].1.ops c)[k]? = some (BlockOp.push f t true) →
      ∀ (c' : CoreId) (k' : Nat), (chain[idx].1.ops c')[k']? ≠ some (BlockOp.pop f t)) ∧
    (∀ hlt : idx + 1 < chain.length,
      (∀ (c : CoreId) (k : Nat) (f : FifoId) (t : Nat),
        (chain[idx].1.ops c)[k]? ≠ some (BlockOp.push f t true)) ∧
      (∀ (c : CoreId) (k : Nat), (chain[idx].1.ops c)[k]? ≠ some BlockOp.halt) ∧
      ∃ b : Fin 24,
        chain[idx].1.barrierBit = some b ∧
        (∀ fid : FifoId, chain[idx + 1].1.initTok fid = chain[idx].1.endTok fid) ∧
        (∀ fid i, i < chain[idx + 1].1.initTok fid →
          chain[idx + 1].2 fid i =
            chain[idx].2 fid (blockPops chain[idx].1 fid chain[idx].1.endProg + i)) ∧
        (∀ bit : Fin 24, chain[idx + 1].1.initEv1.getLsbD bit.val = true →
          chain[idx].1.endEv1.getLsbD bit.val = true) ∧
        (∀ bit : Fin 24, chain[idx + 1].1.initEv0.getLsbD bit.val = true →
          chain[idx].1.endEv0.getLsbD bit.val = true) ∧
        (∀ c : CoreId, c ≠ 3 →
          chainIoOps (chain.drop (idx + 1)) c = [] ∨
          (chainIoOps (chain.drop (idx + 1)) c)[0]? = some (.evWait (1#32 <<< b.val)))) := by
  induction chain generalizing idx with
  | nil => exact absurd hval (by simp [ChainValid])
  | cons e0 rest ih =>
    cases rest with
    | nil =>
      have hi : idx = 0 := by simp at hidx; omega
      subst hi
      exact ⟨hval.1, hval.2, fun hlt => by simp at hlt⟩
    | cons e1 r =>
      cases idx with
      | zero =>
        exact ⟨hval.1, fun c k f t h => absurd h (hval.2.1 c k f t),
          fun _ => ⟨hval.2.1, hval.2.2.1, hval.2.2.2.1⟩⟩
      | succ j =>
        simpa using ih hval.2.2.2.2 (by simp at hidx; omega)

theorem bioOpReady_congr (op : BlockOp) (t₁ t₂ : FifoId → Nat → BitVec 32)
    (sh : BioSharedState) :
    bioOpReady (op.toBioIoOp t₁) sh ↔ bioOpReady (op.toBioIoOp t₂) sh := by
  cases op with
  | push fid tok isAny => cases isAny <;> rfl
  | pop _ _ | evSet _ | evClr _ | evWait _ | halt => rfl

theorem vec4Sub_set_succ (a b : Vec4 Nat) (cid : CoreId)
    (hle : vec4Le b a = true) :
    vec4Sub (a.set cid (a.get cid + 1)) b =
      (vec4Sub a b).set cid ((vec4Sub a b).get cid + 1) := by
  apply vec4_ext
  intro c
  rw [vec4Sub_get]
  by_cases hc : c = cid
  · subst hc
    rw [vec4_set_get_same, vec4_set_get_same, vec4Sub_get]
    have h := (vec4Le_iff b a).mp hle c
    omega
  · rw [vec4_set_get_ne _ hc, vec4_set_get_ne _ hc, vec4Sub_get]

theorem vec4Le_set_succ (b a : Vec4 Nat) (cid : CoreId) (hle : vec4Le b a = true) :
    vec4Le b (a.set cid (a.get cid + 1)) = true :=
  (vec4Le_iff _ _).mpr fun c => by
    have h := (vec4Le_iff b a).mp hle c
    by_cases hc : c = cid
    · subst hc; rw [vec4_set_get_same]; omega
    · rw [vec4_set_get_ne _ hc]; exact h

private theorem op_toBioIoOp_eq_of_agree {B : EpochBlock4} {cid : CoreId} {k : Nat}
    {op : BlockOp} {t₁ t₂ : FifoId → Nat → BitVec 32}
    (hk : (B.ops cid)[k]? = some op)
    (h1 : ∀ (c : CoreId) (f : FifoId) (t : Nat),
      (∃ j : Nat, (B.ops c)[j]? = some (BlockOp.push f t false)) ∨
      (∃ j : Nat, (B.ops c)[j]? = some (BlockOp.pop f t)) → t₁ f t = t₂ f t) :
    op.toBioIoOp t₁ = op.toBioIoOp t₂ := by
  cases op with
  | push fid tok isAny =>
    cases isAny with
    | false =>
      simp only [BlockOp.toBioIoOp]
      rw [h1 cid fid tok (.inl ⟨k, hk⟩)]
    | true => rfl
  | pop fid tok =>
    simp only [BlockOp.toBioIoOp]
    rw [h1 cid fid tok (.inr ⟨k, hk⟩)]
  | evSet _ | evClr _ | evWait _ | halt => rfl

private theorem chainIoInv_of_blockInv {chain : List ChainEntry} (hval : ChainValid chain)
    {idx : Nat} (hidx : idx < chain.length) {tok'' : FifoId → Nat → BitVec 32}
    {q_io' : Vec4 Nat} {sh' : BioSharedState}
    (hagree : ∀ (cid : CoreId) (fid : FifoId) (tok : Nat),
      (∃ k : Nat, (chain[idx].1.ops cid)[k]? = some (BlockOp.push fid tok false)) ∨
      (∃ k : Nat, (chain[idx].1.ops cid)[k]? = some (BlockOp.pop fid tok)) →
      tok'' fid tok = chain[idx].2 fid tok)
    (hinit : ∀ (fid : FifoId) (i : Nat), i < chain[idx].1.initTok fid →
      tok'' fid i = chain[idx].2 fid i)
    (hrem : ∀ (fid : FifoId) (i : Nat), blockPops chain[idx].1 fid chain[idx].1.endProg ≤ i →
      i < blockPushes chain[idx].1 fid chain[idx].1.endProg →
      (∃ (c : CoreId) (k : Nat), (chain[idx].1.ops c)[k]? = some (BlockOp.push fid i true)) ∨
      tok'' fid i = chain[idx].2 fid i)
    (hpreLe : vec4Le (chainPrefixVec chain idx) q_io' = true)
    (hbi : BlockInv chain[idx].1 tok'' (vec4Sub q_io' (chainPrefixVec chain idx)) sh') :
    ChainIoInv chain q_io' sh' := by
  by_cases hnext : idx + 1 < chain.length ∧
      vec4Sub q_io' (chainPrefixVec chain idx) = chain[idx].1.endProg
  · rcases hnext with ⟨hltNext, hqEnd⟩
    rcases chainValid_at hval hidx with ⟨hchk, _, htrans⟩
    rcases htrans hltNext with ⟨hnoAny, _, _, _, htokEq, htokVal, hev1, hev0, _⟩
    rcases chainValid_at hval hltNext with ⟨hchkNext, _, htransNext⟩
    have hbiEnd : BlockInv chain[idx].1 tok'' chain[idx].1.endProg sh' := hqEnd ▸ hbi
    rcases blockInv_end_state hchk hbiEnd with ⟨hfifEnd, hev1End, hev0End⟩
    have hqEqNext : q_io' = chainPrefixVec chain (idx + 1) := by
      apply vec4_ext
      intro c
      have h1 := congrArg (fun v : Vec4 Nat => v.get c) hqEnd
      rw [vec4Sub_get, chainPrefixVec_get, endProg_get] at h1
      have hle := (vec4Le_iff _ _).mp hpreLe c
      rw [chainPrefixVec_get] at hle ⊢
      rw [chainPrefixLen_succ hidx c]
      omega
    have hsubZero : vec4Sub q_io' (chainPrefixVec chain (idx + 1)) = ⟨0, 0, 0, 0⟩ := by
      rw [hqEqNext]
      apply vec4_ext
      intro c
      rw [vec4Sub_get, Nat.sub_self]
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨idx + 1, hltNext, chain[idx + 1].2, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => .inr rfl,
      by rw [hqEqNext]; exact (vec4Le_iff _ _).mpr fun _ => Nat.le_refl _,
      ?_, fun hlt2 => ?_⟩
    · rw [hsubZero]
      refine blockInv_init hchkNext chain[idx + 1].2 hbiEnd.2.2.1 (fun fid => ?_)
        (fun b hb => hev1End b (hev1 b hb)) (fun b hb => hev0End b (hev0 b hb))
      rw [hfifEnd fid, htokEq fid]
      apply List.map_congr_left
      intro i hi
      have hilt : i < chain[idx + 1].1.initTok fid := List.mem_range.mp (htokEq fid ▸ hi)
      rw [htokVal fid i hilt]
      have hpoLe : blockPops chain[idx].1 fid chain[idx].1.endProg ≤
          blockPushes chain[idx].1 fid chain[idx].1.endProg :=
        ((block_extract_checks hchk).2.1 fid).2.1
      have hltPu : blockPops chain[idx].1 fid chain[idx].1.endProg + i <
          blockPushes chain[idx].1 fid chain[idx].1.endProg := by
        have hlen := hilt
        rw [htokEq fid] at hlen
        unfold EpochBlock4.endTok at hlen
        omega
      rcases hrem fid (blockPops chain[idx].1 fid chain[idx].1.endProg + i) (by omega) hltPu with
        ⟨c, k, hpush⟩ | heq
      · exact absurd hpush (hnoAny c k fid _)
      · exact heq
    · rcases htransNext hlt2 with ⟨_, _, b2, hbar2, _⟩
      have hbc := (block_extract_checks hchkNext).2.2.2.1
      unfold checkBarrier at hbc
      rw [hbar2] at hbc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbc
      have hpos := hbc.1.1.1.2
      rw [hsubZero]
      intro heq
      have h3 := congrArg (fun v : Vec4 Nat => v.get 3) heq
      rw [endProg_get] at h3
      change 0 = (chain[idx + 1].1.ops 3).length at h3
      omega
  · exact ⟨idx, hidx, tok'', hagree, hinit, hrem, hpreLe, hbi,
      fun hlt heq => hnext ⟨hlt, heq⟩⟩

/-- Arbitrary-interleaving preservation of `ChainFullInv` across all `BioIoOp`s and strict
4-core barrier transitions `idx → idx + 1`! -/
theorem chainFullInv_step {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    (hval : ChainValid chain)
    (hstrip : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps chain c)
    (hlast0 : ∀ k s, (tr 0)[k]? = some s → s.2.2 = .halt → k + 1 = (tr 0).length)
    {p : Vec4 Nat} {sh : BioSharedState} {cid : CoreId} (hk : p.get cid < (tr cid).length)
    (hinv : ChainFullInv chain tr p sh) :
    let p' := p.set cid (p.get cid + 1)
    match ((tr cid)[p.get cid]'hk).2.2 with
    | .pure | .readClk => ChainFullInv chain tr p' sh
    | .fifoPush fid val =>
      (sh.fifos.get fid).writable = true →
      ChainFullInv chain tr p' { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPushAny fid =>
      (sh.fifos.get fid).writable = true →
      ∀ val, ChainFullInv chain tr p'
        { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push val) }
    | .fifoPop fid val =>
      (sh.fifos.get fid).readable = true →
      (∃ rest, (sh.fifos.get fid).entries = val :: rest) ∧
      ChainFullInv chain tr p' { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }
    | .evSet mask =>
      ChainFullInv chain tr p' { sh with eventBits := sh.eventBits ||| mask }
    | .evClr mask =>
      ChainFullInv chain tr p' { sh with eventBits := sh.eventBits &&& ~~~mask }
    | .evWait mask =>
      (mask &&& sh.aggregatedEvents) ≠ 0#32 → ChainFullInv chain tr p' sh
    | .halt =>
      cid = 0 ∧ p.get 0 + 1 = (tr 0).length ∧ ChainFullInv chain tr p' sh := by
  dsimp only
  let s := (tr cid)[p.get cid]'hk
  have hgetS : (tr cid)[p.get cid]? = some s := List.getElem?_eq_getElem hk
  have hioEq := ioProgOf_set_succ tr p cid hgetS
  cases hio : isIoStep s.2.2 with
  | false =>
    rw [hio] at hioEq
    cases hop : s.2.2 <;> simp [isIoStep, hop] at hio
    · exact show ChainIoInv chain (ioProgOf tr (p.set cid (p.get cid + 1))) sh by
        rw [hioEq]; exact hinv
    · exact show ChainIoInv chain (ioProgOf tr (p.set cid (p.get cid + 1))) sh by
        rw [hioEq]; exact hinv
  | true =>
    rw [hio] at hioEq
    simp only [↓reduceIte] at hioEq
    rcases hinv with ⟨idx, hidx, tok', hagree, hinitTok, hremTok, hpreLe, hbi, hneEnd⟩
    rcases chainValid_at hval hidx with ⟨hchk, hnoAnyPop, htrans⟩
    let B := chain[idx].1
    let e2 := chain[idx].2
    let pre := chainPrefixVec chain idx
    let q := vec4Sub (ioProgOf tr p) pre
    have hgetIo : (chainIoOps chain cid)[(ioProgOf tr p).get cid]? = some s.2.2 := by
      rw [← hstrip cid]
      have h1 := stripPureOps_get_of_io hgetS hio
      have hcnt : (ioProgOf tr p).get cid = ioCountOf ((tr cid).take (p.get cid)) := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rwa [hcnt]
    have hsplit := chainIoOps_split hidx cid
    have hpreLen := chainIoOps_length_eq_prefixLen chain idx cid
    have hgePre : chainPrefixLen chain idx cid ≤ (ioProgOf tr p).get cid := by
      have h := (vec4Le_iff _ _).mp hpreLe cid
      rwa [chainPrefixVec_get] at h
    have hqLeLen : q.get cid ≤ (chain[idx].1.ops cid).length := hbi.1 cid
    by_cases hlt : q.get cid < (chain[idx].1.ops cid).length
    · let op := (chain[idx].1.ops cid)[q.get cid]'hlt
      have hopGet : (chain[idx].1.ops cid)[q.get cid]? = some op := List.getElem?_eq_getElem hlt
      have hsEq : s.2.2 = op.toBioIoOp e2 := by
        rw [hsplit] at hgetIo
        have hltMid : (ioProgOf tr p).get cid <
            (chainIoOps (chain.take idx) cid ++
              (chain[idx].1.ops cid).map (·.toBioIoOp e2)).length := by
          simp only [List.length_append, List.length_map, hpreLen]
          rw [vec4Sub_get, chainPrefixVec_get] at hlt
          omega
        rw [List.getElem?_append_left hltMid,
          List.getElem?_append_right (by rw [hpreLen]; exact hgePre),
          List.getElem?_map, hpreLen] at hgetIo
        have hqEqSub : (ioProgOf tr p).get cid - chainPrefixLen chain idx cid = q.get cid := by
          rw [vec4Sub_get, chainPrefixVec_get]
        rw [hqEqSub, hopGet] at hgetIo
        injection hgetIo with h'
        exact h'.symm
      have hsEq' : s.2.2 = op.toBioIoOp tok' :=
        hsEq.trans (op_toBioIoOp_eq_of_agree hopGet hagree).symm
      have hpreLe' : vec4Le pre (ioProgOf tr (p.set cid (p.get cid + 1))) = true := by
        rw [hioEq]
        exact vec4Le_set_succ pre (ioProgOf tr p) cid hpreLe
      have hsub' : vec4Sub (ioProgOf tr (p.set cid (p.get cid + 1))) pre =
          q.set cid (q.get cid + 1) := by
        rw [hioEq]
        exact vec4Sub_set_succ (ioProgOf tr p) pre cid hpreLe
      have hstep := blockInv_step hchk hbi hopGet
      dsimp only at hstep
      change match s.2.2 with | _ => _
      rw [hsEq']
      generalize hopEq : op = op' at hopGet hsEq hsEq' hstep
      cases op' with
      | push fid tok isAny =>
        cases isAny with
        | false =>
          intro hw
          exact chainIoInv_of_blockInv hval hidx hagree hinitTok hremTok hpreLe'
            (hsub'.symm ▸ hstep hw)
        | true =>
          intro hw val
          have htokEq : blockPushes chain[idx].1 fid q = tok :=
            (blockInv_exact_push_pop hchk hbi).1 cid fid tok true hopGet
          rcases block_extract_checks hchk with ⟨_, _, _, _, hwave⟩
          rcases checkWaveAux_inv chain[idx].1.wave ⟨0, 0, 0, 0⟩ chain[idx].1.initTok (fun _ => 0)
              chain[idx].1.initEv1 hwave
              (fun f => by simp [blockPushes, countPushes])
              (fun f => by simp [blockPops, countPops])
              (fun b hb => .inl hb) with ⟨_, hpuBnd, _, hpuUniq, _, _⟩
          have hgeInit : chain[idx].1.initTok fid ≤ tok :=
            (hpuBnd cid (q.get cid) fid tok true
              (by
                rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
                  exact Nat.zero_le _) hopGet).1
          refine chainIoInv_of_blockInv hval hidx ?_ ?_ ?_ hpreLe' (hsub'.symm ▸ hstep hw val)
          · intro c' f' t' hmem
            split
            · rename_i heq
              rcases heq with ⟨rfl, rfl⟩
              rw [htokEq] at hmem
              rcases hmem with ⟨k', hk'⟩ | ⟨k', hk'⟩
              · rcases hpuUniq cid (q.get cid) c' k' f' tok true false
                    (by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
                    (by rcases fin4_cases c' with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
                    hopGet hk' with ⟨rfl, rfl⟩
                rw [hopGet] at hk'; cases hk'
              · exact absurd hk' (hnoAnyPop cid (q.get cid) f' tok hopGet c' k')
            · exact hagree c' f' t' hmem
          · intro f' i hi
            split
            · rename_i heq
              rcases heq with ⟨rfl, rfl⟩
              change blockPushes chain[idx].1 f'
                (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)) = tok at htokEq
              omega
            · exact hinitTok f' i hi
          · intro f' i hgeI hltI
            by_cases heq : f' = fid ∧
                i = blockPushes chain[idx].1 fid
                  (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx))
            · rcases heq with ⟨rfl, rfl⟩
              exact .inl ⟨cid, q.get cid, htokEq ▸ hopGet⟩
            · rcases hremTok f' i hgeI hltI with hex | hsame
              · exact .inl hex
              · refine .inr ?_
                rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
                exact hsame
      | pop fid tok =>
        intro hr
        rcases hstep hr with ⟨hcons, hbi'⟩
        exact ⟨hcons, chainIoInv_of_blockInv hval hidx hagree hinitTok hremTok hpreLe'
          (hsub'.symm ▸ hbi')⟩
      | evSet b =>
        exact chainIoInv_of_blockInv hval hidx hagree hinitTok hremTok hpreLe'
          (hsub'.symm ▸ hstep)
      | evClr m =>
        exact chainIoInv_of_blockInv hval hidx hagree hinitTok hremTok hpreLe'
          (hsub'.symm ▸ hstep)
      | evWait b =>
        intro hnz
        exact chainIoInv_of_blockInv hval hidx hagree hinitTok hremTok hpreLe'
          (hsub'.symm ▸ hstep hnz)
      | halt =>
        rcases hstep with ⟨hcid0, _, hbi'⟩
        have hlen0 : p.get 0 + 1 = (tr 0).length := by
          have hsHalt : s.2.2 = .halt := by rw [hsEq']; rfl
          exact hlast0 (p.get 0) s (hcid0 ▸ hgetS) hsHalt
        exact ⟨hcid0, hlen0, chainIoInv_of_blockInv hval hidx hagree hinitTok hremTok hpreLe'
          (hsub'.symm ▸ hbi')⟩
    · -- `q.get cid = (chain[idx].1.ops cid).length`:
      -- impossible unless blocked on barrier `evWait b`!
      have hqEq : q.get cid = (chain[idx].1.ops cid).length := by omega
      by_cases hnext : idx + 1 < chain.length
      · rcases htrans hnext with ⟨_, _, b, hbar, _, _, _, _, hwait⟩
        have hne3 : cid ≠ 3 := fun h3 =>
          hneEnd hnext (blockInv_barrier_exit hchk hbar hbi (h3 ▸ hqEq))
        have hioDrop : (chainIoOps (chain.drop (idx + 1)) cid)[0]? = some s.2.2 := by
          rw [hsplit] at hgetIo
          have hidxSum : (ioProgOf tr p).get cid =
              (chainIoOps (chain.take idx) cid ++
                (chain[idx].1.ops cid).map (·.toBioIoOp chain[idx].2)).length + 0 := by
            simp only [List.length_append, List.length_map, hpreLen, Nat.add_zero]
            rw [vec4Sub_get, chainPrefixVec_get] at hqEq
            omega
          rw [hidxSum, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hgetIo
          exact hgetIo
        rcases hwait cid hne3 with hnil | hhead
        · rw [hnil] at hioDrop; cases hioDrop
        · rw [hhead] at hioDrop
          injection hioDrop with hsEq
          change match s.2.2 with | _ => _
          rw [← hsEq]
          intro hnz
          exfalso
          have hbitTrue := (aggregatedEvents_getLsbD sh b).mp hnz
          have hbc := (block_extract_checks hchk).2.2.2.1
          unfold checkBarrier at hbc
          rw [hbar] at hbc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbc
          have hcnt1 := hbc.1.1.1.1
          have hpos := hbc.1.1.1.2
          have hlast := hbc.1.1.2
          have hclrOr0 := hbc.2.1.1.1.2
          have hlt3 : (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)).get 3 <
              (chain[idx].1.ops 3).length := by
            have hle3 := hbi.1 3
            by_cases heq3 : (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)).get 3 =
                (chain[idx].1.ops 3).length
            · exact absurd (blockInv_barrier_exit hchk hbar hbi heq3) (hneEnd hnext)
            · omega
          have hbitFalse : sh.eventBits.getLsbD b.val = false := by
            rcases Bool.or_eq_true_iff.mp hclrOr0 with h0 | hfc
            · exact (hbi.2.2.2.2 b).2.2.1 h0 fun c k hkSet => by
                rcases countEvSet_unique hcnt1 hkSet hlast with ⟨rfl, rfl⟩
                omega
            · cases hcl : findEvClr chain[idx].1 b with
              | none => rw [hcl] at hfc; cases hfc
              | some pc =>
                rcases pc with ⟨cc, ck⟩
                rw [hcl] at hfc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hfc
                have hmem : cid ∈ ([0, 1, 2] : List CoreId) := by
                  rcases fin4_cases cid with rfl | rfl | rfl | rfl
                  · simp
                  · simp
                  · simp
                  · exact absurd rfl hne3
                have hckNeed : ck + 1 ≤
                    ((chain[idx].1.need cid).getD (chain[idx].1.ops cid).length ⟨0, 0, 0,
                      0⟩).get cc :=
                  decide_eq_true_eq.mp (List.all_eq_true.mp hfc.2 cid hmem)
                have hckLt : ck < (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)).get cc := by
                  have hmn := (vec4Le_iff _ _).mp (hqEq ▸ hbi.2.1 cid) cc
                  omega
                rcases findEvClr_sound hcl with ⟨m, hcm, hmb⟩
                exact (hbi.2.2.2.2 b).2.2.2 cc ck m hcm hmb hckLt fun c' k' hk' => by
                  rcases countEvSet_unique hcnt1 hk' hlast with ⟨rfl, rfl⟩
                  exact .inl (by omega)
          rw [hbitFalse] at hbitTrue
          cases hbitTrue
      · exfalso
        rw [hsplit] at hgetIo
        have hdropNil : chain.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
        have hioNil : chainIoOps (chain.drop (idx + 1)) cid = [] := by simp [hdropNil, chainIoOps]
        rw [hioNil, List.append_nil] at hgetIo
        have hltL := (List.getElem?_eq_some_iff.mp hgetIo).1
        simp only [List.length_append, List.length_map, hpreLen] at hltL
        rw [vec4Sub_get, chainPrefixVec_get] at hqEq
        omega

/-! ## 5. Universal Deadlock-Freedom & Final-Output Extraction -/

private theorem ioCountOf_take_le (xs : List CoreStepSpec) (n : Nat) :
    ioCountOf (xs.take n) ≤ ioCountOf xs := by
  have h := congrArg ioCountOf (List.take_append_drop n xs).symm
  rw [h, ioCountOf_append]
  omega

private theorem ioCountOf_take_lt_of_io {xs : List CoreStepSpec} {n : Nat}
    (hn : n < xs.length) (hio : isIoStep (xs[n]'hn).2.2 = true) :
    ioCountOf (xs.take n) < ioCountOf xs := by
  have h1 := ioCountOf_take_le xs (n + 1)
  have h2 : xs.take (n + 1) = xs.take n ++ [xs[n]'hn] :=
    list_take_succ_core (List.getElem?_eq_getElem hn)
  rw [h2, ioCountOf_append] at h1
  simp [ioCountOf, hio] at h1
  omega

theorem lt_length_of_ioCount_lt {xs : List CoreStepSpec} {n : Nat}
    (hle : n ≤ xs.length) (hlt : ioCountOf (xs.take n) < ioCountOf xs) : n < xs.length := by
  by_cases heq : n = xs.length
  · subst heq
    rw [List.take_length] at hlt
    omega
  · omega

/-- Universal deadlock-freedom for an entire `EpochChain4` + pure-step padding! -/
theorem chainFullInv_progress {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    (hval : ChainValid chain)
    (hstrip : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps chain c)
    {p : Vec4 Nat} {sh : BioSharedState}
    (hle : ∀ c : CoreId, p.get c ≤ (tr c).length)
    (hlt0 : p.get 0 < (tr 0).length)
    (hinv : ChainFullInv chain tr p sh) :
    ∃ cid : CoreId, ∃ hk : p.get cid < (tr cid).length,
      bioOpReady ((tr cid)[p.get cid]'hk).2.2 sh := by
  by_cases hpure : ∃ cid : CoreId, ∃ hk : p.get cid < (tr cid).length,
      isIoStep ((tr cid)[p.get cid]'hk).2.2 = false
  · rcases hpure with ⟨cid, hk, hf⟩
    refine ⟨cid, hk, ?_⟩
    cases hop : ((tr cid)[p.get cid]'hk).2.2 <;> simp [isIoStep, hop] at hf <;> trivial
  · have hallIo : ∀ cid : CoreId, ∀ hk : p.get cid < (tr cid).length,
        isIoStep ((tr cid)[p.get cid]'hk).2.2 = true := fun cid hk => by
      cases h : isIoStep ((tr cid)[p.get cid]'hk).2.2
      · exact absurd ⟨cid, hk, h⟩ hpure
      · rfl
    rcases hinv with ⟨idx, hidx, tok', _, _, _, hpreLe, hbi, hneEnd⟩
    rcases chainValid_at hval hidx with ⟨hchk, _, _⟩
    let q := vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)
    have hne : q ≠ chain[idx].1.endProg := by
      by_cases hnext : idx + 1 < chain.length
      · exact hneEnd hnext
      · have hltIo0 : (ioProgOf tr p).get 0 < (chainIoOps chain 0).length := by
          rw [← hstrip 0, stripPureOps_length]
          exact ioCountOf_take_lt_of_io hlt0 (hallIo 0 hlt0)
        have hsplit0 := chainIoOps_split hidx 0
        have hdropNil : chain.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
        have hlen0 : (chainIoOps chain 0).length =
            chainPrefixLen chain idx 0 + (chain[idx].1.ops 0).length := by
          rw [hsplit0, show chainIoOps (chain.drop (idx + 1)) 0 = [] by simp [hdropNil, chainIoOps]]
          simp [chainIoOps_length_eq_prefixLen]
        intro heq
        have h0 := congrArg (fun v : Vec4 Nat => v.get 0) heq
        rw [vec4Sub_get, chainPrefixVec_get, endProg_get] at h0
        have hge0 := (vec4Le_iff _ _).mp hpreLe 0
        rw [chainPrefixVec_get] at hge0
        omega
    rcases blockInv_progress hchk hbi hne with ⟨cid, op, hopGet, hready⟩
    have hltOp : q.get cid < (chain[idx].1.ops cid).length :=
      (List.getElem?_eq_some_iff.mp hopGet).1
    have hltIo : (ioProgOf tr p).get cid < (chainIoOps chain cid).length := by
      have hsplit := chainIoOps_split hidx cid
      rw [hsplit]
      simp only [List.length_append, List.length_map, chainIoOps_length_eq_prefixLen]
      rw [vec4Sub_get, chainPrefixVec_get] at hltOp
      have hge := (vec4Le_iff _ _).mp hpreLe cid
      rw [chainPrefixVec_get] at hge
      omega
    have hk : p.get cid < (tr cid).length := by
      apply lt_length_of_ioCount_lt (hle cid)
      have hcnt : ioCountOf ((tr cid).take (p.get cid)) = (ioProgOf tr p).get cid := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rw [hcnt, ← stripPureOps_length, hstrip cid]
      exact hltIo
    have hgetIo : (chainIoOps chain cid)[(ioProgOf tr p).get cid]? =
        some ((tr cid)[p.get cid]'hk).2.2 := by
      rw [← hstrip cid]
      have h1 := stripPureOps_get_of_io (List.getElem?_eq_getElem hk) (hallIo cid hk)
      have hcnt : (ioProgOf tr p).get cid = ioCountOf ((tr cid).take (p.get cid)) := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      rwa [hcnt]
    have hsplit := chainIoOps_split hidx cid
    have hpreLen := chainIoOps_length_eq_prefixLen chain idx cid
    have hgePre : chainPrefixLen chain idx cid ≤ (ioProgOf tr p).get cid := by
      have h := (vec4Le_iff _ _).mp hpreLe cid
      rwa [chainPrefixVec_get] at h
    rw [hsplit] at hgetIo
    have hltMid : (ioProgOf tr p).get cid <
        (chainIoOps (chain.take idx) cid ++
          (chain[idx].1.ops cid).map (·.toBioIoOp chain[idx].2)).length := by
      simp only [List.length_append, List.length_map, hpreLen]
      rw [vec4Sub_get, chainPrefixVec_get] at hltOp
      omega
    rw [List.getElem?_append_left hltMid,
      List.getElem?_append_right (by rw [hpreLen]; exact hgePre),
      List.getElem?_map, hpreLen] at hgetIo
    have hqEqSub : (ioProgOf tr p).get cid - chainPrefixLen chain idx cid = q.get cid := by
      rw [vec4Sub_get, chainPrefixVec_get]
    rw [hqEqSub, hopGet] at hgetIo
    injection hgetIo with hspecEq
    refine ⟨cid, hk, ?_⟩
    rw [← hspecEq]
    exact (bioOpReady_congr op chain[idx].2 tok' sh).mpr hready

/-- Final-output extraction at `p.get 0 = (tr 0).length`: when the last block has Core 0 as the
sole producer on `F2` (8 deterministic words, `initTok 2 = 0`, 0 pops) and `F3` (1 cycle-count
word, `initTok 3 = 0`, 0 pops), `F2` contains the exact 8 expected words and `F3` has length 1! -/
theorem chainFullInv_done_out {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    (hne : chain ≠ [])
    (hstrip : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps chain c)
    (hlast : let last := chain.getLast hne
      0 < (last.1.ops 0).length ∧
      last.1.initTok 2 = 0 ∧ last.1.initTok 3 = 0 ∧
      (∀ c : CoreId, c ≠ 0 → (last.1.ops c).length = 0) ∧
      countPushes 2 (last.1.ops 0) = 8 ∧ countPops 2 (last.1.ops 0) = 0 ∧
      countPushes 3 (last.1.ops 0) = 1 ∧ countPops 3 (last.1.ops 0) = 0 ∧
      (∀ (k t : Nat), (last.1.ops 0)[k]? ≠ some (BlockOp.push 2 t true)))
    {p : Vec4 Nat} {sh : BioSharedState}
    (hp0 : p.get 0 = (tr 0).length) (hinv : ChainFullInv chain tr p sh) :
    (sh.fifos.get 2).entries = (List.range 8).map ((chain.getLast hne).2 2) ∧
    (sh.fifos.get 3).entries.length = 1 := by
  rcases hinv with ⟨idx, hidx, tok', _, _, hremTok, hpreLe, hbi, _⟩
  have hlastIdx : idx = chain.length - 1 := by
    by_cases heq : idx = chain.length - 1
    · exact heq
    · exfalso
      have hlt : idx + 1 < chain.length := by omega
      have hio0 : (ioProgOf tr p).get 0 = (chainIoOps chain 0).length := by
        change ioCountOf ((tr 0).take p.e0) = _
        have he0 : p.e0 = (tr 0).length := hp0
        rw [he0, List.take_length, ← stripPureOps_length, hstrip 0]
      have hleEnd : (ioProgOf tr p).get 0 ≤ chainPrefixLen chain idx 0 +
        (chain[idx].1.ops 0).length := by
        have h1 := hbi.1 0
        rw [vec4Sub_get, chainPrefixVec_get] at h1
        have h2 := (vec4Le_iff _ _).mp hpreLe 0
        rw [chainPrefixVec_get] at h2
        omega
      have hgt : chainPrefixLen chain (idx + 1) 0 < (chainIoOps chain 0).length := by
        have hsplit := chainIoOps_split (chain := chain) (idx := chain.length - 1) (by omega) 0
        have hlastEq : chain[chain.length - 1] = chain.getLast hne :=
          (List.getLast_eq_getElem hne).symm
        have hgePref : chainPrefixLen chain (idx + 1) 0 ≤ chainPrefixLen chain (chain.length -
          1) 0 := by
          unfold chainPrefixLen
          have htake : chain.take (chain.length - 1) =
              chain.take (idx + 1) ++ (chain.take (chain.length - 1)).drop (idx + 1) := by
            have h1 := (List.take_append_drop (idx + 1) (chain.take (chain.length - 1))).symm
            rw [List.take_take] at h1
            rwa [Nat.min_eq_left (show idx + 1 ≤ chain.length - 1 by omega)] at h1
          rw [htake, List.map_append, List.sum_append]
          omega
        rw [hsplit]
        simp only [List.length_append, List.length_map, chainIoOps_length_eq_prefixLen, hlastEq]
        have hpos := hlast.1
        omega
      rw [chainPrefixLen_succ hidx 0] at hgt
      omega
  subst hlastIdx
  have hlastEq : chain[chain.length - 1] = chain.getLast hne := (List.getLast_eq_getElem hne).symm
  rcases hlast with ⟨_, hit2, hit3, hcne0, hpu2, hpo2, hpu3, hpo3, hnoAny2⟩
  let q := vec4Sub (ioProgOf tr p) (chainPrefixVec chain (chain.length - 1))
  have hq0 : q.get 0 = ((chain.getLast hne).1.ops 0).length := by
    have hio0 : (ioProgOf tr p).get 0 = (chainIoOps chain 0).length := by
      change ioCountOf ((tr 0).take p.e0) = _
      have he0 : p.e0 = (tr 0).length := hp0
      rw [he0, List.take_length, ← stripPureOps_length, hstrip 0]
    have hsplit := chainIoOps_split (idx := chain.length - 1) (by omega) 0
    have hdropNil : chain.drop (chain.length - 1 + 1) = [] := List.drop_of_length_le (by omega)
    rw [hsplit, show chainIoOps (chain.drop (chain.length - 1 + 1)) 0 = [] by simp [hdropNil,
      chainIoOps]] at hio0
    simp only [List.append_nil, List.length_append, List.length_map, chainIoOps_length_eq_prefixLen,
      hlastEq] at hio0
    rw [vec4Sub_get, chainPrefixVec_get, hio0, Nat.add_sub_cancel_left]
  have hq1 : q.get 1 = 0 := by
    have h1 : q.get 1 ≤ (chain[chain.length - 1].1.ops 1).length := hbi.1 1
    rw [hlastEq, hcne0 1 (by decide)] at h1; omega
  have hq2 : q.get 2 = 0 := by
    have h2 : q.get 2 ≤ (chain[chain.length - 1].1.ops 2).length := hbi.1 2
    rw [hlastEq, hcne0 2 (by decide)] at h2; omega
  have hq3 : q.get 3 = 0 := by
    have h3 : q.get 3 ≤ (chain[chain.length - 1].1.ops 3).length := hbi.1 3
    rw [hlastEq, hcne0 3 (by decide)] at h3; omega
  have hqEnd : q = chain[chain.length - 1].1.endProg := by
    apply vec4_ext; intro c
    rw [endProg_get, hlastEq]
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact hq0
    · rw [hq1, hcne0 1 (by decide)]
    · rw [hq2, hcne0 2 (by decide)]
    · rw [hq3, hcne0 3 (by decide)]
  have hpu2Eq : blockPushes chain[chain.length - 1].1 2 q = 8 := by
    unfold blockPushes
    rw [hlastEq, hit2]
    change 0 + countPushes 2 (((chain.getLast hne).1.ops 0).take (q.get 0)) +
      countPushes 2 (((chain.getLast hne).1.ops 1).take (q.get 1)) +
      countPushes 2 (((chain.getLast hne).1.ops 2).take (q.get 2)) +
      countPushes 2 (((chain.getLast hne).1.ops 3).take (q.get 3)) = 8
    rw [hq0, hq1, hq2, hq3, List.take_length]
    simp [countPushes, hpu2]
  have hpo2Eq : blockPops chain[chain.length - 1].1 2 q = 0 := by
    unfold blockPops
    rw [hlastEq]
    change countPops 2 (((chain.getLast hne).1.ops 0).take (q.get 0)) +
      countPops 2 (((chain.getLast hne).1.ops 1).take (q.get 1)) +
      countPops 2 (((chain.getLast hne).1.ops 2).take (q.get 2)) +
      countPops 2 (((chain.getLast hne).1.ops 3).take (q.get 3)) = 0
    rw [hq0, hq1, hq2, hq3, List.take_length]
    simp [countPops, hpo2]
  have hpu3Eq : blockPushes chain[chain.length - 1].1 3 q = 1 := by
    unfold blockPushes
    rw [hlastEq, hit3]
    change 0 + countPushes 3 (((chain.getLast hne).1.ops 0).take (q.get 0)) +
      countPushes 3 (((chain.getLast hne).1.ops 1).take (q.get 1)) +
      countPushes 3 (((chain.getLast hne).1.ops 2).take (q.get 2)) +
      countPushes 3 (((chain.getLast hne).1.ops 3).take (q.get 3)) = 1
    rw [hq0, hq1, hq2, hq3, List.take_length]
    simp [countPushes, hpu3]
  have hpo3Eq : blockPops chain[chain.length - 1].1 3 q = 0 := by
    unfold blockPops
    rw [hlastEq]
    change countPops 3 (((chain.getLast hne).1.ops 0).take (q.get 0)) +
      countPops 3 (((chain.getLast hne).1.ops 1).take (q.get 1)) +
      countPops 3 (((chain.getLast hne).1.ops 2).take (q.get 2)) +
      countPops 3 (((chain.getLast hne).1.ops 3).take (q.get 3)) = 0
    rw [hq0, hq1, hq2, hq3, List.take_length]
    simp [countPops, hpo3]
  constructor
  · have hent2 := (hbi.2.2.2.1 2).2.2
    rw [hpu2Eq, hpo2Eq, List.drop_zero] at hent2
    rw [hent2]
    apply List.map_congr_left
    intro i hi
    have hlt8 : i < 8 := List.mem_range.mp hi
    rcases hremTok 2 i (by rw [← hqEnd, hpo2Eq]; omega) (by rw [← hqEnd, hpu2Eq]; exact hlt8) with
      ⟨c, k, hpush⟩ | heq
    · exfalso
      rw [hlastEq] at hpush
      by_cases hc : c = 0
      · subst hc; exact hnoAny2 k i hpush
      · have hltC := (List.getElem?_eq_some_iff.mp hpush).1
        have := hcne0 c hc
        omega
    · rwa [hlastEq] at heq
  · have hent3 := (hbi.2.2.2.1 3).2.2
    rw [hpu3Eq, hpo3Eq, List.drop_zero] at hent3
    rw [hent3]
    simp

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
