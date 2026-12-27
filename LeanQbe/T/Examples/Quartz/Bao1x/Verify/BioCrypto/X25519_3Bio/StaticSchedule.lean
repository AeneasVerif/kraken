/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnCompose
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.Core2Driver

/-!
# Static 3-Core Kahn Certificate for `x25519_3bio` (`X25519_3Bio.StaticSchedule`)

Constructs the purely static, secret-independent `StaticKahn3` certificate (`x25519StaticKahn3`)
for the 3-core Baochip-1x BIO X25519 firmware (`x25519_3core_c{0,1,2}`), proving:
1. Exact tag/PC projections from every per-core `CoreExec` event list to secret-independent
   `c{0,1,2}Tags` / `c{0,1,2}Pcs`.
2. Single-core monotone FIFO/event profiles for Cores `0, 1, 2`.
3. Arbitrary-interleaving inductive invariant `x25519SInv` discharging FIFO depth bounds,
   event-bit discipline, exact global push/pop indices, `waitEv` observations, and completion
   FIFO states (`outF2Base = 8519`, `lastF3Idx = 6128`).
4. Concrete `.coreStep`-only unblocked `StaticWave` advancing `(0, 0, 0)` to `(N0, N1, N2)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Tag Projection & Generic `List.count` / `allLocal` / `StaticWave` Helpers -/

/-- Map 24-bit event bitmask (`1, 2, 4`) to `Fin 3`. -/
def mask24ToFin3 (m : BitVec 24) : Fin 3 :=
  if m == 1#24 then 0 else if m == 2#24 then 1 else 2

/-- Map 32-bit event bitmask (`1, 2, 4`) to `Fin 3`. -/
def mask32ToFin3 (m : BitVec 32) : Fin 3 :=
  if m == 1#32 then 0 else if m == 2#32 then 1 else 2

/-- Project a concrete `CommEvent` to its secret-independent `CommTag`. -/
def evToTag : CommEvent → CommTag
  | .local => .local
  | .push f _ => .push f
  | .pop f _ => .pop f
  | .setEv m => .setEv (mask24ToFin3 m)
  | .clrEv m => .clrEv (mask24ToFin3 m)
  | .waitEv m _ => .waitEv (mask32ToFin3 m)
  | .readClk _ => .readClk
  | .halt => .halt

/-- Extract static `(pc, CommTag)` skeleton from a concrete event list. -/
noncomputable def evsToSpec (evs : List (BitVec 32 × CommEvent)) : List (BitVec 32 × CommTag) :=
  evs.map fun e => (e.1, evToTag e.2)

/-- Predicate: every entry in a concrete event list is `.local`. -/
def AllLocalEvs (evs : List (BitVec 32 × CommEvent)) : Prop :=
  ∀ e ∈ evs, e.2 = .local

/-- Predicate: every tag in a tag list is `.local`. -/
def AllLocalTags (ts : List CommTag) : Prop :=
  ∀ t ∈ ts, t = .local

theorem allLocalTags_of_evs {evs : List (BitVec 32 × CommEvent)} (h : AllLocalEvs evs) :
    AllLocalTags (evs.map fun e => evToTag e.2) := by
  intro t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  rw [h e he]
  rfl

theorem allLocalTags_replicate (n : Nat) : AllLocalTags (List.replicate n CommTag.local) := by
  intro t ht
  exact List.eq_of_mem_replicate ht

theorem allLocalEvs_map_local (pcs : List Nat) (f : Nat → BitVec 32) :
    AllLocalEvs (pcs.map fun p => (f p, CommEvent.local)) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

theorem allLocalEvs_append {a b : List (BitVec 32 × CommEvent)}
    (ha : AllLocalEvs a) (hb : AllLocalEvs b) : AllLocalEvs (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem allLocalEvs_flatten_replicate {a : List (BitVec 32 × CommEvent)} (n : Nat)
    (ha : AllLocalEvs a) : AllLocalEvs (List.replicate n a).flatten := by
  intro e he
  obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
  rw [List.eq_of_mem_replicate hl] at hel
  exact ha e hel

theorem allLocalTags_count_eq_zero {ts : List CommTag} (h : AllLocalTags ts)
    {x : CommTag} (hx : x ≠ .local) : ts.count x = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  exact hx (h x hmem)

theorem allLocalTags_take {ts : List CommTag} (h : AllLocalTags ts) (p : Nat) :
    AllLocalTags (ts.take p) := fun t ht => h t (List.mem_of_mem_take ht)

theorem allLocalTags_getElem {ts : List CommTag} (h : AllLocalTags ts) {i : Nat}
    (hi : i < ts.length) : ts[i]'hi = .local :=
  h _ (List.getElem_mem hi)

theorem count_take_append_left {α : Type} [BEq α] [LawfulBEq α] (a b : List α) (x : α)
    {p : Nat} (hp : p ≤ a.length) :
    ((a ++ b).take p).count x = (a.take p).count x := by
  rw [List.take_append_of_le_length hp]

theorem count_take_append_right {α : Type} [BEq α] [LawfulBEq α] (a b : List α) (x : α)
    {p : Nat} (hp : a.length ≤ p) :
    ((a ++ b).take p).count x = a.count x + (b.take (p - a.length)).count x := by
  rw [List.take_append, List.take_of_length_le hp, List.count_append]

theorem count_take_mono {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α)
    {p q : Nat} (h : p ≤ q) : (l.take p).count x ≤ (l.take q).count x := by
  have hEq : l.take q = l.take p ++ (l.drop p).take (q - p) := by
    rw [← List.take_append_drop p (l.take q), List.take_take, Nat.min_eq_left h, List.drop_take]
  rw [hEq, List.count_append]
  omega

theorem count_take_le_total {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x : α) (p : Nat) :
    (l.take p).count x ≤ l.count x := by
  have h1 := count_take_mono l x (Nat.le_max_left p l.length)
  rw [List.take_of_length_le (Nat.le_max_right p l.length)] at h1
  exact h1

theorem count_flatten {α : Type} [BEq α] [LawfulBEq α] (bs : List (List α)) (x : α) :
    bs.flatten.count x = (bs.map (·.count x)).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [List.flatten_cons, List.count_append, ih]

theorem flatten_take_decomp {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (bs : List (List α)) (p : Nat) (hp : p < bs.flatten.length),
      ∃ (k : Nat) (hk : k < bs.length) (q : Nat) (hq : q < (bs[k]'hk).length),
        p = (bs.take k).flatten.length + q ∧
        (bs.flatten)[p]'hp = (bs[k]'hk)[q]'hq ∧
        ∀ x : α, (bs.flatten.take p).count x =
          ((bs.take k).map (·.count x)).sum + ((bs[k]'hk).take q).count x
  | [], p, hp => by simp at hp
  | b :: rest, p, hp => by
    simp only [List.flatten_cons, List.length_append] at hp
    by_cases hlt : p < b.length
    · refine ⟨0, Nat.zero_lt_succ _, p, hlt, by simp, ?_, ?_⟩
      · simp only [List.flatten_cons, List.getElem_append_left hlt, List.getElem_cons_zero]
      · intro x
        simp only [List.flatten_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
          List.getElem_cons_zero]
        exact count_take_append_left b rest.flatten x (Nat.le_of_lt hlt)
    · have hge : b.length ≤ p := Nat.le_of_not_lt hlt
      obtain ⟨k, hk, q, hq, hpEq, hGet, hCnt⟩ :=
        flatten_take_decomp rest (p - b.length) (by omega)
      refine ⟨k + 1, Nat.succ_lt_succ hk, q, hq, ?_, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
        omega
      · simp only [List.flatten_cons, List.getElem_append_right hge, List.getElem_cons_succ]
        exact hGet
      · intro x
        simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
          List.getElem_cons_succ]
        rw [count_take_append_right b rest.flatten x hge, hCnt x, Nat.add_assoc]

/-! ## 2. `AllLocalEvs` Proofs for Pure-Local Subroutines -/

private theorem allLocal_c0LocEvs (pcs : List Nat) : AllLocalEvs (c0LocEvs pcs) :=
  allLocalEvs_map_local pcs _

private theorem allLocal_c1LocEvs (pcs : List Nat) : AllLocalEvs (c1LocEvs pcs) :=
  allLocalEvs_map_local pcs _

private theorem allLocal_c2LocEvs (pcs : List Nat) : AllLocalEvs (c2LocEvs pcs) :=
  allLocalEvs_map_local pcs _

private theorem allLocal_locEvs (pcs : List Nat) : AllLocalEvs (locEvs pcs) :=
  allLocalEvs_map_local pcs _

private theorem allLocal_reduce512Evs (pc : Nat) : AllLocalEvs (reduce512Evs pc) :=
  allLocalEvs_map_local _ _

private theorem allLocal_wmac3Evs (pc : Nat) : AllLocalEvs (wmac3Evs pc) :=
  allLocalEvs_map_local _ _

private theorem allLocal_p1LoopEvs (pc : Nat) : AllLocalEvs (p1LoopEvs pc) := by
  have hStep : ∀ p, AllLocalEvs (p1StepEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_map_local _ _) (allLocal_wmac3Evs _)
  have hQuad : ∀ p, AllLocalEvs (p1QuadEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
      (allLocalEvs_append (hStep _) (hStep _)) (hStep _)) (hStep _))
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
  exact allLocalEvs_append (hQuad pc) (hQuad pc)

private theorem allLocal_p2LoopEpiEvs (pc : Nat) : AllLocalEvs (p2LoopEpiEvs pc) := by
  have hStep : ∀ p, AllLocalEvs (p2StepEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_map_local _ _) (allLocal_wmac3Evs _)
  have hQuad : ∀ p, AllLocalEvs (p2QuadEvs p) := fun p =>
    allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
      (allLocalEvs_append (hStep _) (hStep _)) (hStep _)) (hStep _))
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> rfl)
  exact allLocalEvs_append (allLocalEvs_append (hQuad pc) (hQuad pc)) (allLocalEvs_map_local _ _)

theorem allLocal_c0FeMulEvs : AllLocalEvs c0FeMulEvs :=
  allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocalEvs_append (allLocalEvs_map_local _ _) (allLocal_p1LoopEvs _))
    (allLocalEvs_map_local _ _)) (allLocal_p2LoopEpiEvs _)) (allLocal_reduce512Evs _)

theorem allLocal_c2FeMulMemEvs : AllLocalEvs c2FeMulMemEvs :=
  allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocalEvs_append (allLocalEvs_map_local _ _) (allLocal_p1LoopEvs _))
    (allLocalEvs_map_local _ _)) (allLocal_p2LoopEpiEvs _)) (allLocal_reduce512Evs _)

theorem allLocal_feSqrRegEvs (pc redPc : Nat) : AllLocalEvs (feSqrRegEvs pc redPc) :=
  allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocalEvs_append (allLocal_locEvs _) (allLocal_locEvs _)) (allLocal_locEvs _))
    (by intro e he; simp at he; subst he; rfl)) (allLocal_reduce512Evs _)

theorem allLocal_c0FeSqrEvs : AllLocalEvs c0FeSqrEvs :=
  allLocalEvs_append (allLocal_locEvs _) (allLocal_feSqrRegEvs _ _)

theorem allLocal_c1DPhaseEvs : AllLocalEvs c1DPhaseEvs := allLocal_c1LocEvs _

theorem allLocal_c0SgLimb0Evs : AllLocalEvs c0SgLimb0Evs := allLocal_c0LocEvs _

theorem allLocal_c0SgUpdateFgNEvs (n : Nat) : AllLocalEvs (c0SgUpdateFgNEvs n) := by
  have hMid : ∀ k, AllLocalEvs (sgFgMidRepEvs k) := fun k => by
    induction k with
    | zero => intro e he; cases he
    | succ m ih => exact allLocalEvs_append (allLocal_c0LocEvs _) ih
  exact allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocal_c0LocEvs _) (allLocal_c0LocEvs _)) (hMid _)) (allLocal_c0LocEvs _)

theorem allLocal_c1DivstepsNEvs (k : Nat) : AllLocalEvs (c1DivstepsNEvs k) := by
  have hLoop : ∀ m, AllLocalEvs (swarHalfLoopEvs m) := fun m => by
    induction m with
    | zero => intro e he; cases he
    | succ j ih => exact allLocalEvs_append (allLocal_c1LocEvs _) ih
  have hHalf : AllLocalEvs (c1DivstepsHalfEvs k) :=
    allLocalEvs_append (allLocalEvs_append (allLocal_c1LocEvs _) (hLoop k)) (allLocal_c1LocEvs _)
  exact allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocalEvs_append (allLocal_c1LocEvs _) hHalf) (allLocal_c1LocEvs _)) hHalf)
    (allLocal_c1LocEvs _)

theorem allLocal_c2FeFreezeEvs : AllLocalEvs c2FeFreezeEvs := by
  have hAddLoop : ∀ m, AllLocalEvs (frzAddLoopEvs m) := fun m => by
    induction m with
    | zero => intro e he; cases he
    | succ j ih => exact allLocalEvs_append (allLocal_c2LocEvs _) ih
  have hAdd : AllLocalEvs c2FrzAddEvs :=
    allLocalEvs_append (allLocalEvs_append (allLocal_c2LocEvs _) (hAddLoop 8)) (allLocal_c2LocEvs _)
  have hSel : ∀ m, AllLocalEvs (frzSelLoopEvs m) := fun m => by
    induction m with
    | zero => intro e he; cases he
    | succ j ih => exact allLocalEvs_append (allLocal_c2LocEvs _) ih
  exact allLocalEvs_append (allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocalEvs_append (allLocalEvs_append (allLocal_c2LocEvs _) hAdd) (allLocal_c2LocEvs _))
    hAdd) (allLocal_c2LocEvs _)) (hSel 8)) (allLocal_c2LocEvs _)

theorem allLocal_c2SgUpdateDeEvs : AllLocalEvs c2SgUpdateDeEvs := by
  have hMac : ∀ m, AllLocalEvs (deMacLoopEvs m) := fun m => by
    induction m with
    | zero => intro e he; cases he
    | succ j ih => exact allLocalEvs_append (allLocal_c2LocEvs _) ih
  have hAdd : ∀ m, AllLocalEvs (deAddLoopEvs m) := fun m => by
    induction m with
    | zero => intro e he; cases he
    | succ j ih => exact allLocalEvs_append (allLocal_c2LocEvs _) ih
  exact allLocalEvs_append (allLocalEvs_append (allLocalEvs_append
    (allLocalEvs_append (allLocal_c2LocEvs _) (hMac 8)) (allLocal_c2LocEvs _)) (hAdd 8))
    (allLocal_c2LocEvs _)

theorem allLocal_c2SgInitEvs : AllLocalEvs c2SgInitEvs :=
  allLocalEvs_append (allLocalEvs_append (allLocal_c2LocEvs _)
    (allLocalEvs_flatten_replicate 8 (allLocal_c2LocEvs _))) (allLocal_c2LocEvs _)

/-! ## 3. Canonical Secret-Independent Event Traces (`c0`, `c1`, `c2`) -/

/-- Ladder round `r ∈ [0, 255)` tail kind on Core 0 (`0`: inner > 1, `1`: reload, `2`: exit). -/
def c0LadderTailKind (r : Nat) : Nat :=
  if (254 - r) % 32 != 0 then 0 else if 0 < (254 - r) / 32 then 1 else 2

/-- Ladder round `r` alternating event bit (`2` on even rounds, `4` on odd rounds). -/
def ladderEvBit (r : Nat) : BitVec 32 :=
  if r % 2 = 0 then 2#32 else 4#32

/-- Ladder round `r` expected `waitEv` observation (`3` on even rounds, `5` on odd rounds). -/
def ladderWaitObs (r : Nat) : BitVec 32 :=
  if r % 2 = 0 then 3#32 else 5#32

/-- Zero 8-word template list for constructing secret-independent tag/PC traces. -/
def z8 : List (BitVec 32) := List.replicate 8 0#32

/-- Canonical zero-data event trace for Core 0. -/
noncomputable def c0RefStageA : List (BitVec 32 × CommEvent) := c0StageAEvs z8 z8
noncomputable def c0RefStageBInit : List (BitVec 32 × CommEvent) := c0StageBInitEvs 0#30 z8
noncomputable def c0RefLadderRound (r : Nat) : List (BitVec 32 × CommEvent) :=
  c0LadderRoundEvs 0#32 (ladderEvBit r) (ladderWaitObs r) z8 z8 z8 z8 z8 z8 z8 (c0LadderTailKind r)
noncomputable def c0RefFswSgInit : List (BitVec 32 × CommEvent) :=
    c0FinalSwapSgInitEvs 0#32 z8 z8 z8
noncomputable def c0RefSgFull (rem : Nat) : List (BitVec 32 × CommEvent) :=
  c0SgRoundFullEvs rem 0#32 0#32 0#32 0#32 0#32 0#32
noncomputable def c0RefSgLast : List (BitVec 32 × CommEvent) := c0SgRoundLastEvs 0#32 0#32 0#32
noncomputable def c0RefStageBFin : List (BitVec 32 × CommEvent) := c0StageBFinishEvs z8 z8 0#32
noncomputable def c0RefStageC : List (BitVec 32 × CommEvent) := c0StageCEvs 0#30 0#30

noncomputable def c0RefStageB : List (BitVec 32 × CommEvent) :=
  c0RefStageBInit ++
  (List.ofFn fun r : Fin 255 => c0RefLadderRound r.val).flatten ++
  c0RefFswSgInit ++
  (List.ofFn fun i : Fin 19 => c0RefSgFull (19 - i.val)).flatten ++
  c0RefSgLast ++
  c0RefStageBFin

noncomputable def c0RefAll : List (BitVec 32 × CommEvent) :=
  c0RefStageA ++ c0RefStageB ++ c0RefStageC

/-- Canonical zero-data event trace for Core 1. -/
noncomputable def c1RefStart : List (BitVec 32 × CommEvent) := c1StartToLoopEvs 1#32 z8
noncomputable def c1RefLadderRound : List (BitVec 32 × CommEvent) :=
  c1LadderRoundEvs 0#32 z8 z8 z8 z8 z8 z8 z8 z8 z8 z8 z8
noncomputable def c1RefFswSgInit : List (BitVec 32 × CommEvent) :=
  c1FinalSwapEvs 0#32 z8 z8 z8 z8 ++ c1SgInitEvs 0#32
noncomputable def c1RefSgFull : List (BitVec 32 × CommEvent) :=
  c1SgRoundFullEvs 0#32 0#32 0#32 0#32 0#32 0#32
noncomputable def c1RefSgLast : List (BitVec 32 × CommEvent) := c1SgRoundLastEvs 0#32 0#32

noncomputable def c1RefAll : List (BitVec 32 × CommEvent) :=
  c1RefStart ++
  (List.replicate 255 c1RefLadderRound).flatten ++
  c1RefFswSgInit ++
  (List.replicate 19 c1RefSgFull).flatten ++
  c1RefSgLast

/-- Canonical zero-data event trace for Core 2. -/
noncomputable def c2RefStart : List (BitVec 32 × CommEvent) := c2StartToLoopEvs z8
noncomputable def c2RefLadderRound (r : Nat) : List (BitVec 32 × CommEvent) :=
  c2LadderRoundEvs 0#32 (ladderEvBit r) z8 z8 z8 z8 z8 z8
noncomputable def c2RefFswSgInit : List (BitVec 32 × CommEvent) :=
  c2FinalSwapFreezeEvs 0#32 z8 z8 z8 ++ c2SgInitEvs
noncomputable def c2RefSgPairFull : List (BitVec 32 × CommEvent) :=
  c2SgPairFullEvs 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0#32
noncomputable def c2RefSgPairLast : List (BitVec 32 × CommEvent) :=
  c2SgPairLastEvs 0#32 0#32 0#32 0#32 0#32 0#32
noncomputable def c2RefFin : List (BitVec 32 × CommEvent) := c2FinishOutEvs 0#32 z8 z8 z8

noncomputable def c2RefAll : List (BitVec 32 × CommEvent) :=
  c2RefStart ++
  (List.ofFn fun r : Fin 255 => c2RefLadderRound r.val).flatten ++
  c2RefFswSgInit ++
  (List.replicate 9 c2RefSgPairFull).flatten ++
  c2RefSgPairLast ++
  c2RefFin

/-- Static PC and `CommTag` lists extracted directly from the canonical zero-data traces. -/
noncomputable def c0Pcs : List (BitVec 32) := c0RefAll.map Prod.fst
noncomputable def c1Pcs : List (BitVec 32) := c1RefAll.map Prod.fst
noncomputable def c2Pcs : List (BitVec 32) := c2RefAll.map Prod.fst

noncomputable def c0Tags : List CommTag := c0RefAll.map fun e => evToTag e.2
noncomputable def c1Tags : List CommTag := c1RefAll.map fun e => evToTag e.2
noncomputable def c2Tags : List CommTag := c2RefAll.map fun e => evToTag e.2

theorem c0Pcs_len : c0Pcs.length = c0Tags.length := by simp [c0Pcs, c0Tags]
theorem c1Pcs_len : c1Pcs.length = c1Tags.length := by simp [c1Pcs, c1Tags]
theorem c2Pcs_len : c2Pcs.length = c2Tags.length := by simp [c2Pcs, c2Tags]

/-! ## 4. Non-Local Skeleton Projection (`nonLoc` & `nonLocBefore`) -/

/-- Strip all `.local` tags from a tag list, leaving only communication / clock / halt ops. -/
def nonLoc (ts : List CommTag) : List CommTag :=
  ts.filter (· != .local)

/-- Number of non-local ops strictly before step index `p` in `ts`. -/
def nonLocBefore (ts : List CommTag) (p : Nat) : Nat :=
  (nonLoc (ts.take p)).length

theorem nonLoc_append (a b : List CommTag) : nonLoc (a ++ b) = nonLoc a ++ nonLoc b := by
  simp [nonLoc, List.filter_append]

theorem nonLoc_flatten (bs : List (List CommTag)) :
    nonLoc bs.flatten = (bs.map nonLoc).flatten := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [List.flatten_cons, nonLoc_append, ih]

theorem nonLoc_of_allLocal {ts : List CommTag} (h : AllLocalTags ts) : nonLoc ts = [] := by
  rw [nonLoc, List.filter_eq_nil_iff]
  intro t ht
  simp [h t ht]

theorem nonLoc_of_allLocalEvs {evs : List (BitVec 32 × CommEvent)} (h : AllLocalEvs evs) :
    nonLoc (evs.map fun e => evToTag e.2) = [] :=
  nonLoc_of_allLocal (allLocalTags_of_evs h)

theorem nonLoc_take_eq (ts : List CommTag) (p : Nat) :
    (nonLoc ts).take (nonLocBefore ts p) = nonLoc (ts.take p) := by
  have h : nonLoc ts = nonLoc (ts.take p) ++ nonLoc (ts.drop p) := by
    rw [← nonLoc_append, List.take_append_drop]
  rw [h, nonLocBefore, List.take_append_of_le_length (Nat.le_refl _),
    List.take_of_length_le (Nat.le_refl _)]

theorem count_eq_nonLoc (ts : List CommTag) {x : CommTag} (hx : x ≠ .local) :
    ts.count x = (nonLoc ts).count x := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [nonLoc, List.filter_cons, List.count_cons]
    by_cases ht : t = .local
    · subst ht
      have hne : (CommTag.local == x) = false := beq_false_of_ne hx.symm
      simp [hne, ih, nonLoc]
    · have hb : (t != .local) = true := bne_iff_ne.mpr ht
      simp only [hb, ↓reduceIte, List.count_cons, ih, nonLoc]

theorem count_take_eq_nonLoc (ts : List CommTag) {x : CommTag} (hx : x ≠ .local) (p : Nat) :
    (ts.take p).count x = ((nonLoc ts).take (nonLocBefore ts p)).count x := by
  rw [nonLoc_take_eq, count_eq_nonLoc _ hx]

theorem nonLocBefore_le (ts : List CommTag) (p : Nat) : nonLocBefore ts p ≤ (nonLoc ts).length := by
  have h := nonLoc_take_eq ts p
  have hlen := congrArg List.length h
  rw [List.length_take] at hlen
  unfold nonLocBefore at hlen ⊢
  omega

theorem nonLocBefore_end (ts : List CommTag) {p : Nat} (hp : ts.length ≤ p) :
    nonLocBefore ts p = (nonLoc ts).length := by
  simp [nonLocBefore, List.take_of_length_le hp]

theorem nonLocBefore_zero (ts : List CommTag) : nonLocBefore ts 0 = 0 := rfl

theorem nonLocBefore_succ (ts : List CommTag) {p : Nat} (hp : p < ts.length) :
    nonLocBefore ts (p + 1) = nonLocBefore ts p + if ts[p]'hp != .local then 1 else 0 := by
  unfold nonLocBefore nonLoc
  rw [List.take_succ_eq_append_getElem hp, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp

theorem nonLoc_getElem_of_ne_local (ts : List CommTag) {p : Nat} (hp : p < ts.length)
    (hne : ts[p]'hp ≠ .local) :
    ∃ hq : nonLocBefore ts p < (nonLoc ts).length,
      (nonLoc ts)[nonLocBefore ts p]'hq = ts[p]'hp := by
  have hSplit : nonLoc ts = nonLoc (ts.take p) ++ (ts[p]'hp :: nonLoc (ts.drop (p + 1))) := by
    have hEq : ts = ts.take p ++ (ts[p]'hp :: ts.drop (p + 1)) := by
      rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]
    calc nonLoc ts
        = nonLoc (ts.take p ++ (ts[p]'hp :: ts.drop (p + 1))) := congrArg nonLoc hEq
      _ = nonLoc (ts.take p) ++ nonLoc (ts[p]'hp :: ts.drop (p + 1)) := nonLoc_append _ _
      _ = nonLoc (ts.take p) ++ (ts[p]'hp :: nonLoc (ts.drop (p + 1))) := by
            congr 1; simp only [nonLoc, List.filter_cons, bne_iff_ne.mpr hne, ↓reduceIte]
  have hlt : nonLocBefore ts p < (nonLoc ts).length := by
    rw [hSplit, List.length_append, List.length_cons]
    unfold nonLocBefore
    omega
  refine ⟨hlt, ?_⟩
  have hget : (nonLoc (ts.take p) ++ (ts[p]'hp :: nonLoc (ts.drop (p + 1))))[nonLocBefore ts p]'(by
      rw [← hSplit]; exact hlt) = ts[p]'hp := by
    simp only [nonLocBefore, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  simpa [hSplit] using hget

theorem nonLocBefore_mono (ts : List CommTag) {p q : Nat} (h : p ≤ q) :
    nonLocBefore ts p ≤ nonLocBefore ts q := by
  have hEq : ts.take q = ts.take p ++ (ts.drop p).take (q - p) := by
    rw [← List.take_append_drop p (ts.take q), List.take_take, Nat.min_eq_left h, List.drop_take]
  unfold nonLocBefore
  rw [hEq, nonLoc_append, List.length_append]
  omega

/-- Exact compact non-local tag lists for each phase of Cores 0, 1, 2. -/
def c0NlStageA : List CommTag :=
  (List.replicate 8 [CommTag.pop 0, CommTag.pop 1]).flatten ++ [CommTag.setEv 0]

def c0NlStageBInit : List CommTag :=
  [CommTag.readClk] ++ (List.replicate 8 [CommTag.push 1, CommTag.push 2]).flatten

def c0NlLadderRound (b : Fin 3) : List CommTag :=
  [CommTag.push 1, CommTag.pop 0, CommTag.push 2, CommTag.push 1] ++
  (List.replicate 7 [CommTag.push 1, CommTag.pop 0]).flatten ++
  [CommTag.pop 0] ++ (List.replicate 7 [CommTag.pop 0, CommTag.push 1]).flatten ++
  List.replicate 8 (CommTag.push 2) ++ [CommTag.push 1, CommTag.waitEv b, CommTag.clrEv b] ++
  List.replicate 8 (CommTag.push 3) ++ List.replicate 8 (CommTag.push 1)

def c0NlFswSgInit : List CommTag :=
  [CommTag.push 1, CommTag.pop 0, CommTag.push 2, CommTag.push 1] ++
  (List.replicate 7 [CommTag.push 1, CommTag.pop 0]).flatten ++
  List.replicate 8 (CommTag.pop 0)

def c0NlSgFull : List CommTag :=
  [CommTag.pop 0, .pop 0, .pop 0, .pop 0, .push 1, .push 1]
def c0NlSgLast : List CommTag := [CommTag.pop 0, .pop 0, .push 2]
def c0NlStageBFin : List CommTag :=
  List.replicate 8 (CommTag.pop 0) ++ List.replicate 8 (CommTag.push 2) ++ [CommTag.pop 0]
def c0NlStageC : List CommTag := [CommTag.readClk, .push 3, .halt]

def ladderEvFin3 (r : Nat) : Fin 3 := if r % 2 = 0 then 1 else 2

noncomputable def c0NlAll : List CommTag :=
  c0NlStageA ++ c0NlStageBInit ++
  (List.ofFn fun r : Fin 255 => c0NlLadderRound (ladderEvFin3 r.val)).flatten ++
  c0NlFswSgInit ++ (List.replicate 19 c0NlSgFull).flatten ++ c0NlSgLast ++
  c0NlStageBFin ++ c0NlStageC

def c1NlStart : List CommTag := [CommTag.waitEv 0] ++ List.replicate 8 (CommTag.pop 1)

def c1NlLadderRound : List CommTag :=
  [CommTag.pop 1] ++
  (List.replicate 8 [CommTag.push 0, CommTag.pop 1, CommTag.push 2]).flatten ++
  (List.replicate 8 [CommTag.pop 3, CommTag.push 2, CommTag.push 0]).flatten ++
  List.replicate 8 (CommTag.pop 1) ++
  (List.replicate 8 [CommTag.push 2, CommTag.pop 3]).flatten ++
  List.replicate 4 (CommTag.pop 1) ++ List.replicate 8 (CommTag.pop 3) ++
  List.replicate 4 (CommTag.pop 1)

def c1NlFswSgInit : List CommTag :=
  [CommTag.pop 1] ++ (List.replicate 8 [CommTag.push 0, CommTag.pop 1]).flatten ++
  (List.replicate 8 [CommTag.pop 3, CommTag.push 2]).flatten ++ [CommTag.pop 1]

def c1NlSgFull : List CommTag :=
  [CommTag.push 2, .push 2, .push 0, .push 0, .push 2, .push 2, .push 0, .push 0, .pop 1, .pop 1]

def c1NlSgLast : List CommTag := [CommTag.push 2, .push 2, .push 0, .push 0]

noncomputable def c1NlAll : List CommTag :=
  c1NlStart ++ (List.replicate 255 c1NlLadderRound).flatten ++
  c1NlFswSgInit ++ (List.replicate 19 c1NlSgFull).flatten ++ c1NlSgLast

def c2NlStart : List CommTag := List.replicate 8 (CommTag.pop 2)

def c2NlLadderRound (b : Fin 3) : List CommTag :=
  [CommTag.pop 2] ++ List.replicate 8 (CommTag.push 3) ++ List.replicate 8 (CommTag.pop 2) ++
  List.replicate 8 (CommTag.pop 2) ++ List.replicate 8 (CommTag.pop 2) ++
  List.replicate 8 (CommTag.push 3) ++ [CommTag.setEv b] ++ List.replicate 8 (CommTag.pop 2)

def c2NlFswSgInit : List CommTag :=
  [CommTag.pop 2] ++ List.replicate 8 (CommTag.push 3) ++ List.replicate 8 (CommTag.pop 2) ++
  List.replicate 8 (CommTag.push 0) ++ [CommTag.push 1]

def c2NlSgPairFull : List CommTag := List.replicate 8 (CommTag.pop 2)
def c2NlSgPairLast : List CommTag := List.replicate 6 (CommTag.pop 2)

def c2NlFin : List CommTag :=
  [CommTag.pop 2] ++ List.replicate 8 (CommTag.push 0) ++ List.replicate 8 (CommTag.pop 2) ++
  List.replicate 8 (CommTag.push 2) ++ [CommTag.push 0]

noncomputable def c2NlAll : List CommTag :=
  c2NlStart ++ (List.ofFn fun r : Fin 255 => c2NlLadderRound (ladderEvFin3 r.val)).flatten ++
  c2NlFswSgInit ++ (List.replicate 9 c2NlSgPairFull).flatten ++ c2NlSgPairLast ++ c2NlFin

/-- Helper: `nonLoc` of any event list projected via `evToTag`. -/
noncomputable def evsNonLoc (evs : List (BitVec 32 × CommEvent)) : List CommTag :=
  nonLoc (evs.map fun e => evToTag e.2)

theorem evsNonLoc_append (a b : List (BitVec 32 × CommEvent)) :
    evsNonLoc (a ++ b) = evsNonLoc a ++ evsNonLoc b := by
  simp [evsNonLoc, nonLoc_append]

theorem evsNonLoc_of_allLocal {evs : List (BitVec 32 × CommEvent)} (h : AllLocalEvs evs) :
    evsNonLoc evs = [] := nonLoc_of_allLocalEvs h

theorem evsNonLoc_flatten (bs : List (List (BitVec 32 × CommEvent))) :
    evsNonLoc bs.flatten = (bs.map evsNonLoc).flatten := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [List.flatten_cons, evsNonLoc_append, ih]

private theorem evsNonLoc_c0Loc (pcs : List Nat) : evsNonLoc (c0LocEvs pcs) = [] :=
  evsNonLoc_of_allLocal (allLocal_c0LocEvs pcs)

private theorem evsNonLoc_c1Loc (pcs : List Nat) : evsNonLoc (c1LocEvs pcs) = [] :=
  evsNonLoc_of_allLocal (allLocal_c1LocEvs pcs)

private theorem evsNonLoc_c2Loc (pcs : List Nat) : evsNonLoc (c2LocEvs pcs) = [] :=
  evsNonLoc_of_allLocal (allLocal_c2LocEvs pcs)

private theorem evsNonLoc_feSqrReg (pc redPc : Nat) : evsNonLoc (feSqrRegEvs pc redPc) = [] :=
  evsNonLoc_of_allLocal (allLocal_feSqrRegEvs pc redPc)

private theorem evsNonLoc_c0SgUpdateFgN (n : Nat) : evsNonLoc (c0SgUpdateFgNEvs n) = [] :=
  evsNonLoc_of_allLocal (allLocal_c0SgUpdateFgNEvs n)

private theorem evsNonLoc_c1DivstepsN (k : Nat) : evsNonLoc (c1DivstepsNEvs k) = [] :=
  evsNonLoc_of_allLocal (allLocal_c1DivstepsNEvs k)

private theorem evsNonLoc_p1Loop (pc : Nat) : evsNonLoc (p1LoopEvs pc) = [] :=
  evsNonLoc_of_allLocal (allLocal_p1LoopEvs pc)

private theorem evsNonLoc_p2LoopEpi (pc : Nat) : evsNonLoc (p2LoopEpiEvs pc) = [] :=
  evsNonLoc_of_allLocal (allLocal_p2LoopEpiEvs pc)

private theorem evsNonLoc_reduce512 (pc : Nat) : evsNonLoc (reduce512Evs pc) = [] :=
  evsNonLoc_of_allLocal (allLocal_reduce512Evs pc)

private theorem evsNonLoc_c0StageA : evsNonLoc c0RefStageA = c0NlStageA := by
  unfold c0RefStageA c0StageAEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c0Loc, List.nil_append]
  rfl

private theorem evsNonLoc_c0StageBInit : evsNonLoc c0RefStageBInit = c0NlStageBInit := by
  unfold c0RefStageBInit c0StageBInitEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c0Loc,
    evsNonLoc_of_allLocal (allLocalEvs_flatten_replicate 8 (allLocal_c0LocEvs _)),
    List.append_nil]
  rfl

private theorem evsNonLoc_c0FeET2 (e0 e1 e2 e3 e4 e5 e6 e7 r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 32) :
    evsNonLoc (c0FeET2Evs e0 e1 e2 e3 e4 e5 e6 e7 r0 r1 r2 r3 r4 r5 r6 r7) =
      List.replicate 8 (.push 3) ++ List.replicate 8 (.push 1) := by
  have hStep : ∀ w, evsNonLoc (et2LoopStepEvs w) = [.push 3] := fun w => by
    unfold et2LoopStepEvs
    simp only [evsNonLoc_append, evsNonLoc_c0Loc, List.nil_append, List.append_nil]
    rfl
  have hFold : ∀ pc w, evsNonLoc (et2FoldEvs pc w) = [.push 1] := fun pc w => by
    unfold et2FoldEvs evsNonLoc nonLoc
    rfl
  unfold c0FeET2Evs
  simp only [evsNonLoc_append, evsNonLoc_c0Loc, hStep, hFold, List.nil_append, List.append_nil]
  rfl

private theorem evsNonLoc_c0LadderRound (r : Nat) :
    evsNonLoc (c0RefLadderRound r) = c0NlLadderRound (ladderEvFin3 r) := by
  have hTail : ∀ k, evsNonLoc (c0LadderTailEvs k) = [] := fun k => by
    cases k with
    | zero => exact evsNonLoc_c0Loc _
    | succ k' => cases k' <;> exact evsNonLoc_c0Loc _
  have hBa : ∀ pc z a, evsNonLoc (c0BaLimbEvs pc z a) = [.pop 0, .push 1] := fun _ _ _ => by
    unfold c0BaLimbEvs
    simp only [evsNonLoc_append, evsNonLoc_c0Loc, List.append_nil]
    rfl
  unfold c0RefLadderRound c0LadderRoundEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c0Loc, evsNonLoc_feSqrReg,
    evsNonLoc_of_allLocal allLocal_c0FeSqrEvs, evsNonLoc_of_allLocal allLocal_c0FeMulEvs,
    hTail, hBa, evsNonLoc_c0FeET2, List.nil_append, List.append_nil]
  unfold ladderEvBit ladderWaitObs ladderEvFin3
  split <;> rfl

private theorem evsNonLoc_c0FswSgInit : evsNonLoc c0RefFswSgInit = c0NlFswSgInit := by
  unfold c0RefFswSgInit c0FinalSwapSgInitEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c0Loc,
    evsNonLoc_of_allLocal (allLocalEvs_flatten_replicate 6 (allLocal_c0LocEvs _)),
    List.nil_append, List.append_nil]
  rfl

private theorem evsNonLoc_c0SgFull (rem : Nat) : evsNonLoc (c0RefSgFull rem) = c0NlSgFull := by
  unfold c0RefSgFull c0SgRoundFullEvs
  have hClamp : AllLocalEvs (if rem / 2 + 2 < 8 then c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82,
    0x0e84, 0x0e8a]
      else c0LocEvs [0x0e7a, 0x0e7c, 0x0e80, 0x0e82, 0x0e84, 0x0e88, 0x0e8a]) := by
    split <;> exact allLocal_c0LocEvs _
  simp only [evsNonLoc_append, evsNonLoc_c0Loc, evsNonLoc_of_allLocal allLocal_c0SgLimb0Evs,
    evsNonLoc_c0SgUpdateFgN,
    evsNonLoc_of_allLocal (allLocalEvs_flatten_replicate _ (allLocal_c0LocEvs _)),
    evsNonLoc_of_allLocal hClamp, List.append_nil]
  rfl

private theorem evsNonLoc_c0SgLast : evsNonLoc c0RefSgLast = c0NlSgLast := by
  unfold c0RefSgLast c0SgRoundLastEvs
  simp only [evsNonLoc_append, evsNonLoc_c0Loc, evsNonLoc_c0SgUpdateFgN, List.append_nil]
  rfl

private theorem evsNonLoc_c0StageBFin : evsNonLoc c0RefStageBFin = c0NlStageBFin := by
  unfold c0RefStageBFin c0StageBFinishEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c0Loc, evsNonLoc_of_allLocal allLocal_c0FeMulEvs,
    List.nil_append, List.append_nil]
  rfl

private theorem evsNonLoc_c0StageC : evsNonLoc c0RefStageC = c0NlStageC := rfl

private theorem ofFn_const_eq {α : Type} (n : Nat) (x : α) :
    List.ofFn (fun _ : Fin n => x) = List.replicate n x := by
  apply List.ext_getElem <;> simp

theorem nonLoc_c0Tags : nonLoc c0Tags = c0NlAll := by
  change evsNonLoc c0RefAll = c0NlAll
  unfold c0RefAll c0RefStageB c0NlAll
  simp only [evsNonLoc_append, evsNonLoc_flatten, List.map_ofFn, Function.comp_def,
    evsNonLoc_c0StageA, evsNonLoc_c0StageBInit, evsNonLoc_c0LadderRound,
    evsNonLoc_c0FswSgInit, evsNonLoc_c0SgFull, evsNonLoc_c0SgLast,
    evsNonLoc_c0StageBFin, evsNonLoc_c0StageC, ofFn_const_eq, List.append_assoc]

private theorem evsNonLoc_c1Start : evsNonLoc c1RefStart = c1NlStart := rfl

private theorem evsNonLoc_c1FeMul (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    evsNonLoc (c1FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) = List.replicate 8 (.pop 1) := by
  unfold c1FeMulEvs
  simp only [evsNonLoc_append, evsNonLoc_p1Loop, evsNonLoc_p2LoopEpi, evsNonLoc_reduce512,
    List.append_nil]
  rfl

private theorem evsNonLoc_c1FeMulBfifo (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec
    32) :
    evsNonLoc (c1FeMulBfifoEvs a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7) =
      List.replicate 4 (.pop 1) ++ List.replicate 8 (.pop 3) ++ List.replicate 4 (.pop 1) := by
  have hStep : ∀ pc b, evsNonLoc (p1BfifoStepEvs pc b) = [.pop 3] := fun pc b => by
    unfold p1BfifoStepEvs
    rw [List.cons_append]
    have hRest : AllLocalEvs (([4, 8, 12, 16, 18, 20, 24].map fun o =>
        (BitVec.ofNat 32 (pc + o), CommEvent.local)) ++ wmac3Evs (pc + 28)) :=
      allLocalEvs_append (allLocalEvs_map_local _ _) (allLocal_wmac3Evs _)
    have hEq : (BitVec.ofNat 32 pc, CommEvent.pop 3 b) ::
        (([4, 8, 12, 16, 18, 20, 24].map fun o => (BitVec.ofNat 32 (pc + o), CommEvent.local)) ++
          wmac3Evs (pc + 28)) =
        [(BitVec.ofNat 32 pc, CommEvent.pop 3 b)] ++
        (([4, 8, 12, 16, 18, 20, 24].map fun o => (BitVec.ofNat 32 (pc + o), CommEvent.local)) ++
          wmac3Evs (pc + 28)) := rfl
    rw [hEq, evsNonLoc_append, evsNonLoc_of_allLocal hRest]
    rfl
  have hQuad : ∀ pc x0 x1 x2 x3, evsNonLoc (p1BfifoQuadEvs pc x0 x1 x2 x3) =
      List.replicate 4 (.pop 3) := fun pc _ _ _ _ => by
    unfold p1BfifoQuadEvs
    have hTail : AllLocalEvs [(BitVec.ofNat 32 (pc + 400), .local),
        (BitVec.ofNat 32 (pc + 402), .local), (BitVec.ofNat 32 (pc + 404), .local),
        (BitVec.ofNat 32 (pc + 408), .local)] := by
      intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> rfl
    simp only [evsNonLoc_append, hStep, evsNonLoc_of_allLocal hTail, List.append_nil]
    rfl
  unfold c1FeMulBfifoEvs p1BfifoLoopEvs
  simp only [evsNonLoc_append, hQuad, evsNonLoc_p2LoopEpi, evsNonLoc_reduce512, List.append_nil]
  rfl

private theorem evsNonLoc_c1LadderRound : evsNonLoc c1RefLadderRound = c1NlLadderRound := by
  have hP0x : ∀ pc a b c, evsNonLoc (c1P0xLimbEvs pc a b c) = [.push 0, .pop 1, .push 2] :=
    fun _ _ _ _ => rfl
  have hP0z : ∀ pc a b c, evsNonLoc (c1P0zLimbEvs pc a b c) = [.pop 3, .push 2, .push 0] :=
    fun _ _ _ _ => rfl
  have hDacb : ∀ pc sz a b, evsNonLoc (c1DacbLimbEvs pc sz a b) = [.push 2, .pop 3] :=
    fun _ _ _ _ => rfl
  unfold c1RefLadderRound c1LadderRoundEvs z8
  simp only [evsNonLoc_append, hP0x, hP0z, hDacb, evsNonLoc_c1FeMul, evsNonLoc_c1FeMulBfifo,
    evsNonLoc_of_allLocal allLocal_c1DPhaseEvs, evsNonLoc_c1Loc, evsNonLoc_feSqrReg,
    List.append_nil]
  rfl

private theorem evsNonLoc_c1FswSgInit : evsNonLoc c1RefFswSgInit = c1NlFswSgInit := rfl

private theorem evsNonLoc_c1SgFull : evsNonLoc c1RefSgFull = c1NlSgFull := by
  unfold c1RefSgFull c1SgRoundFullEvs
  simp only [evsNonLoc_append, evsNonLoc_c1Loc, evsNonLoc_c1DivstepsN, List.nil_append]
  rfl

private theorem evsNonLoc_c1SgLast : evsNonLoc c1RefSgLast = c1NlSgLast := by
  unfold c1RefSgLast c1SgRoundLastEvs
  simp only [evsNonLoc_append, evsNonLoc_c1Loc, evsNonLoc_c1DivstepsN,
    List.nil_append, List.append_nil]
  rfl

theorem nonLoc_c1Tags : nonLoc c1Tags = c1NlAll := by
  change evsNonLoc c1RefAll = c1NlAll
  unfold c1RefAll c1NlAll
  simp only [evsNonLoc_append, evsNonLoc_flatten, List.map_replicate,
    evsNonLoc_c1Start, evsNonLoc_c1LadderRound, evsNonLoc_c1FswSgInit,
    evsNonLoc_c1SgFull, evsNonLoc_c1SgLast, List.append_assoc]

private theorem evsNonLoc_c2Start : evsNonLoc c2RefStart = c2NlStart := by
  unfold c2RefStart c2StartToLoopEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c2Loc, List.nil_append, List.append_nil]
  rfl

private theorem evsNonLoc_c2FeMul (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    evsNonLoc (c2FeMulEvs a0 a1 a2 a3 a4 a5 a6 a7) = List.replicate 8 (.pop 2) := by
  unfold c2FeMulEvs
  simp only [evsNonLoc_append, evsNonLoc_p1Loop, evsNonLoc_p2LoopEpi, evsNonLoc_reduce512,
    List.append_nil]
  rfl

private theorem evsNonLoc_c2LadderRound (r : Nat) :
    evsNonLoc (c2RefLadderRound r) = c2NlLadderRound (ladderEvFin3 r) := by
  have hC : ∀ pc z, evsNonLoc (c2CLimbEvs pc z) = [.pop 2] := fun _ _ => by
    unfold c2CLimbEvs
    simp only [evsNonLoc_append, evsNonLoc_c2Loc, List.append_nil]
    rfl
  have hDa : ∀ pc d, evsNonLoc (c2DaCbLimbEvs pc d) = [.pop 2] := fun _ _ => by
    unfold c2DaCbLimbEvs
    simp only [evsNonLoc_append, evsNonLoc_c2Loc, List.append_nil]
    rfl
  unfold c2RefLadderRound c2LadderRoundEvs z8
  simp only [evsNonLoc_append, hC, hDa, evsNonLoc_c2FeMul, evsNonLoc_c2Loc, evsNonLoc_feSqrReg,
    evsNonLoc_of_allLocal allLocal_c2FeMulMemEvs, List.append_nil]
  unfold ladderEvBit ladderEvFin3
  split <;> rfl

private theorem evsNonLoc_c2FswSgInit : evsNonLoc c2RefFswSgInit = c2NlFswSgInit := by
  unfold c2RefFswSgInit c2FinalSwapFreezeEvs z8
  simp only [evsNonLoc_append, evsNonLoc_of_allLocal allLocal_c2FeFreezeEvs,
    evsNonLoc_of_allLocal allLocal_c2SgInitEvs, List.append_nil]
  rfl

private theorem evsNonLoc_c2SgPairFull : evsNonLoc c2RefSgPairFull = c2NlSgPairFull := by
  unfold c2RefSgPairFull c2SgPairFullEvs
  simp only [evsNonLoc_append, evsNonLoc_c2Loc, evsNonLoc_of_allLocal allLocal_c2SgUpdateDeEvs,
    List.append_nil]
  rfl

private theorem evsNonLoc_c2SgPairLast : evsNonLoc c2RefSgPairLast = c2NlSgPairLast := by
  unfold c2RefSgPairLast c2SgPairLastEvs
  simp only [evsNonLoc_append, evsNonLoc_c2Loc, evsNonLoc_of_allLocal allLocal_c2SgUpdateDeEvs,
    List.append_nil]
  rfl

private theorem evsNonLoc_c2Fin : evsNonLoc c2RefFin = c2NlFin := by
  unfold c2RefFin c2FinishOutEvs z8
  simp only [evsNonLoc_append, evsNonLoc_c2Loc, evsNonLoc_of_allLocal allLocal_c2FeFreezeEvs,
    evsNonLoc_of_allLocal (allLocalEvs_flatten_replicate 8 (allLocal_c2LocEvs _)),
    List.nil_append, List.append_nil]
  rfl

theorem nonLoc_c2Tags : nonLoc c2Tags = c2NlAll := by
  change evsNonLoc c2RefAll = c2NlAll
  unfold c2RefAll c2NlAll
  simp only [evsNonLoc_append, evsNonLoc_flatten, List.map_ofFn, Function.comp_def,
    List.map_replicate, evsNonLoc_c2Start, evsNonLoc_c2LadderRound, evsNonLoc_c2FswSgInit,
    evsNonLoc_c2SgPairFull, evsNonLoc_c2SgPairLast, evsNonLoc_c2Fin, List.append_assoc]

/-! ## 5. Exact Non-Local Count & Indexing Formulas (`c0NlAll`, `c1NlAll`, `c2NlAll`) -/

private theorem sum_replicate_nat (n c : Nat) : (List.replicate n c).sum = n * c := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_const_ofFn (n c : Nat) : (List.ofFn fun _ : Fin n => c).sum = n * c := by
  rw [ofFn_const_eq, sum_replicate_nat]

private theorem flatten_ofFn_length {α : Type} {n L : Nat} (f : Nat → List α)
    (hlen : ∀ i < n, (f i).length = L) :
    (List.ofFn fun i : Fin n => f i.val).flatten.length = n * L := by
  rw [List.length_flatten, List.map_ofFn]
  have hEq : (List.ofFn (List.length ∘ fun i : Fin n => f i.val)) = List.ofFn fun _ : Fin n => L :=
    by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, Function.comp_def]
      exact hlen j (by simp at hj1; exact hj1)
  rw [hEq, sum_const_ofFn]

private theorem flatten_ofFn_take_count {α : Type} [BEq α] [LawfulBEq α]
    {n L : Nat} (hL : 0 < L) (f : Nat → List α) (hlen : ∀ i < n, (f i).length = L)
    (x : α) (k : Nat) (hk : k ≤ n * L) :
    ((List.ofFn fun i : Fin n => f i.val).flatten.take k).count x =
      (List.ofFn fun i : Fin (k / L) => (f i.val).count x).sum +
        if k / L < n then ((f (k / L)).take (k % L)).count x else 0 := by
  have hTotLen : (List.ofFn fun i : Fin n => f i.val).flatten.length = n * L :=
    flatten_ofFn_length f hlen
  by_cases hEnd : k = n * L
  · subst hEnd
    have hdiv : n * L / L = n := Nat.mul_div_cancel n hL
    have hmod : n * L % L = 0 := Nat.mul_mod_left n L
    rw [List.take_of_length_le (Nat.le_of_eq hTotLen), count_flatten, List.map_ofFn, hdiv, hmod]
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]
    rfl
  · have hlt : k < (List.ofFn fun i : Fin n => f i.val).flatten.length := by omega
    obtain ⟨idx, hidx, q, hq, hkEq, _, hCnt⟩ := flatten_take_decomp _ k hlt
    simp only [List.length_ofFn] at hidx
    simp only [List.getElem_ofFn] at hq
    have hqLt : q < L := by rwa [hlen idx hidx] at hq
    have hTakeLen : ((List.ofFn fun i : Fin n => f i.val).take idx).flatten.length = idx * L := by
      have hT : (List.ofFn fun i : Fin n => f i.val).take idx =
          List.ofFn fun i : Fin idx => f i.val := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2; simp
      rw [hT]; exact flatten_ofFn_length f (fun i hi => hlen i (by omega))
    rw [hTakeLen] at hkEq
    have hdiv : k / L = idx := by
      rw [hkEq, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hqLt, Nat.zero_add]
    have hmod : k % L = q := by
      rw [hkEq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqLt]
    rw [hCnt x, hdiv, hmod]
    simp only [List.getElem_ofFn, hidx, ↓reduceIte]
    congr 1
    have hT : (List.ofFn fun i : Fin n => f i.val).take idx =
        List.ofFn fun i : Fin idx => f i.val := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2; simp
    rw [hT, List.map_ofFn]
    rfl

private theorem flatten_ofFn_getElem {α : Type} [BEq α] [LawfulBEq α]
    {n L : Nat} (hL : 0 < L) (f : Nat → List α) (hlen : ∀ i < n, (f i).length = L)
    (k : Nat) (hk : k < (List.ofFn fun i : Fin n => f i.val).flatten.length) :
    (List.ofFn fun i : Fin n => f i.val).flatten[k]'hk =
      (f (k / L))[k % L]'(by
        have hTot := flatten_ofFn_length f hlen
        have hdiv : k / L < n := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
        rw [hlen (k / L) hdiv]; exact Nat.mod_lt k hL) := by
  obtain ⟨idx, hidx, q, hq, hkEq, hGet, _⟩ := flatten_take_decomp _ k hk
  simp only [List.length_ofFn] at hidx
  simp only [List.getElem_ofFn] at hq hGet
  have hqLt : q < L := by rwa [hlen idx hidx] at hq
  have hTakeLen : ((List.ofFn fun i : Fin n => f i.val).take idx).flatten.length = idx * L := by
    have hT : (List.ofFn fun i : Fin n => f i.val).take idx =
        List.ofFn fun i : Fin idx => f i.val := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2; simp
    rw [hT]; exact flatten_ofFn_length f (fun i hi => hlen i (by omega))
  rw [hTakeLen] at hkEq
  have hdiv : k / L = idx := by
    rw [hkEq, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hqLt, Nat.zero_add]
  have hmod : k % L = q := by
    rw [hkEq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqLt]
  rw [hGet]
  simp only [hdiv, hmod]

private theorem flatten_replicate_length {α : Type} (n : Nat) (l : List α) :
    (List.replicate n l).flatten.length = n * l.length := by
  rw [← ofFn_const_eq]; exact flatten_ofFn_length (fun _ => l) (fun _ _ => rfl)

private theorem flatten_replicate_take_count {α : Type} [BEq α] [LawfulBEq α]
    (n : Nat) (l : List α) (hL : 0 < l.length) (x : α) (k : Nat) (hk : k ≤ n * l.length) :
    ((List.replicate n l).flatten.take k).count x =
      (k / l.length) * l.count x + if k / l.length < n then (l.take (k % l.length)).count x else
        0 := by
  rw [← ofFn_const_eq, flatten_ofFn_take_count hL (fun _ => l) (fun _ _ => rfl) x k hk,
    sum_const_ofFn]

private theorem flatten_replicate_getElem {α : Type} [BEq α] [LawfulBEq α]
    (n : Nat) (l : List α) (hL : 0 < l.length) (k : Nat)
    (hk : k < (List.replicate n l).flatten.length) :
    (List.replicate n l).flatten[k]'hk = l[k % l.length]'(Nat.mod_lt k hL) := by
  have hk' : k < (List.ofFn fun _ : Fin n => l).flatten.length := by rwa [ofFn_const_eq]
  have h := flatten_ofFn_getElem hL (fun _ => l) (fun _ _ => rfl) k hk'
  simpa only [ofFn_const_eq] using h

private theorem ofFn_succ_last {α : Type} (k : Nat) (f : Nat → α) :
    (List.ofFn fun i : Fin (k + 1) => f i.val) =
      (List.ofFn fun i : Fin k => f i.val) ++ [f k] := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj : j < k + 1 := by simpa using hj1
    rw [List.getElem_ofFn]
    by_cases h : j < k
    · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    · have hjk : j = k := by omega
      subst hjk
      rw [List.getElem_append_right (by simp)]
      simp

private theorem sum_even_ind (m : Nat) :
    (List.ofFn fun i : Fin m => if i.val % 2 = 0 then 1 else 0).sum = (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [ofFn_succ_last k (fun n => if n % 2 = 0 then 1 else 0),
      List.sum_append, List.sum_singleton, ih]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

private theorem sum_odd_ind (m : Nat) :
    (List.ofFn fun i : Fin m => if i.val % 2 = 0 then 0 else 1).sum = m / 2 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [ofFn_succ_last k (fun n => if n % 2 = 0 then 0 else 1),
      List.sum_append, List.sum_singleton, ih]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

/-! ### Exact lengths and block-level counts for `c0NlAll`, `c1NlAll`, `c2NlAll` -/

theorem c0NlStageA_len : c0NlStageA.length = 17 := by
  unfold c0NlStageA; rw [List.length_append, flatten_replicate_length]; rfl
theorem c0NlStageBInit_len : c0NlStageBInit.length = 17 := by
  unfold c0NlStageBInit; rw [List.length_append, flatten_replicate_length]; rfl
theorem c0NlLadderRound_len (b : Fin 3) : (c0NlLadderRound b).length = 60 := by
  unfold c0NlLadderRound
  simp only [List.length_append, flatten_replicate_length, List.length_replicate,
    List.length_cons, List.length_nil]
theorem c0NlFswSgInit_len : c0NlFswSgInit.length = 26 := by
  unfold c0NlFswSgInit
  simp only [List.length_append, flatten_replicate_length, List.length_replicate,
    List.length_cons, List.length_nil]
theorem c0NlSgFull_len : c0NlSgFull.length = 6 := rfl
theorem c0NlSgLast_len : c0NlSgLast.length = 3 := rfl
theorem c0NlStageBFin_len : c0NlStageBFin.length = 17 := by
  unfold c0NlStageBFin
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
theorem c0NlStageC_len : c0NlStageC.length = 3 := rfl

theorem c0NlAll_len : c0NlAll.length = 15497 := by
  unfold c0NlAll
  have hL := flatten_ofFn_length (n := 255) (fun r => c0NlLadderRound (ladderEvFin3 r))
    (fun _ _ => c0NlLadderRound_len _)
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_append,
    c0NlStageA_len, c0NlStageBInit_len, hL, c0NlFswSgInit_len,
    flatten_replicate_length, c0NlSgFull_len, c0NlSgLast_len, c0NlStageBFin_len, c0NlStageC_len]

theorem c1NlStart_len : c1NlStart.length = 9 := by
  unfold c1NlStart
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
theorem c1NlLadderRound_len : c1NlLadderRound.length = 89 := by
  unfold c1NlLadderRound
  simp only [List.length_append, flatten_replicate_length, List.length_replicate,
    List.length_cons, List.length_nil]
theorem c1NlFswSgInit_len : c1NlFswSgInit.length = 34 := by
  unfold c1NlFswSgInit
  simp only [List.length_append, flatten_replicate_length, List.length_cons, List.length_nil]
theorem c1NlSgFull_len : c1NlSgFull.length = 10 := rfl
theorem c1NlSgLast_len : c1NlSgLast.length = 4 := rfl

theorem c1NlAll_len : c1NlAll.length = 22932 := by
  unfold c1NlAll
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    c1NlStart_len, flatten_replicate_length, c1NlLadderRound_len, c1NlFswSgInit_len,
    flatten_replicate_length, c1NlSgFull_len, c1NlSgLast_len]

theorem c2NlStart_len : c2NlStart.length = 8 := by unfold c2NlStart; simp
theorem c2NlLadderRound_len (b : Fin 3) : (c2NlLadderRound b).length = 50 := by
  unfold c2NlLadderRound
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
theorem c2NlFswSgInit_len : c2NlFswSgInit.length = 26 := by
  unfold c2NlFswSgInit
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
theorem c2NlSgPairFull_len : c2NlSgPairFull.length = 8 := by unfold c2NlSgPairFull; simp
theorem c2NlSgPairLast_len : c2NlSgPairLast.length = 6 := by unfold c2NlSgPairLast; simp
theorem c2NlFin_len : c2NlFin.length = 26 := by
  unfold c2NlFin
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]

theorem c2NlAll_len : c2NlAll.length = 12888 := by
  unfold c2NlAll
  have hL := flatten_ofFn_length (n := 255) (fun r => c2NlLadderRound (ladderEvFin3 r))
    (fun _ _ => c2NlLadderRound_len _)
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append, c2NlStart_len, hL, c2NlFswSgInit_len,
    flatten_replicate_length, c2NlSgPairFull_len, c2NlSgPairLast_len, c2NlFin_len]

/-- Closed-form exact count of tag `x` in `c0NlAll.take k` (`k ≤ 15497`). -/
def c0NlCnt (x : CommTag) (k : Nat) : Nat :=
  if k ≤ 17 then (c0NlStageA.take k).count x
  else c0NlStageA.count x +
    if k ≤ 34 then (c0NlStageBInit.take (k - 17)).count x
    else c0NlStageBInit.count x +
      if k ≤ 15334 then
        let r := (k - 34) / 60
        let q := (k - 34) % 60
        (match x with
         | .push 1 => 25 * r | .push 2 => 9 * r | .push 3 => 8 * r | .pop 0 => 16 * r
         | .clrEv 1 => (r + 1) / 2 | .clrEv 2 => r / 2
         | .waitEv 1 => (r + 1) / 2 | .waitEv 2 => r / 2 | _ => 0) +
        if r < 255 then ((c0NlLadderRound (ladderEvFin3 r)).take q).count x else 0
      else
        (match x with
         | .push 1 => 25 * 255 | .push 2 => 9 * 255 | .push 3 => 8 * 255 | .pop 0 => 16 * 255
         | .clrEv 1 => 128 | .clrEv 2 => 127 | .waitEv 1 => 128 | .waitEv 2 => 127 | _ => 0) +
        if k ≤ 15360 then (c0NlFswSgInit.take (k - 15334)).count x
        else c0NlFswSgInit.count x +
          if k ≤ 15474 then
            let s := (k - 15360) / 6
            let q := (k - 15360) % 6
            s * c0NlSgFull.count x + if s < 19 then (c0NlSgFull.take q).count x else 0
          else 19 * c0NlSgFull.count x +
            if k ≤ 15477 then (c0NlSgLast.take (k - 15474)).count x
            else c0NlSgLast.count x +
              if k ≤ 15494 then (c0NlStageBFin.take (k - 15477)).count x
              else c0NlStageBFin.count x + (c0NlStageC.take (k - 15494)).count x

/-- Closed-form exact count of tag `x` in `c1NlAll.take k` (`k ≤ 22932`). -/
def c1NlCnt (x : CommTag) (k : Nat) : Nat :=
  if k ≤ 9 then (c1NlStart.take k).count x
  else c1NlStart.count x +
    if k ≤ 22704 then
      let r := (k - 9) / 89
      let q := (k - 9) % 89
      r * c1NlLadderRound.count x + if r < 255 then (c1NlLadderRound.take q).count x else 0
    else 255 * c1NlLadderRound.count x +
      if k ≤ 22738 then (c1NlFswSgInit.take (k - 22704)).count x
      else c1NlFswSgInit.count x +
        if k ≤ 22928 then
          let s := (k - 22738) / 10
          let q := (k - 22738) % 10
          s * c1NlSgFull.count x + if s < 19 then (c1NlSgFull.take q).count x else 0
        else 19 * c1NlSgFull.count x + (c1NlSgLast.take (k - 22928)).count x

/-- Closed-form exact count of tag `x` in `c2NlAll.take k` (`k ≤ 12888`). -/
def c2NlCnt (x : CommTag) (k : Nat) : Nat :=
  if k ≤ 8 then (c2NlStart.take k).count x
  else c2NlStart.count x +
    if k ≤ 12758 then
      let r := (k - 8) / 50
      let q := (k - 8) % 50
      (match x with
       | .push 3 => 16 * r | .pop 2 => 33 * r | .setEv 1 => (r + 1) / 2 | .setEv 2 => r / 2
       | _ => 0) +
      if r < 255 then ((c2NlLadderRound (ladderEvFin3 r)).take q).count x else 0
    else
      (match x with
       | .push 3 => 16 * 255 | .pop 2 => 33 * 255 | .setEv 1 => 128 | .setEv 2 => 127
       | _ => 0) +
      if k ≤ 12784 then (c2NlFswSgInit.take (k - 12758)).count x
      else c2NlFswSgInit.count x +
        if k ≤ 12856 then
          let p := (k - 12784) / 8
          let q := (k - 12784) % 8
          p * c2NlSgPairFull.count x + if p < 9 then (c2NlSgPairFull.take q).count x else 0
        else 9 * c2NlSgPairFull.count x +
          if k ≤ 12862 then (c2NlSgPairLast.take (k - 12856)).count x
          else c2NlSgPairLast.count x + (c2NlFin.take (k - 12862)).count x

private theorem count_c0NlLadderRound (b : Fin 3) (hb : b = 1 ∨ b = 2) (t : CommTag) :
    (c0NlLadderRound b).count t =
      match t with
      | .push 1 => 25 | .push 2 => 9 | .push 3 => 8 | .pop 0 => 16
      | .clrEv b' => if b' = b then 1 else 0
      | .waitEv b' => if b' = b then 1 else 0
      | _ => 0 := by
  have hRep : ∀ (n : Nat) (l : List CommTag), (List.replicate n l).flatten.count t = n *
    l.count t :=
    fun n l => by rw [count_flatten, List.map_replicate, sum_replicate_nat]
  unfold c0NlLadderRound
  simp only [List.count_append, hRep, List.count_replicate, List.count_cons, List.count_nil]
  rcases hb with rfl | rfl <;> (
    cases t with
    | «local» | readClk | halt => simp
    | push f =>
      rcases f with ⟨v, hv⟩
      match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | pop f =>
      rcases f with ⟨v, hv⟩
      match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | setEv x =>
      rcases x with ⟨v, hv⟩
      match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | clrEv x =>
      rcases x with ⟨v, hv⟩
      match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | waitEv x =>
      rcases x with ⟨v, hv⟩
      match v with | 0 | 1 | 2 => simp | _ + 3 => omega)

private theorem c0NlLadderRound_sum (m : Nat) (x : CommTag) :
    (List.ofFn fun i : Fin m => (c0NlLadderRound (ladderEvFin3 i.val)).count x).sum =
      match x with
      | .push 1 => 25 * m | .push 2 => 9 * m | .push 3 => 8 * m | .pop 0 => 16 * m
      | .clrEv 1 => (m + 1) / 2 | .clrEv 2 => m / 2
      | .waitEv 1 => (m + 1) / 2 | .waitEv 2 => m / 2 | _ => 0 := by
  have hStep : ∀ i : Nat, (c0NlLadderRound (ladderEvFin3 i)).count x =
      match x with
      | .push 1 => 25 | .push 2 => 9 | .push 3 => 8 | .pop 0 => 16
      | .clrEv 1 => if i % 2 = 0 then 1 else 0
      | .clrEv 2 => if i % 2 = 0 then 0 else 1
      | .waitEv 1 => if i % 2 = 0 then 1 else 0
      | .waitEv 2 => if i % 2 = 0 then 0 else 1
      | _ => 0 := fun i => by
    unfold ladderEvFin3; split
    · rw [count_c0NlLadderRound 1 (Or.inl rfl)]
      cases x with
      | push f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | pop f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | clrEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      | waitEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      | _ => rfl
    · rw [count_c0NlLadderRound 2 (Or.inr rfl)]
      cases x with
      | push f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | pop f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | clrEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      | waitEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      | _ => rfl
  simp only [hStep]
  cases x with
  | «local» | readClk | halt => simp [sum_const_ofFn]
  | push f =>
    rcases f with ⟨v, hv⟩
    match v with
    | 0 => simp [sum_const_ofFn]
    | 1 | 2 | 3 => simp [sum_const_ofFn, Nat.mul_comm]
    | _ + 4 => omega
  | pop f =>
    rcases f with ⟨v, hv⟩
    match v with
    | 0 => simp [sum_const_ofFn, Nat.mul_comm]
    | 1 | 2 | 3 => simp [sum_const_ofFn]
    | _ + 4 => omega
  | setEv b => simp [sum_const_ofFn]
  | clrEv b =>
    rcases b with ⟨v, hv⟩
    match v with
    | 0 => simp [sum_const_ofFn]
    | 1 => exact sum_even_ind m
    | 2 => exact sum_odd_ind m
    | _ + 3 => omega
  | waitEv b =>
    rcases b with ⟨v, hv⟩
    match v with
    | 0 => simp [sum_const_ofFn]
    | 1 => exact sum_even_ind m
    | 2 => exact sum_odd_ind m
    | _ + 3 => omega

private theorem count_c2NlLadderRound (b : Fin 3) (hb : b = 1 ∨ b = 2) (t : CommTag) :
    (c2NlLadderRound b).count t =
      match t with
      | .push 3 => 16 | .pop 2 => 33
      | .setEv b' => if b' = b then 1 else 0
      | _ => 0 := by
  unfold c2NlLadderRound
  simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil]
  rcases hb with rfl | rfl <;> (
    cases t with
    | «local» | readClk | halt => simp
    | push f =>
      rcases f with ⟨v, hv⟩
      match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | pop f =>
      rcases f with ⟨v, hv⟩
      match v with | 0 | 1 | 2 | 3 => simp | _ + 4 => omega
    | setEv x =>
      rcases x with ⟨v, hv⟩
      match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | clrEv x =>
      rcases x with ⟨v, hv⟩
      match v with | 0 | 1 | 2 => simp | _ + 3 => omega
    | waitEv x =>
      rcases x with ⟨v, hv⟩
      match v with | 0 | 1 | 2 => simp | _ + 3 => omega)

private theorem c2NlLadderRound_sum (m : Nat) (x : CommTag) :
    (List.ofFn fun i : Fin m => (c2NlLadderRound (ladderEvFin3 i.val)).count x).sum =
      match x with
      | .push 3 => 16 * m | .pop 2 => 33 * m
      | .setEv 1 => (m + 1) / 2 | .setEv 2 => m / 2 | _ => 0 := by
  have hStep : ∀ i : Nat, (c2NlLadderRound (ladderEvFin3 i)).count x =
      match x with
      | .push 3 => 16 | .pop 2 => 33
      | .setEv 1 => if i % 2 = 0 then 1 else 0
      | .setEv 2 => if i % 2 = 0 then 0 else 1
      | _ => 0 := fun i => by
    unfold ladderEvFin3; split
    · rw [count_c2NlLadderRound 1 (Or.inl rfl)]
      cases x with
      | push f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | pop f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | setEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      | _ => rfl
    · rw [count_c2NlLadderRound 2 (Or.inr rfl)]
      cases x with
      | push f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | pop f => rcases f with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
      | setEv b => rcases b with ⟨v, hv⟩; match v with | 0 | 1 | 2 => rfl | _ + 3 => omega
      | _ => rfl
  simp only [hStep]
  cases x with
  | «local» | readClk | halt => simp [sum_const_ofFn]
  | push f =>
    rcases f with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 => simp [sum_const_ofFn]
    | 3 => simp [sum_const_ofFn, Nat.mul_comm]
    | _ + 4 => omega
  | pop f =>
    rcases f with ⟨v, hv⟩
    match v with
    | 0 | 1 | 3 => simp [sum_const_ofFn]
    | 2 => simp [sum_const_ofFn, Nat.mul_comm]
    | _ + 4 => omega
  | setEv b =>
    rcases b with ⟨v, hv⟩
    match v with
    | 0 => simp [sum_const_ofFn]
    | 1 => exact sum_even_ind m
    | 2 => exact sum_odd_ind m
    | _ + 3 => omega
  | clrEv b => simp [sum_const_ofFn]
  | waitEv b => simp [sum_const_ofFn]

theorem c0NlAll_take_count (x : CommTag) (k : Nat) (hk : k ≤ 15497) :
    (c0NlAll.take k).count x = c0NlCnt x k := by
  unfold c0NlAll c0NlCnt
  simp only [List.append_assoc]
  by_cases h1 : k ≤ 17
  · simp only [h1, ↓reduceIte]
    exact count_take_append_left _ _ x (by rw [c0NlStageA_len]; omega)
  · simp only [h1, ↓reduceIte]
    rw [count_take_append_right _ _ x (by rw [c0NlStageA_len]; omega), c0NlStageA_len]
    apply congrArg (c0NlStageA.count x + ·)
    by_cases h2 : k ≤ 34
    · simp only [h2, ↓reduceIte]
      exact count_take_append_left _ _ x (by rw [c0NlStageBInit_len]; omega)
    · simp only [h2, ↓reduceIte]
      rw [count_take_append_right _ _ x (by rw [c0NlStageBInit_len]; omega),
        c0NlStageBInit_len, show k - 17 - 17 = k - 34 by omega]
      apply congrArg (c0NlStageBInit.count x + ·)
      have hLlen : (List.ofFn fun r : Fin 255 =>
        c0NlLadderRound (ladderEvFin3 r.val)).flatten.length =
          255 * 60 :=
        flatten_ofFn_length (fun r => c0NlLadderRound (ladderEvFin3 r)) (fun _ _ =>
          c0NlLadderRound_len _)
      by_cases h3 : k ≤ 15334
      · simp only [h3, ↓reduceIte]
        rw [count_take_append_left _ _ x (by rw [hLlen]; omega),
          flatten_ofFn_take_count (by decide : 0 < 60) (fun r => c0NlLadderRound (ladderEvFin3 r))
            (fun _ _ => c0NlLadderRound_len _) x _ (by omega),
          c0NlLadderRound_sum]
        rfl
      · simp only [h3, ↓reduceIte]
        rw [count_take_append_right _ _ x (by rw [hLlen]; omega), hLlen,
          count_flatten, List.map_ofFn, show k - 34 - 255 * 60 = k - 15334 by omega]
        have hTot : (List.ofFn (List.count x ∘ fun i : Fin 255 =>
            c0NlLadderRound (ladderEvFin3 i.val))).sum =
            match x with
            | .push 1 => 25 * 255 | .push 2 => 9 * 255 | .push 3 => 8 * 255 | .pop 0 => 16 * 255
            | .clrEv 1 => 128 | .clrEv 2 => 127 | .waitEv 1 => 128 | .waitEv 2 => 127 | _ => 0 :=
          c0NlLadderRound_sum 255 x
        rw [hTot]; apply congrArg (_ + ·)
        by_cases h4 : k ≤ 15360
        · simp only [h4, ↓reduceIte]
          exact count_take_append_left _ _ x (by rw [c0NlFswSgInit_len]; omega)
        · simp only [h4, ↓reduceIte]
          rw [count_take_append_right _ _ x (by rw [c0NlFswSgInit_len]; omega),
            c0NlFswSgInit_len, show k - 15334 - 26 = k - 15360 by omega]
          apply congrArg (c0NlFswSgInit.count x + ·)
          have hSlen : (List.replicate 19 c0NlSgFull).flatten.length = 19 * 6 :=
            flatten_replicate_length 19 c0NlSgFull
          by_cases h5 : k ≤ 15474
          · simp only [h5, ↓reduceIte]
            rw [count_take_append_left _ _ x (by rw [hSlen]; omega),
              flatten_replicate_take_count 19 c0NlSgFull (by decide) x _
                (by rw [c0NlSgFull_len]; omega), c0NlSgFull_len]
          · simp only [h5, ↓reduceIte]
            rw [count_take_append_right _ _ x (by rw [hSlen]; omega), hSlen,
              count_flatten, List.map_replicate, sum_replicate_nat,
              show k - 15360 - 19 * 6 = k - 15474 by omega]
            apply congrArg (19 * c0NlSgFull.count x + ·)
            by_cases h6 : k ≤ 15477
            · simp only [h6, ↓reduceIte]
              exact count_take_append_left _ _ x (by rw [c0NlSgLast_len]; omega)
            · simp only [h6, ↓reduceIte]
              rw [count_take_append_right _ _ x (by rw [c0NlSgLast_len]; omega),
                c0NlSgLast_len, show k - 15474 - 3 = k - 15477 by omega]
              apply congrArg (c0NlSgLast.count x + ·)
              by_cases h7 : k ≤ 15494
              · simp only [h7, ↓reduceIte]
                exact count_take_append_left _ _ x (by rw [c0NlStageBFin_len]; omega)
              · simp only [h7, ↓reduceIte]
                rw [count_take_append_right _ _ x (by rw [c0NlStageBFin_len]; omega),
                  c0NlStageBFin_len, show k - 15477 - 17 = k - 15494 by omega]

theorem c1NlAll_take_count (x : CommTag) (k : Nat) (hk : k ≤ 22932) :
    (c1NlAll.take k).count x = c1NlCnt x k := by
  unfold c1NlAll c1NlCnt
  simp only [List.append_assoc]
  by_cases h1 : k ≤ 9
  · simp only [h1, ↓reduceIte]
    exact count_take_append_left _ _ x (by rw [c1NlStart_len]; omega)
  · simp only [h1, ↓reduceIte]
    rw [count_take_append_right _ _ x (by rw [c1NlStart_len]; omega), c1NlStart_len]
    apply congrArg (c1NlStart.count x + ·)
    have hLlen : (List.replicate 255 c1NlLadderRound).flatten.length = 255 * 89 := by
      rw [flatten_replicate_length, c1NlLadderRound_len]
    by_cases h2 : k ≤ 22704
    · simp only [h2, ↓reduceIte]
      rw [count_take_append_left _ _ x (by rw [hLlen]; omega),
        flatten_replicate_take_count 255 c1NlLadderRound (by rw [c1NlLadderRound_len]; decide) x _
          (by rw [c1NlLadderRound_len]; omega), c1NlLadderRound_len]
    · simp only [h2, ↓reduceIte]
      rw [count_take_append_right _ _ x (by rw [hLlen]; omega), hLlen,
        count_flatten, List.map_replicate, sum_replicate_nat,
        show k - 9 - 255 * 89 = k - 22704 by omega]
      apply congrArg (255 * c1NlLadderRound.count x + ·)
      by_cases h3 : k ≤ 22738
      · simp only [h3, ↓reduceIte]
        exact count_take_append_left _ _ x (by rw [c1NlFswSgInit_len]; omega)
      · simp only [h3, ↓reduceIte]
        rw [count_take_append_right _ _ x (by rw [c1NlFswSgInit_len]; omega),
          c1NlFswSgInit_len, show k - 22704 - 34 = k - 22738 by omega]
        apply congrArg (c1NlFswSgInit.count x + ·)
        have hSlen : (List.replicate 19 c1NlSgFull).flatten.length = 19 * 10 :=
          flatten_replicate_length 19 c1NlSgFull
        by_cases h4 : k ≤ 22928
        · simp only [h4, ↓reduceIte]
          rw [count_take_append_left _ _ x (by rw [hSlen]; omega),
            flatten_replicate_take_count 19 c1NlSgFull (by decide) x _
              (by rw [c1NlSgFull_len]; omega), c1NlSgFull_len]
        · simp only [h4, ↓reduceIte]
          rw [count_take_append_right _ _ x (by rw [hSlen]; omega), hSlen,
            count_flatten, List.map_replicate, sum_replicate_nat,
            show k - 22738 - 19 * 10 = k - 22928 by omega]

theorem c2NlAll_take_count (x : CommTag) (k : Nat) (hk : k ≤ 12888) :
    (c2NlAll.take k).count x = c2NlCnt x k := by
  unfold c2NlAll c2NlCnt
  simp only [List.append_assoc]
  by_cases h1 : k ≤ 8
  · simp only [h1, ↓reduceIte]
    exact count_take_append_left _ _ x (by rw [c2NlStart_len]; omega)
  · simp only [h1, ↓reduceIte]
    rw [count_take_append_right _ _ x (by rw [c2NlStart_len]; omega), c2NlStart_len]
    apply congrArg (c2NlStart.count x + ·)
    have hLlen : (List.ofFn fun r : Fin 255 =>
      c2NlLadderRound (ladderEvFin3 r.val)).flatten.length =
        255 * 50 :=
      flatten_ofFn_length (fun r => c2NlLadderRound (ladderEvFin3 r)) (fun _ _ =>
        c2NlLadderRound_len _)
    by_cases h2 : k ≤ 12758
    · simp only [h2, ↓reduceIte]
      rw [count_take_append_left _ _ x (by rw [hLlen]; omega),
        flatten_ofFn_take_count (by decide : 0 < 50) (fun r => c2NlLadderRound (ladderEvFin3 r))
          (fun _ _ => c2NlLadderRound_len _) x _ (by omega),
        c2NlLadderRound_sum]
      rfl
    · simp only [h2, ↓reduceIte]
      rw [count_take_append_right _ _ x (by rw [hLlen]; omega), hLlen,
        count_flatten, List.map_ofFn, show k - 8 - 255 * 50 = k - 12758 by omega]
      have hTot : (List.ofFn (List.count x ∘ fun i : Fin 255 =>
          c2NlLadderRound (ladderEvFin3 i.val))).sum =
          match x with
          | .push 3 => 16 * 255 | .pop 2 => 33 * 255 | .setEv 1 => 128 | .setEv 2 => 127 | _ => 0 :=
        c2NlLadderRound_sum 255 x
      rw [hTot]; apply congrArg (_ + ·)
      by_cases h3 : k ≤ 12784
      · simp only [h3, ↓reduceIte]
        exact count_take_append_left _ _ x (by rw [c2NlFswSgInit_len]; omega)
      · simp only [h3, ↓reduceIte]
        rw [count_take_append_right _ _ x (by rw [c2NlFswSgInit_len]; omega),
          c2NlFswSgInit_len, show k - 12758 - 26 = k - 12784 by omega]
        apply congrArg (c2NlFswSgInit.count x + ·)
        have hSlen : (List.replicate 9 c2NlSgPairFull).flatten.length = 9 * 8 :=
          flatten_replicate_length 9 c2NlSgPairFull
        by_cases h4 : k ≤ 12856
        · simp only [h4, ↓reduceIte]
          rw [count_take_append_left _ _ x (by rw [hSlen]; omega),
            flatten_replicate_take_count 9 c2NlSgPairFull (by rw [c2NlSgPairFull_len]; decide) x _
              (by rw [c2NlSgPairFull_len]; omega), c2NlSgPairFull_len]
        · simp only [h4, ↓reduceIte]
          rw [count_take_append_right _ _ x (by rw [hSlen]; omega), hSlen,
            count_flatten, List.map_replicate, sum_replicate_nat,
            show k - 12784 - 9 * 8 = k - 12856 by omega]
          apply congrArg (9 * c2NlSgPairFull.count x + ·)
          by_cases h5 : k ≤ 12862
          · simp only [h5, ↓reduceIte]
            exact count_take_append_left _ _ x (by rw [c2NlSgPairLast_len]; omega)
          · simp only [h5, ↓reduceIte]
            rw [count_take_append_right _ _ x (by rw [c2NlSgPairLast_len]; omega),
              c2NlSgPairLast_len, show k - 12856 - 6 = k - 12862 by omega]

/-- Exact element lookup in `c0NlAll`, `c1NlAll`, `c2NlAll`. -/
def c0NlAt (k : Nat) : CommTag :=
  if h1 : k < 17 then c0NlStageA[k]'(by rw [c0NlStageA_len]; exact h1)
  else if h2 : k < 34 then c0NlStageBInit[k - 17]'(by rw [c0NlStageBInit_len]; omega)
  else if h3 : k < 15334 then
    (c0NlLadderRound (ladderEvFin3 ((k - 34) / 60)))[(k - 34) % 60]'(by
      rw [c0NlLadderRound_len]; exact Nat.mod_lt _ (by decide))
  else if h4 : k < 15360 then c0NlFswSgInit[k - 15334]'(by rw [c0NlFswSgInit_len]; omega)
  else if h5 : k < 15474 then c0NlSgFull[(k - 15360) % 6]'(by
    rw [c0NlSgFull_len]; exact Nat.mod_lt _ (by decide))
  else if h6 : k < 15477 then c0NlSgLast[k - 15474]'(by rw [c0NlSgLast_len]; omega)
  else if h7 : k < 15494 then c0NlStageBFin[k - 15477]'(by rw [c0NlStageBFin_len]; omega)
  else if h8 : k < 15497 then c0NlStageC[k - 15494]'(by rw [c0NlStageC_len]; omega)
  else .local

def c1NlAt (k : Nat) : CommTag :=
  if h1 : k < 9 then c1NlStart[k]'(by rw [c1NlStart_len]; exact h1)
  else if h2 : k < 22704 then c1NlLadderRound[(k - 9) % 89]'(by
    rw [c1NlLadderRound_len]; exact Nat.mod_lt _ (by decide))
  else if h3 : k < 22738 then c1NlFswSgInit[k - 22704]'(by rw [c1NlFswSgInit_len]; omega)
  else if h4 : k < 22928 then c1NlSgFull[(k - 22738) % 10]'(by
    rw [c1NlSgFull_len]; exact Nat.mod_lt _ (by decide))
  else if h5 : k < 22932 then c1NlSgLast[k - 22928]'(by rw [c1NlSgLast_len]; omega)
  else .local

def c2NlAt (k : Nat) : CommTag :=
  if h1 : k < 8 then c2NlStart[k]'(by rw [c2NlStart_len]; exact h1)
  else if h2 : k < 12758 then
    (c2NlLadderRound (ladderEvFin3 ((k - 8) / 50)))[(k - 8) % 50]'(by
      rw [c2NlLadderRound_len]; exact Nat.mod_lt _ (by decide))
  else if h3 : k < 12784 then c2NlFswSgInit[k - 12758]'(by rw [c2NlFswSgInit_len]; omega)
  else if h4 : k < 12856 then c2NlSgPairFull[(k - 12784) % 8]'(by
    rw [c2NlSgPairFull_len]; exact Nat.mod_lt _ (by decide))
  else if h5 : k < 12862 then c2NlSgPairLast[k - 12856]'(by rw [c2NlSgPairLast_len]; omega)
  else if h6 : k < 12888 then c2NlFin[k - 12862]'(by rw [c2NlFin_len]; omega)
  else .local

theorem c0NlAll_getElem (k : Nat) (hk : k < c0NlAll.length) : c0NlAll[k]'hk = c0NlAt k := by
  have hkB : k < 15497 := c0NlAll_len ▸ hk
  unfold c0NlAll c0NlAt
  simp only [List.append_assoc]
  by_cases h1 : k < 17
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [c0NlStageA_len]; exact h1)]
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_right (by rw [c0NlStageA_len]; omega)]
    simp only [c0NlStageA_len]
    by_cases h2 : k < 34
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [c0NlStageBInit_len]; omega)]
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [c0NlStageBInit_len]; omega)]
      simp only [c0NlStageBInit_len, show k - 17 - 17 = k - 34 by omega]
      have hLlen : (List.ofFn fun r : Fin 255 =>
        c0NlLadderRound (ladderEvFin3 r.val)).flatten.length =
          255 * 60 := flatten_ofFn_length _ (fun _ _ => c0NlLadderRound_len _)
      by_cases h3 : k < 15334
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_left (by rw [hLlen]; omega),
          flatten_ofFn_getElem (by decide : 0 < 60) _ (fun _ _ => c0NlLadderRound_len _)]
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_right (by rw [hLlen]; omega)]
        simp only [hLlen, show k - 34 - 255 * 60 = k - 15334 by omega]
        by_cases h4 : k < 15360
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem_append_left (by rw [c0NlFswSgInit_len]; omega)]
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem_append_right (by rw [c0NlFswSgInit_len]; omega)]
          simp only [c0NlFswSgInit_len, show k - 15334 - 26 = k - 15360 by omega]
          have hSlen : (List.replicate 19 c0NlSgFull).flatten.length = 19 * 6 :=
            flatten_replicate_length 19 c0NlSgFull
          by_cases h5 : k < 15474
          · simp only [h5, ↓reduceDIte]
            rw [List.getElem_append_left (by rw [hSlen]; omega),
              flatten_replicate_getElem 19 c0NlSgFull (by decide)]
            rfl
          · simp only [h5, ↓reduceDIte]
            rw [List.getElem_append_right (by rw [hSlen]; omega)]
            simp only [hSlen, show k - 15360 - 19 * 6 = k - 15474 by omega]
            by_cases h6 : k < 15477
            · simp only [h6, ↓reduceDIte]
              rw [List.getElem_append_left (by rw [c0NlSgLast_len]; omega)]
            · simp only [h6, ↓reduceDIte]
              rw [List.getElem_append_right (by rw [c0NlSgLast_len]; omega)]
              simp only [c0NlSgLast_len, show k - 15474 - 3 = k - 15477 by omega]
              by_cases h7 : k < 15494
              · simp only [h7, ↓reduceDIte]
                rw [List.getElem_append_left (by rw [c0NlStageBFin_len]; omega)]
              · simp only [h7, hkB, ↓reduceDIte]
                rw [List.getElem_append_right (by rw [c0NlStageBFin_len]; omega)]
                simp only [c0NlStageBFin_len, show k - 15477 - 17 = k - 15494 by omega]

theorem c1NlAll_getElem (k : Nat) (hk : k < c1NlAll.length) : c1NlAll[k]'hk = c1NlAt k := by
  have hkB : k < 22932 := c1NlAll_len ▸ hk
  unfold c1NlAll c1NlAt
  simp only [List.append_assoc]
  by_cases h1 : k < 9
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [c1NlStart_len]; exact h1)]
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_right (by rw [c1NlStart_len]; omega)]
    simp only [c1NlStart_len]
    have hLlen : (List.replicate 255 c1NlLadderRound).flatten.length = 255 * 89 :=
      flatten_replicate_length 255 c1NlLadderRound
    by_cases h2 : k < 22704
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [hLlen]; omega),
        flatten_replicate_getElem 255 c1NlLadderRound (by decide)]
      rfl
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [hLlen]; omega)]
      simp only [hLlen, show k - 9 - 255 * 89 = k - 22704 by omega]
      by_cases h3 : k < 22738
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_left (by rw [c1NlFswSgInit_len]; omega)]
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_right (by rw [c1NlFswSgInit_len]; omega)]
        simp only [c1NlFswSgInit_len, show k - 22704 - 34 = k - 22738 by omega]
        have hSlen : (List.replicate 19 c1NlSgFull).flatten.length = 19 * 10 :=
          flatten_replicate_length 19 c1NlSgFull
        by_cases h4 : k < 22928
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem_append_left (by rw [hSlen]; omega),
            flatten_replicate_getElem 19 c1NlSgFull (by decide)]
          rfl
        · simp only [h4, hkB, ↓reduceDIte]
          rw [List.getElem_append_right (by rw [hSlen]; omega)]
          simp only [hSlen, show k - 22738 - 19 * 10 = k - 22928 by omega]

theorem c2NlAll_getElem (k : Nat) (hk : k < c2NlAll.length) : c2NlAll[k]'hk = c2NlAt k := by
  have hkB : k < 12888 := c2NlAll_len ▸ hk
  unfold c2NlAll c2NlAt
  simp only [List.append_assoc]
  by_cases h1 : k < 8
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [c2NlStart_len]; exact h1)]
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_right (by rw [c2NlStart_len]; omega)]
    simp only [c2NlStart_len]
    have hLlen : (List.ofFn fun r : Fin 255 =>
      c2NlLadderRound (ladderEvFin3 r.val)).flatten.length =
        255 * 50 := flatten_ofFn_length _ (fun _ _ => c2NlLadderRound_len _)
    by_cases h2 : k < 12758
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [hLlen]; omega),
        flatten_ofFn_getElem (by decide : 0 < 50) _ (fun _ _ => c2NlLadderRound_len _)]
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [hLlen]; omega)]
      simp only [hLlen, show k - 8 - 255 * 50 = k - 12758 by omega]
      by_cases h3 : k < 12784
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_left (by rw [c2NlFswSgInit_len]; omega)]
      · simp only [h3, ↓reduceDIte]
        rw [List.getElem_append_right (by rw [c2NlFswSgInit_len]; omega)]
        simp only [c2NlFswSgInit_len, show k - 12758 - 26 = k - 12784 by omega]
        have hSlen : (List.replicate 9 c2NlSgPairFull).flatten.length = 9 * 8 :=
          flatten_replicate_length 9 c2NlSgPairFull
        by_cases h4 : k < 12856
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem_append_left (by rw [hSlen]; omega),
            flatten_replicate_getElem 9 c2NlSgPairFull (by decide)]
          rfl
        · simp only [h4, ↓reduceDIte]
          rw [List.getElem_append_right (by rw [hSlen]; omega)]
          simp only [hSlen, show k - 12784 - 9 * 8 = k - 12856 by omega]
          by_cases h5 : k < 12862
          · simp only [h5, ↓reduceDIte]
            rw [List.getElem_append_left (by rw [c2NlSgPairLast_len]; omega)]
          · simp only [h5, hkB, ↓reduceDIte]
            rw [List.getElem_append_right (by rw [c2NlSgPairLast_len]; omega)]
            simp only [c2NlSgPairLast_len, show k - 12856 - 6 = k - 12862 by omega]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio
