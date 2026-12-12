module

public import LeanQbe.T.MemLoadLemmas2
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit
import LeanQbe.T.PassFlatKit

/-!
# `MemLoad` Correctness Part 3: Group Summaries, `memLoad_wp` & `Func.memLoad_spec`
-/

set_option autoImplicit false

namespace LeanQbe.T

open PassFlatKit (DiagCtx)
open MemLoadImpl

/-! ## Group block helpers, `analyzeMem_noSeed`, `analyzeMem_reach_sum`, and `memLoad_wp` -/
/-- True iff `mst` does not have `.blockSeed` at root. -/
def MemSumTree.noSeed : MemSumTree → Bool | .blockSeed _ _ _ => false | _ => true
theorem applySeed_of_noSeed {V : Ty → Type} (c : List (CacheEntry V)) {t : MemSumTree}
    (ht : t.noSeed = true) : applySeed c t = (c, t) := by
  cases t <;> simp_all [MemSumTree.noSeed, applySeed]
theorem mstBody_of_noSeed {t : MemSumTree} (ht : t.noSeed = true) : mstBody t = t := by
  cases t <;> simp_all [MemSumTree.noSeed, mstBody]
theorem memLoadSweep_blockSeed {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V))
    (pre : MemSummary) (extra : List SymImmEntry) (body : MemSumTree)
    (hns : body.noSeed = true) (e : Expr (MVal V) L rs) :
    memLoadSweep next baseOff cache (.blockSeed pre extra body) e =
      memLoadSweep next baseOff (seedImmCache extra (filterCacheSummary pre cache)) body e := by
  cases body with
  | blockSeed _ _ _ => cases hns
  | _ =>
    cases e with
    | load => delta memLoadSweep; dsimp only [Expr.brecOn, Expr.rec, memLoadSweep._f, applySeed]
    | jump | ret | exit | hlt => rfl
    | _ => dsimp only [memLoadSweep, applySeed, mstBody]


theorem MemSumTree.noSeed_eq {rs : List Ty} :
    ∀ (next nl : Nat) (bo : BaseOffMap) (ic : List SymImmEntry) (e : Expr K KL rs),
      (analyzeMem next nl bo ic e).2.2.noSeed = true
  | _, _, _, _, .let_ _ _ | _, _, _, _, .roAddr _ _ | _, _, _, _, .fnAddr _ _
  | _, _, _, _, .load _ _ _ | _, _, _, _, .store _ _ _ | _, _, _, _, .call _ _ _ _
  | _, _, _, _, .callTable _ _ _ _ | _, _, _, _, .callInd _ _ _
  | _, _, _, _, .stackalloc _ _ _ _
  | _, _, _, _, .jnz _ _ _ | _, _, _, _, .jump _ _
  | _, _, _, _, .ret _ | _, _, _, _, .exit _ _ | _, _, _, _, .hlt
  | _, _, _, _, .group _ _ => rfl
def memberIdx : {sig : List (List Ty)} → {ts : List Ty} → Member ts sig → Nat
  | _ :: _, _, .here => 0 | _ :: _, _, .there i => memberIdx i + 1
theorem memberIdx_lt : {sig : List (List Ty)} → {ts : List Ty} → (i : Member ts sig) →
    memberIdx i < sig.length
  | _ :: _, _, .here => Nat.zero_lt_succ _
  | _ :: _, _, .there i => Nat.succ_lt_succ (memberIdx_lt i)
theorem analyzeMemB_get_summary {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    {inv : List InvEntry} :
    {sig : List (List Ty)} → (bs : Blocks K KL rs sig) → {ts : List Ty} → (i : Member ts sig) →
    SummaryPreserves (analyzeMemB next nl baseOff bs).1 inv →
    SummaryPreserves
      (analyzeMem (next + ts.length) nl baseOff [] (bs.get i (Tup.levels ts next))).1 inv
  | _ :: _, .cons _ _, _, .here, h => (SummaryPreserves.join.1 h).1
  | _ :: _, .cons _ tl, _, .there i, h =>
    analyzeMemB_get_summary next nl baseOff tl i (SummaryPreserves.join.1 h).2
theorem analyzeMemB_get_reach {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → (bs : Blocks K KL rs sig) → {ts : List Ty} → (i : Member ts sig) →
    (analyzeMemB next nl baseOff bs).2.1[memberIdx i]? =
      some (analyzeMem (next + ts.length) nl baseOff [] (bs.get i (Tup.levels ts next))).2.1
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ tl, _, .there i => analyzeMemB_get_reach next nl baseOff tl i
theorem analyzeMemB_reach_len {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → (bs : Blocks K KL rs sig) →
    (analyzeMemB next nl baseOff bs).2.1.length = sig.length
  | _, .nil => rfl | _, .cons _ tl => congrArg Nat.succ (analyzeMemB_reach_len next nl baseOff tl)
theorem foldl_trieMergeWith_some (rbs : List (Trie ReachTarget)) (lvl : Nat) :
    ∀ (acc : Trie ReachTarget), ((acc.find? lvl).isSome ∨ ∃ rb ∈ rbs, (rb.find? lvl).isSome) ↔
      ((rbs.foldl (trieMergeWith ReachTarget.join) acc).find? lvl).isSome := by
  induction rbs with | nil => exact fun _ => by simp | cons rb _ ih =>
    intro acc; dsimp only [List.foldl]
    have hstep : ((trieMergeWith ReachTarget.join acc rb).find? lvl).isSome =
        ((acc.find? lvl).isSome || (rb.find? lvl).isSome) := by
      rw [trieMergeWith_find?]; cases acc.find? lvl <;> cases rb.find? lvl <;> rfl
    rw [← ih (trieMergeWith ReachTarget.join acc rb), hstep]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]
theorem analyzeMemB_get_rbAll {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    {sig : List (List Ty)} (bs : Blocks K KL rs sig) {ts : List Ty} (i : Member ts sig)
    {lvl : Nat} {rt : ReachTarget}
    (h : (analyzeMem (next + ts.length) nl baseOff []
      (bs.get i (Tup.levels ts next))).2.1.find? lvl = some rt) :
    (((analyzeMemB next nl baseOff bs).2.1.foldl (trieMergeWith ReachTarget.join) .empty).find?
      lvl).isSome = true := by
  rw [← foldl_trieMergeWith_some]; right
  exact ⟨_, List.mem_of_getElem? (analyzeMemB_get_reach next nl baseOff bs i), by rw [h]; rfl⟩
theorem memLoadSweepB_wrapGroupBlocks_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next nl nlBody kIdx : Nat) (rk rbAll : Trie ReachTarget) (sb sk : MemSummary)
    (blockRBs : List (Trie ReachTarget)) (baseOff baseOffK : BaseOffMap)
    (cache : List (CacheEntry V)) :
    {sig : List (List Ty)} → (bk : Blocks K KL rs sig) → (bs : Blocks (MVal V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
    (memLoadSweepB next baseOff cache
      (wrapGroupBlocks next nl rk rbAll sb sk blockRBs kIdx
        (analyzeMemB next nlBody baseOffK bk).2.2) bs).get i xs =
      let plan := planForBlock next nl rk rbAll sb sk blockRBs (kIdx + memberIdx i)
      memLoadSweep (next + ts.length) baseOff cache
        (.blockSeed plan.preSum plan.extra
          (analyzeMem (next + ts.length) nlBody baseOffK [] (bk.get i (Tup.levels ts next))).2.2)
        (bs.get i (freshMVals ts xs next))
  | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .cons _ bkt, .cons _ bst, _, .there i', xs => by
    have ih := memLoadSweepB_wrapGroupBlocks_get next nl nlBody (kIdx + 1) rk rbAll sb sk blockRBs
      baseOff baseOffK cache bkt bst i' xs
    change (memLoadSweepB next baseOff cache (wrapGroupBlocks next nl rk rbAll sb sk blockRBs
      (kIdx + 1) (analyzeMemB next nlBody baseOffK bkt).2.2) bst).get i' xs = _
    rw [ih]; simp only [memberIdx, Blocks.get, Nat.add_assoc, Nat.add_comm]
private theorem uniqueOtherPredAux_acc_none (nl targetIdx : Nat) :
    ∀ (idx : Nat) (rbs : List (Trie ReachTarget)) (p0 p : Nat) (rt0 rt : ReachTarget),
      uniqueOtherPredAux nl targetIdx idx rbs (some (p0, rt0)) = some (p, rt) →
      (∀ rb ∈ rbs, rb.find? (nl + targetIdx) = none) ∧ p0 = p ∧ rt0 = rt
  | _, [], _, _, _, _, h => by cases h; exact ⟨(fun _ hm => nomatch hm), rfl, rfl⟩
  | idx, rb :: rest, p0, p, rt0, rt, h => by
    dsimp only [uniqueOtherPredAux] at h; cases hrb : rb.find? (nl + targetIdx) with
    | none =>
      rw [hrb] at h; obtain ⟨hrest, hp, hrt⟩ :=
        uniqueOtherPredAux_acc_none nl targetIdx (idx + 1) rest p0 p rt0 rt h
      exact ⟨fun _ hr => by cases hr with | head => exact hrb | tail _ h => exact hrest _ h,
        hp, hrt⟩
    | some _ => rw [hrb] at h; by_cases hp : (idx == targetIdx) = true <;> simp [hp] at h
theorem uniqueOtherPredAux_spec (nl targetIdx : Nat) :
    ∀ (idx : Nat) (rbs : List (Trie ReachTarget)) (acc : Option (Nat × ReachTarget))
      (p : Nat) (rt : ReachTarget), uniqueOtherPredAux nl targetIdx idx rbs acc = some (p, rt) →
      (∀ rb ∈ rbs, rb.find? (nl + targetIdx) = none) ∨
        (idx ≤ p ∧ p < idx + rbs.length ∧ p ≠ targetIdx ∧ acc = none ∧
          ∃ (hlt : p - idx < rbs.length), (rbs[p - idx]'hlt).find? (nl + targetIdx) = some rt ∧
            ∀ q (hq : q < rbs.length), q ≠ p - idx → (rbs[q]'hq).find? (nl + targetIdx) = none)
  | _, [], _, _, _, h => Or.inl (fun _ hm => nomatch hm)
  | idx, rb :: rest, acc, p, rt, h => by
    dsimp only [uniqueOtherPredAux] at h; cases hrb : rb.find? (nl + targetIdx) with
    | none =>
      rw [hrb] at h; rcases uniqueOtherPredAux_spec nl targetIdx (idx + 1) rest acc p rt h with
        hnone | ⟨hle, hlt, hne, rfl, _, hfind, hothers⟩
      · exact Or.inl fun _ hr => by cases hr with | head => exact hrb | tail _ h => exact hnone _ h
      · refine Or.inr ⟨by omega, by simp; omega, hne, rfl, by simp; omega,
          by simpa [show p - idx = (p - (idx + 1)) + 1 by omega] using hfind, fun q hq hqn => ?_⟩
        cases q with
        | zero => exact hrb | succ q' => exact hothers q' (by simp at hq; omega) (by omega)
    | some rt0 =>
      rw [hrb] at h; by_cases hp : (idx == targetIdx) = true
      · simp [hp] at h
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases acc with
        | some _ => cases h
        | none =>
          obtain ⟨hnone, rfl, rfl⟩ :=
            uniqueOtherPredAux_acc_none nl targetIdx (idx + 1) rest idx p rt0 rt h
          refine Or.inr ⟨Nat.le_refl _, by simp, fun heq => hp (beq_iff_eq.2 heq), rfl, by simp,
            by simpa using hrb, fun q hq hqn => ?_⟩
          cases q with
          | zero => exact absurd (Nat.sub_self idx).symm hqn
          | succ _ => exact hnone _ (List.getElem_mem _)
theorem analyzeMem_reach_sum {rs : List Ty} :
    ∀ (next nl : Nat) (bo : BaseOffMap) (ic : List SymImmEntry) (e : Expr K KL rs)
      (inv : List InvEntry) (lvl : Nat) (rt : ReachTarget),
      (analyzeMem next nl bo ic e).2.1.find? lvl = some rt →
      SummaryPreserves (analyzeMem next nl bo ic e).1 inv → SummaryPreserves rt.sum inv
  | next, nl, bo, ic, .let_ _ _, inv, lvl, rt, hf, hsp =>
    analyzeMem_reach_sum (next + _) nl _ ic _ inv lvl rt hf hsp
  | next, nl, bo, ic, .roAddr _ _, inv, lvl, rt, hf, hsp
  | next, nl, bo, ic, .fnAddr _ _, inv, lvl, rt, hf, hsp
  | next, nl, bo, ic, .load _ _ _, inv, lvl, rt, hf, hsp =>
    analyzeMem_reach_sum (next + 1) nl bo ic _ inv lvl rt hf hsp
  | next, nl, bo, ic, .store _ _ k, inv, lvl, rt, hf, hsp => by
    dsimp only [analyzeMem] at hf hsp; rw [trieMap_find?] at hf
    rcases Option.map_eq_some_iff.1 hf with ⟨rt', hrt', rfl⟩
    obtain ⟨hw, hsp'⟩ := SummaryPreserves.addWrite.1 hsp
    exact SummaryPreserves.addWrite.2
      ⟨hw, analyzeMem_reach_sum next nl bo _ k inv lvl rt' hrt' hsp'⟩
  | _, _, _, _, .call _ _ _ _, _, _, _, hf, hsp
  | _, _, _, _, .callTable _ _ _ _, _, _, _, hf, hsp
  | _, _, _, _, .callInd _ _ _, _, _, _, hf, hsp
  | _, _, _, _, .stackalloc _ _ _ _, _, _, _, hf, hsp => by
    dsimp only [analyzeMem] at hf hsp; rw [trieMap_find?] at hf
    rcases Option.map_eq_some_iff.1 hf with ⟨_, _, rfl⟩; exact fun e he => False.elim (hsp e he)
  | next, nl, bo, ic, .jnz _ t e, inv, lvl, rt, hf, hsp => by
    dsimp only [analyzeMem] at hf hsp; rw [trieMergeWith_find?] at hf
    obtain ⟨hspt, hspe⟩ := SummaryPreserves.join.1 hsp
    cases ht : (analyzeMem next nl bo ic t).2.1.find? lvl <;>
      cases he : (analyzeMem next nl bo ic e).2.1.find? lvl <;> rw [ht, he] at hf <;> cases hf
    · exact analyzeMem_reach_sum next nl bo ic e inv lvl rt he hspe
    · exact analyzeMem_reach_sum next nl bo ic t inv lvl rt ht hspt
    · exact SummaryPreserves.join.2 ⟨analyzeMem_reach_sum next nl bo ic t inv lvl _ ht hspt,
        analyzeMem_reach_sum next nl bo ic e inv lvl _ he hspe⟩
  | _, _, _, _, .jump _ _, _, _, _, hf, _ => by
    dsimp only [analyzeMem] at hf; rw [Trie.find?_insert] at hf
    split at hf
    · cases hf; intro _ _ _ hw; nomatch hw
    · cases hf
  | _, _, _, _, .ret _, _, _, _, hf, _ | _, _, _, _, .exit _ _, _, _, _, hf, _
  | _, _, _, _, .hlt, _, _, _, hf, _ => by cases hf
  | next, nl, bo, ic, .group (sig := sig) bodies k, inv, lvl, rt, hf, hsp => by
    dsimp only [analyzeMem, combineGroupReach] at hf hsp; rw [trieEraseRange_find?] at hf
    split at hf
    · cases hf
    · rw [trieMergeWith_find?, trieMap_find?] at hf
      let ls := Tup.levels sig nl; let nl' := nl + sig.length
      cases hrb : ((analyzeMemB next nl' bo (bodies ls)).2.1.foldl
          (trieMergeWith ReachTarget.join) .empty).find? lvl with
      | some _ => rw [hrb] at hf; cases hrk : (analyzeMem next nl' bo ic (k ls)).2.1.find? lvl <;>
          rw [hrk] at hf <;> cases hf <;> exact hsp
      | none =>
        rw [hrb] at hf
        exact analyzeMem_reach_sum next nl' bo ic (k ls) inv lvl rt hf
          (SummaryPreserves.join.1 hsp).2

/-- Collect all `preInvOf` invariants for outer labels reachable in `rb`. -/
def collectReachInv (rb : Trie ReachTarget) (preInvOf : Nat → List InvEntry) :
    Ctx Cont LCont → List InvEntry
  | [] => []
  | p :: D =>
    if (rb.find? p.2.2.1).isSome then preInvOf p.2.2.1 ++ collectReachInv rb preInvOf D
    else collectReachInv rb preInvOf D
theorem collectReachInv_all (P : List InvEntry → Prop)
    (hNil : P []) (hApp : ∀ a b, P (a ++ b) ↔ P a ∧ P b)
    (rb : Trie ReachTarget) (preInvOf : Nat → List InvEntry) :
    ∀ (D : Ctx Cont LCont), P (collectReachInv rb preInvOf D) ↔
      ∀ p ∈ D, (rb.find? p.2.2.1).isSome = true → P (preInvOf p.2.2.1)
  | [] => ⟨(fun _ _ hp => nomatch hp), (fun _ => hNil)⟩
  | p :: D => by
    dsimp only [collectReachInv]
    cases h : (rb.find? p.2.2.1).isSome with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, collectReachInv_all P hNil hApp]
      exact ⟨fun hd q hq hqb => hq.elim (fun he => by rw [he, h] at hqb; cases hqb) (hd q · hqb),
        fun hd q hq => hd q (Or.inr hq)⟩
    | true =>
      simp only [↓reduceIte, List.mem_cons, hApp, collectReachInv_all P hNil hApp]
      exact ⟨fun ⟨hp, hD⟩ q hq hqb => hq.elim (fun he => he ▸ hp) (hD q · hqb),
        fun hd => ⟨hd p (Or.inl rfl) h, fun q hq => hd q (Or.inr hq)⟩⟩

/-- Per-target label invariant guarded by reaching map `r`, enclosing `frame`, fixed
`preInvOf`, and `immInvOf`. -/
public def ReachDGood (frame : List InvEntry) (preInvOf immInvOf : Nat → List InvEntry)
    (r : Trie ReachTarget) (D : Ctx Cont LCont) : Prop :=
  ∀ p ∈ D, ∀ rt, r.find? p.2.2.1 = some rt →
    SummaryPreserves rt.sum (preInvOf p.2.2.1 ++ frame) ∧ ImmReqSat rt.imm (immInvOf p.2.2.1) ∧
    (∀ xs m, InvMemGood (preInvOf p.2.2.1) m → InvMemGood (immInvOf p.2.2.1) m →
      InvMemGood frame m → p.2.2.2 xs m → p.2.1 xs m)

/-- Wrap a group's continuations `Js` with per-block precondition `P (base + idx) m'`. -/
private def mkGroupJs (P : Nat → Mem 64 → Prop) :
    {sig : List (List Ty)} → Nat → Tup Cont sig → Tup Cont sig
  | [], _, () => ()
  | _ :: _, base, (J, Js') => ((fun xs m' => P base m' → J xs m'), mkGroupJs P (base + 1) Js')
private theorem mkGroupJs_get (P : Nat → Mem 64 → Prop) :
    {sig : List (List Ty)} → (base : Nat) → (JsA : Tup Cont sig) →
    {ts : List Ty} → (j : Member ts sig) →
    (mkGroupJs P base JsA).get j = fun xs m' => P (base + memberIdx j) m' → JsA.get j xs m'
  | _ :: _, _, (_, _), _, .here => rfl
  | _ :: _, base, (_, JsR), _, .there j' => by
    change (mkGroupJs P (base + 1) JsR).get j' = _
    rw [mkGroupJs_get P (base + 1) JsR j', Nat.add_assoc, Nat.add_comm 1]; rfl
private theorem mem_zip_tagConts_mkGroupJs (P : Nat → Mem 64 → Prop) :
    {sig : List (List Ty)} → (base n0 : Nat) → (JsA : Tup Cont sig) →
    ∀ p ∈ Tup.zip JsA (tagConts n0 (mkGroupJs P base JsA)),
      ∀ xs m', P (base + (p.2.2.1 - n0)) m' → p.2.2.2 xs m' → p.2.1 xs m'
  | [], _, _, (), _, hp => nomatch hp
  | _ :: _, base, n0, (_, JsR), p, hp => by
    dsimp only [mkGroupJs, tagConts, Tup.zip] at hp; cases hp with
    | head =>
      intro xs m' hpre hJ; dsimp only at hpre
      simpa [Nat.sub_self, Nat.add_zero] using
        hJ (by simpa [Nat.sub_self, Nat.add_zero] using hpre)
    | tail _ hp =>
      intro xs m' hpre hJ
      have hb := mem_zip_tagConts_bounds (n0 + 1) JsR (mkGroupJs P (base + 1) JsR) p hp
      exact mem_zip_tagConts_mkGroupJs P (base + 1) (n0 + 1) JsR p hp xs m'
        ((show (base + 1) + (p.2.2.1 - (n0 + 1)) = base + (p.2.2.1 - n0) by omega) ▸ hpre) hJ
private theorem planForBlock_extra_flt (next nl : Nat) (rk rbAll : Trie ReachTarget)
    (sb sk : MemSummary) (blockRBs : List (Trie ReachTarget)) (idx : Nat) :
    ∀ e ∈ (planForBlock next nl rk rbAll sb sk blockRBs idx).extra, e.ak.FLt next := by
  intro e he
  cases hrb : rbAll.find? (nl + idx) <;> simp only [planForBlock, hrb] at he
  · cases hrk : rk.find? (nl + idx) with
    | none => simp [hrk] at he
    | some _ => simp only [hrk, List.mem_filter, MemAddrKey.fltBool_iff_FLt] at he; exact he.2
  · split at he
    · split at he
      · simp only [List.mem_filter, MemAddrKey.fltBool_iff_FLt] at he; exact he.2
      · cases he
    · cases he
private theorem immReqSat_of_filter (next : Nat) (ρ : FEnv) (imms? : Option (List SymImmEntry)) :
    ImmReqSat imms? (immToInv ρ ((imms?.getD []).filter (·.ak.fltBool next))) := by
  cases imms? with
  | none => rfl
  | some _ => intro r hr; simp only [immToInv, List.mem_map, List.mem_filter] at hr
              rcases hr with ⟨_, ⟨he, _⟩, rfl⟩; exact he
private theorem immReqSat_nil {α : Option (List SymImmEntry)} : ImmReqSat α [] := by
  cases α <;> first | rfl | exact fun _ hm => nomatch hm
private theorem memberOfIdx {sig : List (List Ty)} :
    ∀ {pIdx : Nat}, pIdx < sig.length → ∃ (tsP : List Ty) (mP : Member tsP sig), memberIdx mP = pIdx
  | 0, h => match sig, h with | ts :: _, _ => ⟨ts, .here, rfl⟩
  | _ + 1, h => match sig, h with
    | _ :: rest, h => let ⟨tsP, mP, hm⟩ := memberOfIdx (sig := rest) (Nat.succ_lt_succ_iff.1 h)
                      ⟨tsP, .there mP, congrArg Nat.succ hm⟩
private theorem singDisj_iff (ρ : FEnv) (s : MemSummary) (ce : CacheEntry Val) :
    SummaryPreserves s [⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩] ↔
      summaryDisjointEntry s ce = true := by
  cases s <;> simp [SummaryPreserves, summaryDisjointEntry, entryDisjointWrite]
private theorem planForBlock_entryOrC {rs : List Ty} (next nl : Nat) (ρ : FEnv)
    (baseOffK : BaseOffMap) (immCache : List SymImmEntry) (kk : Expr K KL rs)
    (sb : MemSummary) (ce : CacheEntry Val)
    (hce : SummaryPreserves (sb.join (analyzeMem next nl baseOffK immCache kk).1)
      [⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩]) (idx : Nat) :
    SummaryPreserves (match (analyzeMem next nl baseOffK immCache kk).2.1.find? idx with
        | none => sb.join (analyzeMem next nl baseOffK immCache kk).1 | some rt => rt.sum)
      [⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩] := by
  cases hrk : (analyzeMem next nl baseOffK immCache kk).2.1.find? idx with
  | none => exact hce
  | some rt =>
    exact analyzeMem_reach_sum next nl baseOffK immCache kk _ idx rt hrk
      (SummaryPreserves.join.1 hce).2
private theorem planForBlock_mono {rs : List Ty} {sig : List (List Ty)}
    (next nl : Nat) (ρ : FEnv) (baseOffK : BaseOffMap) (immCache : List SymImmEntry)
    (ls : Tup KL sig) (bk : Tup KL sig → Blocks K KL rs sig) (kk : Expr K KL rs)
    (ce : CacheEntry Val) :
    let resB := analyzeMemB next (nl + sig.length) baseOffK (bk ls)
    let resK := analyzeMem next (nl + sig.length) baseOffK immCache kk
    let rbAll := resB.2.1.foldl (trieMergeWith ReachTarget.join) .empty
    summaryDisjointEntry (resB.1.join resK.1) ce = true →
    ∀ idx, summaryDisjointEntry
      (planForBlock next nl resK.2.1 rbAll resB.1 resK.1 resB.2.1 idx).preSum ce = true := by
  intro resB resK rbAll hsub idx; rw [← singDisj_iff ρ] at hsub ⊢
  have hEC := planForBlock_entryOrC next (nl + sig.length) ρ baseOffK immCache kk resB.1 ce hsub
  dsimp only [planForBlock]
  cases hrb : rbAll.find? (nl + idx) with
  | none =>
    cases hrk : resK.2.1.find? (nl + idx) <;>
      (have h1 := hEC (nl + idx); rw [hrk] at h1; exact h1)
  | some _ =>
    cases hrk : resK.2.1.find? (nl + idx) with
    | some _ => exact hsub
    | none =>
      cases hup : uniqueOtherPredAux nl idx 0 resB.2.1 none with
      | none => exact hsub
      | some prt =>
        rcases prt with ⟨pIdx, rt_pi⟩; dsimp only; split
        · rcases uniqueOtherPredAux_spec nl idx 0 resB.2.1 none pIdx rt_pi hup with
            hnone | ⟨_, hplt, _, _, _, hfind, _⟩
          · rcases (foldl_trieMergeWith_some resB.2.1 (nl + idx) .empty).2
                (by rw [hrb]; rfl) with hf | ⟨rb0, hmem0, hs0⟩
            · exact Bool.noConfusion hf
            · rw [hnone rb0 hmem0] at hs0; exact Bool.noConfusion hs0
          · have hplt' : pIdx < resB.2.1.length := by simpa [Nat.sub_zero] using hplt
            have hfind' : resB.2.1[pIdx].find? (nl + idx) = some rt_pi := by simpa using hfind
            obtain ⟨tsP, mP, hmP⟩ :=
              memberOfIdx (analyzeMemB_reach_len next (nl + sig.length) baseOffK (bk ls) ▸ hplt')
            have hgetR := analyzeMemB_get_reach next (nl + sig.length) baseOffK (bk ls) mP
            rw [hmP] at hgetR
            have heqRb : resB.2.1[pIdx] = (analyzeMem (next + tsP.length) (nl + sig.length)
                baseOffK [] ((bk ls).get mP (Tup.levels tsP next))).2.1 := by
              simpa using (List.getElem_eq_iff _).2 hgetR
            rw [heqRb] at hfind'
            have hrtSP := analyzeMem_reach_sum (next + tsP.length) (nl + sig.length) baseOffK []
              _ _ _ _ hfind' (analyzeMemB_get_summary next (nl + sig.length) baseOffK (bk ls) mP
                (SummaryPreserves.join.1 hsub).1)
            have hEp := hEC (nl + pIdx)
            cases rbAll.find? (nl + pIdx) with
            | some _ => exact SummaryPreserves.join.2 ⟨hsub, hrtSP⟩
            | none =>
              dsimp only; cases hrkp : resK.2.1.find? (nl + pIdx) <;>
                (rw [hrkp] at hEp; exact SummaryPreserves.join.2 ⟨hEp, hrtSP⟩)
        · exact hsub
private theorem planForBlock_reachB {rs : List Ty} {sig : List (List Ty)}
    (next nl : Nat) (ρ : FEnv) (baseOffK : BaseOffMap)
    (ls : Tup KL sig) (bk : Tup KL sig → Blocks K KL rs sig)
    (rk : Trie ReachTarget) (sk : MemSummary) (cache : List (CacheEntry Val))
    {ts : List Ty} (i : Member ts sig) (jIdx : Nat) (_hj : jIdx < sig.length) (rt : ReachTarget) :
    let resB := analyzeMemB next (nl + sig.length) baseOffK (bk ls)
    let rbAll := resB.2.1.foldl (trieMergeWith ReachTarget.join) .empty
    let blkK := (bk ls).get i (Tup.levels ts next)
    let planOf (idx : Nat) := planForBlock next nl rk rbAll resB.1 sk resB.2.1 idx
    (analyzeMem (next + ts.length) (nl + sig.length) baseOffK [] blkK).2.1.find?
        (nl + jIdx) = some rt →
    (∀ idx (ce : CacheEntry Val), summaryDisjointEntry (resB.1.join sk) ce = true →
        summaryDisjointEntry (planOf idx).preSum ce = true) →
    ∀ m', InvMemGood (cacheToInv ρ (filterCacheSummary (planOf (memberIdx i)).preSum cache)) m' →
      SummaryPreserves rt.sum (cacheToInv ρ (filterCacheSummary (planOf jIdx).preSum cache)) ∧
        ImmReqSat rt.imm (immToInv ρ (planOf jIdx).extra) ∧
        InvMemGood (cacheToInv ρ (filterCacheSummary (planOf jIdx).preSum cache)) m' := by
  intro resB rbAll blkK planOf hfindJ hMono m' hpreM
  let preI (idx : Nat) := cacheToInv ρ (filterCacheSummary (planOf idx).preSum cache)
  change ∀ idx, _ at hMono
  have hFiltMono : ∀ idx, InvMemGood (preI idx) m' →
      InvMemGood (cacheToInv ρ (filterCacheSummary (resB.1.join sk) cache)) m' := by
    intro idx hm' _ he
    simp only [cacheToInv, filterCacheSummary, List.mem_map, List.mem_filter] at he
    rcases he with ⟨ce, ⟨hmem, hdisj⟩, rfl⟩
    exact hm' _ (List.mem_map.2 ⟨ce, List.mem_filter.2 ⟨hmem, hMono idx ce hdisj⟩, rfl⟩)
  have hrbSome := analyzeMemB_get_rbAll next (nl + sig.length) baseOffK (bk ls) i hfindJ
  have hcaseC : (planOf jIdx).preSum = resB.1.join sk → (planOf jIdx).extra = [] →
      SummaryPreserves rt.sum (preI jIdx) ∧
        ImmReqSat rt.imm (immToInv ρ (planOf jIdx).extra) ∧ InvMemGood (preI jIdx) m' := by
    intro hpreEq hexEq; rw [show preI jIdx = cacheToInv ρ
        (filterCacheSummary (resB.1.join sk) cache) by simp [preI, hpreEq], hexEq]
    exact ⟨analyzeMem_reach_sum (next + ts.length) (nl + sig.length) baseOffK [] blkK _
        (nl + jIdx) rt hfindJ (analyzeMemB_get_summary next (nl + sig.length) baseOffK (bk ls) i
          (SummaryPreserves.join.1 (SummaryPreserves.filterSummary ρ (resB.1.join sk) cache)).1),
      immReqSat_nil, hFiltMono (memberIdx i) hpreM⟩
  cases hrb : rbAll.find? (nl + jIdx) with
  | none => rw [hrb] at hrbSome; cases hrbSome
  | some _ =>
    cases hrkj : rk.find? (nl + jIdx) with
    | some _ =>
      exact hcaseC (by simp [planOf, planForBlock, hrb, hrkj])
        (by simp [planOf, planForBlock, hrb, hrkj])
    | none =>
      cases hup : uniqueOtherPredAux nl jIdx 0 resB.2.1 none with
      | none =>
        exact hcaseC (by simp [planOf, planForBlock, hrb, hrkj, hup])
          (by simp [planOf, planForBlock, hrb, hrkj, hup])
      | some prt =>
        rcases prt with ⟨pIdx, rt_pj⟩
        by_cases hcond : ((rk.find? (nl + pIdx)).isSome ||
            (uniqueOtherPredAux nl pIdx 0 resB.2.1 none).isNone) = true
        · rcases uniqueOtherPredAux_spec nl jIdx 0 resB.2.1 none pIdx rt_pj hup with
            hnone | ⟨_, _, _, _, _, hfindP, hothers⟩
          · have hmemRb := hnone _ (List.mem_of_getElem?
              (analyzeMemB_get_reach next (nl + sig.length) baseOffK (bk ls) i))
            rw [hfindJ] at hmemRb; cases hmemRb
          · have hgetR := analyzeMemB_get_reach next (nl + sig.length) baseOffK (bk ls) i
            have hltI : memberIdx i < resB.2.1.length := by
              rw [analyzeMemB_reach_len]; exact memberIdx_lt i
            have heqE : resB.2.1[memberIdx i]'hltI =
                (analyzeMem (next + ts.length) (nl + sig.length) baseOffK [] blkK).2.1 :=
              (List.getElem_eq_iff _).2 hgetR
            have heqIdx : memberIdx i = pIdx := by
              by_cases heq : memberIdx i = pIdx; exact heq
              have h0 := hothers (memberIdx i) hltI heq; rw [heqE, hfindJ] at h0; cases h0
            subst heqIdx
            have hfindP' : (resB.2.1[memberIdx i]'hltI).find? (nl + jIdx) = some rt_pj := by
              simpa using hfindP
            rw [heqE, hfindJ, Option.some.injEq] at hfindP'; subst hfindP'
            have hprePl : (planOf jIdx).preSum =
                (match rbAll.find? (nl + memberIdx i) with
                  | none => match rk.find? (nl + memberIdx i) with
                    | none => resB.1.join sk | some rt => rt.sum
                  | some _ => resB.1.join sk).join rt.sum := by
              dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond]
              cases rbAll.find? (nl + memberIdx i) <;> cases rk.find? (nl + memberIdx i) <;> rfl
            have hexPl : (planOf jIdx).extra = (rt.imm.getD []).filter (·.ak.fltBool next) := by
              dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond]
            refine ⟨by rw [hprePl]; exact (SummaryPreserves.join.1
                (SummaryPreserves.filterSummary ρ _ cache)).2,
              by rw [hexPl]; exact immReqSat_of_filter next ρ rt.imm, fun _ he => ?_⟩
            obtain ⟨ce, hmemCe, rfl⟩ := SummaryPreserves.of_filter_join_left (by rwa [hprePl] at he)
            simp only [filterCacheSummary, List.mem_filter] at hmemCe
            refine hpreM _ (List.mem_map.2 ⟨ce, List.mem_filter.2 ⟨hmemCe.1, ?_⟩, rfl⟩)
            dsimp only [planOf, planForBlock] at hmemCe ⊢
            cases hrbI : rbAll.find? (nl + memberIdx i) with
            | none => simp only [hrbI] at hmemCe ⊢; cases hrkm : rk.find? (nl + memberIdx i) <;>
                simp only [hrkm] at hmemCe ⊢ <;> exact hmemCe.2
            | some _ => cases hrkI : rk.find? (nl + memberIdx i) with
              | some _ => simp only [hrbI] at hmemCe ⊢; exact hmemCe.2
              | none => cases hupI : uniqueOtherPredAux nl (memberIdx i) 0 resB.2.1 none with
                | none => simp only [hrbI] at hmemCe ⊢; exact hmemCe.2 | some _ => simp_all
        · exact hcaseC (by dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond])
            (by dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond])
private theorem memLoad_wp_jnz_arm {next : Nat} {ρ : FEnv}
    {preInvOf immInvOf : Nat → List InvEntry} {frame : List InvEntry} {D : Ctx Cont LCont}
    {rA rJ : Trie ReachTarget} (hSub : ∀ {lvl : Nat} {rt : ReachTarget},
      rA.find? lvl = some rt → ∃ rtJ, rJ.find? lvl = some rtJ ∧ (rtJ = rt ∨
        (∃ rt2, rtJ = ReachTarget.join rt rt2) ∨ ∃ rt1, rtJ = ReachTarget.join rt1 rt))
    (hInvK : ∀ p ∈ D, rJ.find? p.2.2.1 ≠ none →
      InvKeysGood ρ next (preInvOf p.2.2.1) ∧ InvKeysGood ρ next (immInvOf p.2.2.1))
    (hD : ReachDGood frame preInvOf immInvOf rJ D)
    {m : Mem 64} (hInvM : ∀ p ∈ D, rJ.find? p.2.2.1 ≠ none → InvMemGood (preInvOf p.2.2.1) m) :
    (∀ p ∈ D, rA.find? p.2.2.1 ≠ none →
      InvKeysGood ρ next (preInvOf p.2.2.1) ∧ InvKeysGood ρ next (immInvOf p.2.2.1)) ∧
    ReachDGood frame preInvOf immInvOf rA D ∧
    (∀ p ∈ D, rA.find? p.2.2.1 ≠ none → InvMemGood (preInvOf p.2.2.1) m) := by
  have hNe : ∀ {p : Σ ts, Cont ts × LCont ts}, rA.find? p.2.2.1 ≠ none → rJ.find? p.2.2.1 ≠ none :=
    fun {p} hf => by cases hft : rA.find? p.2.2.1 with
    | none => exact absurd hft hf | some _ => obtain ⟨_, hJ, _⟩ := hSub hft; rw [hJ]; simp
  refine ⟨fun p hp hf => hInvK p hp (hNe hf), fun p hp rt hft => ?_,
    fun p hp hf => hInvM p hp (hNe hf)⟩
  obtain ⟨rtJ, hJ, hcase⟩ := hSub hft; obtain ⟨hspJ, himmJ, hcont⟩ := hD p hp rtJ hJ
  rcases hcase with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hspJ, himmJ, hcont⟩
  · exact ⟨(SummaryPreserves.join.1 hspJ).1, by rw [himmJ]; exact immReqSat_nil, hcont⟩
  · exact ⟨(SummaryPreserves.join.1 hspJ).2, by rw [himmJ]; exact immReqSat_nil, hcont⟩

/-- Induction hypothesis for `memLoad_wp`. -/
public abbrev MemLoadWPHyp (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (G : Ctx (MVal Val) Val) (D : Ctx Cont LCont) (e₁ : Expr (MVal Val) Cont rs)
    (eL : Expr Val LCont rs) : Prop :=
  ∀ {Gk : Ctx K Val} {Dk : Ctx KL LCont} {G₂ : Ctx Val Val} {D₂ : Ctx Cont LCont}
    (next nl : Nat) (ρ : FEnv) (baseOff baseOffK : BaseOffMap)
    (immCache : List SymImmEntry) (cache : List (CacheEntry Val))
    (preInvOf immInvOf : Nat → List InvEntry) (frame : List InvEntry)
    (ek : Expr K KL rs) (e₂ : Expr Val Cont rs),
    Wf Gk Dk ek eL → Wf G₂ D₂ e₂ eL → KGood ρ next Gk → MGood ρ next G → EqG G₂ → EqD D₂ →
    KLGood nl Dk → MLDGood nl D → BaseOffGood ρ next baseOff → BaseOffGood ρ next baseOffK →
    InvKeysGood ρ next frame → SummaryPreserves (analyzeMem next nl baseOffK immCache ek).1 frame →
    (∀ p ∈ D, (analyzeMem next nl baseOffK immCache ek).2.1.find? p.2.2.1 ≠ none →
      InvKeysGood ρ next (preInvOf p.2.2.1) ∧ InvKeysGood ρ next (immInvOf p.2.2.1)) →
    ReachDGood frame preInvOf immInvOf (analyzeMem next nl baseOffK immCache ek).2.1 D →
    ∀ m, MemCacheGood ρ next cache m → ImmGood ρ next immCache m → InvMemGood frame m →
      (∀ p ∈ D, (analyzeMem next nl baseOffK immCache ek).2.1.find? p.2.2.1 ≠ none →
        InvMemGood (preInvOf p.2.2.1) m) →
      wp Γ Q X e₂ m →
      wp Γ Q X (memLoadSweep next baseOff cache (analyzeMem next nl baseOffK immCache ek).2.2 e₁) m
private theorem reachDGood_outer_step {sum : MemSummary} {preI outerList frame immI : List InvEntry}
    {immO : Option (List SymImmEntry)} {ts : List Ty} {J₁ J₂ : Cont ts}
    (hsp_out : SummaryPreserves sum outerList) (hsp_pf : SummaryPreserves sum (preI ++ frame))
    (himmS : ImmReqSat immO immI)
    (hcont : ∀ xs m, InvMemGood preI m → InvMemGood immI m → InvMemGood frame m →
      J₂ xs m → J₁ xs m) :
    SummaryPreserves sum (preI ++ (outerList ++ frame)) ∧ ImmReqSat immO immI ∧
      (∀ xs m, InvMemGood preI m → InvMemGood immI m → InvMemGood (outerList ++ frame) m →
        J₂ xs m → J₁ xs m) := by
  rw [SummaryPreserves.append] at hsp_pf
  exact ⟨SummaryPreserves.append.2 ⟨hsp_pf.1, SummaryPreserves.append.2 ⟨hsp_out, hsp_pf.2⟩⟩,
    himmS, fun xs' m'' hpre'' himm'' hfr'' hJ =>
      hcont xs' m'' hpre'' himm'' (InvMemGood.append.1 hfr'').2 hJ⟩
private theorem memLoad_wp_group {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (MVal Val) Val} {D : Ctx Cont LCont} {sig : List (List Ty)}
    {b₁ : Tup Cont sig → Blocks (MVal Val) Cont rs sig}
    {bL : Tup LCont sig → Blocks Val LCont rs sig}
    {k₁ : Tup Cont sig → Expr (MVal Val) Cont rs}
    {kL : Tup LCont sig → Expr Val LCont rs}
    (ihb : ∀ Js₁ Js₂ {ts} (i : Member ts sig) (xs₁ : Tup (MVal Val) ts) xs₂,
      MemLoadWPHyp Γ Q X (xs₁.zip xs₂ ++ G) (Js₁.zip Js₂ ++ D)
        ((b₁ Js₁).get i xs₁) ((bL Js₂).get i xs₂))
    (ihk : ∀ Js₁ Js₂, MemLoadWPHyp Γ Q X G (Js₁.zip Js₂ ++ D) (k₁ Js₁) (kL Js₂)) :
    MemLoadWPHyp Γ Q X G D (.group b₁ k₁) (.group bL kL) := by
  intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
    hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hcM himm hfrM hInvM hw
  rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩
  rcases hw2.rhs_group with ⟨b₂, k₂, rfl, hb2, hk2⟩
  dsimp only [analyzeMem, memLoadSweep, applySeed,
    mstGroupB, mstGroupK, wp] at hfrSP hInvK hD hInvM hw ⊢
  intro Js hclosed
  let ls := Tup.levels sig nl; let nl' := nl + sig.length
  let resB := analyzeMemB next nl' baseOffK (bk ls); let sb := resB.1; let blockRBs := resB.2.1
  let rbAll := blockRBs.foldl (trieMergeWith ReachTarget.join) .empty
  let resK := analyzeMem next nl' baseOffK immCache (kk ls); let sk := resK.1; let rk := resK.2.1
  let planOf (idx : Nat) := planForBlock next nl rk rbAll sb sk blockRBs idx
  let preI (idx : Nat) := cacheToInv ρ (filterCacheSummary (planOf idx).preSum cache)
  let immI (idx : Nat) := immToInv ρ (planOf idx).extra
  let outerList := collectReachInv rbAll preInvOf D; let frame' := outerList ++ frame
  let preOf (lvl : Nat) := if nl ≤ lvl ∧ lvl < nl' then preI (lvl - nl) else preInvOf lvl
  let immOf (lvl : Nat) := if nl ≤ lvl ∧ lvl < nl' then immI (lvl - nl) else immInvOf lvl
  let preBlockOk (idx : Nat) (m' : Mem 64) : Prop :=
    InvMemGood (preI idx) m' ∧ InvMemGood (immI idx) m' ∧ InvMemGood frame' m'
  let Js' := mkGroupJs preBlockOk 0 Js; let JsL := tagConts nl Js'
  have hKL' := hKL.append_levels Js'; have hD2' := hD2.append_tag nl Js'
  have hDn' := hDn.append_tag Js Js'; have hbounds := mem_zip_tagConts_bounds nl Js Js'
  have hmemJs := fun p hp xs m' hpre hJ => mem_zip_tagConts_mkGroupJs preBlockOk 0 nl Js p hp xs m'
    (by simpa [Nat.zero_add] using hpre) hJ
  have hReachOut_eq : ∀ p ∈ D, (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 =
      if (rbAll.find? p.2.2.1).isSome then some ⟨sb.join sk, none⟩ else rk.find? p.2.2.1 := by
    intro p hp; dsimp only [combineGroupReach]; rw [trieEraseRange_find?]
    have hlt := hDn p hp
    simp only [show ¬ (nl ≤ p.2.2.1 ∧ p.2.2.1 < nl + sig.length) by omega, ↓reduceIte,
      trieMergeWith_find?, trieMap_find?]
    cases rbAll.find? p.2.2.1 <;> cases rk.find? p.2.2.1 <;> rfl
  have hReachOut_some : ∀ p ∈ D, (rbAll.find? p.2.2.1).isSome = true →
      (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 = some ⟨sb.join sk, none⟩ :=
    fun p hp hrb => by rw [hReachOut_eq p hp, hrb]; rfl
  have hOuterK : InvKeysGood ρ next outerList :=
    (collectReachInv_all (InvKeysGood ρ next) (fun _ h => nomatch h)
      (fun _ _ => InvKeysGood.append) rbAll preInvOf D).2 fun p hp hrb =>
        (hInvK p hp (by rw [hReachOut_some p hp hrb]; simp)).1
  have hFrameK' := InvKeysGood.append.2 ⟨hOuterK, hfrK⟩
  have hOuterM : InvMemGood outerList m :=
    (collectReachInv_all (fun inv => InvMemGood inv m) (fun _ h => nomatch h)
      (fun _ _ => InvMemGood.append) rbAll preInvOf D).2 fun p hp hrb =>
        hInvM p hp (by rw [hReachOut_some p hp hrb]; simp)
  have hFrameM' := InvMemGood.append.2 ⟨hOuterM, hfrM⟩
  have hOuterSP : SummaryPreserves (sb.join sk) outerList :=
    (collectReachInv_all (SummaryPreserves (sb.join sk)) (fun _ h => nomatch h)
      (fun _ _ => SummaryPreserves.append) rbAll preInvOf D).2 fun p hp hrb =>
        (SummaryPreserves.append.1 (hD p hp _ (hReachOut_some p hp hrb)).1).1
  have hFrameSP' := SummaryPreserves.append.2 ⟨hOuterSP, hfrSP⟩
  have hPlan_flt := planForBlock_extra_flt next nl rk rbAll sb sk blockRBs
  have hInvKeys_plan : ∀ idx, InvKeysGood ρ next (preI idx) ∧ InvKeysGood ρ next (immI idx) :=
    fun idx => ⟨InvKeysGood.of_cache (hcM.filterSummary _), invKeys_immToInv (hPlan_flt idx)⟩
  have hPre_lt : ∀ p ∈ D, preOf p.2.2.1 = preInvOf p.2.2.1 := fun p hp =>
    ite_eq_right (by have := hDn p hp; omega)
  have hImm_lt : ∀ p ∈ D, immOf p.2.2.1 = immInvOf p.2.2.1 := fun p hp =>
    ite_eq_right (by have := hDn p hp; omega)
  have hPre_in : ∀ idx < sig.length, preOf (nl + idx) = preI idx := fun idx h => by
    simp [preOf, show nl ≤ nl + idx ∧ nl + idx < nl' by omega]
  have hImm_in : ∀ idx < sig.length, immOf (nl + idx) = immI idx := fun idx h => by
    simp [immOf, show nl ≤ nl + idx ∧ nl + idx < nl' by omega]
  have inPre : ∀ p ∈ Tup.zip Js JsL, preOf p.2.2.1 = preI (p.2.2.1 - nl) := fun p hp => by
    obtain ⟨hlo, hhi⟩ := hbounds p hp
    simpa [Nat.add_sub_cancel' hlo] using hPre_in (p.2.2.1 - nl) (by omega)
  have inImm : ∀ p ∈ Tup.zip Js JsL, immOf p.2.2.1 = immI (p.2.2.1 - nl) := fun p hp => by
    obtain ⟨hlo, hhi⟩ := hbounds p hp
    simpa [Nat.add_sub_cancel' hlo] using hImm_in (p.2.2.1 - nl) (by omega)
  have reachOutNe : ∀ p ∈ D, rk.find? p.2.2.1 ≠ none →
      (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 ≠ none := fun p hp h => by
    rw [hReachOut_eq p hp]; cases rbAll.find? p.2.2.1 with | none => exact h | some _ => simp
  have hMono := fun ce hsub idx =>
    planForBlock_mono next nl ρ baseOffK immCache ls bk (kk ls) ce hsub idx
  have hcl2 : Closed Γ Q X (b₂ Js') Js' := by
    rw [closed_iff] at hclosed ⊢; intro ts i xs m' hb₂; change (Js'.get i) xs m'
    rw [show Js' = mkGroupJs preBlockOk 0 Js from rfl, mkGroupJs_get preBlockOk 0 Js i,
      Nat.zero_add]
    rintro ⟨hpreM, himmM, houterM⟩; apply hclosed i xs m'
    rw [memLoadSweepB_wrapGroupBlocks_get next nl nl' 0 rk rbAll sb sk blockRBs baseOff baseOffK
        cache (bk ls) _ i xs, Nat.zero_add,
      memLoadSweep_blockSeed _ _ _ _ _ _ (MemSumTree.noSeed_eq _ _ _ _ _)]
    have hcb_m' : MemCacheGood (fupdTup ρ next xs) (next + ts.length)
        (seedImmCache (planOf (memberIdx i)).extra
          (filterCacheSummary (planOf (memberIdx i)).preSum cache)) m' := by
      refine MemCacheGood.seedImmCache (((hcM.filterSummary _).of_inv hpreM).upd_fupdTup xs)
        (fun e he => (hPlan_flt (memberIdx i) e he).add) fun r hr => ?_
      simp only [immToInv, List.mem_map] at hr; rcases hr with ⟨e, he, rfl⟩
      rw [MemAddrKey.eval_fupdTup xs (hPlan_flt (memberIdx i) e he)]
      exact himmM _ (List.mem_map.2 ⟨e, he, rfl⟩)
    let blkK := (bk ls).get i (Tup.levels ts next)
    let rbI := (analyzeMem (next + ts.length) nl' baseOffK [] blkK).2.1
    have hRb : ∀ {p} (_hp : p ∈ Tup.zip Js JsL) {rt}, rbI.find? p.2.2.1 = some rt →
        SummaryPreserves rt.sum (preI (p.2.2.1 - nl)) ∧
        ImmReqSat rt.imm (immI (p.2.2.1 - nl)) ∧ InvMemGood (preI (p.2.2.1 - nl)) m' :=
      fun {p} hp {rt} hfind =>
        let ⟨hlo, _⟩ := hbounds p hp
        planForBlock_reachB next nl ρ baseOffK ls bk rk sk cache i (p.2.2.1 - nl) (by omega) _
          (by simpa [Nat.add_sub_cancel' hlo] using hfind) (fun idx ce hc => hMono ce hc idx) m'
          hpreM
    refine ihb Js JsL i (freshMVals ts xs next) xs (next + ts.length) nl' (fupdTup ρ next xs)
      baseOff baseOffK [] _ preOf immOf frame' blkK ((b₂ Js').get i xs)
      ((hbk ls JsL).get i (Tup.levels ts next) xs) ((hb2 Js' JsL).get i xs xs)
      (hGk.freshTup xs) (hG.freshMVals xs) (DiagCtx.append (DiagCtx.zip_self xs) hG2) hD2' hKL' hDn'
      (hbo.upd_fupdTup xs) (hboK.upd_fupdTup xs) (hFrameK'.upd_fupdTup xs)
      (analyzeMemB_get_summary next nl' baseOffK (bk ls) i (SummaryPreserves.join.1 hFrameSP').1)
      (fun p hp hf => by
        rcases List.mem_append.1 hp with hp | hp
        · rw [inPre p hp, inImm p hp]
          exact ⟨(hInvKeys_plan _).1.upd_fupdTup xs, (hInvKeys_plan _).2.upd_fupdTup xs⟩
        · rw [hPre_lt p hp, hImm_lt p hp]; cases hf' : rbI.find? p.2.2.1 with
          | none => exact absurd hf' hf
          | some _ =>
            have hne : (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 ≠ none := by
              rw [hReachOut_some p hp (analyzeMemB_get_rbAll next nl' baseOffK (bk ls) i hf')]
              simp
            exact ⟨(hInvK p hp hne).1.upd_fupdTup xs, (hInvK p hp hne).2.upd_fupdTup xs⟩)
      (fun p hp rt hfind => by
        rcases List.mem_append.1 hp with hp | hp
        · rw [inPre p hp, inImm p hp]; have ⟨hspR, himmR, _⟩ := hRb hp hfind
          exact ⟨SummaryPreserves.append.2 ⟨hspR, analyzeMem_reach_sum (next + ts.length) nl'
              baseOffK [] blkK frame' p.2.2.1 rt hfind (analyzeMemB_get_summary next nl' baseOffK
                (bk ls) i (SummaryPreserves.join.1 hFrameSP').1)⟩,
            himmR, fun xs' m'' hpre'' himm'' hfr'' hJ =>
              hmemJs p hp xs' m'' ⟨hpre'', himm'', hfr''⟩ hJ⟩
        · rw [hPre_lt p hp, hImm_lt p hp]
          obtain ⟨hsp, himmS, hcont⟩ := hD p hp _
            (hReachOut_some p hp (analyzeMemB_get_rbAll next nl' baseOffK (bk ls) i hfind))
          have hr1 := reachDGood_outer_step
            (analyzeMem_reach_sum (next + ts.length) nl' baseOffK [] blkK _ p.2.2.1 rt hfind
              (analyzeMemB_get_summary next nl' baseOffK (bk ls) i
                (SummaryPreserves.join.1 hOuterSP).1))
            (analyzeMem_reach_sum (next + ts.length) nl' baseOffK [] blkK _ p.2.2.1 rt hfind
              (analyzeMemB_get_summary next nl' baseOffK (bk ls) i (SummaryPreserves.join.1 hsp).1))
            himmS hcont
          exact ⟨hr1.1, by rw [hr1.2.1]; exact immReqSat_nil, hr1.2.2⟩)
      m' hcb_m' (fun _ h => nomatch h) houterM (fun p hp hf => by
        cases hfind : rbI.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          rcases List.mem_append.1 hp with hp | hp
          · rw [inPre p hp]; exact (hRb hp hfind).2.2
          · rw [hPre_lt p hp]
            exact (collectReachInv_all (fun inv => InvMemGood inv m') (fun _ h => nomatch h)
              (fun _ _ => InvMemGood.append) rbAll preInvOf D).1
              (InvMemGood.append.1 houterM).1 p hp
              (analyzeMemB_get_rbAll next nl' baseOffK (bk ls) i hfind)) hb₂
  refine ihk Js JsL next nl' ρ baseOff baseOffK immCache cache preOf immOf frame' (kk ls) (k₂ Js')
    (hkk ls JsL) (hk2 Js' JsL) hGk hG hG2 hD2' hKL' hDn' hbo hboK hFrameK'
    (SummaryPreserves.join.1 hFrameSP').2 ?_ ?_ m hcM himm hFrameM' ?_ (hw Js' hcl2)
  · intro p hp hf; rcases List.mem_append.1 hp with hp | hp
    · rw [inPre p hp, inImm p hp]; exact hInvKeys_plan _
    · rw [hPre_lt p hp, hImm_lt p hp]; exact hInvK p hp (reachOutNe p hp hf)
  · intro p hp rt hfind; rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨hlo, _⟩ := hbounds p hp; let idx := p.2.2.1 - nl
      rw [inPre p hp, inImm p hp]
      have hspF := analyzeMem_reach_sum next nl' baseOffK immCache (kk ls) frame' (nl + idx) rt
        (by simpa [idx, Nat.add_sub_cancel' hlo] using hfind) (SummaryPreserves.join.1 hFrameSP').2
      rcases rt with ⟨rtSum, rtImm⟩
      have hrkEq : rk.find? (nl + idx) = some ⟨rtSum, rtImm⟩ := by
        simpa [idx, Nat.add_sub_cancel' hlo] using hfind
      have hrt : SummaryPreserves rtSum (preI idx) ∧ ImmReqSat rtImm (immI idx) := by
        dsimp only [planOf, planForBlock, preI, immI]; cases hrb : rbAll.find? (nl + idx) with
        | none => simp only [hrkEq]; exact ⟨SummaryPreserves.filterSummary ρ rtSum cache,
            immReqSat_of_filter next ρ rtImm⟩
        | some _ => simp only [hrkEq]; exact ⟨analyzeMem_reach_sum next nl' baseOffK immCache
            (kk ls) _ (nl + idx) ⟨rtSum, rtImm⟩ hrkEq
            (SummaryPreserves.join.1 (SummaryPreserves.filterSummary ρ (sb.join sk) cache)).2,
            immReqSat_nil⟩
      exact ⟨SummaryPreserves.append.2 ⟨hrt.1, hspF⟩, hrt.2, fun xs' m' hpre' himm' hfr' hJ =>
        hmemJs p hp xs' m' ⟨hpre', himm', hfr'⟩ hJ⟩
    · rw [hPre_lt p hp, hImm_lt p hp]
      have hsp_out := analyzeMem_reach_sum next nl' baseOffK immCache (kk ls) outerList p.2.2.1 rt
        hfind (SummaryPreserves.join.1 hOuterSP).2
      have hReachOut := hReachOut_eq p hp
      cases hrb : rbAll.find? p.2.2.1 with
      | none =>
        rw [hrb] at hReachOut
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hReachOut
        obtain ⟨hsp, himmS, hcont⟩ := hD p hp rt (by rw [← hReachOut] at hfind; exact hfind)
        exact reachDGood_outer_step hsp_out hsp himmS hcont
      | some _ =>
        obtain ⟨hsp, himmS, hcont⟩ :=
          hD p hp ⟨sb.join sk, none⟩ (hReachOut_some p hp (by rw [hrb]; rfl))
        have hr1 := reachDGood_outer_step hsp_out
          (analyzeMem_reach_sum next nl' baseOffK immCache (kk ls) _ p.2.2.1 rt hfind
            (SummaryPreserves.join.1 hsp).2) himmS hcont
        exact ⟨hr1.1, by rw [hr1.2.1]; exact immReqSat_nil, hr1.2.2⟩
  · intro p hp hf; rcases List.mem_append.1 hp with hp | hp
    · rw [inPre p hp]; exact InvMemGood.of_cache (hcM.filterSummary _)
    · rw [hPre_lt p hp]; exact hInvM p hp (reachOutNe p hp hf)

private theorem memLoad_wp_aux {Γ : Env} {rs : List Ty}
    {G : Ctx (MVal Val) Val} {D : Ctx Cont LCont}
    {e₁ : Expr (MVal Val) Cont rs} {eL : Expr Val LCont rs} (hwf : Wf G D e₁ eL) :
    ∀ {Q : Post rs} {X : XPost}, MemLoadWPHyp Γ Q X G D e₁ eL := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ opL k₁ kL hop _ ih =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hc himm hfrM hInvM hw
    rcases hwk.rhs_let with ⟨opk, kk, rfl, hopk, hkk⟩
    rcases hw2.rhs_let with ⟨op₂, k₂, rfl, hop2, hkk2⟩
    cases hop with | @mk sig _ code args₁ argsL hargs => cases hopk with
    | @mk _ _ _ argsk _ hargsk =>
      dsimp only [analyzeMem, memLoadSweep, applySeed, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
      rw [DiagCtx.opRel_eq hG2 hop2] at hw; dsimp only [Op.wp] at hw ⊢
      have hw1 := stepBaseOff_good ρ next baseOff hbo code (tupMKey args₁) (hargs.mkey_lt hG)
        argsL (hargs.mkey_vals hG) _ (letMVals_good hG code hargs hw)
      have hw2' := stepBaseOff_good ρ next baseOffK hboK code argsk (hargsk.k_lt hGk) argsL
        (hargsk.k_vals hGk) _ hw1
      rw [hargs.mout_vals hG]
      refine OpCode.wp_mono code _ (fun xs ⟨⟨⟨hk2, hMG⟩, hbo'⟩, hboK'⟩ => ?_) hw2'
      exact ih (letMVals ts xs next code args₁) xs (next + ts.length) nl (fupdTup ρ next xs) _ _
        immCache cache preInvOf immInvOf frame (kk (Tup.levels ts next)) (k₂ xs)
        (hkk (Tup.levels ts next) xs) (hkk2 xs xs) (hGk.freshTup xs) hMG (DiagCtx.append
          (DiagCtx.zip_self xs) hG2) hD2 hKL hDn hbo' hboK' (hfrK.upd_fupdTup xs) hfrSP
        (fun p hp hf => ⟨(hInvK p hp hf).1.upd_fupdTup xs, (hInvK p hp hf).2.upd_fupdTup xs⟩)
        hD m (hc.upd_fupdTup xs) (himm.upd_fupdTup xs) hfrM hInvM hk2
  | @load G D t a₁ aL k₁ kL ha _ ih =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hc himm hfrM hInvM hw
    rcases hwk.rhs_load with ⟨ak, kk, rfl, _, hkk⟩
    rcases hw2.rhs_load with ⟨a₂, k₂, rfl, ha2, hkk2⟩
    dsimp only [analyzeMem] at hfrSP hInvK hD hInvM ⊢; rw [memLoadSweep_load']
    dsimp only [applySeed, mstNode1]; rw [DiagCtx.argRel_eq hG2 ha2] at hw
    rcases hw with ⟨v, hv, hk⟩; obtain ⟨hakflt, hakev⟩ := resolveKey_good hbo (ha.mkey_lt hG)
    have haddr : (resolveKey baseOff a₁.mkey).eval ρ = aL.val := hakev.trans (ha.mkey_ev hG)
    have updK := fun p hp hf =>
      And.intro ((hInvK p hp hf).1.upd_one v) ((hInvK p hp hf).2.upd_one v)
    cases hlook : lookupCache (resolveKey baseOff a₁.mkey) t cache with
    | some cached =>
      dsimp only; obtain ⟨hkeyflt, hkeyev, hlow, hld⟩ := lookupCache_mem hc hlook
      rw [haddr, hv, Option.some.injEq] at hld; have hv_eq : cached.out.val = v := hld.symm
      exact ih cached v (next + 1) nl (fupd ρ next v) baseOff baseOffK immCache cache preInvOf
        immInvOf frame (kk next) (k₂ v) (hkk next v) (hkk2 v v) (hGk.cons v)
        (hG.cons_fupd hv_eq hkeyflt.mono (by rw [FKey.fev_fupd v hkeyflt, hkeyev, hv_eq])
          (hv_eq ▸ hlow.upd_one v)) (DiagCtx.cons hG2) hD2 hKL hDn (hbo.upd_fupd v)
        (hboK.upd_fupd v) (hfrK.upd_one v) hfrSP updK hD m (hc.upd_one v) (himm.upd_one v)
        hfrM hInvM hk
    | none =>
      dsimp only [wp]; rw [ha.mout_val hG]
      exact ⟨v, hv, ih (MVal.fresh v next) v (next + 1) nl (fupd ρ next v) baseOff baseOffK
        immCache _ preInvOf immInvOf frame (kk next) (k₂ v) (hkk next v) (hkk2 v v) (hGk.cons v)
        (hG.cons_fresh v) (DiagCtx.cons hG2) hD2 hKL hDn (hbo.upd_fupd v) (hboK.upd_fupd v)
        (hfrK.upd_one v) hfrSP updK hD m (hc.cons_load hakflt (by rw [haddr]; exact hv))
        (himm.upd_one v) hfrM hInvM hk⟩
  | @store G D t v₁ vL a₁ aL k₁ kL hv ha _ ih =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hc himm hfrM hInvM hw
    rcases hwk.rhs_store with ⟨vk, ak, kk, rfl, hvk, hak, hkk⟩
    rcases hw2.rhs_store with ⟨v₂, a₂, k₂, rfl, hv2, ha2, hkk2⟩
    dsimp only [analyzeMem, memLoadSweep, applySeed, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
    rw [DiagCtx.argRel_eq hG2 hv2, DiagCtx.argRel_eq hG2 ha2] at hw
    obtain ⟨hakflt, hakev⟩ := resolveKey_good hbo (ha.mkey_lt hG)
    have haddr : (resolveKey baseOff a₁.mkey).eval ρ = aL.val := hakev.trans (ha.mkey_ev hG)
    have haddrK : (resolveKey baseOffK ak).eval ρ = aL.val :=
      (resolveKey_good hboK (hak.k_lt hGk)).2.trans (hak.k_ev hGk)
    have hImm' := himm.stepImmStore (resolveKey_good hboK (hak.k_lt hGk)).1 vk vL.val
      (fun c h => by rw [h] at hvk; cases hvk; rfl) haddrK
    obtain ⟨hfrDisj, hfrSP'⟩ := SummaryPreserves.addWrite.1 hfrSP
    rw [ha.mout_val hG, hv.mout_val hG]; refine ⟨hw.1, ?_⟩
    let rK :=
      (analyzeMem next nl baseOffK (stepImmStore (resolveKey baseOffK ak) vk immCache) kk).2.1
    let rM := trieMap (fun rt => { rt with
      sum := rt.sum.addWrite ⟨resolveKey baseOffK ak, t.bytes⟩ }) rK
    have hMap : ∀ {lvl rt}, rK.find? lvl = some rt → rM.find? lvl = some
        { rt with sum := rt.sum.addWrite ⟨resolveKey baseOffK ak, t.bytes⟩ } :=
      fun hf => by simp only [rM, trieMap_find?, hf]; rfl
    refine ih (Gk := Gk) (Dk := Dk) (G₂ := G₂) (D₂ := D₂) next nl ρ baseOff baseOffK _ _ preInvOf
      immInvOf frame kk k₂ hkk hkk2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP' (fun p hp hf =>
        hInvK p hp (by rw [trieMap_find?]; cases hf' : rK.find? p.2.2.1 with
          | none => exact absurd hf' hf | some _ => simp)) (fun p hp rt hf =>
        let ⟨hsp, hi, hc⟩ := hD p hp _ (hMap hf); ⟨(SummaryPreserves.addWrite.1 hsp).2, hi, hc⟩)
      (storeMem m t aL.val vL.val) ?_ hImm' (hfrM.store_disjoint hfrK vL.val haddrK hfrDisj)
      (fun p hp hf => by cases hfind : rK.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          have hne : rM.find? p.2.2.1 ≠ none := by rw [hMap hfind]; simp
          exact (hInvM p hp hne).store_disjoint (hInvK p hp hne).1 vL.val haddrK (fun e he =>
            (SummaryPreserves.addWrite.1 (hD p hp _ (hMap hfind)).1).1 e
              (List.mem_append_left _ he))) hw.2
    split
    · next hbytes =>
      exact hc.store_push hakflt (hv.mkey_lt hG) ((hv.mkey_ev hG).trans (hv.mout_val hG).symm)
        (hv.mout_val hG) (hv.mout_val hG ▸ hv.mlow_good hG) haddr hbytes
    · exact hc.store_filter _ t aL.val vL.val haddr
  | @call G D f as bs _ args₁ argsL k₁ kL hargs _ ih =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache _ preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK _ hfrSP hInvK hD m _ _ _ hInvM hw
    rcases hwk.rhs_call with ⟨_, kk, rfl, _, hkk⟩
    rcases hw2.rhs_call with ⟨args₂, k₂, rfl, hargs2, hkk2⟩
    dsimp only [analyzeMem, memLoadSweep, mstBody, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
    have hfrNil : frame = [] := by
      cases frame with | nil => rfl | cons e _ => exact False.elim (hfrSP e List.mem_cons_self)
    subst hfrNil; rw [DiagCtx.trel_eq hG2 hargs2] at hw; rcases hw with ⟨P, E, hΓ, hP, hE⟩
    rw [hargs.mout_vals hG]; refine ⟨P, E, hΓ, fun r m' hp => ?_, hE⟩
    let rC := (analyzeMem (next + bs.length) nl baseOffK [] (kk (Tup.levels bs next))).2.1
    let rM := trieMap (fun rt => { rt with sum := .unknown }) rC
    have hMap : ∀ {lvl rt},
        rC.find? lvl = some rt → rM.find? lvl = some { rt with sum := .unknown } :=
      fun hf => by simp only [rM, trieMap_find?, hf]; rfl
    exact ih (freshMVals _ r next) r (next + _) nl (fupdTup ρ next r) baseOff baseOffK [] []
      preInvOf immInvOf [] (kk (Tup.levels _ next)) (k₂ r) (hkk (Tup.levels _ next) r) (hkk2 r r)
      (hGk.freshTup r) (hG.freshMVals r) (DiagCtx.append (DiagCtx.zip_self r) hG2) hD2 hKL hDn
      (hbo.upd_fupdTup r) (hboK.upd_fupdTup r) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun p hp hf =>
        let hm : rM.find? p.2.2.1 ≠ none := by
          rw [trieMap_find?]; cases hfd : rC.find? p.2.2.1 with
          | none => dsimp only [rC] at hfd; rw [hfd] at hf; exact absurd rfl hf | some _ => simp
        ⟨(hInvK p hp hm).1.upd_fupdTup r, (hInvK p hp hm).2.upd_fupdTup r⟩)
      (fun p hp rt hfind => let ⟨_, himmS, hcont⟩ := hD p hp _ (hMap hfind)
        ⟨fun e he => False.elim ((hD p hp _ (hMap hfind)).1 e
          ((List.mem_append.1 he).elim (List.mem_append_left _) (fun h => nomatch h))),
          himmS, hcont⟩)
      m' (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun p hp hf => by cases hfind : rC.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          intro e he
          exact False.elim ((hD p hp _ (hMap hfind)).1 e (List.mem_append_left _ he)))
      (hP r m' hp)
  | @callTable G D tbl as bs idx₁ idxL args₁ argsL k₁ kL hidx hargs _ ih =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache _ preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK _ hfrSP hInvK hD m _ _ _ hInvM hw
    rcases hwk.rhs_callTable with ⟨_, _, kk, rfl, _, _, hkk⟩
    rcases hw2.rhs_callTable with ⟨idx₂, args₂, k₂, rfl, hidx2, hargs2, hkk2⟩
    dsimp only [analyzeMem, memLoadSweep, mstBody, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
    have hfrNil : frame = [] := by
      cases frame with | nil => rfl | cons e _ => exact False.elim (hfrSP e List.mem_cons_self)
    subst hfrNil; rw [DiagCtx.argRel_eq hG2 hidx2, DiagCtx.trel_eq hG2 hargs2] at hw
    rcases hw with ⟨f, hf, P, E, hΓ, hP, hE⟩
    rw [hidx.mout_val hG, hargs.mout_vals hG]; refine ⟨f, hf, P, E, hΓ, fun r m' hp => ?_, hE⟩
    let rC := (analyzeMem (next + bs.length) nl baseOffK [] (kk (Tup.levels bs next))).2.1
    let rM := trieMap (fun rt => { rt with sum := .unknown }) rC
    have hMap : ∀ {lvl rt},
        rC.find? lvl = some rt → rM.find? lvl = some { rt with sum := .unknown } :=
      fun hf => by simp only [rM, trieMap_find?, hf]; rfl
    exact ih (freshMVals _ r next) r (next + _) nl (fupdTup ρ next r) baseOff baseOffK [] []
      preInvOf immInvOf [] (kk (Tup.levels _ next)) (k₂ r) (hkk (Tup.levels _ next) r) (hkk2 r r)
      (hGk.freshTup r) (hG.freshMVals r) (DiagCtx.append (DiagCtx.zip_self r) hG2) hD2 hKL hDn
      (hbo.upd_fupdTup r) (hboK.upd_fupdTup r) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun p hp hf =>
        let hm : rM.find? p.2.2.1 ≠ none := by
          rw [trieMap_find?]; cases hfd : rC.find? p.2.2.1 with
          | none => dsimp only [rC] at hfd; rw [hfd] at hf; exact absurd rfl hf | some _ => simp
        ⟨(hInvK p hp hm).1.upd_fupdTup r, (hInvK p hp hm).2.upd_fupdTup r⟩)
      (fun p hp rt hfind => let ⟨_, himmS, hcont⟩ := hD p hp _ (hMap hfind)
        ⟨fun e he => False.elim ((hD p hp _ (hMap hfind)).1 e
          ((List.mem_append.1 he).elim (List.mem_append_left _) (fun h => nomatch h))),
          himmS, hcont⟩)
      m' (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun p hp hf => by cases hfind : rC.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          intro e he
          exact False.elim ((hD p hp _ (hMap hfind)).1 e (List.mem_append_left _ he)))
      (hP r m' hp)
  | @stackalloc G D size align ts body₁ bodyL k₁ kL _ _ ihb ihk =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache _ preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK _ hfrSP hInvK hD m _ _ _ hInvM hw
    rcases hwk.rhs_stackalloc with ⟨bodyk, kk, rfl, hbodyk, hkk⟩
    rcases hw2.rhs_stackalloc with ⟨body₂, k₂, rfl, hbody2, hk2⟩
    dsimp only [analyzeMem, memLoadSweep, mstBody, mstNode2L, mstNode2R, wp]
      at hfrSP hInvK hD hInvM hw ⊢
    have hfrNil : frame = [] := by
      cases frame with | nil => rfl | cons e _ => exact False.elim (hfrSP e List.mem_cons_self)
    subst hfrNil
    refine ⟨hw.1, fun p bs hal hlen m_all hm done hdone => ?_⟩
    let rC := (analyzeMem (next + ts.length) nl baseOffK [] (kk (Tup.levels ts next))).2.1
    let rM := trieMap (fun rt => { rt with sum := .unknown }) rC
    have hMap : ∀ {lvl rt},
        rC.find? lvl = some rt → rM.find? lvl = some { rt with sum := .unknown } :=
      fun hf => by simp only [rM, trieMap_find?, hf]; rfl
    have hdone₂ : ∀ res m_out,
        (∃ m', (Std.ExtHashMap.sep (Eq m') (region p size)) m_out ∧ wp Γ Q X (k₂ res) m') →
        done res m_out :=
      fun res m_out ⟨m', hm', hkr⟩ =>
        hdone res m_out ⟨m', hm',
          ihk (freshMVals ts res next) res (next + ts.length) nl (fupdTup ρ next res) baseOff
            baseOffK [] [] preInvOf immInvOf [] (kk (Tup.levels ts next)) (k₂ res)
            (hkk (Tup.levels ts next) res) (hk2 res res) (hGk.freshTup res) (hG.freshMVals res)
            (DiagCtx.append (DiagCtx.zip_self res) hG2) hD2 hKL hDn
            (hbo.upd_fupdTup res) (hboK.upd_fupdTup res)
            (fun _ h => nomatch h) (fun _ h => nomatch h)
            (fun q hq hf =>
              let hm' : rM.find? q.2.2.1 ≠ none := by
                rw [trieMap_find?]; cases hfd : rC.find? q.2.2.1 with
                | none => dsimp only [rC] at hfd; rw [hfd] at hf; exact absurd rfl hf
                | some _ => simp
              ⟨(hInvK q hq hm').1.upd_fupdTup res, (hInvK q hq hm').2.upd_fupdTup res⟩)
            (fun q hq rt hfind => let ⟨_, himmS, hcont⟩ := hD q hq _ (hMap hfind)
              ⟨fun e he => False.elim ((hD q hq _ (hMap hfind)).1 e
                ((List.mem_append.1 he).elim (List.mem_append_left _) (fun h => nomatch h))),
                himmS, hcont⟩)
            m' (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
            (fun q hq hf => by cases hfind : rC.find? q.2.2.1 with
              | none => exact absurd hfind hf
              | some _ =>
                intro e he
                exact False.elim ((hD q hq _ (hMap hfind)).1 e (List.mem_append_left _ he)))
            hkr⟩
    have hD2_done : EqD [⟨ts, done, (0, done)⟩] := by
      intro q hq; rcases List.mem_singleton.1 hq with rfl; rfl
    have hKL_done : KLGood 1 [⟨ts, 0, (0, done)⟩] := by
      intro q hq; rcases List.mem_singleton.1 hq with rfl; exact ⟨rfl, Nat.zero_lt_one⟩
    have hDn_done : MLDGood 1 [⟨ts, done, (0, done)⟩] := by
      intro q hq; rcases List.mem_singleton.1 hq with rfl; exact Nat.zero_lt_one
    exact ihb (MVal.fresh (t := i64) p next) p done (0, done) (next + 1) 1
      (fupd ρ next (t := i64) p) baseOff baseOffK [] [] (fun _ => []) (fun _ => []) []
      (bodyk next 0) (body₂ p done) (hbodyk next p 0 (0, done)) (hbody2 p p done (0, done))
      (hGk.cons (t := i64) p) (hG.cons_fresh (t := i64) p) (DiagCtx.cons hG2)
      hD2_done hKL_done hDn_done
      (hbo.upd_fupd (u := i64) p) (hboK.upd_fupd (u := i64) p)
      (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun _ _ _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
      (fun q hq _ _ => by
        rcases List.mem_singleton.1 hq with rfl
        exact ⟨(fun _ h => nomatch h), immReqSat_nil, fun _ _ _ _ _ h => h⟩)
      m_all (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun _ _ _ _ h => nomatch h) (hw.2 p bs hal hlen m_all hm done hdone₂)
  | @jnz G D c₁ cL t₁ tL e₁' eL' hc _ _ iht ihe =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hcM himm hfrM hInvM hw
    rcases hwk.rhs_jnz with ⟨ck, tk, ek', rfl, _, htk, hek⟩
    rcases hw2.rhs_jnz with ⟨c₂, t₂, e₂', rfl, hc2, ht2, he2⟩
    dsimp only [analyzeMem, memLoadSweep, applySeed, mstNode2L, mstNode2R, wp]
      at hfrSP hInvK hD hInvM hw ⊢
    obtain ⟨hfrSPT, hfrSPE⟩ := SummaryPreserves.join.1 hfrSP
    rw [hc.mout_val hG]; rw [DiagCtx.argRel_eq hG2 hc2] at hw
    let rtT := (analyzeMem next nl baseOffK immCache tk).2.1
    let reE := (analyzeMem next nl baseOffK immCache ek').2.1
    have armL := memLoad_wp_jnz_arm (rA := rtT) (rJ := trieMergeWith ReachTarget.join rtT reE)
      (fun {lvl rt} hrt => by rw [trieMergeWith_find?, hrt]; cases reE.find? lvl with
        | none => exact ⟨rt, rfl, Or.inl rfl⟩
        | some rt2 => exact ⟨ReachTarget.join rt rt2, rfl, Or.inr (Or.inl ⟨rt2, rfl⟩)⟩)
      hInvK hD hInvM
    have armR := memLoad_wp_jnz_arm (rA := reE) (rJ := trieMergeWith ReachTarget.join rtT reE)
      (fun {lvl re} hre => by rw [trieMergeWith_find?, hre]; cases rtT.find? lvl with
        | none => exact ⟨re, rfl, Or.inl rfl⟩
        | some rt1 => exact ⟨ReachTarget.join rt1 re, rfl, Or.inr (Or.inr ⟨rt1, rfl⟩)⟩)
      hInvK hD hInvM
    exact ⟨fun h => iht next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame tk t₂
        htk ht2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSPT armL.1 armL.2.1 m hcM himm hfrM
        armL.2.2 (hw.1 h),
      fun h => ihe next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek' e₂'
        hek he2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSPE armR.1 armR.2.1 m hcM himm hfrM
        armR.2.2 (hw.2 h)⟩
  | @jump G D ts j₁ jL args₁ argsL hj hargs =>
    intro Q X Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache _ preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK _ _ hInvK hD m hcM himm hfrM hInvM hw
    rcases hwk.rhs_jump with ⟨jk, _, rfl, hjk, _⟩
    rcases hw2.rhs_jump with ⟨j₂, args₂, rfl, hj2, hargs2⟩
    dsimp only [analyzeMem, memLoadSweep, wp] at hInvK hD hInvM hw ⊢
    have hj2eq : j₂ = jL.2 := hD2 _ hj2
    rw [hargs.mout_vals hG]; rw [DiagCtx.trel_eq hG2 hargs2, hj2eq] at hw
    have hjkeq : jk = jL.1 := (hKL _ hjk).1
    have hfind : ((Trie.empty : Trie ReachTarget).insert jk ⟨.empty, some immCache⟩).find? jL.1 =
        some ⟨.empty, some immCache⟩ := by rw [hjkeq, Trie.find?_insert_self]
    have hne : ((Trie.empty : Trie ReachTarget).insert jk ⟨.empty, some immCache⟩).find? jL.1 ≠
        none := by rw [hfind]; simp
    obtain ⟨_, himmS, hcont⟩ := hD _ hj _ hfind
    exact hcont (vals argsL) m (hInvM _ hj hne)
      (fun r hr => by rw [← ((hInvK _ hj hne).2 r hr).2]; exact (himm _ (himmS r hr)).2) hfrM hw
  | @ret _ _ _ _ hvs =>
    intro Q X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₂ hwk hw2 _ hG hG2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩; rcases hw2.rhs_ret with ⟨vs₂, rfl, hvs2⟩
    dsimp only [memLoadSweep, wp] at hw ⊢; rw [hvs.mout_vals hG]
    rwa [DiagCtx.trel_eq hG2 hvs2] at hw
  | @exit _ _ _ _ _ _ hargs =>
    intro Q X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₂ hwk hw2 _ hG hG2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩; rcases hw2.rhs_exit with ⟨args₂, rfl, hargs2⟩
    dsimp only [memLoadSweep, wp] at hw ⊢; rw [hargs.mout_vals hG]
    rwa [DiagCtx.trel_eq hG2 hargs2] at hw
  | roAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hw2.rhs_roAddr with ⟨_, rfl, _⟩
    exact False.elim hw
  | fnAddr _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hw2.rhs_fnAddr with ⟨_, rfl, _⟩
    exact False.elim hw
  | callInd _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hw2.rhs_callInd with ⟨_, _, _, rfl, _, _, _⟩
    exact False.elim hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₂ hwk hw2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rw [hw2.rhs_hlt] at hw; rw [hwk.rhs_hlt]; exact hw
  | @group _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro Q X
    exact memLoad_wp_group (fun Js₁ Js₂ _ i xs₁ xs₂ => ihb Js₁ Js₂ i xs₁ xs₂)
      (fun Js₁ Js₂ => ihk Js₁ Js₂)

/-- Weakest-precondition preservation for `memLoadSweep`, proved via `Wf.induct`. -/
public theorem memLoad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (MVal Val) Val} {D : Ctx Cont LCont}
    {e₁ : Expr (MVal Val) Cont rs} {eL : Expr Val LCont rs} (hwf : Wf G D e₁ eL) :
    MemLoadWPHyp Γ Q X G D e₁ eL :=
  memLoad_wp_aux hwf


public theorem Func.memLoad_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.memLoad f) xs m Q X := by
  let ρ := fupdTup (fun _ _ => default) 0 xs
  have hGk0 := KGood.freshTup (ρ := fun _ _ => default) (next := 0) (Gk := [])
    (fun _ h => nomatch h) xs
  have hMG0 := MGood.freshMVals (ρ := fun _ _ => default) (next := 0) (G := [])
    (⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ : MGood _ 0 []) xs
  exact memLoad_wp (hf (MVal Val) Val Cont LCont (freshMVals as xs 0) xs)
    as.length 0 ρ .empty .empty [] [] (fun _ => []) (fun _ => []) [] (f K KL (Tup.levels as 0))
    (f Val Cont xs) (hf K Val KL LCont (Tup.levels as 0) xs) (hf Val Val Cont LCont xs xs)
    (by simpa [ρ] using hGk0) (by simpa [ρ] using hMG0) (DiagCtx.zip_self xs)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (BaseOffGood.empty ρ as.length) (BaseOffGood.empty ρ as.length) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) m
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) h

end LeanQbe.T
