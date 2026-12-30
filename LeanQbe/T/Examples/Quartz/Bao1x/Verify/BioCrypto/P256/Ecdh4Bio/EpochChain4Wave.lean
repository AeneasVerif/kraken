/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.EpochChain4

/-!
# Constructive Wave Schedule Expansion for `EpochChain4` (`Ecdh4Bio.EpochChain4Wave`)

Zero-Kraken-TCB constructive input-independent wave schedule (`chainWaveSched`) expanding static
per-block IO waves through arbitrary pure/readClk padding, proving `SchedUnblocked4` and
Core 0 completion (`wave_reaches_c0_end`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto

@[expose] public section

/-! ## 6. Constructive Input-Independent Wave Schedule (`expandWave`) -/

/-- Boolean IO-step predicate on public `BioCommKind` (input-independent!). -/
def isIoKind : BioCommKind → Bool
  | .pure | .readClk => false
  | _ => true

theorem isIoKind_of_pubObs (s : CoreStepSpec) : isIoKind s.pubObs.2.2 = isIoStep s.2.2 := by
  rcases s with ⟨_, _, op⟩
  cases op <;> rfl

/-- Number of leading `false` entries in a `List Bool`. -/
def countFalsePrefix : List Bool → Nat
  | false :: rest => 1 + countFalsePrefix rest
  | _ => 0

/-- Expand a static IO-level wave schedule into a full-step `List CoreId` schedule by flushing
all leading `.pure`/`.readClk` steps on each core before its next IO step. -/
def expandWave (ioFlags : CoreId → List Bool) : List CoreId → Vec4 Nat → List CoreId
  | [], _ => []
  | cid :: rest, p =>
    let nPure := countFalsePrefix ((ioFlags cid).drop (p.get cid))
    List.replicate nPure cid ++ [cid] ++ expandWave ioFlags rest (p.set cid (p.get cid + nPure + 1))

private theorem schedProgress4_append (s₁ s₂ : List CoreId) (p : Vec4 Nat) :
    schedProgress4 (s₁ ++ s₂) p = schedProgress4 s₂ (schedProgress4 s₁ p) := by
  induction s₁ generalizing p with
  | nil => rfl
  | cons c rest ih => exact ih _

private theorem schedProgress4_replicate (n : Nat) (cid : CoreId) (p : Vec4 Nat) :
    schedProgress4 (List.replicate n cid) p = p.set cid (p.get cid + n) := by
  induction n generalizing p with
  | zero =>
    apply vec4_ext; intro c
    by_cases h : c = cid
    · subst h; simp [schedProgress4, vec4_set_get_same]
    · simp [schedProgress4, vec4_set_get_ne _ h]
  | succ k ih =>
    simp only [List.replicate_succ, schedProgress4, ih]
    apply vec4_ext; intro c
    by_cases h : c = cid
    · subst h; rw [vec4_set_get_same, vec4_set_get_same, vec4_set_get_same]; omega
    · rw [vec4_set_get_ne _ h, vec4_set_get_ne _ h, vec4_set_get_ne _ h]

private theorem schedUnblocked4_append {tr : CoreId → List CoreStepSpec}
    {Inv : Vec4 Nat → BioSharedState → Prop} {s₁ s₂ : List CoreId} {p : Vec4 Nat}
    (h1 : SchedUnblocked4 tr Inv s₁ p)
    (h2 : SchedUnblocked4 tr Inv s₂ (schedProgress4 s₁ p)) :
    SchedUnblocked4 tr Inv (s₁ ++ s₂) p := by
  induction s₁ generalizing p with
  | nil => exact h2
  | cons c rest ih =>
    rcases h1 with ⟨hk, hr, hrest⟩
    exact ⟨hk, hr, ih hrest h2⟩

private theorem countFalsePrefix_le (bs : List Bool) : countFalsePrefix bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.zero_le _
  | cons b tl ih =>
    cases b with
    | true => exact Nat.zero_le _
    | false => simp only [countFalsePrefix, List.length_cons]; omega

private theorem countFalsePrefix_spec (bs : List Bool) :
    (∀ i, i < countFalsePrefix bs → bs[i]? = some false) ∧
    (countFalsePrefix bs < bs.length → bs[countFalsePrefix bs]? = some true) := by
  induction bs with
  | nil => simp [countFalsePrefix]
  | cons b rest ih =>
    cases b with
    | true => simp [countFalsePrefix]
    | false =>
      simp only [countFalsePrefix]
      constructor
      · intro i hi
        cases i with
        | zero => rfl
        | succ j => exact ih.1 j (by omega)
      · intro hlt
        simp only [Nat.add_comm 1]
        exact ih.2 (by simp at hlt; omega)

private theorem schedUnblocked4_pure_replicate {tr : CoreId → List CoreStepSpec}
    {Inv : Vec4 Nat → BioSharedState → Prop} {cid : CoreId} {p : Vec4 Nat} {n : Nat}
    (hle : p.get cid + n ≤ (tr cid).length)
    (hpure : ∀ i, i < n → ∃ hk : p.get cid + i < (tr cid).length,
      isIoStep ((tr cid)[p.get cid + i]'hk).2.2 = false) :
    SchedUnblocked4 tr Inv (List.replicate n cid) p := by
  induction n generalizing p with
  | zero => trivial
  | succ k ih =>
    rcases hpure 0 (Nat.zero_lt_succ k) with ⟨hk0, hf0⟩
    have hk : p.get cid < (tr cid).length := by omega
    refine ⟨hk, fun _ _ => ?_, ?_⟩
    · cases hop : ((tr cid)[p.get cid]'hk).2.2 <;>
        (have : ((tr cid)[p.get cid + 0]'hk0).2.2 = ((tr cid)[p.get cid]'hk).2.2 := by congr 1
         rw [this, hop] at hf0; simp [isIoStep] at hf0) <;> trivial
    · refine ih (by rw [vec4_set_get_same]; omega) fun i hi => ?_
      rcases hpure (i + 1) (by omega) with ⟨hk', hf'⟩
      have heq : (p.set cid (p.get cid + 1)).get cid + i = p.get cid + (i + 1) := by
        rw [vec4_set_get_same]; omega
      refine ⟨heq ▸ hk', ?_⟩
      have hge : (tr cid)[(p.set cid (p.get cid + 1)).get cid + i]'(heq ▸ hk') =
          (tr cid)[p.get cid + (i + 1)]'hk' := by
        simp only [heq]
      rw [hge]
      exact hf'

private theorem ioCountOf_take_add_pure {xs : List CoreStepSpec} {pos n : Nat}
    (hle : pos + n ≤ xs.length)
    (hpure : ∀ i, i < n → ∃ hk : pos + i < xs.length, isIoStep (xs[pos + i]'hk).2.2 = false) :
    ioCountOf (xs.take (pos + n)) = ioCountOf (xs.take pos) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases hpure k (by omega) with ⟨hkk, hfk⟩
    have htake : xs.take (pos + (k + 1)) = xs.take (pos + k) ++ [xs[pos + k]'hkk] := by
      rw [← Nat.add_assoc]
      exact list_take_succ_core (List.getElem?_eq_getElem hkk)
    rw [htake, ioCountOf_append, ih (by omega) (fun i hi => hpure i (by omega))]
    simp [ioCountOf, hfk]

/-- Single-block wave readiness + progress soundness under `ChainFullInv`! -/
private theorem expandWave_block {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    {ioFlags : CoreId → List Bool}
    (hval : ChainValid chain)
    (hstrip : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps chain c)
    (hflags : ∀ c : CoreId, ioFlags c = (tr c).map (fun s => isIoStep s.2.2))
    {idx : Nat} (hidx : idx < chain.length) :
    ∀ (w : List CoreId) (p : Vec4 Nat) (pushed popped : FifoId → Nat) (ev1 : BitVec 24),
      let B := chain[idx].1
      let pre := chainPrefixVec chain idx
      let q := vec4Sub (ioProgOf tr p) pre
      (∀ c : CoreId, p.get c ≤ (tr c).length) →
      vec4Le pre (ioProgOf tr p) = true →
      checkWaveAux B w q pushed popped ev1 = true →
      (∀ f, pushed f = blockPushes B f q) →
      (∀ f, popped f = blockPops B f q) →
      (∀ b : Fin 24, ev1.getLsbD b.val = true →
        B.initEv1.getLsbD b.val = true ∨
        ∃ c k, (B.ops c)[k]? = some (BlockOp.evSet b) ∧ k < q.get c) →
      SchedUnblocked4 tr (ChainFullInv chain tr) (expandWave ioFlags w p) p ∧
      (let pEnd := schedProgress4 (expandWave ioFlags w p) p
       (∀ c : CoreId, pEnd.get c ≤ (tr c).length) ∧
       ioProgOf tr pEnd = chainPrefixVec chain (idx + 1)) := by
  rcases chainValid_at hval hidx with ⟨hchk, _, _⟩
  rcases block_extract_checks hchk with ⟨_, _, hnd, _, _⟩
  intro w
  induction w with
  | nil =>
    intro p pushed popped ev1
    dsimp only
    intro hle hpreLe hw _ _ _
    have hqEnd : vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx) = chain[idx].1.endProg :=
      (vec4Eq_iff _ _).mp hw
    refine ⟨trivial, hle, ?_⟩
    dsimp only [expandWave, schedProgress4]
    apply vec4_ext; intro c
    have h1 := congrArg (fun v : Vec4 Nat => v.get c) hqEnd
    rw [vec4Sub_get, chainPrefixVec_get, endProg_get] at h1
    have h2 := (vec4Le_iff _ _).mp hpreLe c
    rw [chainPrefixVec_get] at h2 ⊢
    rw [chainPrefixLen_succ hidx c]
    omega
  | cons cid rest ih =>
    intro p pushed popped ev1
    dsimp only
    intro hle hpreLe hw hpu hpo hev
    simp only [checkWaveAux] at hw
    let B := chain[idx].1
    let pre := chainPrefixVec chain idx
    let q := vec4Sub (ioProgOf tr p) pre
    cases hget : (B.ops cid)[q.get cid]? with
    | none => rw [hget] at hw; cases hw
    | some op =>
      rw [hget] at hw
      dsimp only at hw
      have hltOp : q.get cid < (chain[idx].1.ops cid).length :=
        (List.getElem?_eq_some_iff.mp hget).1
      have hltIo : (ioProgOf tr p).get cid < (chainIoOps chain cid).length := by
        rw [chainIoOps_split hidx cid]
        simp only [List.length_append, List.length_map, chainIoOps_length_eq_prefixLen]
        rw [vec4Sub_get, chainPrefixVec_get] at hltOp
        have hge := (vec4Le_iff _ _).mp hpreLe cid
        rw [chainPrefixVec_get] at hge
        omega
      let nPure := countFalsePrefix ((ioFlags cid).drop (p.get cid))
      have hflSpec := countFalsePrefix_spec ((ioFlags cid).drop (p.get cid))
      have hdropLen : ((ioFlags cid).drop (p.get cid)).length = (tr cid).length - p.get cid := by
        rw [List.length_drop, hflags cid, List.length_map]
      have hnPureLe : p.get cid + nPure ≤ (tr cid).length := by
        have h1 : nPure ≤ ((ioFlags cid).drop (p.get cid)).length := countFalsePrefix_le _
        have h2 := hle cid
        omega
      have hpureSteps : ∀ i, i < nPure → ∃ hk : p.get cid + i < (tr cid).length,
          isIoStep ((tr cid)[p.get cid + i]'hk).2.2 = false := fun i hi => by
        have hltI : p.get cid + i < (tr cid).length := by omega
        refine ⟨hltI, ?_⟩
        have hgi := hflSpec.1 i hi
        rw [List.getElem?_drop, hflags cid, List.getElem?_map,
          List.getElem?_eq_getElem hltI] at hgi
        injection hgi with h'
      have hioPureEq : ioCountOf ((tr cid).take (p.get cid + nPure)) =
          ioCountOf ((tr cid).take (p.get cid)) :=
        ioCountOf_take_add_pure hnPureLe hpureSteps
      have hltAtIo : p.get cid + nPure < (tr cid).length := by
        apply lt_length_of_ioCount_lt hnPureLe
        rw [hioPureEq]
        have hcnt : ioCountOf ((tr cid).take (p.get cid)) = (ioProgOf tr p).get cid := by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
        rw [hcnt, ← stripPureOps_length, hstrip cid]
        exact hltIo
      have hisIoAt : isIoStep ((tr cid)[p.get cid + nPure]'hltAtIo).2.2 = true := by
        have hgt : ((ioFlags cid).drop (p.get cid))[nPure]? = some true := hflSpec.2 (by omega)
        rw [List.getElem?_drop, hflags cid, List.getElem?_map,
          List.getElem?_eq_getElem hltAtIo] at hgt
        injection hgt with h'
      let pMid := p.set cid (p.get cid + nPure)
      let pNext := p.set cid (p.get cid + nPure + 1)
      have hioMid : ioProgOf tr pMid = ioProgOf tr p := by
        apply vec4_ext; intro c
        have hgetC : ∀ v : Vec4 Nat, (ioProgOf tr v).get c = ioCountOf ((tr c).take (v.get c)) :=
          fun v => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
        rw [hgetC pMid, hgetC p]
        by_cases hc : c = cid
        · subst hc; rw [vec4_set_get_same]; exact hioPureEq
        · rw [vec4_set_get_ne _ hc]
      have hioNext : ioProgOf tr pNext = (ioProgOf tr p).set cid ((ioProgOf tr p).get cid + 1) := by
        have hpEq : pNext = pMid.set cid (pMid.get cid + 1) := by
          apply vec4_ext; intro c
          by_cases hc : c = cid
          · subst hc; rw [vec4_set_get_same, vec4_set_get_same, vec4_set_get_same]
          · rw [vec4_set_get_ne _ hc, vec4_set_get_ne _ hc, vec4_set_get_ne _ hc]
        rw [hpEq, ioProgOf_set_succ tr pMid cid (by
          rw [vec4_set_get_same]; exact List.getElem?_eq_getElem hltAtIo)]
        simp only [hisIoAt, ↓reduceIte, hioMid]
      have hspecAt : ((tr cid)[p.get cid + nPure]'hltAtIo).2.2 = op.toBioIoOp chain[idx].2 := by
        have h1 : (chainIoOps chain cid)[(ioProgOf tr p).get cid]? =
            some ((tr cid)[p.get cid + nPure]'hltAtIo).2.2 := by
          rw [← hstrip cid]
          have h2 := stripPureOps_get_of_io (List.getElem?_eq_getElem hltAtIo) hisIoAt
          have hcnt : (ioProgOf tr p).get cid = ioCountOf ((tr cid).take (p.get cid)) := by
            rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
          rwa [hcnt, ← hioPureEq]
        rw [chainIoOps_split hidx cid] at h1
        have hpreLen := chainIoOps_length_eq_prefixLen chain idx cid
        have hgePre : chainPrefixLen chain idx cid ≤ (ioProgOf tr p).get cid := by
          have h := (vec4Le_iff _ _).mp hpreLe cid
          rwa [chainPrefixVec_get] at h
        have hltMid : (ioProgOf tr p).get cid <
            (chainIoOps (chain.take idx) cid ++
              (chain[idx].1.ops cid).map (·.toBioIoOp chain[idx].2)).length := by
          simp only [List.length_append, List.length_map, hpreLen]
          rw [vec4Sub_get, chainPrefixVec_get] at hltOp
          omega
        rw [List.getElem?_append_left hltMid,
          List.getElem?_append_right (by rw [hpreLen]; exact hgePre),
          List.getElem?_map, hpreLen] at h1
        have hqSub : (ioProgOf tr p).get cid - chainPrefixLen chain idx cid = q.get cid := by
          rw [vec4Sub_get, chainPrefixVec_get]
        rw [hqSub, hget] at h1
        injection h1 with h'
        exact h'.symm
      have hreadyAt : ∀ sh, ChainFullInv chain tr pMid sh →
          bioOpReady ((tr cid)[pMid.get cid]'(by rw [vec4_set_get_same]; exact hltAtIo)).2.2 sh :=
            by
        intro sh hinvMid
        unfold ChainFullInv at hinvMid
        rw [hioMid] at hinvMid
        rcases hinvMid with ⟨idx', hidx', tok', _, _, _, hpreLe', hbi', hneEnd'⟩
        -- Since `q` is strictly inside block `idx` (`q.get cid < (B.ops cid).length`) and
        -- `ioProgOf tr p` has `pre(idx) ≤ ioProgOf tr p`, we MUST have `idx' = idx`!
        have hidxEq : idx' = idx := by
          by_cases hneIdx : idx' = idx
          · exact hneIdx
          · exfalso
            rcases Nat.lt_or_gt_of_ne hneIdx with hltI | hgtI
            · have hleI : (ioProgOf tr p).get 3 ≤ chainPrefixLen chain (idx' + 1) 3 := by
                have h1 := hbi'.1 3
                rw [vec4Sub_get, chainPrefixVec_get] at h1
                have h2 := (vec4Le_iff _ _).mp hpreLe' 3
                rw [chainPrefixVec_get] at h2
                rw [chainPrefixLen_succ hidx' 3]
                omega
              have hgeIdx : chainPrefixLen chain (idx' + 1) 3 ≤ chainPrefixLen chain idx 3 := by
                unfold chainPrefixLen
                have htake : chain.take idx =
                    chain.take (idx' + 1) ++ (chain.take idx).drop (idx' + 1) := by
                  have h1 := (List.take_append_drop (idx' + 1) (chain.take idx)).symm
                  rw [List.take_take] at h1
                  rwa [Nat.min_eq_left (show idx' + 1 ≤ idx by omega)] at h1
                rw [htake, List.map_append, List.sum_append]
                omega
              have hge3 := (vec4Le_iff _ _).mp hpreLe 3
              rw [chainPrefixVec_get] at hge3
              have hq3Eq : (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx')).get 3 =
                  (chain[idx'].1.ops 3).length := by
                rw [vec4Sub_get, chainPrefixVec_get]
                have h2 := (vec4Le_iff _ _).mp hpreLe' 3
                rw [chainPrefixVec_get] at h2
                rw [chainPrefixLen_succ hidx' 3] at hleI hgeIdx
                omega
              rcases chainValid_at hval hidx' with ⟨hchk', _, htr'⟩
              rcases htr' (by omega) with ⟨_, _, b', hbar', _⟩
              exact hneEnd' (by omega) (blockInv_barrier_exit hchk' hbar' hbi' hq3Eq)
            · have hgeC : chainPrefixLen chain (idx + 1) cid ≤ (ioProgOf tr p).get cid := by
                have h1 := (vec4Le_iff _ _).mp hpreLe' cid
                rw [chainPrefixVec_get] at h1
                have hgeIdx : chainPrefixLen chain (idx +
                  1) cid ≤ chainPrefixLen chain idx' cid := by
                  unfold chainPrefixLen
                  have htake : chain.take idx' =
                      chain.take (idx + 1) ++ (chain.take idx').drop (idx + 1) := by
                    have h1 := (List.take_append_drop (idx + 1) (chain.take idx')).symm
                    rw [List.take_take] at h1
                    rwa [Nat.min_eq_left (show idx + 1 ≤ idx' by omega)] at h1
                  rw [htake, List.map_append, List.sum_append]
                  omega
                omega
              rw [chainPrefixLen_succ hidx cid] at hgeC
              rw [vec4Sub_get, chainPrefixVec_get] at hltOp
              omega
        subst idx'
        have hmidSame : pMid.get cid = p.get cid + nPure := vec4_set_get_same p cid _
        have heqOp : ((tr cid)[pMid.get cid]'(by rw [vec4_set_get_same]; exact hltAtIo)).2.2 =
            op.toBioIoOp chain[idx].2 := by
          have hge : (tr cid)[pMid.get cid]'(by rw [vec4_set_get_same]; exact hltAtIo) =
              (tr cid)[p.get cid + nPure]'hltAtIo := by
            simp only [hmidSame]
          rw [hge]
          exact hspecAt
        rw [heqOp, bioOpReady_congr op chain[idx].2 tok' sh]
        cases hop : op with
        | push fid tok isAny =>
          rw [hop] at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have hlt9 : blockPushes B fid q < blockPops B fid q + 9 := by
            rw [← hpu fid, ← hpo fid]; exact hw.1.2
          have ⟨hpoLe, _, hent⟩ := hbi'.2.2.2.1 fid
          have hlen9 : (sh.fifos.get fid).entries.length < 9 := by
            rw [hent, List.length_map, List.length_drop, List.length_range]
            exact Nat.sub_lt_left_of_lt_add hpoLe hlt9
          cases isAny <;> simp [BlockOp.toBioIoOp, bioOpReady, BioFifo.writable, bioFifoDepth,
            hlen9]
        | pop fid tok =>
          rw [hop] at hw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          have hltPu : blockPops B fid q < blockPushes B fid q := by
            rw [← hpu fid, ← hpo fid]; exact hw.1.2
          have ⟨_, _, hent⟩ := hbi'.2.2.2.1 fid
          have hpos : 0 < (sh.fifos.get fid).entries.length := by
            rw [hent, List.length_map, List.length_drop, List.length_range]
            change blockPops chain[idx].1 fid (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)) <
              blockPushes chain[idx].1 fid
                (vec4Sub (ioProgOf tr p) (chainPrefixVec chain idx)) at hltPu
            omega
          cases h0 : (sh.fifos.get fid).entries with
          | nil => rw [h0] at hpos; cases hpos
          | cons _ _ => simp [BlockOp.toBioIoOp, bioOpReady, BioFifo.readable, h0]
        | evWait b =>
          rw [hop] at hw hget
          simp only [Bool.and_eq_true] at hw
          have hnc := hnd cid
          unfold checkNeedCore at hnc
          simp only [Bool.and_eq_true] at hnc
          have hst := List.all_eq_true.mp hnc.2 (q.get cid) (List.mem_range.mpr hltOp)
          rw [hget] at hst
          simp only [Bool.and_eq_true] at hst
          have hbit : sh.eventBits.getLsbD b.val = true := by
            cases h1 : chain[idx].1.initEv1.getLsbD b.val
            · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                beq_iff_eq] at hst
              rcases hst.2 with ⟨hcnt1, hfind⟩
              cases hf : findEvSet chain[idx].1 b with
              | none => rw [hf] at hfind; cases hfind
              | some ps =>
                rcases ps with ⟨sc, sk⟩
                rw [hf] at hfind
                simp only [Bool.and_eq_true] at hfind
                have hskGet := findEvSet_sound hf
                rcases hev b hw.1 with h1' | ⟨c, k, hkSet, hltK⟩
                · rw [h1] at h1'; cases h1'
                · rcases countEvSet_unique hcnt1 hskGet hkSet with ⟨rfl, rfl⟩
                  refine (hbi'.2.2.2.2 b).2.1 sc sk hskGet hltK fun c' k' m' hk' hm' => ?_
                  rcases allClrsOrdForWait_spec hfind.1.1.2 hk' hm' with hpre | hpost
                  · exact .inr hpre
                  · left
                    exact Classical.byContradiction fun hlt' => by
                      have hlt'' : k' < q.get c' := Nat.lt_of_not_ge hlt'
                      have hmn := vec4Le_trans (need_mono (hnd c') (a := k') (b :=
                        q.get c') (by omega) (hbi'.1 c')) (hbi'.2.1 c')
                      have hcid : ((chain[idx].1.need c').getD k' ⟨0, 0, 0,
                        0⟩).get cid ≤ q.get cid :=
                        (vec4Le_iff _ _).mp hmn cid
                      omega
            · simp only [h1, ↓reduceIte, Bool.and_eq_true] at hst
              refine (hbi'.2.2.2.2 b).1 h1 fun c' k' m' hk' hm' => ?_
              have hpost := allClrsAfter_spec hst.2.1 hk' hm'
              exact Classical.byContradiction fun hlt' => by
                have hlt'' : k' < q.get c' := Nat.lt_of_not_ge hlt'
                have hmn := vec4Le_trans (need_mono (hnd c') (a := k') (b :=
                  q.get c') (by omega) (hbi'.1 c')) (hbi'.2.1 c')
                have hcid : ((chain[idx].1.need c').getD k' ⟨0, 0, 0, 0⟩).get cid ≤ q.get cid :=
                  (vec4Le_iff _ _).mp hmn cid
                omega
          exact (aggregatedEvents_getLsbD sh b).mpr hbit
        | evSet _ => trivial
        | evClr _ => trivial
        | halt => trivial
      have hpreLeNext : vec4Le pre (ioProgOf tr pNext) = true := by
        rw [hioNext]; exact vec4Le_set_succ pre (ioProgOf tr p) cid hpreLe
      have hqNext : vec4Sub (ioProgOf tr pNext) pre = q.set cid (q.get cid + 1) := by
        rw [hioNext]; exact vec4Sub_set_succ (ioProgOf tr p) pre cid hpreLe
      have hleNext : ∀ c : CoreId, pNext.get c ≤ (tr c).length := fun c => by
        by_cases hc : c = cid
        · subst hc; rw [vec4_set_get_same]; omega
        · rw [vec4_set_get_ne _ hc]; exact hle c
      have hqLeNext : vec4Le q (q.set cid (q.get cid + 1)) = true :=
        (vec4Le_iff _ _).mpr fun c => by
          by_cases hc : c = cid
          · subst hc; rw [vec4_set_get_same]; omega
          · rw [vec4_set_get_ne _ hc]; exact Nat.le_refl _
      have hevMono : ∀ b : Fin 24, ev1.getLsbD b.val = true →
          B.initEv1.getLsbD b.val = true ∨
          ∃ c k, (B.ops c)[k]? = some (BlockOp.evSet b) ∧ k < (q.set cid (q.get cid + 1)).get c :=
        fun b hb => (hev b hb).imp id fun ⟨c, k, hk, hlt⟩ =>
          ⟨c, k, hk, Nat.lt_of_lt_of_le hlt ((vec4Le_iff _ _).mp hqLeNext c)⟩
      have hrestRes : SchedUnblocked4 tr (ChainFullInv chain tr)
        (expandWave ioFlags rest pNext) pNext ∧
          (let pEnd := schedProgress4 (expandWave ioFlags rest pNext) pNext
           (∀ c : CoreId, pEnd.get c ≤ (tr c).length) ∧
           ioProgOf tr pEnd = chainPrefixVec chain (idx + 1)) := by
        cases hop : op with
        | push fid tok isAny =>
          rw [hop] at hw hget
          simp only [Bool.and_eq_true] at hw
          refine ih pNext (fun f => if f == fid then pushed f + 1 else pushed f) popped ev1
            hleNext hpreLeNext (hqNext.symm ▸ hw.2) (fun f => ?_) (fun f => ?_)
              (hqNext.symm ▸ hevMono)
          · rw [hqNext, blockPushes_set_succ B f q cid hget, ← hpu f]
            dsimp only [opPushDelta]
            by_cases hf : f = fid
            · subst hf; simp
            · simp [beq_false_of_ne hf, beq_false_of_ne (Ne.symm hf)]
          · rw [hqNext, blockPops_set_succ B f q cid hget, ← hpo f]; rfl
        | pop fid tok =>
          rw [hop] at hw hget
          simp only [Bool.and_eq_true] at hw
          refine ih pNext pushed (fun f => if f == fid then popped f + 1 else popped f) ev1
            hleNext hpreLeNext (hqNext.symm ▸ hw.2) (fun f => ?_) (fun f => ?_)
              (hqNext.symm ▸ hevMono)
          · rw [hqNext, blockPushes_set_succ B f q cid hget, ← hpu f]; rfl
          · rw [hqNext, blockPops_set_succ B f q cid hget, ← hpo f]
            dsimp only [opPopDelta]
            by_cases hf : f = fid
            · subst hf; simp
            · simp [beq_false_of_ne hf, beq_false_of_ne (Ne.symm hf)]
        | evSet b =>
          rw [hop] at hw hget
          refine ih pNext pushed popped (ev1 ||| (1#24 <<< b.val))
            hleNext hpreLeNext (hqNext.symm ▸ hw)
            (fun f => by rw [hqNext, blockPushes_set_succ B f q cid hget, ← hpu f]; rfl)
            (fun f => by rw [hqNext, blockPops_set_succ B f q cid hget, ← hpo f]; rfl)
            (hqNext.symm ▸ fun b' hb' => ?_)
          simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hb'
          rcases hb' with hpreB | hshB
          · exact hevMono b' hpreB
          · have hbe : b' = b := by
              by_cases hneB : b' = b
              · exact hneB
              · exfalso
                have hlt' : b'.val < 24 := b'.isLt
                simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hlt', decide_true,
                  Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not] at hshB
                have hneV : b'.val - b.val ≠ 0 := fun h => hneB (Fin.ext (by omega))
                exact hneV (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hshB.2.2)
            subst hbe
            exact .inr ⟨cid, q.get cid, hget, by rw [vec4_set_get_same]; omega⟩
        | evClr m =>
          rw [hop] at hw hget
          refine ih pNext pushed popped (ev1 &&& ~~~m)
            hleNext hpreLeNext (hqNext.symm ▸ hw)
            (fun f => by rw [hqNext, blockPushes_set_succ B f q cid hget, ← hpu f]; rfl)
            (fun f => by rw [hqNext, blockPops_set_succ B f q cid hget, ← hpo f]; rfl)
            (hqNext.symm ▸ fun b' hb' => by
              simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hb'
              exact hevMono b' hb'.1)
        | evWait b =>
          rw [hop] at hw hget
          simp only [Bool.and_eq_true] at hw
          exact ih pNext pushed popped ev1 hleNext hpreLeNext (hqNext.symm ▸ hw.2)
            (fun f => by rw [hqNext, blockPushes_set_succ B f q cid hget, ← hpu f]; rfl)
            (fun f => by rw [hqNext, blockPops_set_succ B f q cid hget, ← hpo f]; rfl)
            (hqNext.symm ▸ hevMono)
        | halt =>
          rw [hop] at hw hget
          simp only [Bool.and_eq_true] at hw
          exact ih pNext pushed popped ev1 hleNext hpreLeNext (hqNext.symm ▸ hw.2)
            (fun f => by rw [hqNext, blockPushes_set_succ B f q cid hget, ← hpu f]; rfl)
            (fun f => by rw [hqNext, blockPops_set_succ B f q cid hget, ← hpo f]; rfl)
            (hqNext.symm ▸ hevMono)
      have hprogPre : schedProgress4 (List.replicate nPure cid ++ [cid]) p = pNext := by
        rw [schedProgress4_append, schedProgress4_replicate]
        dsimp only [schedProgress4]
        apply vec4_ext; intro c
        by_cases hc : c = cid
        · subst hc; rw [vec4_set_get_same, vec4_set_get_same, vec4_set_get_same]
        · rw [vec4_set_get_ne _ hc, vec4_set_get_ne _ hc, vec4_set_get_ne _ hc]
      have hunbPre : SchedUnblocked4 tr (ChainFullInv chain tr) (List.replicate nPure cid ++
        [cid]) p := by
        refine schedUnblocked4_append (schedUnblocked4_pure_replicate hnPureLe hpureSteps) ?_
        rw [schedProgress4_replicate]
        exact ⟨by rw [vec4_set_get_same]; exact hltAtIo, hreadyAt, trivial⟩
      refine ⟨?_, ?_⟩
      · unfold expandWave
        refine schedUnblocked4_append hunbPre ?_
        rw [hprogPre]
        exact hrestRes.1
      · unfold expandWave
        rw [schedProgress4_append, hprogPre]
        exact hrestRes.2

/-- Full-chain constructive wave schedule (depends ONLY on `ioFlags` and static `EpochBlock4`s!). -/
def chainWaveSched (ioFlags : CoreId → List Bool) (blocks : List EpochBlock4) : List CoreId :=
  expandWave ioFlags (blocks.map (·.wave)).flatten ⟨0, 0, 0, 0⟩

private theorem expandWave_append (ioFlags : CoreId →
    List Bool) (w₁ w₂ : List CoreId) (p : Vec4 Nat) :
    expandWave ioFlags (w₁ ++ w₂) p =
      expandWave ioFlags w₁ p ++
        expandWave ioFlags w₂ (schedProgress4 (expandWave ioFlags w₁ p) p) := by
  induction w₁ generalizing p with
  | nil => rfl
  | cons cid rest ih =>
    have hprog : schedProgress4
      (List.replicate (countFalsePrefix ((ioFlags cid).drop (p.get cid))) cid ++ [cid]) p =
        p.set cid (p.get cid + countFalsePrefix ((ioFlags cid).drop (p.get cid)) + 1) := by
      rw [schedProgress4_append, schedProgress4_replicate]
      dsimp only [schedProgress4]
      apply vec4_ext; intro c
      by_cases hc : c = cid
      · subst hc; rw [vec4_set_get_same, vec4_set_get_same, vec4_set_get_same]
      · rw [vec4_set_get_ne _ hc, vec4_set_get_ne _ hc, vec4_set_get_ne _ hc]
    rw [List.cons_append, expandWave, expandWave]
    dsimp only
    rw [ih, schedProgress4_append, hprog]
    simp only [List.append_assoc]

/-- Full-chain wave soundness: `chainWaveSched` is unconditionally unblocked under `ChainFullInv`
and drives Core 0 all the way to `(tr 0).length` (assuming Core 0's last step is an IO/halt op)! -/
theorem chainWaveSched_sound {chain : List ChainEntry} {tr : CoreId → List CoreStepSpec}
    {ioFlags : CoreId → List Bool}
    (hval : ChainValid chain)
    (hstrip : ∀ c : CoreId, stripPureOps (tr c) = chainIoOps chain c)
    (hflags : ∀ c : CoreId, ioFlags c = (tr c).map (fun s => isIoStep s.2.2))
    (hlastIo0 : ∀ s, (tr 0).getLast? = some s → isIoStep s.2.2 = true) :
    SchedUnblocked4 tr (ChainFullInv chain tr)
      (chainWaveSched ioFlags (chain.map (·.1))) ⟨0, 0, 0, 0⟩ ∧
    (schedProgress4 (chainWaveSched ioFlags (chain.map (·.1))) ⟨0, 0, 0, 0⟩).get 0 =
      (tr 0).length := by
  have hwalk : ∀ (k : Nat) (hk : k ≤ chain.length),
      let wPref := ((chain.take k).map (·.1.wave)).flatten
      SchedUnblocked4 tr (ChainFullInv chain tr) (expandWave ioFlags wPref ⟨0, 0, 0, 0⟩) ⟨0, 0, 0,
        0⟩ ∧
      (let pEnd := schedProgress4 (expandWave ioFlags wPref ⟨0, 0, 0, 0⟩) ⟨0, 0, 0, 0⟩
       (∀ c : CoreId, pEnd.get c ≤ (tr c).length) ∧
       ioProgOf tr pEnd = chainPrefixVec chain k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨trivial,
        fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _,
        by simp [expandWave, schedProgress4, ioProgOf, ioCountOf, chainPrefixVec, chainPrefixLen]⟩
    | succ j ih =>
      intro hsucc
      have hj : j < chain.length := by omega
      rcases ih (by omega) with ⟨hunbPre, hlePre, hioPre⟩
      let wPref := ((chain.take j).map (·.1.wave)).flatten
      let pMid := schedProgress4 (expandWave ioFlags wPref ⟨0, 0, 0, 0⟩) ⟨0, 0, 0, 0⟩
      have hwSplit : ((chain.take (j + 1)).map (·.1.wave)).flatten =
          wPref ++ chain[j].1.wave := by
        rw [list_take_succ_entry hj, List.map_append, List.flatten_append]
        simp [wPref]
      have hsub0 : vec4Sub (ioProgOf tr pMid) (chainPrefixVec chain j) = ⟨0, 0, 0, 0⟩ := by
        rw [hioPre]
        apply vec4_ext; intro c
        rw [vec4Sub_get, Nat.sub_self]
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
      rcases chainValid_at hval hj with ⟨hchk, _, _⟩
      have hwaveJ := (block_extract_checks hchk).2.2.2.2
      rcases expandWave_block hval hstrip hflags hj chain[j].1.wave pMid
          chain[j].1.initTok (fun _ => 0) chain[j].1.initEv1 hlePre
          (by rw [hioPre]; exact (vec4Le_iff _ _).mpr fun _ => Nat.le_refl _)
          (hsub0.symm ▸ hwaveJ)
          (fun f => by rw [hsub0]; simp [blockPushes, countPushes])
          (fun f => by rw [hsub0]; simp [blockPops, countPops])
          (fun b hb => .inl hb) with ⟨hunbBlk, hleBlk, hioBlk⟩
      dsimp only
      rw [hwSplit, expandWave_append]
      refine ⟨schedUnblocked4_append hunbPre hunbBlk, ?_, ?_⟩
      · rw [schedProgress4_append]; exact hleBlk
      · rw [schedProgress4_append]; exact hioBlk
  rcases hwalk chain.length (Nat.le_refl _) with ⟨hunb, hleEnd, hioEnd⟩
  have hwAll : ((chain.take chain.length).map (·.1.wave)).flatten =
      ((chain.map (·.1)).map (·.wave)).flatten := by
    rw [List.take_length, List.map_map]; rfl
  rw [hwAll] at hunb hleEnd hioEnd
  refine ⟨hunb, ?_⟩
  let pEnd := schedProgress4 (chainWaveSched ioFlags (chain.map (·.1))) ⟨0, 0, 0, 0⟩
  have hle0 : pEnd.get 0 ≤ (tr 0).length := hleEnd 0
  by_cases hne0 : pEnd.get 0 = (tr 0).length
  · exact hne0
  · exfalso
    have hlt0 : pEnd.get 0 < (tr 0).length := by omega
    have hio0 : ioCountOf ((tr 0).take (pEnd.get 0)) = ioCountOf (tr 0) := by
      have h1 := congrArg (fun v : Vec4 Nat => v.get 0) hioEnd
      change ioCountOf ((tr 0).take pEnd.e0) = chainPrefixLen chain chain.length 0 at h1
      have h2 : chainPrefixLen chain chain.length 0 = (chainIoOps chain 0).length := by
        rw [← chainIoOps_length_eq_prefixLen chain chain.length 0, List.take_length]
      rw [h2, ← hstrip 0, stripPureOps_length] at h1
      exact h1
    have hdropNe : (tr 0).drop (pEnd.get 0) ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [List.length_drop] at this
      simp at this
      omega
    have hdropPos : 0 < ioCountOf ((tr 0).drop (pEnd.get 0)) := by
      have hlastEq : ((tr 0).drop (pEnd.get 0)).getLast? = (tr 0).getLast? := by
        have hsp := congrArg List.getLast? (List.take_append_drop (pEnd.get 0) (tr 0)).symm
        have hglApp : ∀ (xs ys : List CoreStepSpec),
          ys ≠ [] → (xs ++ ys).getLast? = ys.getLast? := by
          intro xs ys hneY
          induction xs with
          | nil => rfl
          | cons a tl ih =>
            cases tl with
            | nil => cases ys with | nil => exact absurd rfl hneY | cons _ _ => rfl
            | cons _ _ => exact ih
        rw [hsp, hglApp _ _ hdropNe]
      have hgetLast : ∃ s, ((tr 0).drop (pEnd.get 0)).getLast? = some s := by
        cases hgl : ((tr 0).drop (pEnd.get 0)).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hdropNe
        | some s => exact ⟨s, rfl⟩
      rcases hgetLast with ⟨s, hs⟩
      have his : isIoStep s.2.2 = true := hlastIo0 s (hlastEq ▸ hs)
      have hioLast : ∀ l : List CoreStepSpec, l.getLast? = some s → 0 < ioCountOf l := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons a tl ih =>
          intro hl
          cases tl with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst hl
            simp [ioCountOf, his]
          | cons b tl' =>
            have htl := ih (by simpa using hl)
            change 0 < (if isIoStep a.2.2 then 1 else 0) + ioCountOf (b :: tl')
            omega
      exact hioLast _ hs
    have hsum : ioCountOf ((tr 0).take (pEnd.get 0)) + ioCountOf ((tr 0).drop (pEnd.get 0)) =
        ioCountOf (tr 0) := by
      rw [← ioCountOf_append, List.take_append_drop]
    omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio
