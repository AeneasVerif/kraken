/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.BlockOptCheck
public import LeanQbe.T.FastInterp.RB64.OptPasses
public import LeanQbe.T.FastInterp.RB64.BlockOpt
public import LeanQbe.T.FastInterp.RB64.ProgPassSim
public import LeanQbe.T.FastInterp.RB64.BlockOptLemmasSym
public import LeanQbe.T.FastInterp.RB64.BlockOptLemmasStep

/-!
# Top-Level Soundness & Parallel Equivalence for Unified `checkBlockOpt` (`RB64.BlockOptLemmas`)

Instantiates `RB64.ProgSimSpec` from `RB64.ProgPassSim` for any transformation validated by
`RB64.checkProgOpt P P' certs = true` (covering `FuseCore ≫ CleanJmp ≫ FuseAmode` plus
`FUSEAMODE-TRUNC-ST4` in one pass, with zero proofs on untrusted `OptPasses` heuristics):

* `checkProgOpt_{wf,closed,fn_spec,findFn,sound}`
* `optProg_{wf,closed,fn_spec,findFn,sound}`
* `optProgPar_{eq,wf,closed,sound}` (`<= std3`, `0` unsafe, `0` `FastInterp.Instr`/`CallBank`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Agreement Helpers for `checkEventsEq`, `checkLiveSlotsEq*`, `checkSliceSlotsEq` -/

private theorem ite_true_or {b c : Bool} (h : (if b = true then true else c) = true) :
    b = true ∨ c = true := by
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private theorem checkEventsEq_props {entryLive : Array UInt64} {stSrc stDst : SymState}
    (h : checkEventsEq entryLive stSrc stDst = true) :
    stSrc.events = stDst.events ∧
    ∀ ev, ev ∈ stSrc.events.toList → ev.allSlotsLive entryLive = true := by
  unfold checkEventsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, allBelow_iff] at h
  rcases h with ⟨hsz, hall⟩
  have heq : stSrc.events = stDst.events := by
    apply Array.ext hsz
    intro i hi1 hi2
    have h1 := hall i hi1
    simp only [Array.getD, hi1, hi2, ↓reduceDIte] at h1
    exact symEvent_eq_of_beq h1.1
  refine ⟨heq, ?_⟩
  intro ev hmem
  rw [Array.mem_toList_iff] at hmem
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
  have h1 := hall i hi
  simp only [Array.getD, hi, ↓reduceDIte] at h1
  exact h1.2

private theorem replay_dst_of_events {entryLive : Array UInt64} {f0 f0' : List UInt64}
    {sp roBase : UInt64} {m0 m1 : Mem 64} {stSrc stDst : SymState} {l1 d1 p1 : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hev : checkEventsEq entryLive stSrc stDst = true)
    (hrep : replayEvents f0 sp roBase m0 #[] #[] #[] stSrc.events.toList = some (m1, l1, d1, p1)) :
    replayEvents f0' sp roBase m0 #[] #[] #[] stDst.events.toList = some (m1, l1, d1, p1) := by
  obtain ⟨heq, hlive⟩ := checkEventsEq_props hev
  rw [← heq, ← replayEvents_congr hagree hlive]
  exact hrep

private theorem checkNoStoreEvents_mem_eq {f0 : List UInt64} {sp roBase : UInt64} {m0 m1 : Mem 64}
    {stSrc : SymState} {l1 d1 p1 : Array UInt64}
    (hno : checkNoStoreEvents stSrc = true)
    (hrep : replayEvents f0 sp roBase m0 #[] #[] #[] stSrc.events.toList = some (m1, l1, d1, p1)) :
    m1 = m0 := by
  apply replayEvents_noStore_mem_eq _ hrep
  rw [List.all_eq_true]
  intro ev hmem
  unfold checkNoStoreEvents at hno
  rw [allBelow_iff] at hno
  rw [Array.mem_toList_iff] at hmem
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hmem
  have h1 := hno i hi
  simp only [Array.getD, hi, ↓reduceDIte] at h1
  exact h1

private theorem init_env_idsOk_zero (ns v : Nat) :
    ((SymState.init ns).env.getD v (.imm 0)).idsOk 0 0 0 := by
  dsimp only [SymState.init, Array.getD]
  split
  · simp [SymVal.idsOk]
  · trivial

private theorem checkLiveSlotsEq_zero_agree {ns : Nat} {entryLive exitLive : Array UInt64}
    {f0 f0' f1 : List UInt64} {sp roBase roBase' : UInt64} {m0 m0' m1 : Mem 64}
    {stSrc : SymState} {l1 d1 p1 : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hchk : checkLiveSlotsEq ns entryLive exitLive stSrc (SymState.init ns) = true)
    (hl1 : f1.length = ns) (hl0' : f0'.length = ns)
    (hmS : SymMatch f0 sp roBase m0 stSrc f1 m1 l1 d1 p1)
    (hmD0 : SymMatch f0' sp roBase' m0' (SymState.init ns) f0' m0' #[] #[] #[]) :
    LiveAgreeBits exitLive f1 f0' := by
  intro v hv
  by_cases hlt : v < ns
  · unfold checkLiveSlotsEq at hchk
    have h1 := (allBelow_iff ns _).mp hchk v hlt
    simp only [hv, ↓reduceIte, Bool.and_eq_true] at h1
    rw [hmS.slot_eq v (hl1 ▸ hlt), evalSym_congr hagree h1.2,
        symVal_eq_of_beq h1.1, evalSym_idsOk_zero (init_env_idsOk_zero ns v),
        ← hmD0.slot_eq v (hl0' ▸ hlt)]
  · have hge1 : f1.length ≤ v := by omega
    have hge2 : f0'.length ≤ v := by omega
    simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private theorem checkLiveSlotsEq2_zero_agree {ns : Nat} {entryLive exitL1 exitL2 : Array UInt64}
    {f0 f0' f1 : List UInt64} {sp roBase roBase' : UInt64} {m0 m0' m1 : Mem 64}
    {stSrc : SymState} {l1 d1 p1 : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hchk : checkLiveSlotsEq2 ns entryLive exitL1 exitL2 stSrc (SymState.init ns) = true)
    (hl1 : f1.length = ns) (hl0' : f0'.length = ns)
    (hmS : SymMatch f0 sp roBase m0 stSrc f1 m1 l1 d1 p1)
    (hmD0 : SymMatch f0' sp roBase' m0' (SymState.init ns) f0' m0' #[] #[] #[]) :
    LiveAgreeBits exitL1 f1 f0' ∧ LiveAgreeBits exitL2 f1 f0' := by
  have mk : ∀ (exitL : Array UInt64),
      (∀ v, liveBitGet exitL v = true →
        (liveBitGet exitL1 v || liveBitGet exitL2 v) = true) →
      LiveAgreeBits exitL f1 f0' := by
    intro exitL hsub v hv
    by_cases hlt : v < ns
    · unfold checkLiveSlotsEq2 at hchk
      have h1 := (allBelow_iff ns _).mp hchk v hlt
      simp only [hsub v hv, ↓reduceIte, Bool.and_eq_true] at h1
      rw [hmS.slot_eq v (hl1 ▸ hlt), evalSym_congr hagree h1.2,
          symVal_eq_of_beq h1.1, evalSym_idsOk_zero (init_env_idsOk_zero ns v),
          ← hmD0.slot_eq v (hl0' ▸ hlt)]
    · have hge1 : f1.length ≤ v := by omega
      have hge2 : f0'.length ≤ v := by omega
      simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  exact ⟨mk exitL1 fun _ h => by simp [h], mk exitL2 fun _ h => by simp [h]⟩

private theorem checkLiveSlotsEq_agree {ns : Nat} {entryLive exitLive : Array UInt64}
    {f0 f0' f1 f1' : List UInt64} {sp roBase roBase' : UInt64} {m0 m1 m1' : Mem 64}
    {stSrc stDst : SymState} {l1 d1 p1 l1' d1' p1' : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hchk : checkLiveSlotsEq ns entryLive exitLive stSrc stDst = true)
    (hl1 : f1.length = ns) (hl1' : f1'.length = ns)
    (hmS : SymMatch f0 sp roBase m0 stSrc f1 m1 l1 d1 p1)
    (hmD : SymMatch f0' sp roBase' m0 stDst f1' m1' l1' d1' p1')
    (heqL : l1' = l1) (heqD : d1' = d1) (heqP : p1' = p1) :
    LiveAgreeBits exitLive f1 f1' := by
  intro v hv
  by_cases hlt : v < ns
  · unfold checkLiveSlotsEq at hchk
    have h1 := (allBelow_iff ns _).mp hchk v hlt
    simp only [hv, ↓reduceIte, Bool.and_eq_true] at h1
    rw [hmS.slot_eq v (hl1 ▸ hlt), hmD.slot_eq v (hl1' ▸ hlt),
        heqL, heqD, heqP, ← symVal_eq_of_beq h1.1]
    exact evalSym_congr hagree h1.2
  · have hge1 : f1.length ≤ v := by omega
    have hge2 : f1'.length ≤ v := by omega
    simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private theorem checkLiveSlotsEq2_agree {ns : Nat} {entryLive exitL1 exitL2 : Array UInt64}
    {f0 f0' f1 f1' : List UInt64} {sp roBase roBase' : UInt64} {m0 m1 m1' : Mem 64}
    {stSrc stDst : SymState} {l1 d1 p1 l1' d1' p1' : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hchk : checkLiveSlotsEq2 ns entryLive exitL1 exitL2 stSrc stDst = true)
    (hl1 : f1.length = ns) (hl1' : f1'.length = ns)
    (hmS : SymMatch f0 sp roBase m0 stSrc f1 m1 l1 d1 p1)
    (hmD : SymMatch f0' sp roBase' m0 stDst f1' m1' l1' d1' p1')
    (heqL : l1' = l1) (heqD : d1' = d1) (heqP : p1' = p1) :
    LiveAgreeBits exitL1 f1 f1' ∧ LiveAgreeBits exitL2 f1 f1' := by
  have mk : ∀ (exitL : Array UInt64),
      (∀ v, liveBitGet exitL v = true →
        (liveBitGet exitL1 v || liveBitGet exitL2 v) = true) →
      LiveAgreeBits exitL f1 f1' := by
    intro exitL hsub v hv
    by_cases hlt : v < ns
    · unfold checkLiveSlotsEq2 at hchk
      have h1 := (allBelow_iff ns _).mp hchk v hlt
      simp only [hsub v hv, ↓reduceIte, Bool.and_eq_true] at h1
      rw [hmS.slot_eq v (hl1 ▸ hlt), hmD.slot_eq v (hl1' ▸ hlt),
          heqL, heqD, heqP, ← symVal_eq_of_beq h1.1]
      exact evalSym_congr hagree h1.2
    · have hge1 : f1.length ≤ v := by omega
      have hge2 : f1'.length ≤ v := by omega
      simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  exact ⟨mk exitL1 fun _ h => by simp [h], mk exitL2 fun _ h => by simp [h]⟩

private theorem checkSliceSlotsEq_readSlice {entryLive : Array UInt64}
    {baseSrc baseDst count ns : Nat}
    {f0 f0' f1 f1' : List UInt64} {sp roBase roBase' : UInt64} {m0 m1 m1' : Mem 64}
    {stSrc stDst : SymState} {l1 d1 p1 l1' d1' p1' : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hchk : checkSliceSlotsEq entryLive baseSrc baseDst count stSrc stDst = true)
    (hb1 : baseSrc + count ≤ ns) (hb2 : baseDst + count ≤ ns)
    (hl1 : f1.length = ns) (hl1' : f1'.length = ns)
    (hmS : SymMatch f0 sp roBase m0 stSrc f1 m1 l1 d1 p1)
    (hmD : SymMatch f0' sp roBase' m0 stDst f1' m1' l1' d1' p1')
    (heqL : l1' = l1) (heqD : d1' = d1) (heqP : p1' = p1) :
    AVM.readSlice f1 baseSrc count = AVM.readSlice f1' baseDst count := by
  apply readSlice_congr
  intro i hi
  unfold checkSliceSlotsEq at hchk
  have h1 := (allBelow_iff count _).mp hchk i hi
  simp only [Bool.and_eq_true] at h1
  rw [hmS.slot_eq (baseSrc + i) (by omega), hmD.slot_eq (baseDst + i) (by omega),
      heqL, heqD, heqP, ← symVal_eq_of_beq h1.1]
  exact evalSym_congr hagree h1.2

private theorem checkCallSavedEq_agree {ns retBase retCount : Nat}
    {entryLive retLive : Array UInt64}
    {f0 f0' f1 f1' : List UInt64} {sp roBase roBase' : UInt64} {m0 m1 m1' : Mem 64}
    {stSrc stDst : SymState} {l1 d1 p1 l1' d1' p1' : Array UInt64}
    (hagree : LiveAgreeBits entryLive f0 f0')
    (hchk : checkCallSavedEq ns entryLive retLive retBase retCount stSrc stDst = true)
    (hl1 : f1.length = ns) (hl1' : f1'.length = ns)
    (hmS : SymMatch f0 sp roBase m0 stSrc f1 m1 l1 d1 p1)
    (hmD : SymMatch f0' sp roBase' m0 stDst f1' m1' l1' d1' p1')
    (heqL : l1' = l1) (heqD : d1' = d1) (heqP : p1' = p1) :
    ∀ v, liveBitGet retLive v = true → inRange retBase retCount v = false →
      f1.getD v 0 = f1'.getD v 0 := by
  intro v hv hout
  by_cases hlt : v < ns
  · unfold checkCallSavedEq at hchk
    have h1 := (allBelow_iff ns _).mp hchk v hlt
    have hcond : (liveBitGet retLive v && !(inRange retBase retCount v)) = true := by
      rw [hv, hout]; rfl
    simp only [hcond, ↓reduceIte, Bool.and_eq_true] at h1
    rw [hmS.slot_eq v (hl1 ▸ hlt), hmD.slot_eq v (hl1' ▸ hlt),
        heqL, heqD, heqP, ← symVal_eq_of_beq h1.1]
    exact evalSym_congr hagree h1.2
  · have hge1 : f1.length ≤ v := by omega
    have hge2 : f1'.length ≤ v := by omega
    simp [List.getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private theorem runSymBranchExit_some {n cur : Nat} {st st1 : SymState} {ins : Instr}
    {c : SymCond} {t : Nat} {exit : SymExit}
    (hbr : stepSymBranch ins st = some (st1, c, t))
    (h : (if cur + 1 < n then some (.branch cur st1 c t (cur + 1)) else none) = some exit) :
    exit = .branch cur st1 c t (cur + 1) ∧ st1.env.size = st.env.size := by
  by_cases hn : cur + 1 < n
  · simp only [hn, ↓reduceIte, Option.some.injEq] at h
    exact ⟨h.symm, stepSymBranch_env_size hbr⟩
  · simp only [hn, ↓reduceIte] at h; cases h

private theorem runSymSrcAux_meta {src : Array Instr} {sync : Array (Option Nat)} :
    ∀ {fuel cur : Nat} {stepped : Bool} {st : SymState} {exit : SymExit},
      runSymSrcAux src sync fuel cur stepped st = some exit →
      match exit with
      | .syncPt _ stEnd | .branch _ stEnd _ _ _ | .call _ stEnd _ _ _
      | .callTable _ stEnd _ _ _ _ _ _ | .callInd _ stEnd _ _ _ _ _ =>
        stEnd.env.size = st.env.size
      | .ret kRet stEnd _ => stEnd.env.size = st.env.size ∧ kRet < src.size
      | .trap => True
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, cur, stepped, st, exit, h => by
    unfold runSymSrcAux at h
    by_cases hstop : (stepped && (sync.getD cur none).isSome) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h
      cases hget : src[cur]? with
      | none => rw [hget] at h; cases h
      | some ins =>
        have hcur_lt : cur < src.size := by
          rcases Nat.lt_or_ge cur src.size with hl | hg
          · exact hl
          · rw [Array.getElem?_eq_none hg] at hget; cases hget
        rw [hget] at h; dsimp only at h
        cases hss : stepSym ins st with
        | some st1 =>
          rw [hss] at h; dsimp only at h
          by_cases hn : cur + 1 < src.size
          · simp only [hn, ↓reduceIte] at h
            have ih := runSymSrcAux_meta h
            have hs := stepSym_env_size hss
            cases exit <;> simp only [hs] at ih ⊢ <;> exact ih
          · simp only [hn, ↓reduceIte] at h; cases h
        | none =>
          rw [hss] at h; dsimp only at h
          cases ins with
          | opt _ | amode _ => simp [stepSym] at hss
          | fbr _ =>
            dsimp only at h; split at h
            · rcases runSymBranchExit_some ‹_› h with ⟨rfl, hs⟩; exact hs
            · cases h
          | core c =>
            cases c with
            | jmp tgt =>
              dsimp only at h
              by_cases ht : tgt.toNat < src.size
              · simp only [ht, ↓reduceIte] at h; exact runSymSrcAux_meta h
              · simp only [ht, ↓reduceIte] at h; cases h
            | bcall _ _ _ | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ =>
              simp only [Option.some.injEq] at h; subst h; rfl
            | bret _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hcur_lt⟩
            | trap => simp only [Option.some.injEq] at h; subst h; trivial
            | _ =>
              dsimp only at h; split at h
              · rcases runSymBranchExit_some ‹_› h with ⟨rfl, hs⟩; exact hs
              · cases h

private theorem runSymDstAux_meta {dst : Array Instr} {dstLeaders : Array Bool} :
    ∀ {fuel cur : Nat} {stepped : Bool} {st : SymState} {exit : SymExit},
      runSymDstAux dst dstLeaders fuel cur stepped st = some exit →
      match exit with
      | .syncPt _ stEnd | .branch _ stEnd _ _ _ | .call _ stEnd _ _ _
      | .callTable _ stEnd _ _ _ _ _ _ | .callInd _ stEnd _ _ _ _ _ =>
        stEnd.env.size = st.env.size
      | .ret kRet stEnd _ => stEnd.env.size = st.env.size ∧ kRet < dst.size
      | .trap => True
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, cur, stepped, st, exit, h => by
    unfold runSymDstAux at h
    by_cases hstop : (stepped && dstLeaders.getD cur false) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h
      cases hget : dst[cur]? with
      | none => rw [hget] at h; cases h
      | some ins =>
        have hcur_lt : cur < dst.size := by
          rcases Nat.lt_or_ge cur dst.size with hl | hg
          · exact hl
          · rw [Array.getElem?_eq_none hg] at hget; cases hget
        rw [hget] at h; dsimp only at h
        cases hss : stepSym ins st with
        | some st1 =>
          rw [hss] at h; dsimp only at h
          by_cases hn : cur + 1 < dst.size
          · simp only [hn, ↓reduceIte] at h
            have ih := runSymDstAux_meta h
            have hs := stepSym_env_size hss
            cases exit <;> simp only [hs] at ih ⊢ <;> exact ih
          · simp only [hn, ↓reduceIte] at h; cases h
        | none =>
          rw [hss] at h; dsimp only at h
          cases ins with
          | opt _ | amode _ => simp [stepSym] at hss
          | fbr _ =>
            dsimp only at h; split at h
            · rcases runSymBranchExit_some ‹_› h with ⟨rfl, hs⟩; exact hs
            · cases h
          | core c =>
            cases c with
            | jmp tgt =>
              dsimp only at h
              by_cases ht : tgt.toNat < dst.size
              · simp only [ht, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
              · simp only [ht, ↓reduceIte] at h; cases h
            | bcall _ _ _ | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ =>
              simp only [Option.some.injEq] at h; subst h; rfl
            | bret _ => simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hcur_lt⟩
            | trap => simp only [Option.some.injEq] at h; subst h; trivial
            | _ =>
              dsimp only at h; split at h
              · rcases runSymBranchExit_some ‹_› h with ⟨rfl, hs⟩; exact hs
              · cases h

/-! ## 2. `ProgSimSpec` Instantiation for `checkProgOpt` -/

private structure OptCtx (P P' : Prog) (certs : Array FnOptCert) where
  hwf : P.wf = true
  hchk : checkProgOpt P P' certs = true

private theorem OptCtx.fns_size {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) : P'.fns.size = P.fns.size := by
  have hc := ctx.hchk; unfold checkProgOpt at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.2

private theorem OptCtx.certs_size {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) : certs.size = P.fns.size := by
  have hc := ctx.hchk; unfold checkProgOpt at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2

private theorem OptCtx.roBase_eq {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) : P'.roBase = P.roBase := by
  have hc := ctx.hchk; unfold checkProgOpt at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.1.1.2

private theorem sameStackMeta_of_check {P P' : Prog} (h : checkSameStackMeta P P' = true) :
    SameStackMeta P P' := by
  unfold checkSameStackMeta at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨ha, ha'⟩ | ⟨⟨⟨ha, ha'⟩, hfsb⟩, hsp⟩
  · exact Or.inl ⟨ha, ha'⟩
  · exact Or.inr ⟨ha, ha', hfsb, hsp⟩

private theorem OptCtx.props {P P' : Prog} {certs : Array FnOptCert} (ctx : OptCtx P P' certs) :
    P'.wf = true ∧ P'.closed = true ∧ P'.fnNames = P.fnNames ∧
    P'.callTables = P.callTables ∧ SameStackMeta P P' ∧
    P'.fns.size = P.fns.size ∧ certs.size = P.fns.size ∧
    ∀ (idx : Nat) (h : idx < P.fns.size),
      let fn := P.fns[idx]
      let fn' := P'.fns[idx]'(ctx.fns_size ▸ h)
      let cert := certs[idx]'(ctx.certs_size ▸ h)
      fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots ∧
      checkFnOpt P.fns fn
        (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn))
        (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')) cert =
          true := by
  have hc := ctx.hchk
  unfold checkProgOpt at hc
  simp only [Bool.and_eq_true, beq_iff_eq, allBelow_iff] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hwf', hcl'⟩, hnames⟩, hcts⟩, _hro⟩, hsm⟩, hfsz⟩, hcsz⟩, hall⟩
  refine ⟨hwf', hcl', hnames, hcts, sameStackMeta_of_check hsm, hfsz, hcsz, fun idx h => ?_⟩
  have hi := hall idx h
  rw [Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem (hfsz ▸ h),
      Array.getElem?_eq_getElem (hcsz ▸ h)] at hi
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2, hi.2⟩

private def OptLocalInv {P P' : Prog} {certs : Array FnOptCert} (ctx : OptCtx P P' certs)
    (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat) (f f' : List UInt64) : Prop :=
  let fn := P.fns[idx]
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  k < fn.codeLen.toNat ∧
  cert.sync.getD k none = some j ∧
  f.length = fn.numSlots.toNat ∧
  f'.length = fn.numSlots.toNat ∧
  LiveAgreeBits (cert.liveBits.getD k #[]) f f'

private def OptSavedInv {P P' : Prog} {certs : Array FnOptCert} (ctx : OptCtx P P' certs)
    (idx : Nat) (hidx : idx < P.fns.size) (curRet k j : Nat) (rb rb' : Slot)
    (f f' : List UInt64) : Prop :=
  let fn := P.fns[idx]
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  k < fn.codeLen.toNat ∧
  cert.sync.getD k none = some j ∧
  rb = rb' ∧
  rb.toNat + curRet ≤ fn.numSlots.toNat ∧
  f.length = fn.numSlots.toNat ∧
  f'.length = fn.numSlots.toNat ∧
  ∀ v, liveBitGet (cert.liveBits.getD k #[]) v = true →
    inRange rb.toNat curRet v = false → f.getD v 0 = f'.getD v 0

private theorem OptCtx.init_ok {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (args : List UInt64) :
    OptLocalInv ctx idx hidx 0 0
      (AVM.initFrame P.fns[idx].numSlots.toNat args)
      (AVM.initFrame (P'.fns[idx]'(ctx.fns_size ▸ hidx)).numSlots.toNat args) := by
  obtain ⟨_, _, _, _, _, _, _, hfn⟩ := ctx.props
  obtain ⟨_, _, hns', hcfn⟩ := hfn idx hidx
  have hwfP := (prog_wf_props ctx.hwf).2.2.2.2 idx hidx
  unfold checkFnOpt at hcfn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcfn
  refine ⟨hwfP.1, hcfn.1.2, initFrame_length .., by rw [hns']; exact initFrame_length .., ?_⟩
  intro v _
  rw [hns']

private theorem OptCtx.ret_restore {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size)
    (curRet k j : Nat) (rb rb' : Slot) (f f' res : List UInt64)
    (hlenRes : res.length = curRet)
    (hsav : OptSavedInv ctx idx hidx curRet k j rb rb' f f') :
    OptLocalInv ctx idx hidx k j
      (AVM.writeSlice f rb.toNat res) (AVM.writeSlice f' rb'.toNat res) := by
  rcases hsav with ⟨hk, hsync, rfl, hfit, hlf, hlf', hagree⟩
  refine ⟨hk, hsync, by rw [writeSlice_length, hlf], by rw [writeSlice_length, hlf'], ?_⟩
  intro v hv
  by_cases hin : inRange rb.toNat curRet v = true
  · rw [inRange_iff] at hin
    have hidxR : v - rb.toNat < res.length := by omega
    have hvEq : rb.toNat + (v - rb.toNat) = v := by omega
    rw [← hvEq, writeSlice_getD_in f rb.toNat res (v - rb.toNat) hidxR (by omega),
        writeSlice_getD_in f' rb.toNat res (v - rb.toNat) hidxR (by omega)]
  · have hout : v < rb.toNat ∨ rb.toNat + res.length ≤ v := by
      rcases Nat.lt_or_ge v rb.toNat with h | h
      · exact Or.inl h
      · rcases Nat.lt_or_ge v (rb.toNat + curRet) with h2 | h2
        · exfalso; exact hin ((inRange_iff rb.toNat curRet v).mpr ⟨h, h2⟩)
        · exact Or.inr (by omega)
    rw [writeSlice_getD_out f rb.toNat res v hout,
        writeSlice_getD_out f' rb.toNat res v hout]
    exact hagree v hv (Bool.eq_false_iff.mpr hin)

private theorem replay_match_eq {f0 : List UInt64} {sp roBase : UInt64} {m0 mS mD : Mem 64}
    {stD : SymState} {lS dS pS lD dD pD : Array UInt64} {fD : List UInt64}
    (hmD : SymMatch f0 sp roBase m0 stD fD mD lD dD pD)
    (hrep : replayEvents f0 sp roBase m0 #[] #[] #[] stD.events.toList = some (mS, lS, dS, pS)) :
    mD = mS ∧ lD = lS ∧ dD = dS ∧ pD = pS := by
  have h1 := Option.some.inj (hmD.replay_ok.symm.trans hrep)
  rcases Prod.mk.inj h1 with ⟨hm, h1⟩
  rcases Prod.mk.inj h1 with ⟨hl, h1⟩
  rcases Prod.mk.inj h1 with ⟨hd, hp⟩
  exact ⟨hm, hl, hd, hp⟩

private theorem OptCtx.step_sim_exit_syncPt {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) (sp : UInt64)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp' : ∀ pc, (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc →
      pc < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hlf' : s'.frame.length = P.fns[idx].numSlots.toNat)
    (hagree : LiveAgreeBits
      ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[]) s.frame s'.frame)
    (hns' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).numSlots = P.fns[idx].numSlots)
    (hsyncSz : (certs[idx]'(ctx.certs_size ▸ hidx)).sync.size =
      (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])).size)
    (hsync_j_lt : ∀ kE jE, (certs[idx]'(ctx.certs_size ▸ hidx)).sync.getD kE none = some jE →
      jE < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hwfP' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat ≤ P'.code.size ∧
      wfRange P'.code P'.fns (P'.fns[idx]'(ctx.fns_size ▸ hidx))
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat = true)
    (kEnd : Nat) (stSrc : SymState)
    (hsrc_sz : (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
      (extractSlice P.code P.fns[idx])).size = P.fns[idx].codeLen.toNat)
    (hsrcMeta : stSrc.env.size = (SymState.init P.fns[idx].numSlots.toNat).env.size)
    (hinitSz : (SymState.init P.fns[idx].numSlots.toNat).env.size = P.fns[idx].numSlots.toNat)
    (hsrcOut : SrcRunOutcome P P.fns[idx] s.frame sp s.mem s fuel (.syncPt kEnd stSrc))
    (hchkB : (match (certs[idx]'(ctx.certs_size ▸ hidx)).sync.getD kEnd none with
      | none => false
      | some jTgt =>
        if jTgt == j &&
            checkNoStoreEvents stSrc &&
            checkLiveSlotsEq P.fns[idx].numSlots.toNat
              ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[])
              ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD kEnd #[])
              stSrc (SymState.init P.fns[idx].numSlots.toNat) then
          true
        else
          let dst0 := rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
            (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
            (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))
          match runSymDstAux dst0
              (computeDstLeaders dst0 (certs[idx]'(ctx.certs_size ▸ hidx)).sync)
              (dst0.size + 2) j false (SymState.init P.fns[idx].numSlots.toNat) with
          | some (.syncPt jEnd stDst) =>
            jEnd == jTgt && checkEventsEq ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[])
              stSrc stDst &&
            checkLiveSlotsEq P.fns[idx].numSlots.toNat
              ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[])
              ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD kEnd #[]) stSrc stDst
          | _ => false) = true) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  cases hsrcOut with
  | syncPt srcSteps hposS hleS s1 l1 d1 p1 hrS hpc1 hrc1 hstk1 hmS =>
    have hkEnd_lt : kEnd < fn.codeLen.toNat := by
      rcases Nat.lt_or_ge kEnd fn.codeLen.toNat with h | h
      · exact h
      · exfalso
        have hnone : cert.sync.getD kEnd none = none := by
          have hsz : cert.sync.size = fn.codeLen.toNat := hsyncSz.trans hsrc_sz
          simp [Array.getD, show ¬(kEnd < cert.sync.size) by omega]
        dsimp only at hchkB; rw [hnone] at hchkB; cases hchkB
    have hlen1 : s1.frame.length = fn.numSlots.toNat := by
      rw [← hmS.env_size, hsrcMeta, hinitSz]
    dsimp only at hchkB
    cases hsyncE : cert.sync.getD kEnd none with
    | none => rw [hsyncE] at hchkB; cases hchkB
    | some jTgt =>
      rw [hsyncE] at hchkB; dsimp only at hchkB
      have hjTgt_lt : jTgt < fn'.codeLen.toNat := hsync_j_lt kEnd jTgt hsyncE
      split at hchkB
      · next hz =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hz
        rcases hz with ⟨⟨rfl, hno0⟩, hlive0⟩
        have hlt16 : s'.frame.length < 2 ^ 16 := hlf' ▸ UInt16.toNat_lt fn.numSlots
        have hmD0 : SymMatch s'.frame sp P'.roBase s'.mem (SymState.init fn.numSlots.toNat)
            s'.frame s'.mem #[] #[] #[] :=
          hlf' ▸ SymMatch.init hlt16
        have hmEq : s1.mem = s.mem := checkNoStoreEvents_mem_eq hno0 hmS.replay_ok
        refine .localStep srcSteps 0 hposS hleS s1 s' hrS rfl hstk1 rfl (hmEq.trans hmem)
          (hrc1.trans hrc) hrc' kEnd jTgt hkEnd_lt hjTgt_lt hpc1 hpc'
          ⟨hkEnd_lt, hsyncE, hlen1, hlf', ?_⟩
        exact checkLiveSlotsEq_zero_agree hagree hlive0 hlen1 hlf' hmS hmD0
      · cases hdstRun : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
            (SymState.init fn.numSlots.toNat) with
        | none => rw [hdstRun] at hchkB; cases hchkB
        | some exitDst =>
          rw [hdstRun] at hchkB
          have hdstMeta := runSymDstAux_meta hdstRun
          cases exitDst with
          | syncPt jEnd stDst =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hchkB
            rcases hchkB with ⟨⟨rfl, hev⟩, hlive⟩
            have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
            have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
                j false (SymState.init fn'.numSlots.toNat) = some (.syncPt jEnd stDst) := by
              rw [hns']; exact hdstRun
            have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
              (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
            cases hdstOut with
            | syncPt dstSteps s1' l1' d1' p1' hrD hpc1' hrc1' hstk1' hmD =>
              obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ := replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
              have hlen1' : s1'.frame.length = fn.numSlots.toNat := by
                dsimp only at hdstMeta
                rw [← hmD.env_size, hdstMeta, hinitSz]
              refine .localStep srcSteps dstSteps hposS hleS s1 s1' hrS hrD hstk1 hstk1'
                hmEq.symm (hrc1.trans hrc) (hrc1'.trans hrc') kEnd jEnd hkEnd_lt hjTgt_lt
                hpc1 hpc1' ⟨hkEnd_lt, hsyncE, hlen1, hlen1', ?_⟩
              exact checkLiveSlotsEq_agree hagree hlive hlen1 hlen1' hmS (hmem ▸ hmD)
                hlEq hdEq hpEq
          | _ => cases hchkB

private theorem OptCtx.step_sim_branch_arm {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size)
    (s s' s1 s1' : AVM.State) (fuel srcSteps dstSteps : Nat) (res : List UInt64) (m' : Mem 64)
    (hposS : 0 < srcSteps) (hleS : srcSteps ≤ fuel)
    (hrS : runSteps P srcSteps s = some s1) (hrD : runSteps P' dstSteps s' = some s1')
    (hstk1 : s1.stk = s.stk) (hstk1' : s1'.stk = s'.stk)
    (hmEq : s1'.mem = s1.mem) (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hrc1 : s1.retCount = s.retCount) (hrc1' : s1'.retCount = s'.retCount)
    (hlen1 : s1.frame.length = P.fns[idx].numSlots.toNat)
    (hlen1' : s1'.frame.length = P.fns[idx].numSlots.toNat)
    (hrun1 : run P (fuel - srcSteps) s1 = .done res m')
    (hwfP : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
      wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true)
    (hsync_lt : ∀ kE jE,
      (certs[idx]'(ctx.certs_size ▸ hidx)).sync.getD kE none = some jE →
      kE < P.fns[idx].codeLen.toNat)
    (hsync_j_lt : ∀ kE jE,
      (certs[idx]'(ctx.certs_size ▸ hidx)).sync.getD kE none = some jE →
      jE < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    {rawArm jArm kArm : Nat}
    (hch : chaseToSync
      (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx]))
      (certs[idx]'(ctx.certs_size ▸ hidx)).sync jArm 64 rawArm = some kArm)
    (hpc1Arm : s1.pc = P.fns[idx].entry.toNat + rawArm)
    (hpc1'Arm : s1'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + jArm)
    (hLA : LiveAgreeBits ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD kArm #[])
      s1.frame s1'.frame) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  obtain ⟨hsyncArm, hops, hleH, hrH⟩ :=
    chaseToSync_sound hwfP.1 hwfP.2 64 rawArm kArm (fuel - srcSteps) s1 res m' hch hpc1Arm hrun1
  refine .localStep (srcSteps + hops) dstSteps (by omega) (by omega)
    { s1 with pc := P.fns[idx].entry.toNat + kArm } s1'
    (runSteps_add hrS hrH) hrD hstk1 hstk1' hmEq.symm
    (hrc1.trans hrc) (hrc1'.trans hrc') kArm jArm
    (hsync_lt kArm jArm hsyncArm) (hsync_j_lt kArm jArm hsyncArm) rfl hpc1'Arm
    ⟨hsync_lt kArm jArm hsyncArm, hsyncArm, hlen1, hlen1', hLA⟩

private theorem OptCtx.step_sim_exit_branch {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) (sp : UInt64)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp' : ∀ pc, (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc →
      pc < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hlf' : s'.frame.length = P.fns[idx].numSlots.toNat)
    (hagree : LiveAgreeBits
      ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[]) s.frame s'.frame)
    (hns' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).numSlots = P.fns[idx].numSlots)
    (hsyncSz : (certs[idx]'(ctx.certs_size ▸ hidx)).sync.size =
      (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])).size)
    (hsync_j_lt : ∀ kE jE,
      (certs[idx]'(ctx.certs_size ▸ hidx)).sync.getD kE none = some jE →
      jE < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hwfP : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
      wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true)
    (hwfP' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat ≤ P'.code.size ∧
      wfRange P'.code P'.fns (P'.fns[idx]'(ctx.fns_size ▸ hidx))
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat = true)
    (hrun : run P fuel s = .done res m')
    (brOff : Nat) (stSrc : SymState) (condSrc : SymCond) (trueRaw falseRaw : Nat)
    (hsrc_sz : (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
      (extractSlice P.code P.fns[idx])).size = P.fns[idx].codeLen.toNat)
    (hsrcMeta : stSrc.env.size = (SymState.init P.fns[idx].numSlots.toNat).env.size)
    (hinitSz : (SymState.init P.fns[idx].numSlots.toNat).env.size = P.fns[idx].numSlots.toNat)
    (hsrcOut : SrcRunOutcome P P.fns[idx] s.frame sp s.mem s fuel
      (.branch brOff stSrc condSrc trueRaw falseRaw))
    (hchkB :
      (let dst0 := rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
        (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))
      let src0 := rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])
      let cert := certs[idx]'(ctx.certs_size ▸ hidx)
      if checkNoStoreEvents stSrc &&
          match chaseToSync src0 cert.sync j 64 trueRaw,
              chaseToSync src0 cert.sync j 64 falseRaw with
          | some kT, some kF =>
            checkLiveSlotsEq2 P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
              (cert.liveBits.getD kT #[]) (cert.liveBits.getD kF #[]) stSrc
              (SymState.init P.fns[idx].numSlots.toNat)
          | _, _ => false then
        true
      else
        match runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
            (SymState.init P.fns[idx].numSlots.toNat) with
        | some (.syncPt jEnd stDst) =>
          checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
          match chaseToSync src0 cert.sync jEnd 64 trueRaw,
              chaseToSync src0 cert.sync jEnd 64 falseRaw with
          | some kT, some kF =>
            checkLiveSlotsEq2 P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
              (cert.liveBits.getD kT #[]) (cert.liveBits.getD kF #[]) stSrc stDst
          | _, _ => false
        | some (.branch _ stDst condDst jTrue jFalse) =>
          if !(checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
              condSrc.allSlotsLive (cert.liveBits.getD k #[])) then false
          else if (if condSrc == condDst then
              match chaseToSync src0 cert.sync jTrue 64 trueRaw,
                  chaseToSync src0 cert.sync jFalse 64 falseRaw with
              | some kT, some kF =>
                checkLiveSlotsEq2 P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
                  (cert.liveBits.getD kT #[]) (cert.liveBits.getD kF #[]) stSrc stDst
              | _, _ => false
            else false) then true
          else if condDst == condSrc.neg then
            match chaseToSync src0 cert.sync jFalse 64 trueRaw,
                chaseToSync src0 cert.sync jTrue 64 falseRaw with
            | some kT, some kF =>
              checkLiveSlotsEq2 P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
                (cert.liveBits.getD kT #[]) (cert.liveBits.getD kF #[]) stSrc stDst
            | _, _ => false
          else false
        | _ => false) = true) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let src0 := rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  cases hsrcOut with
  | branch srcSteps hposS hleS s1 l1 d1 p1 hrS hpc1 hrc1 hstk1 hmS =>
    have hlen1 : s1.frame.length = fn.numSlots.toNat := by
      rw [← hmS.env_size, hsrcMeta, hinitSz]
    have hrun1 : run P (fuel - srcSteps) s1 = .done res m' := by
      rw [← run_eq_of_runSteps hrS hleS]; exact hrun
    have hsync_lt : ∀ kE jE, cert.sync.getD kE none = some jE →
        kE < fn.codeLen.toNat := by
      intro kE jE hE
      rcases Nat.lt_or_ge kE fn.codeLen.toNat with h | h
      · exact h
      · exfalso
        have hsz : cert.sync.size = fn.codeLen.toNat := hsyncSz.trans hsrc_sz
        simp [Array.getD, show ¬(kE < cert.sync.size) by omega] at hE
    dsimp only at hchkB
    rcases ite_true_or hchkB with hz | hchkB
    · simp only [Bool.and_eq_true] at hz
      rcases hz with ⟨hno0, hch0⟩
      cases hchT : chaseToSync src0 cert.sync j 64 trueRaw with
      | none => rw [hchT] at hch0; cases hch0
      | some kT =>
        cases hchF : chaseToSync src0 cert.sync j 64 falseRaw with
        | none => rw [hchT, hchF] at hch0; cases hch0
        | some kF =>
          rw [hchT, hchF] at hch0
          have hlt16 : s'.frame.length < 2 ^ 16 := hlf' ▸ UInt16.toNat_lt fn.numSlots
          have hmD0 : SymMatch s'.frame sp P'.roBase s'.mem (SymState.init fn.numSlots.toNat)
              s'.frame s'.mem #[] #[] #[] :=
            hlf' ▸ SymMatch.init hlt16
          have hmEq : s'.mem = s1.mem :=
            hmem.symm.trans (checkNoStoreEvents_mem_eq hno0 hmS.replay_ok).symm
          obtain ⟨hLA_T, hLA_F⟩ := checkLiveSlotsEq2_zero_agree hagree hch0 hlen1 hlf' hmS hmD0
          cases hbrVal : evalSymCond s.frame sp l1 d1 p1 condSrc with
          | true =>
            simp only [hbrVal, ↓reduceIte] at hpc1
            exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s' fuel srcSteps 0 res m'
              hposS hleS hrS rfl hstk1 rfl hmEq hrc hrc' hrc1 rfl
              hlen1 hlf' hrun1 hwfP hsync_lt hsync_j_lt hchT hpc1 hpc' hLA_T
          | false =>
            simp only [hbrVal, Bool.false_eq_true, ↓reduceIte] at hpc1
            exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s' fuel srcSteps 0 res m'
              hposS hleS hrS rfl hstk1 rfl hmEq hrc hrc' hrc1 rfl
              hlen1 hlf' hrun1 hwfP hsync_lt hsync_j_lt hchF hpc1 hpc' hLA_F
    · cases hdstRun : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
          (SymState.init fn.numSlots.toNat) with
      | none => rw [hdstRun] at hchkB; cases hchkB
      | some exitDst =>
        rw [hdstRun] at hchkB
        have hdstMeta := runSymDstAux_meta hdstRun
        cases exitDst with
        | syncPt jEnd stDst =>
          dsimp only at hchkB
          simp only [Bool.and_eq_true] at hchkB
          rcases hchkB with ⟨hev, hchS⟩
          cases hchT : chaseToSync src0 cert.sync jEnd 64 trueRaw with
          | none => rw [hchT] at hchS; cases hchS
          | some kT =>
            cases hchF : chaseToSync src0 cert.sync jEnd 64 falseRaw with
            | none => rw [hchT, hchF] at hchS; cases hchS
            | some kF =>
              rw [hchT, hchF] at hchS
              have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
              have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
                  j false (SymState.init fn'.numSlots.toNat) = some (.syncPt jEnd stDst) := by
                rw [hns']; exact hdstRun
              have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
                (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
              cases hdstOut with
              | syncPt dstSteps s1' l1' d1' p1' hrD hpc1' hrc1' hstk1' hmD =>
                obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ :=
                  replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
                have hlen1' : s1'.frame.length = fn.numSlots.toNat := by
                  dsimp only at hdstMeta
                  rw [← hmD.env_size, hdstMeta, hinitSz]
                obtain ⟨hLA_T, hLA_F⟩ := checkLiveSlotsEq2_agree hagree hchS
                  hlen1 hlen1' hmS (hmem ▸ hmD) hlEq hdEq hpEq
                cases hbrVal : evalSymCond s.frame sp l1 d1 p1 condSrc with
                | true =>
                  simp only [hbrVal, ↓reduceIte] at hpc1
                  exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s1' fuel srcSteps dstSteps
                    res m' hposS hleS hrS hrD hstk1 hstk1' hmEq hrc hrc' hrc1 hrc1'
                    hlen1 hlen1' hrun1 hwfP hsync_lt hsync_j_lt hchT hpc1 hpc1' hLA_T
                | false =>
                  simp only [hbrVal, Bool.false_eq_true, ↓reduceIte] at hpc1
                  exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s1' fuel srcSteps dstSteps
                    res m' hposS hleS hrS hrD hstk1 hstk1' hmEq hrc hrc' hrc1 hrc1'
                    hlen1 hlen1' hrun1 hwfP hsync_lt hsync_j_lt hchF hpc1 hpc1' hLA_F
        | branch brOff' stDst condDst jTrue jFalse =>
          dsimp only at hchkB
          split at hchkB
          · cases hchkB
          · next hpreN =>
            have hpre : (checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
                condSrc.allSlotsLive (cert.liveBits.getD k #[])) = true := by
              cases hc : (checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
                  condSrc.allSlotsLive (cert.liveBits.getD k #[]))
              · exfalso; apply hpreN; rw [hc]; rfl
              · rfl
            simp only [Bool.and_eq_true] at hpre
            rcases hpre with ⟨hev, hcLive⟩
            have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
            have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
                j false (SymState.init fn'.numSlots.toNat) =
                some (.branch brOff' stDst condDst jTrue jFalse) := by
              rw [hns']; exact hdstRun
            have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
              (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
            cases hdstOut with
            | branch dstSteps s1' l1' d1' p1' hrD hpc1' hrc1' hstk1' hmD =>
              obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ := replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
              have hlen1' : s1'.frame.length = fn.numSlots.toNat := by
                dsimp only at hdstMeta
                rw [← hmD.env_size, hdstMeta, hinitSz]
              have hcCong : evalSymCond s.frame sp l1 d1 p1 condSrc =
                  evalSymCond s'.frame sp l1' d1' p1' condSrc := by
                rw [hlEq, hdEq, hpEq]; exact evalSymCond_congr hagree hcLive
              rcases ite_true_or hchkB with hsp | hchkB
              · by_cases hce : (condSrc == condDst) = true
                · simp only [hce, ↓reduceIte] at hsp
                  have hcondEq : condSrc = condDst := symCond_eq_of_beq hce
                  cases hchT : chaseToSync src0 cert.sync jTrue 64 trueRaw with
                  | none => rw [hchT] at hsp; cases hsp
                  | some kT =>
                    cases hchF : chaseToSync src0 cert.sync jFalse 64 falseRaw with
                    | none => rw [hchT, hchF] at hsp; cases hsp
                    | some kF =>
                      rw [hchT, hchF] at hsp
                      obtain ⟨hLA_T, hLA_F⟩ := checkLiveSlotsEq2_agree hagree hsp
                        hlen1 hlen1' hmS (hmem ▸ hmD) hlEq hdEq hpEq
                      cases hbrVal : evalSymCond s.frame sp l1 d1 p1 condSrc with
                      | true =>
                        have hbrD : evalSymCond s'.frame sp l1' d1' p1' condDst = true := by
                          rw [← hcondEq, ← hcCong, hbrVal]
                        simp only [hbrVal, ↓reduceIte] at hpc1
                        simp only [hbrD, ↓reduceIte] at hpc1'
                        exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s1' fuel srcSteps
                          dstSteps res m' hposS hleS hrS hrD hstk1 hstk1' hmEq hrc hrc' hrc1 hrc1'
                          hlen1 hlen1' hrun1 hwfP hsync_lt hsync_j_lt hchT hpc1 hpc1' hLA_T
                      | false =>
                        have hbrD : evalSymCond s'.frame sp l1' d1' p1' condDst = false := by
                          rw [← hcondEq, ← hcCong, hbrVal]
                        simp only [hbrVal, Bool.false_eq_true, ↓reduceIte] at hpc1
                        simp only [hbrD, Bool.false_eq_true, ↓reduceIte] at hpc1'
                        exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s1' fuel srcSteps
                          dstSteps res m' hposS hleS hrS hrD hstk1 hstk1' hmEq hrc hrc' hrc1 hrc1'
                          hlen1 hlen1' hrun1 hwfP hsync_lt hsync_j_lt hchF hpc1 hpc1' hLA_F
                · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hsp
              · by_cases hneg : (condDst == condSrc.neg) = true
                · simp only [hneg, ↓reduceIte] at hchkB
                  have hcondNeg : condDst = condSrc.neg := symCond_eq_of_beq hneg
                  cases hchT : chaseToSync src0 cert.sync jFalse 64 trueRaw with
                  | none => rw [hchT] at hchkB; cases hchkB
                  | some kT =>
                    cases hchF : chaseToSync src0 cert.sync jTrue 64 falseRaw with
                    | none => rw [hchT, hchF] at hchkB; cases hchkB
                    | some kF =>
                      rw [hchT, hchF] at hchkB
                      obtain ⟨hLA_T, hLA_F⟩ := checkLiveSlotsEq2_agree hagree hchkB
                        hlen1 hlen1' hmS (hmem ▸ hmD) hlEq hdEq hpEq
                      cases hbrVal : evalSymCond s.frame sp l1 d1 p1 condSrc with
                      | true =>
                        have hbrD : evalSymCond s'.frame sp l1' d1' p1' condDst = false := by
                          rw [hcondNeg, evalSymCond_neg, ← hcCong, hbrVal]; rfl
                        simp only [hbrVal, ↓reduceIte] at hpc1
                        simp only [hbrD, Bool.false_eq_true, ↓reduceIte] at hpc1'
                        exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s1' fuel srcSteps
                          dstSteps res m' hposS hleS hrS hrD hstk1 hstk1' hmEq hrc hrc' hrc1 hrc1'
                          hlen1 hlen1' hrun1 hwfP hsync_lt hsync_j_lt hchT hpc1 hpc1' hLA_T
                      | false =>
                        have hbrD : evalSymCond s'.frame sp l1' d1' p1' condDst = true := by
                          rw [hcondNeg, evalSymCond_neg, ← hcCong, hbrVal]; rfl
                        simp only [hbrVal, Bool.false_eq_true, ↓reduceIte] at hpc1
                        simp only [hbrD, ↓reduceIte] at hpc1'
                        exact OptCtx.step_sim_branch_arm ctx idx hidx s s' s1 s1' fuel srcSteps
                          dstSteps res m' hposS hleS hrS hrD hstk1 hstk1' hmEq hrc hrc' hrc1 hrc1'
                          hlen1 hlen1' hrun1 hwfP hsync_lt hsync_j_lt hchF hpc1 hpc1' hLA_F
                · simp only [hneg] at hchkB; cases hchkB
        | _ => cases hchkB

private theorem OptCtx.step_sim_exit_call {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) (sp : UInt64)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp' : ∀ pc, (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc →
      pc < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hlf' : s'.frame.length = P.fns[idx].numSlots.toNat)
    (hagree : LiveAgreeBits
      ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[]) s.frame s'.frame)
    (hfn : ∀ (i : Nat) (hi : i < P.fns.size),
      (P'.fns[i]'(ctx.fns_size ▸ hi)).arity = P.fns[i].arity ∧
      (P'.fns[i]'(ctx.fns_size ▸ hi)).retCount = P.fns[i].retCount ∧
      (P'.fns[i]'(ctx.fns_size ▸ hi)).numSlots = P.fns[i].numSlots ∧
      checkFnOpt P.fns P.fns[i]
        (rebaseSlice0 P.fns[i].entry.toNat P.fns[i].codeLen.toNat (extractSlice P.code P.fns[i]))
        (rebaseSlice0 (P'.fns[i]'(ctx.fns_size ▸ hi)).entry.toNat
          (P'.fns[i]'(ctx.fns_size ▸ hi)).codeLen.toNat
          (extractSlice P'.code (P'.fns[i]'(ctx.fns_size ▸ hi))))
        (certs[i]'(ctx.certs_size ▸ hi)) = true)
    (hwfP : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
      wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true)
    (hwfP' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat ≤ P'.code.size ∧
      wfRange P'.code P'.fns (P'.fns[idx]'(ctx.fns_size ▸ hidx))
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat = true)
    (kCall : Nat) (stSrc : SymState) (fnIdx : UInt32) (argBase retBase : Slot)
    (hsrc_sz : (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
      (extractSlice P.code P.fns[idx])).size = P.fns[idx].codeLen.toNat)
    (hdst_sz : (rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
      (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))).size =
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hsrcMeta : stSrc.env.size = (SymState.init P.fns[idx].numSlots.toNat).env.size)
    (hinitSz : (SymState.init P.fns[idx].numSlots.toNat).env.size = P.fns[idx].numSlots.toNat)
    (hsrcOut : SrcRunOutcome P P.fns[idx] s.frame sp s.mem s fuel
      (.call kCall stSrc fnIdx argBase retBase))
    (hchkB :
      (let dst0 := rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
        (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))
      let src0 := rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])
      let cert := certs[idx]'(ctx.certs_size ▸ hidx)
      match runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
          (SymState.init P.fns[idx].numSlots.toNat) with
      | some (.call jCall stDst fnIdx' argBase' retBase') =>
        match P.fns[fnIdx.toNat]? with
        | none => false
        | some callee =>
          fnIdx == fnIdx' && argBase == argBase' && retBase == retBase' &&
          kCall + 1 < src0.size && jCall + 1 < dst0.size &&
          (cert.sync.getD (kCall + 1) none == some (jCall + 1)) &&
          checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
          checkSliceSlotsEq (cert.liveBits.getD k #[]) argBase.toNat argBase'.toNat
            callee.arity.toNat stSrc stDst &&
          checkCallSavedEq P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
            (cert.liveBits.getD (kCall + 1) #[]) retBase.toNat callee.retCount.toNat stSrc stDst
      | _ => false) = true) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  have hns' : fn'.numSlots = fn.numSlots := (hfn idx hidx).2.2.1
  cases hsrcOut with
  | call srcPref hltS sA lA dA pA hrS hpcA hcodeA hrcA hstkA hmS =>
    have hlenA : sA.frame.length = fn.numSlots.toNat := by
      rw [← hmS.env_size, hsrcMeta, hinitSz]
    dsimp only at hchkB
    cases hdstRun : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
    | none => rw [hdstRun] at hchkB; cases hchkB
    | some exitDst =>
      rw [hdstRun] at hchkB
      have hdstMeta := runSymDstAux_meta hdstRun
      cases exitDst with
      | call jCall stDst fnIdx' argBase' retBase' =>
        dsimp only at hchkB
        cases hcal : P.fns[fnIdx.toNat]? with
        | none => rw [hcal] at hchkB; cases hchkB
        | some callee =>
          rw [hcal] at hchkB
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkB
          rcases hchkB with
            ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hkC_lt⟩, hjC_lt⟩, hsyncNext⟩, hev⟩, hargs⟩, hsaved⟩
          have hcal_lt : fnIdx.toNat < P.fns.size := by
            rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at hcal; cases hcal
          have hcal_eq : P.fns[fnIdx.toNat] = callee := by
            rw [Array.getElem?_eq_getElem hcal_lt] at hcal; exact Option.some.inj hcal
          have hcal'_get : P'.fns[fnIdx.toNat]? =
              some (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)) :=
            Array.getElem?_eq_getElem (ctx.fns_size ▸ hcal_lt)
          obtain ⟨hcalAr', hcalRc', hcalNs', _⟩ := hfn fnIdx.toNat hcal_lt
          have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
          have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
              j false (SymState.init fn'.numSlots.toNat) =
              some (.call jCall stDst fnIdx argBase retBase) := by
            rw [hns']; exact hdstRun
          have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
            (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
          cases hdstOut with
          | call dstPref s'A lA' dA' pA' hrD hpc'A hcode'A hrc'A hstk'A hmD =>
            obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ := replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
            have hlen'A : s'A.frame.length = fn.numSlots.toNat := by
              dsimp only at hdstMeta
              rw [← hmD.env_size, hdstMeta, hinitSz]
            have hcallWf : (Instr.core (.bcall fnIdx argBase retBase)).wf P.fns fn = true := by
              have hkC : kCall < fn.codeLen.toNat := Nat.lt_of_succ_lt (hsrc_sz ▸ hkC_lt)
              obtain ⟨insW, hcw, hww⟩ :=
                (wfRange_iff P.code P.fns fn fn.entry.toNat fn.codeLen.toNat).mp
                hwfP.2 kCall hkC
              rw [hpcA] at hcodeA; rw [hcodeA] at hcw
              exact (Option.some.inj hcw) ▸ hww
            dsimp only [Instr.wf, CoreOp.wf] at hcallWf
            rw [hcal] at hcallWf
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcallWf
            have hargsEq : AVM.readSlice sA.frame argBase.toNat callee.arity.toNat =
                AVM.readSlice s'A.frame argBase.toNat callee.arity.toNat :=
              checkSliceSlotsEq_readSlice hagree hargs hcallWf.1 hcallWf.1 hlenA hlen'A
                hmS (hmem ▸ hmD) hlEq hdEq hpEq
            have hstepC : step P sA = .next {
                pc := callee.entry.toNat
                frame := AVM.initFrame callee.numSlots.toNat
                  (AVM.readSlice sA.frame argBase.toNat callee.arity.toNat)
                retCount := callee.retCount.toNat
                mem := sA.mem
                stk := ⟨sA.pc + 1, sA.frame, sA.retCount, retBase⟩ :: sA.stk } := by
              dsimp only [step]; rw [hcodeA]; dsimp only [execIns, execCore]; rw [hcal]
            have hstepC' : step P' s'A = .next {
                pc := (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).entry.toNat
                frame := AVM.initFrame (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).numSlots.toNat
                  (AVM.readSlice s'A.frame argBase.toNat
                    (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).arity.toNat)
                retCount := (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).retCount.toNat
                mem := s'A.mem
                stk := ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retBase⟩ :: s'A.stk } := by
              dsimp only [step]; rw [hcode'A]; dsimp only [execIns, execCore]; rw [hcal'_get]
            refine .callStep (srcPref + 1) (dstPref + 1) (Nat.zero_lt_succ _) (by omega)
              fnIdx.toNat hcal_lt _ _
              (runSteps_add hrS (runSteps_one hstepC))
              (runSteps_add hrD (runSteps_one hstepC'))
              ⟨sA.pc + 1, sA.frame, sA.retCount, retBase⟩
              ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retBase⟩
              (kCall + 1) (jCall + 1) (hsrc_sz ▸ hkC_lt) (hdst_sz ▸ hjC_lt)
              (by simp [hstkA]) (by simp [hstk'A])
              (by dsimp only; omega) (by dsimp only; omega)
              (hrcA.trans hrc) (hrc'A.trans hrc')
              ⟨hsrc_sz ▸ hkC_lt, hsyncNext, rfl, hcal_eq ▸ hcallWf.2, hlenA, hlen'A,
                hcal_eq ▸ checkCallSavedEq_agree hagree hsaved hlenA hlen'A hmS (hmem ▸ hmD)
                  hlEq hdEq hpEq⟩
              hmEq.symm (by dsimp only; rw [hcal_eq]) rfl
              (by dsimp only; rw [hcal_eq]) (by dsimp only; rw [hcalRc']) ?_
            dsimp only
            rw [hcalAr', hcal_eq, ← hargsEq, ← hcal_eq]
            exact ctx.init_ok fnIdx.toNat hcal_lt _
      | _ => cases hchkB

private theorem OptCtx.step_sim_exit_callTable {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) (sp : UInt64)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp' : ∀ pc, (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc →
      pc < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hlf' : s'.frame.length = P.fns[idx].numSlots.toNat)
    (hagree : LiveAgreeBits
      ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[]) s.frame s'.frame)
    (hcts : P'.callTables = P.callTables)
    (hfn : ∀ (i : Nat) (hi : i < P.fns.size),
      (P'.fns[i]'(ctx.fns_size ▸ hi)).arity = P.fns[i].arity ∧
      (P'.fns[i]'(ctx.fns_size ▸ hi)).retCount = P.fns[i].retCount ∧
      (P'.fns[i]'(ctx.fns_size ▸ hi)).numSlots = P.fns[i].numSlots ∧
      checkFnOpt P.fns P.fns[i]
        (rebaseSlice0 P.fns[i].entry.toNat P.fns[i].codeLen.toNat (extractSlice P.code P.fns[i]))
        (rebaseSlice0 (P'.fns[i]'(ctx.fns_size ▸ hi)).entry.toNat
          (P'.fns[i]'(ctx.fns_size ▸ hi)).codeLen.toNat
          (extractSlice P'.code (P'.fns[i]'(ctx.fns_size ▸ hi))))
        (certs[i]'(ctx.certs_size ▸ hi)) = true)
    (hwfP : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
      wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true)
    (hwfP' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat ≤ P'.code.size ∧
      wfRange P'.code P'.fns (P'.fns[idx]'(ctx.fns_size ▸ hidx))
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat = true)
    (hrun : run P fuel s = .done res m')
    (kCall : Nat) (stSrc : SymState) (tblIdx : UInt32) (idxSlot argBase retBase : Slot)
    (arity retCount : UInt16)
    (hsrc_sz : (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
      (extractSlice P.code P.fns[idx])).size = P.fns[idx].codeLen.toNat)
    (hdst_sz : (rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
      (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))).size =
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hsrcMeta : stSrc.env.size = (SymState.init P.fns[idx].numSlots.toNat).env.size)
    (hinitSz : (SymState.init P.fns[idx].numSlots.toNat).env.size = P.fns[idx].numSlots.toNat)
    (hsrcOut : SrcRunOutcome P P.fns[idx] s.frame sp s.mem s fuel
      (.callTable kCall stSrc tblIdx idxSlot argBase retBase arity retCount))
    (hchkB :
      (let dst0 := rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
        (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))
      let src0 := rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])
      let cert := certs[idx]'(ctx.certs_size ▸ hidx)
      match runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
          (SymState.init P.fns[idx].numSlots.toNat) with
      | some (.callTable jCall stDst tblIdx' idxSlot' argBase' retBase' arity' retCount') =>
        let eIdxS := stSrc.get idxSlot
        let eIdxD := stDst.get idxSlot'
        tblIdx == tblIdx' && argBase == argBase' && retBase == retBase' &&
        arity == arity' && retCount == retCount' &&
        kCall + 1 < src0.size && jCall + 1 < dst0.size &&
        (cert.sync.getD (kCall + 1) none == some (jCall + 1)) &&
        checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
        eIdxS == eIdxD && eIdxS.allSlotsLive (cert.liveBits.getD k #[]) &&
        checkSliceSlotsEq (cert.liveBits.getD k #[]) argBase.toNat argBase'.toNat
          arity.toNat stSrc stDst &&
        checkCallSavedEq P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
          (cert.liveBits.getD (kCall + 1) #[]) retBase.toNat retCount.toNat stSrc stDst
      | _ => false) = true) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  have hns' : fn'.numSlots = fn.numSlots := (hfn idx hidx).2.2.1
  cases hsrcOut with
  | callTable srcPref hltS sA lA dA pA hrS hpcA hcodeA hrcA hstkA hmS =>
    have hlenA : sA.frame.length = fn.numSlots.toNat := by
      rw [← hmS.env_size, hsrcMeta, hinitSz]
    dsimp only at hchkB
    cases hdstRun : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
    | none => rw [hdstRun] at hchkB; cases hchkB
    | some exitDst =>
      rw [hdstRun] at hchkB
      have hdstMeta := runSymDstAux_meta hdstRun
      cases exitDst with
      | callTable jCall stDst tblIdx' idxSlot' argBase' retBase' arity' retCount' =>
        dsimp only at hchkB
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkB
        rcases hchkB with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hkC_lt⟩, hjC_lt⟩, hsyncNext⟩, hev⟩,
            hidxEq⟩, hidxLive⟩, hargs⟩, hsaved⟩
        have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
        have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
            j false (SymState.init fn'.numSlots.toNat) =
            some (.callTable jCall stDst tblIdx idxSlot' argBase retBase arity retCount) := by
          rw [hns']; exact hdstRun
        have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
          (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
        cases hdstOut with
        | callTable dstPref s'A lA' dA' pA' hrD hpc'A hcode'A hrc'A hstk'A hmD =>
          obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ := replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
          have hlen'A : s'A.frame.length = fn.numSlots.toNat := by
            dsimp only at hdstMeta
            rw [← hmD.env_size, hdstMeta, hinitSz]
          have hcallWf :
              (Instr.core (.bcallt tblIdx idxSlot argBase retBase arity retCount)).wf P.fns fn =
                true := by
            have hkC : kCall < fn.codeLen.toNat := Nat.lt_of_succ_lt (hsrc_sz ▸ hkC_lt)
            obtain ⟨insW, hcw, hww⟩ :=
              (wfRange_iff P.code P.fns fn fn.entry.toNat fn.codeLen.toNat).mp hwfP.2 kCall hkC
            rw [hpcA] at hcodeA; rw [hcodeA] at hcw
            exact (Option.some.inj hcw) ▸ hww
          have hcallWf' :
              (Instr.core (.bcallt tblIdx idxSlot' argBase retBase arity retCount)).wf P'.fns fn' =
                true := by
            have hjC : jCall < fn'.codeLen.toNat := Nat.lt_of_succ_lt (hdst_sz ▸ hjC_lt)
            obtain ⟨insW, hcw, hww⟩ :=
              (wfRange_iff P'.code P'.fns fn' fn'.entry.toNat fn'.codeLen.toNat).mp
                hwfP'.2 jCall hjC
            rw [hpc'A] at hcode'A; rw [hcode'A] at hcw
            exact (Option.some.inj hcw) ▸ hww
          dsimp only [Instr.wf, CoreOp.wf] at hcallWf hcallWf'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcallWf hcallWf'
          have hidxVal : AVM.frameGet sA.frame idxSlot = AVM.frameGet s'A.frame idxSlot' := by
            rw [hmS.frameGet_eq (hlenA ▸ hcallWf.1.1),
                hmD.frameGet_eq (by rw [hlen'A, ← hns']; exact hcallWf'.1.1),
                hlEq, hdEq, hpEq, ← symVal_eq_of_beq hidxEq]
            exact evalSym_congr hagree hidxLive
          have hargsEq : AVM.readSlice sA.frame argBase.toNat arity.toNat =
              AVM.readSlice s'A.frame argBase.toNat arity.toNat :=
            checkSliceSlotsEq_readSlice hagree hargs hcallWf.1.2 hcallWf.1.2 hlenA hlen'A
              hmS (hmem ▸ hmD) hlEq hdEq hpEq
          have hrunA : run P (fuel - srcPref) sA = .done res m' := by
            rw [← run_eq_of_runSteps hrS (Nat.le_of_lt hltS)]; exact hrun
          have hsub : fuel - srcPref = (fuel - srcPref - 1) + 1 := by omega
          rw [hsub, run] at hrunA
          have hstA_eq : step P sA =
              execCore P.fns (.bcallt tblIdx idxSlot argBase retBase arity retCount) sA
                P.callTables (P.evalSp sA.pc (sA.stk.map (·.pc))) P.roBase := by
            dsimp only [step]; rw [hcodeA]; rfl
          rw [hstA_eq] at hrunA
          dsimp only [execCore] at hrunA
          have hlt32 : (AVM.frameGet sA.frame idxSlot).toNat < 2 ^ 32 :=
            if h : (AVM.frameGet sA.frame idxSlot).toNat < 2 ^ 32 then h
            else by simp only [h, ↓reduceIte] at hrunA; cases hrunA
          simp only [hlt32, ↓reduceIte] at hrunA
          cases htbl : P.callTables[tblIdx.toNat]? with
          | none => rw [htbl] at hrunA; cases hrunA
          | some tbl =>
            rw [htbl] at hrunA; dsimp only at hrunA
            cases hent : tbl[(AVM.frameGet sA.frame idxSlot).toNat]? with
            | none => rw [hent] at hrunA; cases hrunA
            | some fnIdx =>
              rw [hent] at hrunA; dsimp only at hrunA
              cases hcal : P.fns[fnIdx.toNat]? with
              | none => rw [hcal] at hrunA; cases hrunA
              | some callee =>
                rw [hcal] at hrunA; dsimp only at hrunA
                have hsigC : (callee.arity == arity && callee.retCount == retCount) = true := by
                  cases h : (callee.arity == arity && callee.retCount == retCount)
                  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hrunA; cases hrunA
                  · rfl
                have harC : callee.arity = arity :=
                  beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).1
                have hrcC : callee.retCount = retCount :=
                  beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).2
                have hcal_lt : fnIdx.toNat < P.fns.size := by
                  rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
                  · exact h
                  · rw [Array.getElem?_eq_none h] at hcal; cases hcal
                have hcal_eq : P.fns[fnIdx.toNat] = callee := by
                  rw [Array.getElem?_eq_getElem hcal_lt] at hcal; exact Option.some.inj hcal
                have hcal'_get : P'.fns[fnIdx.toNat]? =
                    some (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)) :=
                  Array.getElem?_eq_getElem (ctx.fns_size ▸ hcal_lt)
                obtain ⟨hcalAr', hcalRc', hcalNs', _⟩ := hfn fnIdx.toNat hcal_lt
                have hcalRcEq : P.fns[fnIdx.toNat].retCount = retCount := by rw [hcal_eq, hrcC]
                have hstepC : step P sA = .next {
                    pc := callee.entry.toNat
                    frame := AVM.initFrame callee.numSlots.toNat
                      (AVM.readSlice sA.frame argBase.toNat callee.arity.toNat)
                    retCount := callee.retCount.toNat
                    mem := sA.mem
                    stk := ⟨sA.pc + 1, sA.frame, sA.retCount, retBase⟩ :: sA.stk } := by
                  rw [hstA_eq]; dsimp only [execCore]
                  simp only [hlt32, ↓reduceIte, htbl, hent, hcal, hsigC]
                have hstepC' : step P' s'A = .next {
                    pc := (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).entry.toNat
                    frame := AVM.initFrame
                      (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).numSlots.toNat
                      (AVM.readSlice s'A.frame argBase.toNat
                        (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).arity.toNat)
                    retCount := (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).retCount.toNat
                    mem := s'A.mem
                    stk := ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retBase⟩ :: s'A.stk } := by
                  dsimp only [step]; rw [hcode'A]; dsimp only [execIns, execCore]
                  rw [hcts, ← hidxVal]
                  simp only [hlt32, ↓reduceIte, htbl, hent, hcal'_get, hcalAr', hcalRc', hcal_eq,
                    hsigC]
                refine .callStep (srcPref + 1) (dstPref + 1) (Nat.zero_lt_succ _) (by omega)
                  fnIdx.toNat hcal_lt _ _
                  (runSteps_add hrS (runSteps_one hstepC))
                  (runSteps_add hrD (runSteps_one hstepC'))
                  ⟨sA.pc + 1, sA.frame, sA.retCount, retBase⟩
                  ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retBase⟩
                  (kCall + 1) (jCall + 1) (hsrc_sz ▸ hkC_lt) (hdst_sz ▸ hjC_lt)
                  (by simp [hstkA]) (by simp [hstk'A])
                  (by dsimp only; omega) (by dsimp only; omega)
                  (hrcA.trans hrc) (hrc'A.trans hrc')
                  ⟨hsrc_sz ▸ hkC_lt, hsyncNext, rfl, hcalRcEq.symm ▸ hcallWf.2, hlenA, hlen'A,
                    hcalRcEq.symm ▸ checkCallSavedEq_agree hagree hsaved hlenA hlen'A
                      hmS (hmem ▸ hmD) hlEq hdEq hpEq⟩
                  hmEq.symm (by dsimp only; rw [hcal_eq]) rfl
                  (by dsimp only; rw [hcal_eq]) (by dsimp only; rw [hcalRc']) ?_
                dsimp only
                rw [hcalAr', hcal_eq, harC, ← hargsEq, ← harC, ← hcal_eq]
                exact ctx.init_ok fnIdx.toNat hcal_lt _
      | _ => cases hchkB

private theorem OptCtx.step_sim_exit_callInd {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) (sp : UInt64)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp' : ∀ pc, (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc →
      pc < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hlf' : s'.frame.length = P.fns[idx].numSlots.toNat)
    (hagree : LiveAgreeBits
      ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[]) s.frame s'.frame)
    (hfn : ∀ (i : Nat) (hi : i < P.fns.size),
      (P'.fns[i]'(ctx.fns_size ▸ hi)).arity = P.fns[i].arity ∧
      (P'.fns[i]'(ctx.fns_size ▸ hi)).retCount = P.fns[i].retCount ∧
      (P'.fns[i]'(ctx.fns_size ▸ hi)).numSlots = P.fns[i].numSlots ∧
      checkFnOpt P.fns P.fns[i]
        (rebaseSlice0 P.fns[i].entry.toNat P.fns[i].codeLen.toNat (extractSlice P.code P.fns[i]))
        (rebaseSlice0 (P'.fns[i]'(ctx.fns_size ▸ hi)).entry.toNat
          (P'.fns[i]'(ctx.fns_size ▸ hi)).codeLen.toNat
          (extractSlice P'.code (P'.fns[i]'(ctx.fns_size ▸ hi))))
        (certs[i]'(ctx.certs_size ▸ hi)) = true)
    (hwfP : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
      wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true)
    (hwfP' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat ≤ P'.code.size ∧
      wfRange P'.code P'.fns (P'.fns[idx]'(ctx.fns_size ▸ hidx))
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat = true)
    (hrun : run P fuel s = .done res m')
    (kCall : Nat) (stSrc : SymState) (ptrSlot argBase retBase : Slot)
    (arity retCount : UInt16)
    (hsrc_sz : (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
      (extractSlice P.code P.fns[idx])).size = P.fns[idx].codeLen.toNat)
    (hdst_sz : (rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
      (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))).size =
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hsrcMeta : stSrc.env.size = (SymState.init P.fns[idx].numSlots.toNat).env.size)
    (hinitSz : (SymState.init P.fns[idx].numSlots.toNat).env.size = P.fns[idx].numSlots.toNat)
    (hsrcOut : SrcRunOutcome P P.fns[idx] s.frame sp s.mem s fuel
      (.callInd kCall stSrc ptrSlot argBase retBase arity retCount))
    (hchkB :
      (let dst0 := rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
        (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))
      let src0 := rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])
      let cert := certs[idx]'(ctx.certs_size ▸ hidx)
      match runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
          (SymState.init P.fns[idx].numSlots.toNat) with
      | some (.callInd jCall stDst ptrSlot' argBase' retBase' arity' retCount') =>
        let ePtrS := stSrc.get ptrSlot
        let ePtrD := stDst.get ptrSlot'
        argBase == argBase' && retBase == retBase' &&
        arity == arity' && retCount == retCount' &&
        kCall + 1 < src0.size && jCall + 1 < dst0.size &&
        (cert.sync.getD (kCall + 1) none == some (jCall + 1)) &&
        checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
        ePtrS == ePtrD && ePtrS.allSlotsLive (cert.liveBits.getD k #[]) &&
        checkSliceSlotsEq (cert.liveBits.getD k #[]) argBase.toNat argBase'.toNat
          arity.toNat stSrc stDst &&
        checkCallSavedEq P.fns[idx].numSlots.toNat (cert.liveBits.getD k #[])
          (cert.liveBits.getD (kCall + 1) #[]) retBase.toNat retCount.toNat stSrc stDst
      | _ => false) = true) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  have hns' : fn'.numSlots = fn.numSlots := (hfn idx hidx).2.2.1
  cases hsrcOut with
  | callInd srcPref hltS sA lA dA pA hrS hpcA hcodeA hrcA hstkA hmS =>
    have hlenA : sA.frame.length = fn.numSlots.toNat := by
      rw [← hmS.env_size, hsrcMeta, hinitSz]
    dsimp only at hchkB
    cases hdstRun : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
    | none => rw [hdstRun] at hchkB; cases hchkB
    | some exitDst =>
      rw [hdstRun] at hchkB
      have hdstMeta := runSymDstAux_meta hdstRun
      cases exitDst with
      | callInd jCall stDst ptrSlot' argBase' retBase' arity' retCount' =>
        dsimp only at hchkB
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkB
        rcases hchkB with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hkC_lt⟩, hjC_lt⟩, hsyncNext⟩, hev⟩,
            hptrEq⟩, hptrLive⟩, hargs⟩, hsaved⟩
        have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
        have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
            j false (SymState.init fn'.numSlots.toNat) =
            some (.callInd jCall stDst ptrSlot' argBase retBase arity retCount) := by
          rw [hns']; exact hdstRun
        have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
          (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
        cases hdstOut with
        | callInd dstPref s'A lA' dA' pA' hrD hpc'A hcode'A hrc'A hstk'A hmD =>
          obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ :=
            replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
          have hlen'A : s'A.frame.length = fn.numSlots.toNat := by
            dsimp only at hdstMeta
            rw [← hmD.env_size, hdstMeta, hinitSz]
          have hcallWf :
              (Instr.core (.bcalli ptrSlot argBase retBase arity retCount)).wf P.fns fn = true := by
            have hkC : kCall < fn.codeLen.toNat := Nat.lt_of_succ_lt (hsrc_sz ▸ hkC_lt)
            obtain ⟨insW, hcw, hww⟩ :=
              (wfRange_iff P.code P.fns fn fn.entry.toNat fn.codeLen.toNat).mp hwfP.2 kCall hkC
            rw [hpcA] at hcodeA; rw [hcodeA] at hcw
            exact (Option.some.inj hcw) ▸ hww
          have hcallWf' :
              (Instr.core (.bcalli ptrSlot' argBase retBase arity retCount)).wf P'.fns fn' =
                true := by
            have hjC : jCall < fn'.codeLen.toNat := Nat.lt_of_succ_lt (hdst_sz ▸ hjC_lt)
            obtain ⟨insW, hcw, hww⟩ :=
              (wfRange_iff P'.code P'.fns fn' fn'.entry.toNat fn'.codeLen.toNat).mp
                hwfP'.2 jCall hjC
            rw [hpc'A] at hcode'A; rw [hcode'A] at hcw
            exact (Option.some.inj hcw) ▸ hww
          dsimp only [Instr.wf, CoreOp.wf] at hcallWf hcallWf'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcallWf hcallWf'
          have hptrVal : AVM.frameGet sA.frame ptrSlot = AVM.frameGet s'A.frame ptrSlot' := by
            rw [hmS.frameGet_eq (hlenA ▸ hcallWf.1.1),
                hmD.frameGet_eq (by rw [hlen'A, ← hns']; exact hcallWf'.1.1),
                hlEq, hdEq, hpEq, ← symVal_eq_of_beq hptrEq]
            exact evalSym_congr hagree hptrLive
          have hargsEq : AVM.readSlice sA.frame argBase.toNat arity.toNat =
              AVM.readSlice s'A.frame argBase.toNat arity.toNat :=
            checkSliceSlotsEq_readSlice hagree hargs hcallWf.1.2 hcallWf.1.2 hlenA hlen'A
              hmS (hmem ▸ hmD) hlEq hdEq hpEq
          have hrunA : run P (fuel - srcPref) sA = .done res m' := by
            rw [← run_eq_of_runSteps hrS (Nat.le_of_lt hltS)]; exact hrun
          have hsub : fuel - srcPref = (fuel - srcPref - 1) + 1 := by omega
          rw [hsub, run] at hrunA
          have hstA_eq : step P sA =
              execCore P.fns (.bcalli ptrSlot argBase retBase arity retCount) sA
                P.callTables (P.evalSp sA.pc (sA.stk.map (·.pc))) P.roBase := by
            dsimp only [step]; rw [hcodeA]; rfl
          rw [hstA_eq] at hrunA
          dsimp only [execCore] at hrunA
          cases hdec : decodeFnHandle? (AVM.frameGet sA.frame ptrSlot) with
          | none => rw [hdec] at hrunA; cases hrunA
          | some fnIdx =>
            rw [hdec] at hrunA; dsimp only at hrunA
            cases hcal : P.fns[fnIdx.toNat]? with
            | none => rw [hcal] at hrunA; cases hrunA
            | some callee =>
              rw [hcal] at hrunA; dsimp only at hrunA
              have hsigC : (callee.arity == arity && callee.retCount == retCount) = true := by
                cases h : (callee.arity == arity && callee.retCount == retCount)
                · simp only [h, Bool.false_eq_true, ↓reduceIte] at hrunA; cases hrunA
                · rfl
              have harC : callee.arity = arity :=
                beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).1
              have hrcC : callee.retCount = retCount :=
                beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).2
              have hcal_lt : fnIdx.toNat < P.fns.size := by
                rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
                · exact h
                · rw [Array.getElem?_eq_none h] at hcal; cases hcal
              have hcal_eq : P.fns[fnIdx.toNat] = callee := by
                rw [Array.getElem?_eq_getElem hcal_lt] at hcal; exact Option.some.inj hcal
              have hcal'_get : P'.fns[fnIdx.toNat]? =
                  some (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)) :=
                Array.getElem?_eq_getElem (ctx.fns_size ▸ hcal_lt)
              obtain ⟨hcalAr', hcalRc', hcalNs', _⟩ := hfn fnIdx.toNat hcal_lt
              have hcalRcEq : P.fns[fnIdx.toNat].retCount = retCount := by rw [hcal_eq, hrcC]
              have hstepC : step P sA = .next {
                  pc := callee.entry.toNat
                  frame := AVM.initFrame callee.numSlots.toNat
                    (AVM.readSlice sA.frame argBase.toNat callee.arity.toNat)
                  retCount := callee.retCount.toNat
                  mem := sA.mem
                  stk := ⟨sA.pc + 1, sA.frame, sA.retCount, retBase⟩ :: sA.stk } := by
                rw [hstA_eq]; dsimp only [execCore]
                simp only [hdec, hcal, hsigC, ↓reduceIte]
              have hstepC' : step P' s'A = .next {
                  pc := (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).entry.toNat
                  frame := AVM.initFrame
                    (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).numSlots.toNat
                    (AVM.readSlice s'A.frame argBase.toNat
                      (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).arity.toNat)
                  retCount := (P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).retCount.toNat
                  mem := s'A.mem
                  stk := ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retBase⟩ :: s'A.stk } := by
                dsimp only [step]; rw [hcode'A]; dsimp only [execIns, execCore]
                rw [← hptrVal]
                simp only [hdec, hcal'_get, hcalAr', hcalRc', hcal_eq, hsigC, ↓reduceIte]
              refine .callStep (srcPref + 1) (dstPref + 1) (Nat.zero_lt_succ _) (by omega)
                fnIdx.toNat hcal_lt _ _
                (runSteps_add hrS (runSteps_one hstepC))
                (runSteps_add hrD (runSteps_one hstepC'))
                ⟨sA.pc + 1, sA.frame, sA.retCount, retBase⟩
                ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retBase⟩
                (kCall + 1) (jCall + 1) (hsrc_sz ▸ hkC_lt) (hdst_sz ▸ hjC_lt)
                (by simp [hstkA]) (by simp [hstk'A])
                (by dsimp only; omega) (by dsimp only; omega)
                (hrcA.trans hrc) (hrc'A.trans hrc')
                ⟨hsrc_sz ▸ hkC_lt, hsyncNext, rfl, hcalRcEq.symm ▸ hcallWf.2, hlenA, hlen'A,
                  hcalRcEq.symm ▸ checkCallSavedEq_agree hagree hsaved hlenA hlen'A
                    hmS (hmem ▸ hmD) hlEq hdEq hpEq⟩
                hmEq.symm (by dsimp only; rw [hcal_eq]) rfl
                (by dsimp only; rw [hcal_eq]) (by dsimp only; rw [hcalRc']) ?_
              dsimp only
              rw [hcalAr', hcal_eq, harC, ← hargsEq, ← harC, ← hcal_eq]
              exact ctx.init_ok fnIdx.toNat hcal_lt _
      | _ => cases hchkB

private theorem OptCtx.step_sim_exit_ret {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64) (sp : UInt64)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp' : ∀ pc, (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc →
      pc < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hlf' : s'.frame.length = P.fns[idx].numSlots.toNat)
    (hagree : LiveAgreeBits
      ((certs[idx]'(ctx.certs_size ▸ hidx)).liveBits.getD k #[]) s.frame s'.frame)
    (hrcF' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).retCount = P.fns[idx].retCount)
    (hns' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).numSlots = P.fns[idx].numSlots)
    (hwfP : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
      wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true)
    (hwfP' : (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat ≤ P'.code.size ∧
      wfRange P'.code P'.fns (P'.fns[idx]'(ctx.fns_size ▸ hidx))
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat = true)
    (kRet : Nat) (stSrc : SymState) (resBase : Slot)
    (hsrc_sz : (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
      (extractSlice P.code P.fns[idx])).size = P.fns[idx].codeLen.toNat)
    (hdst_sz : (rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
      (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))).size =
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hsrcMeta : stSrc.env.size = (SymState.init P.fns[idx].numSlots.toNat).env.size ∧
      kRet < (rebaseSlice0 P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat
        (extractSlice P.code P.fns[idx])).size)
    (hinitSz : (SymState.init P.fns[idx].numSlots.toNat).env.size = P.fns[idx].numSlots.toNat)
    (hsrcOut : SrcRunOutcome P P.fns[idx] s.frame sp s.mem s fuel (.ret kRet stSrc resBase))
    (hchkB :
      (let dst0 := rebaseSlice0 (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat
        (extractSlice P'.code (P'.fns[idx]'(ctx.fns_size ▸ hidx)))
      let cert := certs[idx]'(ctx.certs_size ▸ hidx)
      match runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
          (SymState.init P.fns[idx].numSlots.toNat) with
      | some (.ret _ stDst resBase') =>
        checkEventsEq (cert.liveBits.getD k #[]) stSrc stDst &&
        checkSliceSlotsEq (cert.liveBits.getD k #[]) resBase.toNat resBase'.toNat
          P.fns[idx].retCount.toNat stSrc stDst
      | _ => false) = true) :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  cases hsrcOut with
  | ret srcPref hltS sA lA dA pA hrS hpcA hcodeA hrcA hstkA hmS =>
    have hlenA : sA.frame.length = fn.numSlots.toNat := by
      rw [← hmS.env_size, hsrcMeta.1, hinitSz]
    have hkR : kRet < fn.codeLen.toNat := hsrc_sz ▸ hsrcMeta.2
    dsimp only at hchkB
    cases hdstRun : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
    | none => rw [hdstRun] at hchkB; cases hchkB
    | some exitDst =>
      rw [hdstRun] at hchkB
      have hdstMeta := runSymDstAux_meta hdstRun
      cases exitDst with
      | ret kRet' stDst resBase' =>
        dsimp only at hdstMeta
        have hkR' : kRet' < fn'.codeLen.toNat := hdst_sz ▸ hdstMeta.2
        simp only [Bool.and_eq_true] at hchkB
        rcases hchkB with ⟨hev, hres⟩
        have hrepD := replay_dst_of_events hagree hev hmS.replay_ok
        have hdstRun' : runSymDstAux dst0 (computeDstLeaders dst0 cert.sync) (dst0.size + 2)
            j false (SymState.init fn'.numSlots.toNat) = some (.ret kRet' stDst resBase') := by
          rw [hns']; exact hdstRun
        have hdstOut := runSymDstAux_sound hwfP'.1 hwfP'.2 hdstRun' hpc'
          (by rw [hns']; exact hlf') hsp' (by rw [← hmem, ctx.roBase_eq]; exact hrepD)
        cases hdstOut with
        | ret dstPref s'A lA' dA' pA' hrD hpc'A hcode'A hrc'A hstk'A hmD =>
          obtain ⟨hmEq, hlEq, hdEq, hpEq⟩ := replay_match_eq (hmem ▸ ctx.roBase_eq ▸ hmD) hrepD
          have hlen'A : s'A.frame.length = fn.numSlots.toNat := by
            rw [← hmD.env_size, hdstMeta.1, hinitSz]
          have hretWf : resBase.toNat + fn.retCount.toNat ≤ fn.numSlots.toNat := by
            obtain ⟨insW, hcw, hww⟩ :=
              (wfRange_iff P.code P.fns fn fn.entry.toNat fn.codeLen.toNat).mp
              hwfP.2 kRet hkR
            rw [hpcA] at hcodeA; rw [hcodeA] at hcw
            have hbw := (Option.some.inj hcw) ▸ hww
            dsimp only [Instr.wf, CoreOp.wf] at hbw
            exact of_decide_eq_true hbw
          have hretWf' : resBase'.toNat + fn.retCount.toNat ≤ fn.numSlots.toNat := by
            obtain ⟨insW, hcw, hww⟩ :=
              (wfRange_iff P'.code P'.fns fn' fn'.entry.toNat fn'.codeLen.toNat).mp
              hwfP'.2 kRet' hkR'
            rw [hpc'A] at hcode'A; rw [hcode'A] at hcw
            have hbw := (Option.some.inj hcw) ▸ hww
            dsimp only [Instr.wf, CoreOp.wf] at hbw
            have hle := of_decide_eq_true hbw
            rw [hrcF', hns'] at hle; exact hle
          refine .retStep srcPref dstPref hltS sA s'A resBase resBase' hrS hrD hstkA hstk'A
            hmEq.symm (hrcA.trans hrc) (hrc'A.trans hrc') hcodeA hcode'A ?_
          rw [hrcA.trans hrc, hrc'A.trans hrc']
          exact checkSliceSlotsEq_readSlice hagree hres hretWf hretWf' hlenA hlen'A
            hmS (hmem ▸ hmD) hlEq hdEq hpEq
      | _ => cases hchkB

private theorem checkFnOpt_sync_j_lt {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {cert : FnOptCert} {dstLen : Nat}
    (hcfn : checkFnOpt fns fn src0 dst0 cert = true)
    (hdst_sz : dst0.size = dstLen) :
    ∀ kE jE, cert.sync.getD kE none = some jE → jE < dstLen := by
  unfold checkFnOpt at hcfn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allBelow_iff] at hcfn
  intro kE jE hE
  have hkE : kE < src0.size := by
    rcases Nat.lt_or_ge kE src0.size with h | h
    · exact h
    · exfalso
      have hsz : cert.sync.size = src0.size := hcfn.1.1.1.2
      simp [Array.getD, show ¬(kE < cert.sync.size) by omega] at hE
  have hb := hcfn.2 kE hkE
  rw [hE] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hdst_sz ▸ hb.1

private theorem checkBlockAt_none {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)} {k j : Nat}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false
      (SymState.init fn.numSlots.toNat) = none)
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) : False := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; cases h

private theorem checkBlockAt_syncPt {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)} {k j kEnd : Nat}
    {stSrc : SymState}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false (SymState.init fn.numSlots.toNat) =
      some (.syncPt kEnd stSrc))
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) :
    (match sync.getD kEnd none with
      | none => false
      | some jTgt =>
        if jTgt == j &&
            checkNoStoreEvents stSrc &&
            checkLiveSlotsEq fn.numSlots.toNat (liveBits.getD k #[]) (liveBits.getD kEnd #[])
              stSrc (SymState.init fn.numSlots.toNat) then
          true
        else
          match runSymDstAux dst0 dstLeaders (dst0.size + 2) j false
              (SymState.init fn.numSlots.toNat) with
          | some (.syncPt jEnd stDst) =>
            jEnd == jTgt && checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
            checkLiveSlotsEq fn.numSlots.toNat (liveBits.getD k #[]) (liveBits.getD kEnd #[])
              stSrc stDst
          | _ => false) = true := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; exact h

private theorem checkBlockAt_branch {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)}
    {k j brOff trueRaw falseRaw : Nat} {stSrc : SymState} {condSrc : SymCond}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false (SymState.init fn.numSlots.toNat) =
      some (.branch brOff stSrc condSrc trueRaw falseRaw))
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) :
    (if checkNoStoreEvents stSrc &&
        match chaseToSync src0 sync j 64 trueRaw,
            chaseToSync src0 sync j 64 falseRaw with
        | some kT, some kF =>
          checkLiveSlotsEq2 fn.numSlots.toNat (liveBits.getD k #[])
            (liveBits.getD kT #[]) (liveBits.getD kF #[]) stSrc
            (SymState.init fn.numSlots.toNat)
        | _, _ => false then
      true
    else
      match runSymDstAux dst0 dstLeaders (dst0.size + 2) j false
          (SymState.init fn.numSlots.toNat) with
      | some (.syncPt jEnd stDst) =>
        checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
        match chaseToSync src0 sync jEnd 64 trueRaw,
            chaseToSync src0 sync jEnd 64 falseRaw with
        | some kT, some kF =>
          checkLiveSlotsEq2 fn.numSlots.toNat (liveBits.getD k #[])
            (liveBits.getD kT #[]) (liveBits.getD kF #[]) stSrc stDst
        | _, _ => false
      | some (.branch _ stDst condDst jTrue jFalse) =>
        if !(checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
            condSrc.allSlotsLive (liveBits.getD k #[])) then false
        else if (if condSrc == condDst then
            match chaseToSync src0 sync jTrue 64 trueRaw,
                chaseToSync src0 sync jFalse 64 falseRaw with
            | some kT, some kF =>
              checkLiveSlotsEq2 fn.numSlots.toNat (liveBits.getD k #[])
                (liveBits.getD kT #[]) (liveBits.getD kF #[]) stSrc stDst
            | _, _ => false
          else false) then true
        else if condDst == condSrc.neg then
          match chaseToSync src0 sync jFalse 64 trueRaw,
              chaseToSync src0 sync jTrue 64 falseRaw with
          | some kT, some kF =>
            checkLiveSlotsEq2 fn.numSlots.toNat (liveBits.getD k #[])
              (liveBits.getD kT #[]) (liveBits.getD kF #[]) stSrc stDst
          | _, _ => false
        else false
      | _ => false) = true := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; exact h

private theorem checkBlockAt_call {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)}
    {k j kCall : Nat} {stSrc : SymState} {fnIdx : UInt32} {argBase retBase : Slot}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false (SymState.init fn.numSlots.toNat) =
      some (.call kCall stSrc fnIdx argBase retBase))
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) :
    (match runSymDstAux dst0 dstLeaders (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
      | some (.call jCall stDst fnIdx' argBase' retBase') =>
        match fns[fnIdx.toNat]? with
        | none => false
        | some callee =>
          fnIdx == fnIdx' && argBase == argBase' && retBase == retBase' &&
          kCall + 1 < src0.size && jCall + 1 < dst0.size &&
          (sync.getD (kCall + 1) none == some (jCall + 1)) &&
          checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
          checkSliceSlotsEq (liveBits.getD k #[]) argBase.toNat argBase'.toNat
            callee.arity.toNat stSrc stDst &&
          checkCallSavedEq fn.numSlots.toNat (liveBits.getD k #[])
            (liveBits.getD (kCall + 1) #[]) retBase.toNat callee.retCount.toNat stSrc stDst
      | _ => false) = true := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; exact h

private theorem checkBlockAt_callTable {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)}
    {k j kCall : Nat} {stSrc : SymState} {tblIdx : UInt32} {idxSlot argBase retBase : Slot}
    {arity retCount : UInt16}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false (SymState.init fn.numSlots.toNat) =
      some (.callTable kCall stSrc tblIdx idxSlot argBase retBase arity retCount))
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) :
    (match runSymDstAux dst0 dstLeaders (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
      | some (.callTable jCall stDst tblIdx' idxSlot' argBase' retBase' arity' retCount') =>
        let eIdxS := stSrc.get idxSlot
        let eIdxD := stDst.get idxSlot'
        tblIdx == tblIdx' && argBase == argBase' && retBase == retBase' &&
        arity == arity' && retCount == retCount' &&
        kCall + 1 < src0.size && jCall + 1 < dst0.size &&
        (sync.getD (kCall + 1) none == some (jCall + 1)) &&
        checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
        eIdxS == eIdxD && eIdxS.allSlotsLive (liveBits.getD k #[]) &&
        checkSliceSlotsEq (liveBits.getD k #[]) argBase.toNat argBase'.toNat
          arity.toNat stSrc stDst &&
        checkCallSavedEq fn.numSlots.toNat (liveBits.getD k #[])
          (liveBits.getD (kCall + 1) #[]) retBase.toNat retCount.toNat stSrc stDst
      | _ => false) = true := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; exact h

private theorem checkBlockAt_callInd {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)}
    {k j kCall : Nat} {stSrc : SymState} {ptrSlot argBase retBase : Slot}
    {arity retCount : UInt16}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false (SymState.init fn.numSlots.toNat) =
      some (.callInd kCall stSrc ptrSlot argBase retBase arity retCount))
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) :
    (match runSymDstAux dst0 dstLeaders (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
      | some (.callInd jCall stDst ptrSlot' argBase' retBase' arity' retCount') =>
        let ePtrS := stSrc.get ptrSlot
        let ePtrD := stDst.get ptrSlot'
        argBase == argBase' && retBase == retBase' &&
        arity == arity' && retCount == retCount' &&
        kCall + 1 < src0.size && jCall + 1 < dst0.size &&
        (sync.getD (kCall + 1) none == some (jCall + 1)) &&
        checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
        ePtrS == ePtrD && ePtrS.allSlotsLive (liveBits.getD k #[]) &&
        checkSliceSlotsEq (liveBits.getD k #[]) argBase.toNat argBase'.toNat
          arity.toNat stSrc stDst &&
        checkCallSavedEq fn.numSlots.toNat (liveBits.getD k #[])
          (liveBits.getD (kCall + 1) #[]) retBase.toNat retCount.toNat stSrc stDst
      | _ => false) = true := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; exact h

private theorem checkBlockAt_ret {fns : Array FnInfo} {fn : FnInfo}
    {src0 dst0 : Array Instr} {dstLeaders : Array Bool}
    {sync : Array (Option Nat)} {liveBits : Array (Array UInt64)}
    {k j kRet : Nat} {stSrc : SymState} {resBase : Slot}
    (hrun : runSymSrcAux src0 sync (src0.size + 65) k false (SymState.init fn.numSlots.toNat) =
      some (.ret kRet stSrc resBase))
    (h : checkBlockAt fns fn src0 dst0 dstLeaders sync liveBits k j = true) :
    (match runSymDstAux dst0 dstLeaders (dst0.size + 2) j false
        (SymState.init fn.numSlots.toNat) with
      | some (.ret _ stDst resBase') =>
        checkEventsEq (liveBits.getD k #[]) stSrc stDst &&
        checkSliceSlotsEq (liveBits.getD k #[]) resBase.toNat resBase'.toNat
          fn.retCount.toNat stSrc stDst
      | _ => false) = true := by
  unfold checkBlockAt at h; dsimp only at h; rw [hrun] at h; exact h

private theorem OptCtx.step_sim {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64)
    (hk_cl : k < P.fns[idx].codeLen.toNat)
    (_hj_cl : j < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpc' : s'.pc = (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp_fn : ∀ pc₁ pc₂,
      P.fns[idx].entry.toNat ≤ pc₁ → pc₁ < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat →
      (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc₂ →
      pc₂ < (P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      P'.evalSp pc₂ (s'.stk.map (·.pc)) = P.evalSp pc₁ (s.stk.map (·.pc)))
    (hinv : OptLocalInv ctx idx hidx k j s.frame s'.frame)
    (hrun : run P fuel s = .done res m') :
    StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' := by
  obtain ⟨hwf', _, _, hcts, _, _, _, hfn⟩ := ctx.props
  obtain ⟨_, hrcF', hns', hcfn⟩ := hfn idx hidx
  have hwfP := (prog_wf_props ctx.hwf).2.2.2.2 idx hidx
  have hwfP' := (prog_wf_props hwf').2.2.2.2 idx (ctx.fns_size ▸ hidx)
  rcases hinv with ⟨hk, hsync, hlf, hlf', hagree⟩
  let fn := P.fns[idx]
  let fn' := P'.fns[idx]'(ctx.fns_size ▸ hidx)
  let cert := certs[idx]'(ctx.certs_size ▸ hidx)
  let src0 := rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)
  let dst0 := rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')
  have hsrc_sz : src0.size = fn.codeLen.toNat := by
    dsimp only [src0]; rw [rebaseSlice0_size, extractSlice_size]
  have hdst_sz : dst0.size = fn'.codeLen.toNat := by
    dsimp only [dst0]; rw [rebaseSlice0_size, extractSlice_size]
  have hsync_j_lt := checkFnOpt_sync_j_lt hcfn hdst_sz
  unfold checkFnOpt at hcfn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, allBelow_iff] at hcfn
  have hblk := hcfn.2 k (by rw [hsrc_sz]; exact hk)
  rw [hsync] at hblk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hblk
  rcases hblk with ⟨_, hchkB⟩
  let spcs := s.stk.map (·.pc)
  suffices ∀ (sp : UInt64),
      (∀ pc, fn.entry.toNat ≤ pc → pc < fn.entry.toNat + fn.codeLen.toNat →
        P.evalSp pc spcs = sp) →
      (∀ pc, fn'.entry.toNat ≤ pc → pc < fn'.entry.toNat + fn'.codeLen.toNat →
        P'.evalSp pc (s'.stk.map (·.pc)) = sp) →
      StepResult ctx.fns_size (OptLocalInv ctx) (OptSavedInv ctx) idx hidx s s' fuel res m' from
    this (P.evalSp s.pc spcs)
      (fun pc hge hlt =>
        P.evalSp_eq_within_fn hidx (pc1 := pc) (pc2 := s.pc) spcs
          hge hlt (by omega) (by omega))
      (fun pc hge hlt => hsp_fn s.pc pc (by omega) (by omega) hge hlt)
  intro sp hspSrc hspDst
  cases hsrcRun : runSymSrcAux src0 cert.sync (src0.size + 65) k false
      (SymState.init fn.numSlots.toNat) with
  | none => exact False.elim (checkBlockAt_none hsrcRun hchkB)
  | some exitSrc =>
    have hsrcOut := runSymSrcAux_sound hwfP.2.1 hwfP.2.2.2 hsrcRun hpc hlf hspSrc hrun
    have hsrcMeta := runSymSrcAux_meta hsrcRun
    have hinitSz : (SymState.init fn.numSlots.toNat).env.size = fn.numSlots.toNat := by
      simp [SymState.init]
    cases exitSrc with
    | trap => cases hsrcOut
    | syncPt kEnd stSrc =>
      exact OptCtx.step_sim_exit_syncPt ctx idx hidx k j s s' fuel res m' sp hpc' hrc hrc' hmem
        hspDst hlf' hagree hns' hcfn.1.1.1.2 hsync_j_lt ⟨hwfP'.2.1, hwfP'.2.2.2⟩ kEnd stSrc
        hsrc_sz hsrcMeta hinitSz hsrcOut (checkBlockAt_syncPt hsrcRun hchkB)
    | branch brOff stSrc condSrc trueRaw falseRaw =>
      exact OptCtx.step_sim_exit_branch ctx idx hidx k j s s' fuel res m' sp hpc' hrc hrc' hmem
        hspDst hlf' hagree hns' hcfn.1.1.1.2 hsync_j_lt ⟨hwfP.2.1, hwfP.2.2.2⟩
        ⟨hwfP'.2.1, hwfP'.2.2.2⟩ hrun brOff stSrc condSrc trueRaw falseRaw
        hsrc_sz hsrcMeta hinitSz hsrcOut (checkBlockAt_branch hsrcRun hchkB)
    | call kCall stSrc fnIdx argBase retBase =>
      exact OptCtx.step_sim_exit_call ctx idx hidx k j s s' fuel res m' sp hpc' hrc hrc' hmem
        hspDst hlf' hagree hfn ⟨hwfP.2.1, hwfP.2.2.2⟩ ⟨hwfP'.2.1, hwfP'.2.2.2⟩ kCall stSrc fnIdx
        argBase retBase hsrc_sz hdst_sz hsrcMeta hinitSz hsrcOut (checkBlockAt_call hsrcRun hchkB)
    | callTable kCall stSrc tblIdx idxSlot argBase retBase arity retCount =>
      exact OptCtx.step_sim_exit_callTable ctx idx hidx k j s s' fuel res m' sp hpc' hrc hrc' hmem
        hspDst hlf' hagree hcts hfn ⟨hwfP.2.1, hwfP.2.2.2⟩ ⟨hwfP'.2.1, hwfP'.2.2.2⟩ hrun
        kCall stSrc tblIdx idxSlot argBase retBase arity retCount
        hsrc_sz hdst_sz hsrcMeta hinitSz hsrcOut (checkBlockAt_callTable hsrcRun hchkB)
    | callInd kCall stSrc ptrSlot argBase retBase arity retCount =>
      exact OptCtx.step_sim_exit_callInd ctx idx hidx k j s s' fuel res m' sp hpc' hrc hrc' hmem
        hspDst hlf' hagree hfn ⟨hwfP.2.1, hwfP.2.2.2⟩ ⟨hwfP'.2.1, hwfP'.2.2.2⟩ hrun
        kCall stSrc ptrSlot argBase retBase arity retCount
        hsrc_sz hdst_sz hsrcMeta hinitSz hsrcOut (checkBlockAt_callInd hsrcRun hchkB)
    | ret kRet stSrc resBase =>
      exact OptCtx.step_sim_exit_ret ctx idx hidx k j s s' fuel res m' sp hpc' hrc hrc' hmem
        hspDst hlf' hagree hrcF' hns' ⟨hwfP.2.1, hwfP.2.2.2⟩ ⟨hwfP'.2.1, hwfP'.2.2.2⟩ kRet stSrc
        resBase hsrc_sz hdst_sz hsrcMeta hinitSz hsrcOut (checkBlockAt_ret hsrcRun hchkB)

/-- Instantiated `ProgSimSpec` for any `P → P'` passing `checkProgOpt P P' certs = true`. -/
private def OptCtx.simSpec {P P' : Prog} {certs : Array FnOptCert}
    (ctx : OptCtx P P' certs) : ProgSimSpec P P' where
  LocalInv := OptLocalInv ctx
  SavedInv := OptSavedInv ctx
  fns_size := ctx.fns_size
  fnNames_eq := ctx.props.2.2.1
  stackMeta := ctx.props.2.2.2.2.1
  codeLen_pos := fun idx h =>
    ⟨((prog_wf_props ctx.hwf).2.2.2.2 idx h).1,
      ((prog_wf_props ctx.props.1).2.2.2.2 idx (ctx.fns_size ▸ h)).1⟩
  fn_sig := fun idx h => let p := ctx.props.2.2.2.2.2.2.2 idx h; ⟨p.1, p.2.1⟩
  init_ok := ctx.init_ok
  ret_restore := ctx.ret_restore
  step_sim := ctx.step_sim

/-! ## 3. Headline Validator & Driver Soundness Theorems (`<= std3`) -/

/-- `checkProgOpt P P' certs = true` implies `P'.wf = true`. -/
public theorem checkProgOpt_wf {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) : P'.wf = true := by
  unfold checkProgOpt at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1

/-- `checkProgOpt P P' certs = true` implies `P'.closed = true`. -/
public theorem checkProgOpt_closed {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) : P'.closed = true := by
  unfold checkProgOpt at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.2

/-- `checkProgOpt P P' certs = true` implies `P'.callTables = P.callTables`. -/
public theorem checkProgOpt_callTables {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) : P'.callTables = P.callTables := by
  unfold checkProgOpt at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

/-- `checkProgOpt P P' certs = true` implies `P'.roBase = P.roBase`. -/
public theorem checkProgOpt_roBase {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) : P'.roBase = P.roBase := by
  unfold checkProgOpt at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

/-- `checkProgOpt P P' certs = true` implies `SameStackMeta P P'`. -/
public theorem checkProgOpt_sameStackMeta {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) : SameStackMeta P P' := by
  unfold checkProgOpt at h
  simp only [Bool.and_eq_true] at h
  exact sameStackMeta_of_check h.1.1.1.2

/-- `checkProgOpt P P' certs = true` preserves `fnNames`, `fns.size`, and function signatures. -/
public theorem checkProgOpt_fn_spec {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) :
    P'.fnNames = P.fnNames ∧ P'.fns.size = P.fns.size ∧
    ∀ (idx : Nat) (hi : idx < P.fns.size),
      (P'.fns[idx]'(by
        unfold checkProgOpt at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.2]; exact hi)).arity = P.fns[idx].arity ∧
      (P'.fns[idx]'(by
        unfold checkProgOpt at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.2]; exact hi)).retCount = P.fns[idx].retCount := by
  unfold checkProgOpt at h
  simp only [Bool.and_eq_true, beq_iff_eq, allBelow_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hnames⟩, _⟩, _⟩, _⟩, hfsz⟩, hcsz⟩, hall⟩
  refine ⟨hnames, hfsz, fun idx hi => ?_⟩
  have h1 := hall idx hi
  rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem (hfsz ▸ hi),
      Array.getElem?_eq_getElem (hcsz ▸ hi)] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1, h1.1.1.2⟩

/-- `checkProgOpt P P' certs = true` preserves `Prog.findFn`. -/
public theorem checkProgOpt_findFn {P P' : Prog} {certs : Array FnOptCert}
    (h : checkProgOpt P P' certs = true) (entry : String) :
    P'.findFn entry = P.findFn entry := by
  unfold Prog.findFn
  rw [(checkProgOpt_fn_spec h).1]

/-- **Core Validator Soundness (`<= std3`, zero `FastInterp.Instr`/`CallBank`):**
Every terminating `RB64.run` on well-formed `P` terminates with identical return words and memory
on any `P'` accepted by `RB64.checkProgOpt P P' certs = true`. -/
public theorem checkProgOpt_sound {P P' : Prog} {certs : Array FnOptCert}
    (hwf : P.wf = true) (hchk : checkProgOpt P P' certs = true)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : run P fuel (init P entry args m) = .done res m') :
    ∃ steps, run P' steps (init P' entry args m) = .done res m' :=
  (OptCtx.simSpec ⟨hwf, hchk⟩).sim_init hrun

/-- `RB64.optProg` preserves `Prog.wf`. -/
public theorem optProg_wf (P : Prog) (hwf : P.wf = true) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    (optProg P truncSt4 protFn).wf = true := by
  unfold optProg
  split
  · exact hwf
  · dsimp only
    split
    · next hchk => exact checkProgOpt_wf hchk
    · exact hwf

/-- `RB64.optProg` preserves `Prog.closed`. -/
public theorem optProg_closed (P : Prog) (hcl : P.closed = true) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    (optProg P truncSt4 protFn).closed = true := by
  unfold optProg
  split
  · exact hcl
  · dsimp only
    split
    · next hchk => exact checkProgOpt_closed hchk
    · exact hcl

/-- `RB64.optProg` preserves `fnNames`, `fns.size`, and every function's `(arity, retCount)`. -/
public theorem optProg_fn_spec (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    let P' := optProg P truncSt4 protFn
    P'.fnNames = P.fnNames ∧ P'.fns.size = P.fns.size ∧
    ∀ (idx : Nat) (hi : idx < P.fns.size),
      (P'.fns[idx]'(by
        unfold P' optProg; split; · exact hi
        · dsimp only; split
          · next hchk => rw [(checkProgOpt_fn_spec hchk).2.1]; exact hi
          · exact hi)).arity = P.fns[idx].arity ∧
      (P'.fns[idx]'(by
        unfold P' optProg; split; · exact hi
        · dsimp only; split
          · next hchk => rw [(checkProgOpt_fn_spec hchk).2.1]; exact hi
          · exact hi)).retCount = P.fns[idx].retCount := by
  dsimp only
  unfold optProg
  split
  · exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  · dsimp only
    split
    · next hchk => exact checkProgOpt_fn_spec hchk
    · exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- `RB64.optProg` preserves `Prog.findFn`. -/
public theorem optProg_findFn (P : Prog) (entry : String) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    (optProg P truncSt4 protFn).findFn entry = P.findFn entry := by
  unfold Prog.findFn
  rw [(optProg_fn_spec P truncSt4 protFn).1]

/-- `RB64.optProg` preserves `Prog.callTables`. -/
public theorem optProg_callTables (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    (optProg P truncSt4 protFn).callTables = P.callTables := by
  unfold optProg
  split
  · rfl
  · dsimp only
    split
    · next hchk => exact checkProgOpt_callTables hchk
    · rfl

/-- `RB64.optProg` preserves `Prog.roBase`. -/
public theorem optProg_roBase (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    (optProg P truncSt4 protFn).roBase = P.roBase := by
  unfold optProg
  split
  · rfl
  · dsimp only
    split
    · next hchk => exact checkProgOpt_roBase hchk
    · rfl

/-- `RB64.optProg` preserves stack-slab metadata (`SameStackMeta`). -/
public theorem optProg_sameStackMeta (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt) :
    SameStackMeta P (optProg P truncSt4 protFn) := by
  unfold optProg
  split
  · exact sameStackMeta_refl P
  · dsimp only
    split
    · next hchk => exact checkProgOpt_sameStackMeta hchk
    · exact sameStackMeta_refl P

/-- **Top-level soundness of `RB64.optProg` (`<= std3`, zero `FastInterp.Instr`/`CallBank`):**
Every terminating `RB64.run` on well-formed `P` terminates with identical return words and memory
on `RB64.optProg P truncSt4 protFn` (for arbitrary `truncSt4` and arbitrary `protFn`). -/
public theorem optProg_sound {P : Prog} (hwf : P.wf = true) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : run P fuel (init P entry args m) = .done res m') :
    ∃ steps, run (optProg P truncSt4 protFn) steps
      (init (optProg P truncSt4 protFn) entry args m) = .done res m' := by
  unfold optProg
  split
  · exact ⟨fuel, hrun⟩
  · dsimp only
    split
    · next hchk => exact checkProgOpt_sound hwf hchk hrun
    · exact ⟨fuel, hrun⟩

/-! ## 4. Parallel Equivalence (`optProgPar_eq`) & Derived Soundness -/

private theorem optStage1Par_eq (P : Prog) (costs : Array Nat) (rawSlices : Array (Array Instr))
    (hRaw : rawSlices.size = P.fns.size)
    (hSlice : ∀ i : Fin P.fns.size,
      rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm) = extractSlice P.code P.fns[i.1])
    (workers threshold : Nat) :
    optStage1Par P costs rawSlices hRaw hSlice workers threshold = Array.ofFn (optStage1Fn P) :=
  (parEvalFinLptOpt ..).2

private theorem optStage2Par_eq (nFns : Nat) (costs : Array Nat) (fns1 : Array FnInfo)
    (slices1 : Array (Array Instr)) (truncSt4 : Bool) (workers threshold : Nat) :
    optStage2Par nFns costs fns1 slices1 truncSt4 workers threshold =
      Array.ofFn (optStage2Fn nFns fns1 slices1 truncSt4) :=
  (parEvalFinLptOpt ..).2

private theorem optStage3aPar_eq (nFns : Nat) (costs : Array Nat) (P2 : Prog)
    (slices2 : Array (Array Instr)) (prot joins2 : Array (Array Bool)) (wholeFn : Array Bool)
    (truncSt4 : Bool) (workers threshold : Nat) :
    optStage3aPar nFns costs P2 slices2 prot joins2 wholeFn truncSt4 workers threshold =
      Array.ofFn (optStage3aFn nFns P2 slices2 prot joins2 wholeFn truncSt4) :=
  (parEvalFinLptOpt ..).2

private theorem optStage3bPar_eq (nFns : Nat) (costs : Array Nat) (P2 : Prog)
    (slices3Fold : Array (Array Instr)) (prot joins2 : Array (Array Bool)) (wholeFn : Array Bool)
    (truncSt4 : Bool) (workers threshold : Nat) :
    optStage3bPar nFns costs P2 slices3Fold prot joins2 wholeFn truncSt4 workers threshold =
      Array.ofFn (optStage3bFn nFns P2 slices3Fold prot joins2 wholeFn truncSt4) :=
  (parEvalFinLptOpt ..).2

private theorem optStageCertPar_eq (P : Prog) (costs : Array Nat)
    (rawSlices : Array (Array Instr)) (hRaw : rawSlices.size = P.fns.size)
    (hSlice : ∀ i : Fin P.fns.size,
      rawSlices[i.1]'(Nat.lt_of_lt_of_eq i.2 hRaw.symm) = extractSlice P.code P.fns[i.1])
    (slices3 : Array (Array Instr)) (maps1 maps2 maps3 : Array (Array (Option Nat)))
    (truncSt4 : Bool) (workers threshold : Nat) :
    optStageCertPar P costs rawSlices hRaw hSlice slices3 maps1 maps2 maps3 truncSt4
        workers threshold =
      Array.ofFn (optStageCertFn P slices3 maps1 maps2 maps3 truncSt4) :=
  (parEvalFinLptOpt ..).2

/-- `RB64.optProgPar` returns the exact bit-identical `RB64.Prog` as `RB64.optProg`. -/
public theorem optProgPar_eq (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) :
    optProgPar P truncSt4 protFn workers threshold = optProg P truncSt4 protFn := by
  by_cases h1 : (!P.wf || !P.closed || P.fns.size == 0 || 2 ^ 32 ≤ optTotalCodeLen P) = true
  · unfold optProgPar optProg
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h1)]
  · by_cases h2 : (workers ≤ 1 || P.fns.size < threshold) = true
    · unfold optProgPar
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · unfold optProgPar optProg
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false h1)]
      unfold optProgWithCerts
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      simp only [optStage1Par_eq, optStage2Par_eq, optStage3aPar_eq, optStage3bPar_eq,
        optStageCertPar_eq]

/-- `RB64.optProgPar` preserves `Prog.wf`. -/
public theorem optProgPar_wf (P : Prog) (hwf : P.wf = true) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) :
    (optProgPar P truncSt4 protFn workers threshold).wf = true := by
  rw [optProgPar_eq P truncSt4 protFn workers threshold]; exact optProg_wf P hwf truncSt4 protFn

/-- `RB64.optProgPar` preserves `Prog.closed`. -/
public theorem optProgPar_closed (P : Prog) (hcl : P.closed = true) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) :
    (optProgPar P truncSt4 protFn workers threshold).closed = true := by
  rw [optProgPar_eq P truncSt4 protFn workers threshold]; exact optProg_closed P hcl truncSt4 protFn

/-- `RB64.optProgPar` preserves `Prog.callTables`. -/
public theorem optProgPar_callTables (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) :
    (optProgPar P truncSt4 protFn workers threshold).callTables = P.callTables := by
  rw [optProgPar_eq P truncSt4 protFn workers threshold]; exact optProg_callTables P truncSt4 protFn

/-- `RB64.optProgPar` preserves `Prog.roBase`. -/
public theorem optProgPar_roBase (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) :
    (optProgPar P truncSt4 protFn workers threshold).roBase = P.roBase := by
  rw [optProgPar_eq P truncSt4 protFn workers threshold]; exact optProg_roBase P truncSt4 protFn

/-- `RB64.optProgPar` preserves `SameStackMeta`. -/
public theorem optProgPar_sameStackMeta (P : Prog) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16) :
    SameStackMeta P (optProgPar P truncSt4 protFn workers threshold) := by
  rw [optProgPar_eq P truncSt4 protFn workers threshold]
  exact optProg_sameStackMeta P truncSt4 protFn

/-- `RB64.optProgPar` preserves `RB64.run` forward simulation (`<= std3`). -/
public theorem optProgPar_sound {P : Prog} (hwf : P.wf = true) (truncSt4 : Bool := false)
    (protFn : Prog → Array (Array Bool) × Array Bool := noKernelProt)
    (workers : Nat := 24) (threshold : Nat := 16)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : run P fuel (init P entry args m) = .done res m') :
    ∃ steps, run (optProgPar P truncSt4 protFn workers threshold) steps
      (init (optProgPar P truncSt4 protFn workers threshold) entry args m) = .done res m' := by
  rw [optProgPar_eq P truncSt4 protFn workers threshold]
  exact optProg_sound hwf truncSt4 protFn hrun

end LeanQbe.T.FastInterp.RB64
