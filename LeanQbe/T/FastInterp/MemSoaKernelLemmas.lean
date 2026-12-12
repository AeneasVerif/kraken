/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.MemSoaKernel
public import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.MemKernelBaseLemmas
meta import Lean.Elab.Tactic
/-!
# Soundness & Multi-Stream Commutativity Proofs for `MemSoaKernel` (`MemSoaKernelLemmas`)

Proves end-to-end soundness (`<= std3`, `0` `sorry`, `0` `unsafe`, `0` warnings) of
`LeanQbe.T.FastInterp.MemSoaKernel`:
1. Pure multi-stream non-overlap byte algebra (`soaTargetByte`, `soaTargetByte_at_src`,
   `soa_elem_copy_step`, `runMemCpy_soaTargetByte_step`), establishing that `n` interleaved
   `2..4`-stream copy iterations produce the exact byte-for-byte `ByteArray` of sequential
   per-stream `runMemCpy` / `runMemCpyU` execution.
2. Symbolic straight-line body simulation (`stepMemSoaSym_exec`, `evalMemSoaBody_exec`) across
   pointer (`ld*`/`st*`), displaced (`ld*d`/`st*d`), and scaled-indexed (`ld1x`/`st1x`,
   `ld4x`/`st4x`, `ld8x`/`st8x`) instructions.
3. Top-tested unrotated and bottom-tested rotated loop induction (`checkMemSoaAt_sound`,
   `checkMemSoaAt_packedStepRel_sound`, `checkMemSoaAt_vmStepSafe_sound`) plus side-table
   validator soundness (`checkMemSoaSideTable_sound`).
-/
namespace LeanQbe.T.FastInterp
open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
private meta def isAuxMatcherName : Lean.Name → Bool
  | .str _ s => s.startsWith "match_" || s.startsWith "_sparseCasesOn_"
  | _ => false
private meta def isStuckRec (e : Lean.Expr) : Bool :=
  match e.getAppFn with
  | .const (.str _ s) _ => s == "rec" || s == "casesOn" || s == "recOn"
  | _ => false
private meta def deltaHead? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  if let some e' ← Lean.Meta.unfoldDefinition? e then
    return some e'
  let .const nm us := e.getAppFn | return none
  let some ci := (← Lean.getEnv).find? nm | return none
  if !ci.hasValue then return none
  return some ((ci.instantiateValueLevelParams! us).beta e.getAppArgs)
private meta def stepAuxMatcher? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let mut cur := e
  for _ in [:3] do
    let .const nm _ := cur.getAppFn | break
    if !isAuxMatcherName nm then break
    let some next ← deltaHead? cur | return none
    cur ← Lean.Meta.whnfCore next
  if cur == e || isStuckRec cur then return none
  return some cur
private meta def reduceMatchHead (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.withConfig (fun c => { c with beta := true, zeta := false, iota := true }) do
    let mut cur := e
    if let .const nm _ := cur.getAppFn then
      if !isAuxMatcherName nm then
        if let some e1 ← deltaHead? cur then
          cur ← Lean.Meta.whnfCore e1
    for _ in [:4] do
      let some next ← stepAuxMatcher? cur | break
      cur := next
    return cur
local syntax (name := unfoldOp) "unfold_op" ("at" ident)? : tactic
@[local tactic unfoldOp]
private meta def evalUnfoldOp : Lean.Elab.Tactic.Tactic := fun stx =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    if stx[1].isNone then
      let some (α, lhs, rhs) := (← g.getType).eq? | throwError "expected equality"
      let newTgt := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
        (← reduceMatchHead lhs) (← reduceMatchHead rhs)
      let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newTgt (← g.getTag)
      g.assign m
      Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]
    else
      let fvarId ← Lean.Elab.Tactic.getFVarId stx[1][1]
      let ty ← Lean.instantiateMVars (← fvarId.getType)
      let some (α, lhs, rhs) := ty.eq? | throwError "expected equality hypothesis"
      let newTy := Lean.mkApp3 (Lean.mkConst ``Eq [← Lean.Meta.getLevel α]) α
        (← reduceMatchHead lhs) (← reduceMatchHead rhs)
      let g' ← g.replaceLocalDeclDefEq fvarId newTy
      Lean.Elab.Tactic.replaceMainGoal [g']
private theorem if_true_eq {α : Type _} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by split <;> first | rfl | exact absurd hp ‹_›
private theorem if_false_eq {α : Type _} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by split <;> first | rfl | exact absurd ‹_› hp
private theorem opt_none_ne_some {α : Type} {x : α} {P : Prop} (h : (none : Option α) = some x) :
    P := by cases h
/-! ## 1. Pure Descriptor Equality & Side-Table Validator Soundness (`0` `@[extern]`) -/
/-- `BEq` lawfulness for `SoaStreamDesc`. -/
public theorem soaStreamDesc_eq_of_beq {a b : SoaStreamDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨wa, s1, d1⟩; rcases b with ⟨wb, s2, d2⟩
  change ((wa == wb) && ((s1 == s2) && (d1 == d2))) = true at h
  simp only [Bool.and_eq_true] at h
  rw [memWidth_eq_of_beq h.1, memAddrSpec_eq_of_beq h.2.1, memAddrSpec_eq_of_beq h.2.2]
private theorem optSoaStreamDesc_eq_of_beq {a b : Option SoaStreamDesc}
    (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rfl
  · exact congrArg some (soaStreamDesc_eq_of_beq h)
/-- `BEq` lawfulness for `MemSoaDesc`. -/
public theorem memSoaDesc_eq_of_beq {a b : MemSoaDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  change ((a0 == b0) && ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) &&
    ((a5 == b5) && ((a6 == b6) && ((a7 == b7) && ((a8 == b8) && ((a9 == b9) &&
    ((a10 == b10) && ((a11 == b11) && (a12 == b12))))))))))))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [soaStreamDesc_eq_of_beq h0, soaStreamDesc_eq_of_beq h1,
    optSoaStreamDesc_eq_of_beq h2, optSoaStreamDesc_eq_of_beq h3,
    beq_iff_eq.mp h4, beq_iff_eq.mp h5, memLim_eq_of_beq h6,
    beq_iff_eq.mp h7, beq_iff_eq.mp h8, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12]
/-- Side-table validator soundness for `checkMemSoaSideTable`. -/
public theorem checkMemSoaSideTable_sound {P : Prog} {entries : Array (Nat × MemSoaDesc)}
    (hchk : checkMemSoaSideTable P entries = true) {i fnIdx : Nat} {desc : MemSoaDesc}
    (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      memSoaDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true :=
  checkKernelSideTable_sound_of memSoaDesc_eq_of_beq
    (fun fn slice liveIn d => checkMemSoaAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => memSoaDescSlotsLive (liveIn.getD d.headerOff #[]) d) hchk hget
/-! ## 2. Straight-Line Symbolic Body Simulation (`stepMemSoaSym_exec`, `evalMemSoaBody_exec`) -/
/-- Semantics of a symbolic `MemSoaSymVal` slot against start-of-iteration frame `hi0`
and loop-entry memory `mem0`. -/
private def MemSoaSymValSem (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) : MemSoaSymVal → UInt64 → Prop
  | .unk, _ => True
  | .init s, v => s.toNat < ns ∧ v = getSlotD hi0 s
  | .const c, v => v = c
  | .offIdx idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx
      | some sO => sO.toNat < ns ∧
        v = if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
            else getSlotD hi0 sO + getSlotD hi0 idx
  | .byteOff w idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx <<< w.shift.toUInt64
      | some sO => sO.toNat < ns ∧
        v = (if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
             else getSlotD hi0 sO + getSlotD hi0 idx) <<< w.shift.toUInt64
  | .ptrAddr w idx addr, v =>
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (getSlotD hi0 idx)
  | .loaded _ w src, v =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ h : a.toNat + w.bytes ≤ mem0.size, v = loadWidthBA w mem0 a h hmem0
  | .nextIdx idx idx32, v => idx.toNat < ns ∧ v = stepMemIdx idx32 (getSlotD hi0 idx)
private theorem soaSetSlot_props {st st' : MemSoaSymState} {d : Slot} {v : MemSoaSymVal} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : st.setSlot d v = some st') :
    d.toNat < ns ∧ st'.slots.size = ns ∧ st'.written.size = ns ∧
    st'.loads = st.loads ∧ st'.dstIdx? = st.dstIdx? ∧ st'.streams = st.streams ∧
    (∀ j, st'.slots.getD j .unk = if j = d.toNat then v else st.slots.getD j .unk) ∧
    (∀ j, st'.written.getD j false = if j = d.toNat then true else st.written.getD j false) := by
  unfold MemSoaSymState.setSlot at hs
  by_cases hc : (d.toNat < st.slots.size && st.slots.size == st.written.size) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hs; subst hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hd : d.toNat < ns := by omega
    have hsetS : st.slots.set! d.toNat v = st.slots.set d.toNat v (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.slots.size by omega]
    have hsetW : st.written.set! d.toNat true = st.written.set d.toNat true (by omega) := by
      simp [Array.set!, Array.setIfInBounds, show d.toNat < st.written.size by omega]
    exact ⟨hd, by rw [hsetS, Array.size_set]; exact hsz.1,
      by rw [hsetW, Array.size_set]; exact hsz.2, rfl, rfl, rfl,
      fun j => array_getD_setBang st.slots d.toNat j v .unk (by omega),
      fun j => array_getD_setBang st.written d.toNat j true false (by omega)⟩
  · simp [hc] at hs
private theorem soaGetD_ne_unk_lt {a : Array MemSoaSymVal} {s : Slot}
    (hne : a.getD s.toNat .unk ≠ .unk) : s.toNat < a.size :=
  Nat.lt_of_not_ge fun h => hne (by simp [Array.getD, show ¬ s.toNat < a.size by omega])
private def LoadsUsedInStreams (st : MemSoaSymState) : Prop :=
  ∀ i, i < st.loads.size →
    let e := st.loads.getD i (.w1, default, false)
    e.2.2 = true → ∃ s ∈ st.streams.toList, s.width = e.1 ∧ s.src = e.2.1
private structure SoaTraceStep (ns : Nat) (st st' : MemSoaSymState) : Prop where
  slSz   : st'.slots.size = ns
  wrSz   : st'.written.size = ns
  wrMono : ∀ v, st.written.getD v false = true → st'.written.getD v false = true
  ldLe   : st.loads.size ≤ st'.loads.size
  ldProj : ∀ i, i < st.loads.size →
    (st'.loads.getD i (.w1, default, false)).1 = (st.loads.getD i (.w1, default, false)).1 ∧
    (st'.loads.getD i (.w1, default, false)).2.1 = (st.loads.getD i (.w1, default, false)).2.1
  stPref : ∃ sfx, st'.streams.toList = st.streams.toList ++ sfx
  diPres : ∀ di, st.dstIdx? = some di → st'.dstIdx? = some di
  luPres : LoadsUsedInStreams st → LoadsUsedInStreams st'
private theorem soaTraceStep_refl {ns : Nat} {st : MemSoaSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns) : SoaTraceStep ns st st :=
  ⟨hsz.1, hsz.2, fun _ h => h, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩,
    ⟨[], (List.append_nil _).symm⟩, fun _ h => h, fun h => h⟩
private theorem soaTraceStep_trans {ns : Nat} {s1 s2 s3 : MemSoaSymState}
    (h1 : SoaTraceStep ns s1 s2) (h2 : SoaTraceStep ns s2 s3) : SoaTraceStep ns s1 s3 := by
  obtain ⟨sfx1, hs1⟩ := h1.stPref; obtain ⟨sfx2, hs2⟩ := h2.stPref
  refine ⟨h2.slSz, h2.wrSz, fun v hv => h2.wrMono v (h1.wrMono v hv),
    Nat.le_trans h1.ldLe h2.ldLe, fun i hi => ?_,
    ⟨sfx1 ++ sfx2, by rw [hs2, hs1, List.append_assoc]⟩,
    fun di h => h2.diPres di (h1.diPres di h), fun h => h2.luPres (h1.luPres h)⟩
  have hi2 : i < s2.loads.size := Nat.lt_of_lt_of_le hi h1.ldLe
  exact ⟨(h2.ldProj i hi2).1.trans (h1.ldProj i hi).1,
    (h2.ldProj i hi2).2.trans (h1.ldProj i hi).2⟩
private theorem soaTraceStep_ofSet {ns : Nat} {d : Slot} {v : MemSoaSymVal}
    {st st' : MemSoaSymState} (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : st.setSlot d v = some st') : SoaTraceStep ns st st' := by
  obtain ⟨_, h1, h2, hld, hdi, hstr, _, hgW⟩ := soaSetSlot_props hsz hs
  exact ⟨h1, h2, fun v hv => by rw [hgW]; split <;> first | rfl | exact hv,
    by rw [hld]; exact Nat.le_refl _, fun _ _ => by rw [hld]; exact ⟨rfl, rfl⟩,
    ⟨[], by rw [hstr, List.append_nil]⟩, fun _ h => hdi.trans h,
    fun h => by unfold LoadsUsedInStreams; rw [hld, hstr]; exact h⟩
private theorem stepMemSoaLoad_trace {ns : Nat} {sIdx d idx : Slot} {w : MemWidth}
    {src : MemAddrSpec} {st st' : MemSoaSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : stepMemSoaLoad sIdx st d w idx src = some st') :
    idx = sIdx ∧ st'.loads = st.loads.push (w, src, false) ∧ SoaTraceStep ns st st' := by
  unfold stepMemSoaLoad at hs
  by_cases hc : (idx == sIdx && st.loads.size < 4) = true; rotate_left; · simp [hc] at hs
  simp only [hc, ↓reduceIte] at hs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨_, h1, h2, hld, hdi, hstr, _, hgW⟩ :=
    soaSetSlot_props (st := { st with loads := st.loads.push (w, src, false) }) hsz hs
  refine ⟨hc.1, hld, h1, h2,
    fun v hv => by rw [hgW]; split <;> first | rfl | exact hv,
    by rw [hld, Array.size_push]; omega, fun i hi => ?_,
    ⟨[], by rw [hstr, List.append_nil]⟩, fun _ h => hdi.trans h, fun hlu i hi => ?_⟩
  · rw [hld]; simp [Array.getD, Array.size_push, hi, show i < st.loads.size + 1 by omega,
      Array.getElem_push_lt hi]
  · rw [hld, Array.size_push] at hi; rw [hld, hstr]
    by_cases heq : i = st.loads.size
    · subst heq; simp [Array.getD, Array.size_push]
    · have hlt : i < st.loads.size := by omega
      simpa [Array.getD, Array.size_push, hi, hlt, Array.getElem_push_lt hlt] using hlu i hlt
private theorem stepMemSoaStore_props {ns : Nat} {w : MemWidth} {dstIdx : Slot}
    {dstAddr : MemAddrSpec} {vSlot : Slot} {st st' : MemSoaSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hs : stepMemSoaStore st w dstIdx dstAddr vSlot = some st') :
    ∃ lid src,
      st.slots.getD vSlot.toNat .unk = .loaded lid w src ∧
      st'.slots = st.slots ∧ st'.written = st.written ∧
      st'.dstIdx? = some dstIdx ∧
      st'.streams.toList = st.streams.toList ++ [{ width := w, src := src, dst := dstAddr }] ∧
      SoaTraceStep ns st st' := by
  unfold stepMemSoaStore at hs
  by_cases h4 : 4 ≤ st.streams.size; · simp [h4] at hs
  simp only [h4, ↓reduceIte] at hs
  have hifN : ∀ {α : Type} {c : Bool} {x : Option α} {y : α},
      (if c = true then none else x) = some y → c = false ∧ x = some y := by
    intro _ c _ _ h; cases c <;> simp at h; exact ⟨rfl, h⟩
  obtain ⟨hdstF, hs⟩ := hifN hs
  cases hv : st.slots.getD vSlot.toNat .unk with
  | loaded lid w' src =>
    simp only [hv] at hs
    by_cases hw : (w' == w && lid < st.loads.size) = true; rotate_left; · simp [hw] at hs
    simp only [hw, ↓reduceIte] at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    cases memWidth_eq_of_beq hw.1
    obtain ⟨hent, rfl⟩ := ite_some_eq_some hs
    simp only [Bool.and_eq_true] at hent
    have hwEq := memWidth_eq_of_beq hent.1
    have hsEq := memAddrSpec_eq_of_beq hent.2
    refine ⟨lid, src, rfl, rfl, rfl, rfl, by simp [Array.toList_push],
      hsz.1, hsz.2, fun _ h => h, by simp [Array.set!, Array.setIfInBounds, hw.2],
      fun i hi => ?_, ⟨[{ width := w, src := src, dst := dstAddr }], by simp [Array.toList_push]⟩,
      fun di hdi => by
        rw [hdi] at hdstF; exact congrArg some (by simpa using hdstF : di = dstIdx).symm,
      fun hlu i hi hused => ?_⟩
    · dsimp only; rw [array_getD_setBang _ _ _ _ _ hw.2]
      by_cases heq : i = lid
      · subst heq; simp only [↓reduceIte]; exact ⟨hwEq.symm, hsEq.symm⟩
      · simp [heq]
    · dsimp only at hi hused ⊢
      have hszSet : (st.loads.set! lid (w, src, true)).size = st.loads.size := by
        simp [Array.set!, Array.setIfInBounds, hw.2]
      rw [hszSet] at hi; rw [array_getD_setBang _ _ _ _ _ hw.2] at hused ⊢
      rw [Array.toList_push]
      by_cases heq : i = lid
      · subst heq; simp only [↓reduceIte]
        exact ⟨{ width := w, src := src, dst := dstAddr },
          List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩
      · simp only [heq, ↓reduceIte] at hused ⊢
        obtain ⟨s, hsM, h1, h2⟩ := hlu i hi hused
        exact ⟨s, List.mem_append_left _ hsM, h1, h2⟩
  | _ => simp [hv] at hs
private theorem stepMemSoaSym_trace {ns : Nat} {sIdx : Slot} {st st' : MemSoaSymState}
    {ins : Instr} (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSoaSym sIdx st ins = some st') : SoaTraceStep ns st st' := by
  have ofSet : ∀ {d : Slot} {v : MemSoaSymVal},
      st.setSlot d v = some st' → SoaTraceStep ns st st' := soaTraceStep_ofSet hsz
  have ofStore : ∀ {w : MemWidth} {di : Slot} {da : MemAddrSpec} {v : Slot},
      stepMemSoaStore st w di da v = some st' → SoaTraceStep ns st st' := fun hs => by
    obtain ⟨_, _, _, _, _, _, _, ht⟩ := stepMemSoaStore_props hsz hs; exact ht
  cases ins <;> (unfold_op at hstep; try exact opt_none_ne_some hstep)
  case mov => split at hstep; exact ofSet hstep; cases hstep
  case zext => split at hstep; exact ofSet hstep; cases hstep
  case movI => exact ofSet hstep
  case trunc d a mask =>
    cases hv : st.slots.getD a.toNat .unk <;>
      (try rw [hv] at hstep; unfold_op at hstep; try (cases hstep; done))
    · exact ofSet hstep
    · split at hstep; exact ofSet hstep; cases hstep
  case shlI d a amt mask =>
    split at hstep; rotate_left; cases hstep
    dsimp only at hstep
    by_cases h2 : (amt == 2) = true
    · rw [if_true_eq h2] at hstep
      cases hv : st.slots.getD a.toNat .unk <;>
        (try rw [hv] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
    · rw [if_false_eq h2] at hstep
      by_cases h3 : (amt == 3) = true; rotate_left; · rw [if_false_eq h3] at hstep; cases hstep
      rw [if_true_eq h3] at hstep
      cases hv : st.slots.getD a.toNat .unk <;>
        (try rw [hv] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
  case mulI d a imm mask =>
    split at hstep; rotate_left; cases hstep
    dsimp only at hstep
    by_cases h4 : (imm == 4) = true
    · rw [if_true_eq h4] at hstep
      cases hv : st.slots.getD a.toNat .unk <;>
        (try rw [hv] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
    · rw [if_false_eq h4] at hstep
      by_cases h8 : (imm == 8) = true; rotate_left; · rw [if_false_eq h8] at hstep; cases hstep
      rw [if_true_eq h8] at hstep
      cases hv : st.slots.getD a.toNat .unk <;>
        (try rw [hv] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
  case addM d a b mask =>
    dsimp only at hstep; split at hstep
    · cases hva : st.slots.getD a.toNat .unk <;>
        (try rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
      · cases hvb : st.slots.getD b.toNat .unk <;>
          (try rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
        · split at hstep; exact ofSet hstep; split at hstep; exact ofSet hstep; cases hstep
        · exact ofSet hstep
      · cases hvb : st.slots.getD b.toNat .unk <;>
          (try rw [hvb] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
    · split at hstep; rotate_left; cases hstep
      cases hva : st.slots.getD a.toNat .unk <;>
        (try rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
      cases hvb : st.slots.getD b.toNat .unk <;>
        (try rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      split at hstep; exact ofSet hstep; split at hstep; exact ofSet hstep; cases hstep
  case addI d a imm mask =>
    split at hstep
    · cases hv : st.slots.getD a.toNat .unk <;>
        (try rw [hv] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
    · split at hstep; rotate_left; cases hstep
      cases hv : st.slots.getD a.toNat .unk <;>
        (try rw [hv] at hstep; unfold_op at hstep; first | exact ofSet hstep | cases hstep)
  case ld1 d a _ | ld4 d a _ | ld8 d a _ | ld1d d a _ _ | ld4d d a _ _ | ld8d d a _ _ =>
    split at hstep; rotate_left; cases hstep
    rcases hr : resolveSoaPtr? _ (st.slots.getD a.toNat .unk) with _ | ⟨_, _⟩ <;>
      (try rw [hr] at hstep; unfold_op at hstep)
    · cases hstep
    · exact (stepMemSoaLoad_trace hsz hstep).2.2
  case ld1x _ b i disp _ | ld4x _ b i disp _ | ld8x _ b i disp _ =>
    split at hstep; rotate_left; cases hstep
    rcases hr : resolveSoaIndexedAddr? st b i disp with _ | ⟨_, _⟩ <;>
      (try rw [hr] at hstep; unfold_op at hstep)
    · cases hstep
    · exact (stepMemSoaLoad_trace hsz hstep).2.2
  case st1 _ a | st4 _ a | st8 _ a | st1d _ a _ | st4d _ a _ | st8d _ a _ =>
    rcases hr : resolveSoaPtr? _ (st.slots.getD a.toNat .unk) with _ | ⟨_, _⟩ <;>
      (try rw [hr] at hstep; unfold_op at hstep)
    · cases hstep
    · exact ofStore hstep
  case st1x _ b i disp | st4x _ b i disp | st8x _ b i disp =>
    rcases hr : resolveSoaIndexedAddr? st b i disp with _ | ⟨_, _⟩ <;>
      (try rw [hr] at hstep; unfold_op at hstep)
    · cases hstep
    · exact ofStore hstep
private def asSoaJmp? : Instr → Option UInt32
  | .jmp tgtPc => some tgtPc
  | _ => none
private theorem asSoaJmp?_some {ins : Instr} {tgtPc : UInt32} (h : asSoaJmp? ins = some tgtPc) :
    ins = .jmp tgtPc := by
  cases ins <;> first | exact opt_none_ne_some h | exact congrArg Instr.jmp (Option.some.inj h)
private theorem evalMemSoaBody_step_eq (fnEntry : Nat) (slice : Array Instr) (sIdx : Slot)
    (stopOff : Nat) (stopAtExact : Bool) (f cur : Nat) (st : MemSoaSymState) :
    evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact (f + 1) cur st =
      if stopAtExact && cur == stopOff then some st
      else if stopAtExact && stopOff < cur then none
      else match slice[cur]? with
        | none => none
        | some ins =>
          match asSoaJmp? ins with
          | some tgtPc =>
            if !stopAtExact && fnEntry ≤ tgtPc.toNat && tgtPc.toNat - fnEntry == stopOff then
              some st
            else none
          | none =>
            match stepMemSoaSym sIdx st ins with
            | none => none
            | some st' => evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact f (cur + 1) st' :=
  by
  unfold_op
  split; · rfl
  split; · rfl
  cases slice[cur]? with
  | none => rfl
  | some ins => cases ins <;> rfl
private theorem evalMemSoaBody_trace {fnEntry stopOff fuel cur ns : Nat} {sIdx : Slot}
    {slice : Array Instr} {stopAtExact : Bool} {st stEnd : MemSoaSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (heval : evalMemSoaBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    SoaTraceStep ns st stEnd := by
  induction fuel generalizing cur st with
  | zero => cases heval
  | succ f ih =>
    rw [evalMemSoaBody_step_eq] at heval
    split at heval
    · cases Option.some.inj heval; exact soaTraceStep_refl hsz
    split at heval; · cases heval
    cases hget : slice[cur]? with
    | none => rw [hget] at heval; cases heval
    | some ins =>
      rw [hget] at heval; dsimp only at heval
      cases hj : asSoaJmp? ins with
      | some tgtPc =>
        rw [hj] at heval; dsimp only at heval
        split at heval; · cases Option.some.inj heval; exact soaTraceStep_refl hsz
        cases heval
      | none =>
        rw [hj] at heval; dsimp only at heval
        cases hst1 : stepMemSoaSym sIdx st ins with
        | none => rw [hst1] at heval; cases heval
        | some st1 =>
          rw [hst1] at heval; dsimp only at heval
          have ht1 := stepMemSoaSym_trace hsz hst1
          exact soaTraceStep_trans ht1 (ih ⟨ht1.slSz, ht1.wrSz⟩ heval)
private theorem stepMemSoaRotLatchSym_trace {ns : Nat} {linfo : MemRotLatchInfo}
    {stBody stEnd : MemSoaSymState} (hsz : stBody.slots.size = ns ∧ stBody.written.size = ns)
    (hs : stepMemSoaRotLatchSym linfo stBody = some stEnd) : SoaTraceStep ns stBody stEnd := by
  unfold stepMemSoaRotLatchSym at hs
  split at hs
  · split at hs; exact soaTraceStep_ofSet hsz hs; cases hs
  · split at hs
    · cases Option.some.inj hs; exact soaTraceStep_refl hsz
    · exact soaTraceStep_ofSet hsz hs
private structure SoaIterCtx (ns k n : Nat) (sIdx dstIdx : Slot)
    (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size) where
  allStreams  : List SoaStreamDesc
  allRes      : List SoaResolved
  valid       : SoaResolvedValid allRes n mem0.size
  kLt         : k < n
  lenEq       : allStreams.length = allRes.length
  streamMatch : ∀ (idx : Nat) (hs : idx < allStreams.length) (hr : idx < allRes.length),
    let s := allStreams[idx]'hs
    let r := allRes[idx]'hr
    r.w = s.width ∧
    (evalAddrSlotD s.width s.src hi0 (getSlotD hi0 sIdx)).toUSize =
      USize.ofNat (r.src + k * r.w.bytes) ∧
    (USize.ofNat (r.src + k * r.w.bytes)).toNat = r.src + k * r.w.bytes ∧
    r.src + k * r.w.bytes + r.w.bytes ≤ mem0.size ∧
    (evalAddrSlotD s.width s.dst hi0 (getSlotD hi0 dstIdx)).toUSize =
      USize.ofNat (r.dst + k * r.w.bytes) ∧
    (USize.ofNat (r.dst + k * r.w.bytes)).toNat = r.dst + k * r.w.bytes ∧
    r.dst + k * r.w.bytes + r.w.bytes ≤ mem0.size
private structure MemSoaSymInv {ns k n : Nat} {sIdx dstIdx : Slot}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size}
    (ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0)
    (st : MemSoaSymState) (hi mem : ByteArray) : Prop where
  slotsSz      : st.slots.size = ns
  wrSz         : st.written.size = ns
  hiSz         : hi.size = hi0.size
  memSz        : mem.size = mem0.size
  unwr         : ∀ s : Slot, s.toNat < ns → st.written.getD s.toNat false = false →
    getSlotD hi s = getSlotD hi0 s
  sem          : ∀ s : Slot, s.toNat < ns →
    MemSoaSymValSem ns sIdx hi0 mem0 hmem0 (st.slots.getD s.toNat .unk) (getSlotD hi s)
  diConsistent : ∀ di, st.dstIdx? = some di → di = dstIdx
  memInv       : ∀ sfx, ctx.allStreams = st.streams.toList ++ sfx →
    let doneN := st.streams.size
    let rsDone := ctx.allRes.take doneN
    let rsRem  := ctx.allRes.drop doneN
    ∀ j (hj : j < mem0.size),
      mem[j]'(memSz ▸ hj) =
        soaTargetByte mem0 j hj (rsDone.map (·, k + 1) ++ rsRem.map (·, k))
private theorem initMemSoaSymState_inv {ns k n : Nat} {sIdx dstIdx : Slot}
    {hCmp? : Option Slot} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    (ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0)
    (hnsLe : ns ≤ 65536) (hhiSz : hi.size = hi0.size) (hmemSz : mem.size = mem0.size)
    (hagree : ∀ s : Slot, s.toNat < ns → hCmp? ≠ some s → getSlotD hi s = getSlotD hi0 s)
    (hmem0Inv : ∀ j (hj : j < mem0.size),
      mem[j]'(hmemSz ▸ hj) = soaTargetByte mem0 j hj (ctx.allRes.map (·, k))) :
    MemSoaSymInv ctx (initMemSoaSymState ns hCmp?) hi mem := by
  have hbase : ∀ (s : Slot), s.toNat < ns → UInt16.ofNat s.toNat = s := fun s hs =>
    UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hofFnGet : ∀ v,
      (Array.ofFn (n := ns) fun s => MemSoaSymVal.init (UInt16.ofNat s.val)).getD v .unk =
        if v < ns then .init (UInt16.ofNat v) else .unk := fun v => by
    by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]
  have hofSz :
      (Array.ofFn (n := ns) fun s => MemSoaSymVal.init (UInt16.ofNat s.val)).size = ns :=
    Array.size_ofFn
  have hrepSz : (Array.replicate ns false).size = ns := Array.size_replicate
  cases hCmp? with
  | none =>
    refine ⟨hofSz, hrepSz, hhiSz, hmemSz, fun s hs _ => hagree s hs (by simp),
      fun s hs => ?_, (fun _ h => by cases h), fun _ _ j hj => hmem0Inv j hj⟩
    unfold initMemSoaSymState; dsimp only; rw [hofFnGet]
    simp only [hs, ↓reduceIte, hbase s hs]; exact ⟨hs, hagree s hs (by simp)⟩
  | some hcp =>
    unfold initMemSoaSymState
    by_cases hlt : hcp.toNat < ns
    · simp only [hlt, ↓reduceIte]
      refine ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_set, hofSz, hlt],
        by simp [Array.set!, Array.setIfInBounds, Array.size_set, hrepSz, hlt],
        hhiSz, hmemSz, fun s hs hunwr => ?_, fun s hs => ?_,
        (fun _ h => by cases h), fun _ _ j hj => hmem0Inv j hj⟩
      · rw [array_getD_setBang _ _ _ _ _ (by omega)] at hunwr
        have hne : s ≠ hcp := fun h => by subst h; simp at hunwr
        exact hagree s hs (fun h => hne (Option.some.inj h).symm)
      · rw [array_getD_setBang _ _ _ _ _ (by omega)]
        by_cases heq : s.toNat = hcp.toNat
        · rw [if_true_eq heq]; trivial
        · simp only [heq, ↓reduceIte, hofFnGet, hs, hbase s hs]
          exact ⟨hs, hagree s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)⟩
    · simp only [hlt, ↓reduceIte]
      refine ⟨hofSz, hrepSz, hhiSz, hmemSz, fun s hs _ => ?_, fun s hs => ?_,
        (fun _ h => by cases h), fun _ _ j hj => hmem0Inv j hj⟩
      · exact hagree s hs (fun h => hlt (Option.some.inj h ▸ hs))
      · rw [hofFnGet]; simp only [hs, ↓reduceIte, hbase s hs]
        exact ⟨hs, hagree s hs (fun h => hlt (Option.some.inj h ▸ hs))⟩
private theorem memSoaSymInv_setSlot {ns k n : Nat} {sIdx dstIdx d : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0}
    {st st' : MemSoaSymState} {sv : MemSoaSymVal} {v : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSoaSymInv ctx st hi mem) (hset : st.setSlot d sv = some st')
    (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    let hd := slotOk_of_lt (hinv.hiSz.symm ▸ hns)
      (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
    MemSoaSymInv ctx st' (Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0)) mem := by
  obtain ⟨hdLt, hs1, hs2, _, hdi, hstr, hgS, hgW⟩ :=
    soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
  refine ⟨hs1, hs2, (Frame.set_size ..).trans hinv.hiSz, hinv.memSz,
    fun s hs hunwr => ?_, fun s hs => ?_, fun di h => hinv.diConsistent di (hdi.symm.trans h),
    fun sfx hsfx => by rw [hstr] at hsfx ⊢; exact hinv.memInv sfx hsfx⟩
  · rw [hgW] at hunwr
    have hne : s ≠ d := fun h => by subst h; simp at hunwr
    simp only [show s.toNat ≠ d.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte] at hunwr
    rw [getSlotD_set_ne hd hhi hne]; exact hinv.unwr s hs hunwr
  · rw [hgS]
    by_cases heq : s.toNat = d.toNat
    · have hsd : s = d := UInt16.toNat.inj heq
      subst hsd; simp only [↓reduceIte, getSlotD_set_same hd hhi]; exact hsem
    · have hne : s ≠ d := fun h => heq (congrArg UInt16.toNat h)
      simp only [heq, ↓reduceIte, getSlotD_set_ne hd hhi hne]; exact hinv.sem s hs
private theorem memSoaSymInv_reg_step {P : Prog} {ns k n : Nat} {sIdx dstIdx d : Slot}
    {pc : USize} {ins : Instr} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0}
    {st st' : MemSoaSymState} {sv : MemSoaSymVal} {v : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false)
    (hinv : MemSoaSymInv ctx st hi mem) (hset : st.setSlot d sv = some st')
    (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv v)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (hvm : ∀ (hd : Frame.SlotOk hi d) (hmem' : mem.size < USize.size)
        (hhi' : hi.size < USize.size),
      vmStep0 P pc hi mem hmem' hhi' ins hins =
        .next (pc + 1) (Frame.set hi d v hd hhi') mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  have hd := slotOk_of_lt (hinv.hiSz.symm ▸ hns)
    (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  exact ⟨_, mem, .one hpc hmem hhi hcode hcr hins (hvm hd hmem hhi),
    memSoaSymInv_setSlot hns hhi0 hinv hset hsem⟩
private theorem resolveSoaPtr?_sem {ns : Nat} {sIdx : Slot} {w : MemWidth}
    {sv : MemSoaSymVal} {v : UInt64} {idx : Slot} {addr : MemAddrSpec}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size}
    (hr : resolveSoaPtr? w sv = some (idx, addr))
    (hsem : MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (getSlotD hi0 idx) := by
  unfold resolveSoaPtr? at hr; split at hr
  · rename_i w' _ _; by_cases hw : (w' == w) = true; rotate_left; · simp [hw] at hr
    simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩; cases memWidth_eq_of_beq hw; exact hsem
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
    refine ⟨hsem.1, hsem.2.1, (fun _ h => by cases h), ?_⟩
    rw [hsem.2.2]; unfold evalAddrSlotD evalMemAddr; simp [MemWidth.shift]
  · cases hr
private theorem resolveSoaIndexedAddr?_sem {ns k n : Nat} {sIdx dstIdx b i idx : Slot}
    {disp : UInt64} {addr : MemAddrSpec} {hi0 hi mem0 mem : ByteArray}
    {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0} {st : MemSoaSymState}
    (hinv : MemSoaSymInv ctx st hi mem)
    (hr : resolveSoaIndexedAddr? st b i disp = some (idx, addr)) :
    b.toNat < ns ∧ i.toNat < ns ∧
    ∀ w : MemWidth,
      getSlotD hi b + (getSlotD hi i <<< w.shift.toUInt64) + disp =
        evalAddrSlotD w addr hi0 (getSlotD hi0 idx) := by
  unfold resolveSoaIndexedAddr? at hr
  cases hb : st.slots.getD b.toNat .unk <;> cases hiS : st.slots.getD i.toNat .unk <;>
    simp only [hb, hiS] at hr
  case init.init base idx' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hb]; intro h; cases h)
    have hiLt : i.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hiS]; intro h; cases h)
    have hB := hinv.sem b hbLt; rw [hb] at hB
    have hI := hinv.sem i hiLt; rw [hiS] at hI
    refine ⟨hbLt, hiLt, fun w => ?_⟩
    rw [hB.2, hI.2]; unfold evalAddrSlotD evalMemAddr; rfl
  case init.offIdx base idx' sOff? off32 =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, rfl⟩
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hb]; intro h; cases h)
    have hiLt : i.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hiS]; intro h; cases h)
    have hB := hinv.sem b hbLt; rw [hb] at hB
    have hI := hinv.sem i hiLt; rw [hiS] at hI
    refine ⟨hbLt, hiLt, fun w => ?_⟩
    rw [hB.2]; unfold evalAddrSlotD evalMemAddr
    cases sOff? with
    | none => rw [hI.2]
    | some _ => rw [hI.2.2]
  all_goals cases hr
private theorem soaIterCtx_find_src {ns k n : Nat} {sIdx dstIdx : Slot}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size}
    (ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0) {w : MemWidth} {src : MemAddrSpec}
    (hmemS : ∃ s ∈ ctx.allStreams, s.width = w ∧ s.src = src) :
    ∃ r ∈ ctx.allRes, r.w = w ∧
      (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize =
        USize.ofNat (r.src + k * r.w.bytes) ∧
      (USize.ofNat (r.src + k * r.w.bytes)).toNat = r.src + k * r.w.bytes ∧
      r.src + k * r.w.bytes + r.w.bytes ≤ mem0.size := by
  obtain ⟨s, hs, rfl, rfl⟩ := hmemS
  obtain ⟨idx, hidx, hsEq⟩ := List.mem_iff_getElem.mp hs
  have hidxR : idx < ctx.allRes.length := ctx.lenEq ▸ hidx
  have hm := ctx.streamMatch idx hidx hidxR
  dsimp only at hm
  rw [hsEq] at hm
  exact ⟨ctx.allRes[idx]'hidxR, List.getElem_mem hidxR, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1⟩
private theorem exec_soa_load_common {P : Prog} {ns k n : Nat} {sIdx dstIdx d idx : Slot}
    {w : MemWidth} {src : MemAddrSpec} {pc : USize} {ins : Instr}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0} {st st' : MemSoaSymState}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSoaSymInv ctx st hi mem)
    (hld : stepMemSoaLoad sIdx st d w idx src = some st')
    (hsrcInAll : ∃ s ∈ ctx.allStreams, s.width = w ∧ s.src = src)
    (hsfx : ∃ sfx, ctx.allStreams = st.streams.toList ++ sfx)
    (hvm : idx = sIdx → ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size)
        (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& w.loadMask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  obtain ⟨hidxEq, _, _⟩ := stepMemSoaLoad_trace ⟨hinv.slotsSz, hinv.wrSz⟩ hld
  have hset : MemSoaSymState.setSlot { st with loads := st.loads.push (w, src, false) } d
      (.loaded st.loads.size w src) = some st' := by
    unfold stepMemSoaLoad at hld
    by_cases hc : (idx == sIdx && st.loads.size < 4) = true
    · simp only [hc, ↓reduceIte] at hld; exact hld
    · simp [hc] at hld
  obtain ⟨r, hrMem, hrW, haEq, huszNat, hrFit0⟩ := soaIterCtx_find_src ctx hsrcInAll
  have hfit0 : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
      w.bytes ≤ mem0.size := by rw [haEq, huszNat, ← hrW]; exact hrFit0
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  obtain ⟨hdLt, _⟩ := soaSetSlot_props
    (st := { st with loads := st.loads.push (w, src, false) }) ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
  obtain ⟨hins, hstep⟩ := hvm hidxEq hd hmem hhi (hinv.memSz ▸ hfit0)
  obtain ⟨sfx, hsfxEq⟩ := hsfx
  have hldEq : loadWidthBA w mem (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
      (hinv.memSz ▸ hfit0) hmem &&& w.loadMask =
      loadWidthBA w mem0 (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
      hfit0 hmem0 := by
    rw [loadWidthBA_mask]
    apply loadWidthBA_congr_bytes
    intro b hb
    rw [hinv.memInv sfx hsfxEq _ (by omega)]
    have hkLt := ctx.kLt
    have hmul : (k + 1) * r.w.bytes ≤ n * r.w.bytes := Nat.mul_le_mul_right r.w.bytes (by omega)
    have hmulS : (k + 1) * r.w.bytes = k * r.w.bytes + r.w.bytes := Nat.succ_mul k r.w.bytes
    have haNat : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat =
        r.src + k * r.w.bytes := by rw [haEq, huszNat]
    have hbR : b < r.w.bytes := hrW.symm ▸ hb
    refine soaTargetByte_at_src ctx.valid ?_ hrMem (by omega)
      ⟨by rw [haNat]; omega, by rw [haNat]; omega⟩
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1
      exact ⟨List.mem_of_mem_take hq, by omega⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
      exact ⟨List.mem_of_mem_drop hq, by omega⟩
  have hinv1 : MemSoaSymInv ctx { st with loads := st.loads.push (w, src, false) } hi mem :=
    ⟨hinv.slotsSz, hinv.wrSz, hinv.hiSz, hinv.memSz, hinv.unwr, hinv.sem,
      hinv.diConsistent, hinv.memInv⟩
  exact ⟨_, mem, .one hpc hmem hhi hcode hcr hins hstep,
    memSoaSymInv_setSlot hns hhi0 hinv1 hset ⟨hfit0, hldEq⟩⟩
private theorem exec_soa_store_common {P : Prog} {ns k n : Nat} {sIdx dstIdx dstIdxCand v : Slot}
    {w : MemWidth} {dstAddr : MemAddrSpec} {pc : USize} {ins : Instr}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0} {st st' : MemSoaSymState}
    (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSoaSymInv ctx st hi mem)
    (hst : stepMemSoaStore st w dstIdxCand dstAddr v = some st')
    (hdiEq : st'.dstIdx? = some dstIdx)
    (hsfx' : ∃ sfx', ctx.allStreams = st'.streams.toList ++ sfx')
    (hvm : dstIdxCand = dstIdx → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  obtain ⟨lid, src, hvSlot, hsl, hwr, hdiCand, hstrPush, _⟩ :=
    stepMemSoaStore_props ⟨hinv.slotsSz, hinv.wrSz⟩ hst
  have hdiSame : dstIdxCand = dstIdx := Option.some.inj (hdiCand.symm.trans hdiEq)
  have hvLt : v.toNat < ns :=
    hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hvSlot]; intro h; cases h)
  have hsemV := hinv.sem v hvLt; rw [hvSlot] at hsemV
  obtain ⟨hfitS0_raw, hvVal⟩ := hsemV
  obtain ⟨sfx', hsfxEq'⟩ := hsfx'
  let curStream : SoaStreamDesc := { width := w, src := src, dst := dstAddr }
  have hsfxOld : ctx.allStreams = st.streams.toList ++ (curStream :: sfx') := by
    rw [hsfxEq', hstrPush, List.append_assoc]; rfl
  let idx := st.streams.size
  have hidxLen : st.streams.toList.length = idx := Array.length_toList
  have hidxS : idx < ctx.allStreams.length := by
    rw [hsfxOld, List.length_append, hidxLen]; simp
  have hidxR : idx < ctx.allRes.length := ctx.lenEq ▸ hidxS
  have hsAt : ctx.allStreams[idx]'hidxS = curStream := by
    have h1 : (st.streams.toList ++ (curStream :: sfx'))[st.streams.toList.length]'(by
        simp only [List.length_append, List.length_cons]; omega) = curStream := by
      rw [List.getElem_append_right (Nat.le_refl _)]; simp
    have hgetC : ∀ (xs ys : List SoaStreamDesc) (heq : xs = ys) (i j : Nat)
        (hiL : i < xs.length) (hjL : j < ys.length), i = j → xs[i]'hiL = ys[j]'hjL := by
      rintro _ _ rfl _ _ _ _ rfl; rfl
    exact (hgetC _ _ hsfxOld idx st.streams.toList.length hidxS _ hidxLen.symm).trans h1
  let r := ctx.allRes[idx]'hidxR
  have hm := ctx.streamMatch idx hidxS hidxR
  dsimp only at hm
  rw [hsAt] at hm
  obtain ⟨hrW, haSrcEq, huszSrc, hrFitS, haDstEq, huszDst, hrFitD⟩ := hm
  dsimp only [curStream] at hrW haSrcEq haDstEq
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hfitD_mem : (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
      w.bytes ≤ mem.size := by
    rw [hinv.memSz, haDstEq, huszDst, ← hrW]; exact hrFitD
  obtain ⟨hins, hstepVm⟩ := hvm hdiSame hvLt hmem hhi hfitD_mem
  have hsplitR : ctx.allRes = ctx.allRes.take idx ++ r :: ctx.allRes.drop (idx + 1) := by
    conv => lhs; rw [← List.take_append_drop idx ctx.allRes]
    rw [List.drop_eq_getElem_cons hidxR]
  have hdropR : ctx.allRes.drop idx = r :: ctx.allRes.drop (idx + 1) :=
    List.drop_eq_getElem_cons hidxR
  have hmemOld := hinv.memInv (curStream :: sfx') hsfxOld
  have hfitDR : (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize.toNat +
      r.w.bytes ≤ mem.size := hrW.symm ▸ hfitD_mem
  have hfitSR : (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
      r.w.bytes ≤ mem0.size := hrW.symm ▸ hfitS0_raw
  have hstepByte := soa_elem_copy_step hmem0 ctx.valid ctx.kLt
    (pre := (ctx.allRes.take idx).map (·, k + 1)) (post := (ctx.allRes.drop (idx + 1)).map (·, k))
    (r := r) (by simp [List.map_map, Function.comp_def, ← hsplitR])
    (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; have := ctx.kLt; omega)
    hinv.memSz
    (fun j hj => by
      have hm0 := hmemOld j hj
      change _ = soaTargetByte _ _ _
        ((ctx.allRes.take idx).map (·, k + 1) ++ (ctx.allRes.drop idx).map (·, k)) at hm0
      rw [hdropR] at hm0; exact hm0)
    (dU := (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize)
    (sU := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize)
    (by rw [haDstEq, huszDst]) (by rw [haSrcEq, huszSrc])
    hfitDR hfitSR
  have hstCongr : storeWidthBA w mem
      (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize
      (getSlotD hi v) hfitD_mem hmem =
      storeWidthBA r.w mem
      (evalAddrSlotD w dstAddr hi0 (getSlotD hi0 dstIdx)).toUSize
      (loadWidthBA r.w mem0 (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
        hfitSR hmem0)
      hfitDR (hinv.memSz ▸ hmem0) :=
    storeWidthBA_proof_irrel hrW.symm (hvVal.trans (loadWidthBA_proof_irrel hrW.symm))
  have htakeSucc : ctx.allRes.take (idx + 1) = ctx.allRes.take idx ++ [r] :=
    List.take_succ_eq_append_getElem hidxR
  have hszStr' : st'.streams.size = idx + 1 := by
    rw [← Array.length_toList, hstrPush, List.length_append, hidxLen]; simp
  refine ⟨hi, _, .one hpc hmem hhi hcode hcr hins hstepVm,
    hsl ▸ hinv.slotsSz, hwr ▸ hinv.wrSz, hinv.hiSz,
    hstCongr ▸ hstepByte.1,
    fun s hs hu => hinv.unwr s hs (hwr ▸ hu),
    fun s hs => hsl ▸ hinv.sem s hs,
    fun di h => Option.some.inj (hdiEq.symm.trans h) ▸ rfl,
    fun _ _ j hj => ?_⟩
  rw [ba_getElem_eq_of_eq hstCongr j _, hstepByte.2 j hj]
  change _ = soaTargetByte mem0 j hj
    ((ctx.allRes.take st'.streams.size).map (·, k + 1) ++
      (ctx.allRes.drop st'.streams.size).map (·, k))
  rw [hszStr', htakeSucc, List.map_append]; simp [List.append_assoc]
private theorem exec_soa_scale_step {P : Prog} {ns k n : Nat} {sIdx dstIdx d a : Slot}
    {w : MemWidth} {v1 : UInt64} {pc : USize} {ins : Instr}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0} {st st' : MemSoaSymState}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : MemSoaSymInv ctx st hi mem)
    (hmk : ∀ (hd : Frame.SlotOk hi d) (_ha : Frame.SlotOk hi a)
        (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) (Frame.set hi d v1 hd hhi) mem ⟨[], [], 0, 0⟩)
    (hv1 : v1 = getSlotD hi a <<< w.shift.toUInt64) (hcr : isCallOrRet ins = false)
    (hinner : (match st.slots.getD a.toNat .unk with
      | .init idx => st.setSlot d (.byteOff w idx none false)
      | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32)
      | _ => none) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  cases hva : st.slots.getD a.toNat .unk with
  | init idx =>
    simp only [hva] at hinner
    have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    have hdLt := (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hinner).1
    obtain ⟨hins, hvm⟩ := hmk (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt) hmem hhi
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode hcr hinv hinner
      ⟨hA.1, by rw [hv1, hA.2]⟩ hins (fun _ _ _ => hvm)
  | offIdx idx sOff? off32 =>
    simp only [hva] at hinner
    have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    have hdLt := (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hinner).1
    obtain ⟨hins, hvm⟩ := hmk (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt) hmem hhi
    refine memSoaSymInv_reg_step hns hhi0 hpc hcode hcr hinv hinner ?_ hins (fun _ _ _ => hvm)
    cases sOff? with
    | none => exact ⟨hA.1, by rw [hv1, hA.2]⟩
    | some _ => exact ⟨hA.1, hA.2.1, by rw [hv1, hA.2.2]⟩
  | _ => simp [hva] at hinner
private theorem exec_soa_addM_step {P : Prog} {ns k n : Nat} {sIdx dstIdx d a b : Slot}
    {mask : UInt64} {pc : USize} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0} {st st' : MemSoaSymState}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hinv : MemSoaSymInv ctx st hi mem)
    (hstep : stepMemSoaSym sIdx st (.addM d a b mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  let Goal := ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem'
  have goAdd : ∀ {sv : MemSoaSymVal}, a.toNat < ns → b.toNat < ns →
      st.setSlot d sv = some st' →
      MemSoaSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + getSlotD hi b) &&& mask) →
      Goal := fun haLt hbLt hset hsem =>
    memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hset hsem
      ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1,
        slotOk_of_lt hnsHi haLt, slotOk_of_lt hnsHi hbLt⟩
      (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi',
          ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi'])
  have haddBO : ∀ (s1 s2 base : Slot) (w : MemWidth) (idx : Slot) (sOff? : Option Slot)
      (off32 : Bool), mask = 0xffffffffffffffff →
      st.slots.getD s1.toNat .unk = .init base →
      st.slots.getD s2.toNat .unk = .byteOff w idx sOff? off32 →
      ((s1 = a ∧ s2 = b) ∨ (s1 = b ∧ s2 = a)) →
      st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 }) =
        some st' → Goal := fun s1 s2 base w idx sOff? off32 hmEq hs1 hs2 hor hset => by
    have hs1Lt : s1.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hs1]; intro h; cases h)
    have hs2Lt : s2.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hs2]; intro h; cases h)
    have hS1 := hinv.sem s1 hs1Lt; rw [hs1] at hS1
    have hS2 := hinv.sem s2 hs2Lt; rw [hs2] at hS2
    have hab : a.toNat < ns ∧ b.toNat < ns ∧
        getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi s2 := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hs1Lt, hs2Lt, rfl⟩
      · exact ⟨hs2Lt, hs1Lt, UInt64.add_comm ..⟩
    refine goAdd hab.1 hab.2.1 hset ?_
    rw [hmEq, u64_and_all1]
    cases sOff? with
    | none =>
      exact ⟨hS2.1, hS1.1, (fun _ h => by cases h), by
        unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2]; simp⟩
    | some _ =>
      exact ⟨hS2.1, hS1.1, (fun _ h => by cases h; exact hS2.2.1), by
        unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2.2]; simp⟩
  have haddII : ∀ (sA sB : Slot) (off32 : Bool),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) →
      st.slots.getD a.toNat .unk = .init sA → st.slots.getD b.toNat .unk = .init sB →
      (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) off32)
       else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) off32)
       else none) = some st' → Goal := fun sA sB off32 hmEq hva hvb hst => by
    have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hvb]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    by_cases hc1 : (sB == sIdx && sA != sIdx) = true
    · simp only [hc1, ↓reduceIte] at hst; cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc1).1
      exact goAdd haLt hbLt hst
        ⟨hB.1, hA.1, by rw [hA.2, hB.2, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
    by_cases hc2 : (sA == sIdx && sB != sIdx) = true; rotate_left; · simp [hc1, hc2] at hst
    simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hst
    cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc2).1
    exact goAdd haLt hbLt hst
      ⟨hA.1, hB.1, by rw [hA.2, hB.2, UInt64.add_comm, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
  unfold_op at hstep; dsimp only at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · rw [if_true_eq hm64] at hstep; have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk <;>
      (try rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
    · rename_i sA
      cases hvb : st.slots.getD b.toNat .unk <;>
        (try rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      · rename_i sB; exact haddII sA sB false hmEq hva hvb hstep
      · rename_i w idx sOff? off32
        exact haddBO a b sA w idx sOff? off32 hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
    · rename_i w idx sOff? off32
      cases hvb : st.slots.getD b.toNat .unk <;>
        (try rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
      rename_i base
      exact haddBO b a base w idx sOff? off32 hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
  rw [if_false_eq hm64] at hstep
  by_cases hm32 : (mask == 0xffffffff) = true; rotate_left
  · rw [if_false_eq hm32] at hstep; cases hstep
  rw [if_true_eq hm32] at hstep
  cases hva : st.slots.getD a.toNat .unk <;>
    (try rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
  rename_i sA
  cases hvb : st.slots.getD b.toNat .unk <;>
    (try rw [hvb] at hstep; unfold_op at hstep; try (cases hstep; done))
  rename_i sB
  exact haddII sA sB true (beq_iff_eq.mp hm32) hva hvb hstep
private theorem exec_soa_addI_step {P : Prog} {ns k n : Nat} {sIdx dstIdx d a : Slot}
    {imm mask : UInt64} {pc : USize}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0} {st st' : MemSoaSymState}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hinv : MemSoaSymInv ctx st hi mem)
    (hstep : stepMemSoaSym sIdx st (.addI d a imm mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold_op at hstep
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · rw [if_true_eq hinc] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinc; obtain ⟨rfl, hm⟩ := hinc
    cases hva : st.slots.getD a.toNat .unk <;>
      (try rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
    rename_i idx
    have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    have hstepEq : (getSlotD hi0 idx + 1) &&& mask =
        stepMemIdx (mask == 0xffffffff) (getSlotD hi0 idx) := by
      rcases hm with rfl | rfl
      · unfold stepMemIdx; rw [u64_and_all1]; rfl
      · rfl
    refine memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep ⟨hA.1, hstepEq⟩
      ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
        slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2])
  rw [if_false_eq hinc] at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true; rotate_left
  · rw [if_false_eq hm64] at hstep; cases hstep
  rw [if_true_eq hm64] at hstep; have hmEq := beq_iff_eq.mp hm64
  cases hva : st.slots.getD a.toNat .unk <;>
    (try rw [hva] at hstep; unfold_op at hstep; try (cases hstep; done))
  rename_i w idx addr
  have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hva]; intro h; cases h)
  have hA := hinv.sem a haLt; rw [hva] at hA
  refine memSoaSymInv_reg_step (v := getSlotD hi a + imm) hns hhi0 hpc hcode rfl hinv hstep
    ⟨hA.1, hA.2.1, hA.2.2.1, by
      rw [hA.2.2.2]; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
    ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
      slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]
      rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
private def mkLdDisp (w : MemWidth) (d b : Slot) (disp mask : UInt64) : Instr :=
  match w with
  | .w1 => .ld1d d b disp mask
  | .w4 => .ld4d d b disp mask
  | .w8 => .ld8d d b disp mask
private def mkStDisp (w : MemWidth) (v b : Slot) (disp : UInt64) : Instr :=
  match w with
  | .w1 => .st1d v b disp
  | .w4 => .st4d v b disp
  | .w8 => .st8d v b disp
private def mkLdIdx (w : MemWidth) (d b i : Slot) (disp mask : UInt64) : Instr :=
  match w with
  | .w1 => .ld1x d b i disp mask
  | .w4 => .ld4x d b i disp mask
  | .w8 => .ld8x d b i disp mask
private def mkStIdx (w : MemWidth) (v b i : Slot) (disp : UInt64) : Instr :=
  match w with
  | .w1 => .st1x v b i disp
  | .w4 => .st4x v b i disp
  | .w8 => .st8x v b i disp
private theorem ldDisp_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {d b : Slot} {disp mask : UInt64} {aU : USize}
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + disp).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkLdDisp w d b disp mask),
      vmStep0 P pc hi mem hmem hhi (mkLdDisp w d b disp mask) hins =
        .next (pc + 1) (Frame.set hi d (loadWidthBA w mem aU hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes] at hfit <;>
    refine ⟨⟨hd, hb, fun _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩ <;>
    dsimp only [mkLdDisp, vmStep0, VM.stepSafeAux, loadWidthBA]
  · rw [ld1_off_congr haEq _ (by omega)]
  · rw [ld4_off_congr haEq _ (by omega)]
  · rw [ld8_off_congr haEq _ (by omega)]
private theorem stDisp_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {v b : Slot} {disp : UInt64} {aU : USize}
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + disp).toUSize = aU) (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkStDisp w v b disp),
      vmStep0 P pc hi mem hmem hhi (mkStDisp w v b disp) hins =
        .next (pc + 1) hi (storeWidthBA w mem aU (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes] at hfit <;>
    refine ⟨⟨hv, hb, fun _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩ <;>
    dsimp only [mkStDisp, vmStep0, VM.stepSafeAux, storeWidthBA] <;>
    (try simp only [Bool.false_eq_true, ↓reduceDIte]) <;>
    rw [getSlotD_eq hv hhi] <;> congr 1
  · exact st1_off_congr haEq _ (by omega)
  · exact st4_off_congr haEq _ (by omega)
  · exact st8_off_congr haEq _ (by omega)
private theorem ldIdx_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {d b i : Slot} {disp mask : UInt64} {aU : USize}
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< w.shift.toUInt64) +
      disp).toUSize = aU)
    (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkLdIdx w d b i disp mask),
      vmStep0 P pc hi mem hmem hhi (mkLdIdx w d b i disp mask) hins =
        .next (pc + 1) (Frame.set hi d (loadWidthBA w mem aU hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes, MemWidth.shift] at hfit haEq
  · rw [show (0 : UInt8).toUInt64 = 0 from rfl, u64_shl0] at haEq
    refine ⟨⟨hd, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩
    dsimp only [mkLdIdx, vmStep0, VM.stepSafeAux, loadWidthBA]
    rw [ld1_off_congr haEq _ (by omega)]
  · rw [show (2 : UInt8).toUInt64 = 2 from rfl] at haEq
    refine ⟨⟨hd, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩
    dsimp only [mkLdIdx, vmStep0, VM.stepSafeAux, loadWidthBA]
    rw [ld4_off_congr haEq _ (by omega)]
  · rw [show (3 : UInt8).toUInt64 = 3 from rfl] at haEq
    refine ⟨⟨hd, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩
    dsimp only [mkLdIdx, vmStep0, VM.stepSafeAux, loadWidthBA]
    rw [ld8_off_congr haEq _ (by omega)]
private theorem stIdx_vm {P : Prog} {pc : USize} {hi mem : ByteArray}
    {w : MemWidth} {v b i : Slot} {disp : UInt64} {aU : USize}
    (hv : Frame.SlotOk hi v) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
    (haEq : (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< w.shift.toUInt64) +
      disp).toUSize = aU)
    (hfit : aU.toNat + w.bytes ≤ mem.size) :
    ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (mkStIdx w v b i disp),
      vmStep0 P pc hi mem hmem hhi (mkStIdx w v b i disp) hins =
        .next (pc + 1) hi (storeWidthBA w mem aU (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩ := by
  cases w <;> simp only [MemWidth.bytes, MemWidth.shift] at hfit haEq
  · rw [show (0 : UInt8).toUInt64 = 0 from rfl, u64_shl0] at haEq
    refine ⟨⟨hv, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩
    dsimp only [mkStIdx, vmStep0, VM.stepSafeAux, storeWidthBA]
    rw [getSlotD_eq hv hhi]; congr 1; exact st1_off_congr haEq _ (by omega)
  · rw [show (2 : UInt8).toUInt64 = 2 from rfl] at haEq
    refine ⟨⟨hv, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩
    dsimp only [mkStIdx, vmStep0, VM.stepSafeAux, storeWidthBA]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    rw [getSlotD_eq hv hhi]; congr 1; exact st4_off_congr haEq _ (by omega)
  · rw [show (3 : UInt8).toUInt64 = 3 from rfl] at haEq
    refine ⟨⟨hv, hb, hiOk, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, ?_⟩
    dsimp only [mkStIdx, vmStep0, VM.stepSafeAux, storeWidthBA]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    rw [getSlotD_eq hv hhi]; congr 1; exact st8_off_congr haEq _ (by omega)
private theorem stepMemSoaSym_exec {P : Prog} {ns k n : Nat} {sIdx dstIdx : Slot}
    {pc : USize} {ins : Instr} {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0}
    {st st' : MemSoaSymState}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : MemSoaSymInv ctx st hi mem)
    (hstep : stepMemSoaSym sIdx st ins = some st')
    (hldsOk : ∀ i, i < st'.loads.size →
      let e := st'.loads.getD i (.w1, default, false)
      ∃ s ∈ ctx.allStreams, s.width = e.1 ∧ s.src = e.2.1)
    (hdiOk : ∀ di, st'.dstIdx? = some di → di = dstIdx)
    (hsfx : ∃ sfx, ctx.allStreams = st.streams.toList ++ sfx)
    (hsfx' : ∃ sfx', ctx.allStreams = st'.streams.toList ++ sfx') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSoaSymInv ctx st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have ptrEq : ∀ {w : MemWidth} {idx : Slot} {addr : MemAddrSpec} (a : Slot)
      (hhi : hi.size < USize.size),
      resolveSoaPtr? w (st.slots.getD a.toNat .unk) = some (idx, addr) →
      ∃ ha : Frame.SlotOk hi a,
        (Frame.get hi a ha hhi).toUSize =
          (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize := fun a hhi hr => by
    have haLt : a.toNat < ns :=
      hinv.slotsSz ▸ soaGetD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨slotOk_of_lt hnsHi haLt, by
      rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi,
        (resolveSoaPtr?_sem hr (hinv.sem a haLt)).2.2.2]⟩
  have dispEq : ∀ {w : MemWidth} {idx : Slot} {addr : MemAddrSpec} (b : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      resolveSoaPtr? w (st.slots.getD b.toNat .unk) = some (idx, addr) →
      ∃ hb : Frame.SlotOk hi b,
        (Frame.get hi b hb hhi + disp).toUSize =
          (evalAddrSlotD w { addr with disp := addr.disp + disp } hi0
            (getSlotD hi0 idx)).toUSize := fun b disp hhi hr => by
    have hbLt : b.toNat < ns :=
      hinv.slotsSz ▸ soaGetD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨slotOk_of_lt hnsHi hbLt, by
      rw [← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi,
        (resolveSoaPtr?_sem hr (hinv.sem b hbLt)).2.2.2]
      congr 1; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
  have idxEq : ∀ {idx : Slot} {addr : MemAddrSpec} (w : MemWidth) (b i : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      resolveSoaIndexedAddr? st b i disp = some (idx, addr) →
      ∃ (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i),
        (Frame.get hi b hb hhi + (Frame.get hi i hiOk hhi <<< w.shift.toUInt64) + disp).toUSize =
          (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize := fun w b i disp hhi hr => by
    have hix := resolveSoaIndexedAddr?_sem hinv hr
    exact ⟨slotOk_of_lt hnsHi hix.1, slotOk_of_lt hnsHi hix.2.1, by
      rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2 w]⟩
  have ldSrcIn : ∀ {d idx : Slot} {w : MemWidth} {src : MemAddrSpec},
      stepMemSoaLoad sIdx st d w idx src = some st' →
      ∃ s ∈ ctx.allStreams, s.width = w ∧ s.src = src := fun hld => by
    obtain ⟨_, hpush, _⟩ := stepMemSoaLoad_trace ⟨hinv.slotsSz, hinv.wrSz⟩ hld
    have hlt : st.loads.size < st'.loads.size := by rw [hpush, Array.size_push]; omega
    have h := hldsOk st.loads.size hlt
    simpa [hpush, Array.getD, Array.size_push, show st.loads.size < st.loads.size + 1 by omega]
      using h
  have doLdPtr : ∀ (w : MemWidth) (d a : Slot) (mask : UInt64),
      ins = mkLdPtr w d a mask →
      (if mask == w.loadMask then
        match resolveSoaPtr? w (st.slots.getD a.toNat .unk) with
        | some (idx, addr) => stepMemSoaLoad sIdx st d w idx addr
        | none => none else none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro w d a mask hinsEq hres; subst hinsEq
    by_cases hm : (mask == w.loadMask) = true; rotate_left; · simp [hm] at hres
    simp only [hm, ↓reduceIte] at hres; cases beq_iff_eq.mp hm
    cases hr : resolveSoaPtr? w (st.slots.getD a.toNat .unk) with
    | none => rw [hr] at hres; cases hres
    | some p =>
      rcases p with ⟨idx, addr⟩; simp only [hr] at hres
      exact exec_soa_load_common hns hhi0 hpc hcode (by cases w <;> rfl) hinv hres
        (ldSrcIn hres) hsfx fun hidx hd hmem' hhi' hfit => by
          subst hidx; obtain ⟨ha, he⟩ := ptrEq a hhi' hr; exact ldPtr_vm hd ha hmem' hhi' he hfit
  have doLdDisp : ∀ (w : MemWidth) (d b : Slot) (disp mask : UInt64),
      ins = mkLdDisp w d b disp mask →
      (if mask == w.loadMask then
        match resolveSoaPtr? w (st.slots.getD b.toNat .unk) with
        | some (idx, addr) =>
          stepMemSoaLoad sIdx st d w idx { addr with disp := addr.disp + disp }
        | none => none else none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro w d b disp mask hinsEq hres; subst hinsEq
    by_cases hm : (mask == w.loadMask) = true; rotate_left; · simp [hm] at hres
    simp only [hm, ↓reduceIte] at hres; cases beq_iff_eq.mp hm
    cases hr : resolveSoaPtr? w (st.slots.getD b.toNat .unk) with
    | none => rw [hr] at hres; cases hres
    | some p =>
      rcases p with ⟨idx, addr⟩; simp only [hr] at hres
      exact exec_soa_load_common hns hhi0 hpc hcode (by cases w <;> rfl) hinv hres
        (ldSrcIn hres) hsfx fun hidx hd hmem' hhi' hfit => by
          subst hidx; obtain ⟨hb, he⟩ := dispEq b disp hhi' hr
          exact ldDisp_vm hd hb hmem' hhi' he hfit
  have doLdIdx : ∀ (w : MemWidth) (d b i : Slot) (disp mask : UInt64),
      ins = mkLdIdx w d b i disp mask →
      (if mask == w.loadMask then
        match resolveSoaIndexedAddr? st b i disp with
        | some (idx, addr) => stepMemSoaLoad sIdx st d w idx addr
        | none => none else none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro w d b i disp mask hinsEq hres; subst hinsEq
    by_cases hm : (mask == w.loadMask) = true; rotate_left; · simp [hm] at hres
    simp only [hm, ↓reduceIte] at hres; cases beq_iff_eq.mp hm
    cases hr : resolveSoaIndexedAddr? st b i disp with
    | none => rw [hr] at hres; cases hres
    | some p =>
      rcases p with ⟨idx, addr⟩; simp only [hr] at hres
      exact exec_soa_load_common hns hhi0 hpc hcode (by cases w <;> rfl) hinv hres
        (ldSrcIn hres) hsfx fun hidx hd hmem' hhi' hfit => by
          subst hidx; obtain ⟨hb, hiOk, he⟩ := idxEq w b i disp hhi' hr
          exact ldIdx_vm hd hb hiOk hmem' hhi' he hfit
  have getStoreDi : ∀ {w : MemWidth} {idx : Slot} {da : MemAddrSpec} {v : Slot},
      stepMemSoaStore st w idx da v = some st' → st'.dstIdx? = some dstIdx :=
    fun {_ idx _ _} hres => by
      obtain ⟨_, _, _, _, _, hdiS, _, _⟩ := stepMemSoaStore_props ⟨hinv.slotsSz, hinv.wrSz⟩ hres
      rw [hdiOk idx hdiS] at hdiS; exact hdiS
  have doStPtr : ∀ (w : MemWidth) (v a : Slot),
      ins = mkStPtr w v a →
      (match resolveSoaPtr? w (st.slots.getD a.toNat .unk) with
        | some (idx, addr) => stepMemSoaStore st w idx addr v
        | none => none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro w v a hinsEq hres; subst hinsEq
    cases hr : resolveSoaPtr? w (st.slots.getD a.toNat .unk) with
    | none => rw [hr] at hres; cases hres
    | some p =>
      rcases p with ⟨idx, addr⟩; simp only [hr] at hres
      exact exec_soa_store_common hhi0 hpc hcode (by cases w <;> rfl) hinv hres
        (getStoreDi hres) hsfx' fun hidx hvL hmem' hhi' hfit => by
          subst hidx; obtain ⟨ha, he⟩ := ptrEq a hhi' hr
          exact stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit
  have doStDisp : ∀ (w : MemWidth) (v b : Slot) (disp : UInt64),
      ins = mkStDisp w v b disp →
      (match resolveSoaPtr? w (st.slots.getD b.toNat .unk) with
        | some (idx, addr) =>
          stepMemSoaStore st w idx { addr with disp := addr.disp + disp } v
        | none => none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro w v b disp hinsEq hres; subst hinsEq
    cases hr : resolveSoaPtr? w (st.slots.getD b.toNat .unk) with
    | none => rw [hr] at hres; cases hres
    | some p =>
      rcases p with ⟨idx, addr⟩; simp only [hr] at hres
      exact exec_soa_store_common hhi0 hpc hcode (by cases w <;> rfl) hinv hres
        (getStoreDi hres) hsfx' fun hidx hvL hmem' hhi' hfit => by
          subst hidx; obtain ⟨hb, he⟩ := dispEq b disp hhi' hr
          exact stDisp_vm (slotOk_of_lt hnsHi hvL) hb hmem' hhi' he hfit
  have doStIdx : ∀ (w : MemWidth) (v b i : Slot) (disp : UInt64),
      ins = mkStIdx w v b i disp →
      (match resolveSoaIndexedAddr? st b i disp with
        | some (idx, addr) => stepMemSoaStore st w idx addr v
        | none => none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro w v b i disp hinsEq hres; subst hinsEq
    cases hr : resolveSoaIndexedAddr? st b i disp with
    | none => rw [hr] at hres; cases hres
    | some p =>
      rcases p with ⟨idx, addr⟩; simp only [hr] at hres
      exact exec_soa_store_common hhi0 hpc hcode (by cases w <;> rfl) hinv hres
        (getStoreDi hres) hsfx' fun hidx hvL hmem' hhi' hfit => by
          subst hidx; obtain ⟨hb, hiOk, he⟩ := idxEq w b i disp hhi' hr
          exact stIdx_vm (slotOk_of_lt hnsHi hvL) hb hiOk hmem' hhi' he hfit
  have hcopy : ∀ (d a : Slot), isCallOrRet ins = false →
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins, ∀ hmem' hhi',
          vmStep0 P pc hi mem hmem' hhi' ins hins =
            .next (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩) →
      (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none) =
        some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSoaSymInv ctx st' hi' mem' := by
    intro d a hnc hvm hst; split at hst; rotate_left; · cases hst
    rename_i ha; have haLt : a.toNat < ns := hinv.slotsSz ▸ ha
    have hdLt := (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hst).1
    obtain ⟨hok, hvmEq⟩ := hvm (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt)
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode hnc hinv hst
      (by simpa [Array.getD, ha] using hinv.sem a haLt) hok (fun _ hmem' hhi' => hvmEq hmem' hhi')
  cases ins
  case mov d a =>
    unfold_op at hstep
    exact hcopy d a rfl (fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩) hstep
  case zext d a =>
    unfold_op at hstep
    exact hcopy d a rfl (fun hd ha => ⟨⟨hd, ha⟩, fun _ hhi' => by
      dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩) hstep
  case movI d imm =>
    unfold_op at hstep
    exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep rfl
      (slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1) (fun _ _ _ => rfl)
  case trunc d a mask =>
    unfold_op at hstep
    cases hv : st.slots.getD a.toNat .unk <;>
      (try rw [hv] at hstep; unfold_op at hstep; try (cases hstep; done))
    · have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep rfl
        ⟨slotOk_of_lt hnsHi (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
          slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA])
    · rename_i lid w src
      by_cases hm : (mask == w.loadMask) = true; rotate_left
      · rw [if_false_eq hm] at hstep; cases hstep
      rw [if_true_eq hm] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ soaGetD_ne_unk_lt (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      have hdLt := (soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1
      exact memSoaSymInv_reg_step hns hhi0 hpc hcode rfl hinv hstep hA
        ⟨slotOk_of_lt hnsHi hdLt, slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, beq_iff_eq.mp hm,
            loadWidthBA_mask])
  case shlI d a amt mask =>
    unfold_op at hstep
    by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left
    · rw [if_false_eq hm] at hstep; cases hstep
    rw [if_true_eq hm] at hstep; dsimp only at hstep; have hmEq := beq_iff_eq.mp hm
    have hmk : ∀ hd ha hm' hhi',
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.shlI d a amt mask),
          vmStep0 P pc hi mem hm' hhi' (.shlI d a amt mask) hins =
            .next (pc + 1) (Frame.set hi d (getSlotD hi a <<< amt.toUInt64) hd hhi')
              mem ⟨[], [], 0, 0⟩ :=
      fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩
    by_cases h2 : (amt == 2) = true
    · rw [if_true_eq h2] at hstep
      exact exec_soa_scale_step (w := .w4) hns hhi0 hpc hcode hinv hmk
        (by rw [beq_iff_eq.mp h2]; rfl) rfl
        (by cases hva : st.slots.getD a.toNat .unk <;> (rw [hva] at hstep; exact hstep))
    rw [if_false_eq h2] at hstep
    by_cases h3 : (amt == 3) = true; rotate_left
    · rw [if_false_eq h3] at hstep; cases hstep
    rw [if_true_eq h3] at hstep
    exact exec_soa_scale_step (w := .w8) hns hhi0 hpc hcode hinv hmk
      (by rw [beq_iff_eq.mp h3]; rfl) rfl
      (by cases hva : st.slots.getD a.toNat .unk <;> (rw [hva] at hstep; exact hstep))
  case mulI d a imm mask =>
    unfold_op at hstep
    by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left
    · rw [if_false_eq hm] at hstep; cases hstep
    rw [if_true_eq hm] at hstep; dsimp only at hstep; have hmEq := beq_iff_eq.mp hm
    have hmk : ∀ hd ha hm' hhi',
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.mulI d a imm mask),
          vmStep0 P pc hi mem hm' hhi' (.mulI d a imm mask) hins =
            .next (pc + 1) (Frame.set hi d (getSlotD hi a * imm) hd hhi') mem ⟨[], [], 0, 0⟩ :=
      fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩
    by_cases h4 : (imm == 4) = true
    · rw [if_true_eq h4] at hstep
      exact exec_soa_scale_step (w := .w4) hns hhi0 hpc hcode hinv hmk
        (by rw [beq_iff_eq.mp h4, u64_mul4_eq_shl2]; rfl) rfl
        (by cases hva : st.slots.getD a.toNat .unk <;> (rw [hva] at hstep; exact hstep))
    rw [if_false_eq h4] at hstep
    by_cases h8 : (imm == 8) = true; rotate_left
    · rw [if_false_eq h8] at hstep; cases hstep
    rw [if_true_eq h8] at hstep
    exact exec_soa_scale_step (w := .w8) hns hhi0 hpc hcode hinv hmk
      (by rw [beq_iff_eq.mp h8, u64_mul8_eq_shl3]; rfl) rfl
      (by cases hva : st.slots.getD a.toNat .unk <;> (rw [hva] at hstep; exact hstep))
  case addM d a b mask => exact exec_soa_addM_step hns hhi0 hpc hcode hinv hstep
  case addI d a imm mask => exact exec_soa_addI_step hns hhi0 hpc hcode hinv hstep
  case ld1 d a mask => unfold_op at hstep; exact doLdPtr .w1 d a mask rfl hstep
  case ld4 d a mask => unfold_op at hstep; exact doLdPtr .w4 d a mask rfl hstep
  case ld8 d a mask => unfold_op at hstep; exact doLdPtr .w8 d a mask rfl hstep
  case ld1d d b disp mask =>
    unfold_op at hstep; exact doLdDisp .w1 d b disp mask rfl hstep
  case ld4d d b disp mask =>
    unfold_op at hstep; exact doLdDisp .w4 d b disp mask rfl hstep
  case ld8d d b disp mask =>
    unfold_op at hstep; exact doLdDisp .w8 d b disp mask rfl hstep
  case ld1x d b i disp mask =>
    unfold_op at hstep; exact doLdIdx .w1 d b i disp mask rfl hstep
  case ld4x d b i disp mask =>
    unfold_op at hstep; exact doLdIdx .w4 d b i disp mask rfl hstep
  case ld8x d b i disp mask =>
    unfold_op at hstep; exact doLdIdx .w8 d b i disp mask rfl hstep
  case st1 v a => unfold_op at hstep; exact doStPtr .w1 v a rfl hstep
  case st4 v a => unfold_op at hstep; exact doStPtr .w4 v a rfl hstep
  case st8 v a => unfold_op at hstep; exact doStPtr .w8 v a rfl hstep
  case st1d v b disp => unfold_op at hstep; exact doStDisp .w1 v b disp rfl hstep
  case st4d v b disp => unfold_op at hstep; exact doStDisp .w4 v b disp rfl hstep
  case st8d v b disp => unfold_op at hstep; exact doStDisp .w8 v b disp rfl hstep
  case st1x v b i disp => unfold_op at hstep; exact doStIdx .w1 v b i disp rfl hstep
  case st4x v b i disp => unfold_op at hstep; exact doStIdx .w4 v b i disp rfl hstep
  case st8x v b i disp => unfold_op at hstep; exact doStIdx .w8 v b i disp rfl hstep
  all_goals exact opt_none_ne_some hstep
private theorem evalMemSoaBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns k n stopOff fuel cur : Nat} {sIdx dstIdx : Slot} {stopAtExact : Bool}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n sIdx dstIdx hi0 mem0 hmem0}
    {st stEnd : MemSoaSymState}
    (hwf : Prog.wf P = true) (hstopLt : stopOff < slice.size)
    (hcode : ∀ j, j < slice.size → fn.entry.toNat + j < P.code.size ∧
      P.code[fn.entry.toNat + j]? = slice[j]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSoaSymInv ctx st hi mem)
    (heval : evalMemSoaBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd)
    (hstreamsEnd : ctx.allStreams = stEnd.streams.toList)
    (hdiEnd : stEnd.dstIdx? = some dstIdx)
    (hldsEnd : ∀ i, i < stEnd.loads.size →
      let e := stEnd.loads.getD i (.w1, default, false)
      ∃ s ∈ ctx.allStreams, s.width = e.1 ∧ s.src = e.2.1)
    (hsfx0 : ∃ sfx, ctx.allStreams = st.streams.toList ++ sfx) :
    ∀ (pc : USize), pc.toNat = fn.entry.toNat + cur →
      ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray), pcEnd.toNat = fn.entry.toNat + stopOff ∧
        ((pcEnd = pc ∧ hiEnd = hi ∧ memEnd = mem ∧ stEnd = st) ∨
          LocalSteps P pc hi mem pcEnd hiEnd memEnd) ∧
        MemSoaSymInv ctx stEnd hiEnd memEnd := by
  induction fuel generalizing cur st hi mem with
  | zero => cases heval
  | succ f ih =>
    intro pc hpcEq; rw [evalMemSoaBody_step_eq] at heval; split at heval
    · rename_i hstop; simp only [Option.some.injEq] at heval; subst heval
      simp only [Bool.and_eq_true, beq_iff_eq] at hstop
      exact ⟨pc, hi, mem, by rw [hpcEq, hstop.2], Or.inl ⟨rfl, rfl, rfl, rfl⟩, hinv⟩
    split at heval; · cases heval
    cases hget : slice[cur]? with
    | none => rw [hget] at heval; cases heval
    | some ins =>
      rw [hget] at heval; dsimp only at heval
      cases hjmp : asSoaJmp? ins with
      | some tgtPc =>
        rw [hjmp] at heval; dsimp only at heval
        have hget' : slice[cur]? = some (.jmp tgtPc) := asSoaJmp?_some hjmp ▸ hget
        obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget'
        split at heval; rotate_left; · cases heval
        rename_i hj; simp only [Option.some.injEq] at heval; subst heval
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
        exact ⟨tgtPc.toUSize, hi, mem, by rw [UInt32.toNat_toUSize]; omega,
          Or.inr (.one hpcLt (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcodeAt rfl trivial
            rfl), hinv⟩
      | none =>
        rw [hjmp] at heval; dsimp only at heval
        obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
        cases hst : stepMemSoaSym sIdx st ins with
        | none => rw [hst] at heval; cases heval
        | some st1 =>
          rw [hst] at heval; dsimp only at heval
          have ht1 := stepMemSoaSym_trace ⟨hinv.slotsSz, hinv.wrSz⟩ hst
          have htRest := evalMemSoaBody_trace ⟨ht1.slSz, ht1.wrSz⟩ heval
          obtain ⟨sfxRest, hsfxRest⟩ := htRest.stPref
          have hsfx1 : ∃ sfx1, ctx.allStreams = st1.streams.toList ++ sfx1 :=
            ⟨sfxRest, hstreamsEnd.trans hsfxRest⟩
          obtain ⟨hi1, mem1, hstep1, hinv1⟩ := stepMemSoaSym_exec hns hhi0 hpcLt hcodeAt hinv hst
            (fun i hi1Lt => by
              have hiEnd : i < stEnd.loads.size := Nat.lt_of_lt_of_le hi1Lt htRest.ldLe
              have hE := hldsEnd i hiEnd
              have hp := htRest.ldProj i hi1Lt
              obtain ⟨s, hsM, h1, h2⟩ := hE
              exact ⟨s, hsM, h1.trans hp.1, h2.trans hp.2⟩)
            (fun di hdi1 => Option.some.inj (hdiEnd.symm.trans (htRest.diPres di hdi1)).symm)
            hsfx0 hsfx1
          have hlt1 : pc.toNat + 1 < P.code.size := by
            cases f with
            | zero => cases heval
            | succ _ =>
              rw [evalMemSoaBody_step_eq] at heval
              split at heval
              · rename_i h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
                have := (hcode stopOff hstopLt).1; omega
              split at heval; · cases heval
              cases hg : slice[cur + 1]? with
              | none => rw [hg] at heval; cases heval
              | some _ =>
                have := (hcode (cur + 1)
                  (Nat.lt_of_not_ge fun hge => by simp [Array.getElem?_eq_none hge] at hg)).1
                omega
          obtain ⟨pcE, hiE, memE, hpcEEq, hsteps2, hinvE⟩ :=
            ih hinv1 heval hsfx1 (pc + 1) (by rw [pc_add1_toNat hwf hlt1, hpcEq]; omega)
          refine ⟨pcE, hiE, memE, hpcEEq, Or.inr ?_, hinvE⟩
          rcases hsteps2 with ⟨rfl, rfl, rfl, _⟩ | hloc2
          · exact hstep1
          · exact .trans hstep1 hloc2
/-! ## 4. Rotated Latch, Validator Unpacking, and `execMemSoaHi` Unpacking -/
private theorem matchMemSoaRotLatch_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns k n hdr latch : Nat} {linfo : MemRotLatchInfo} {dstIdx : Slot}
    {hi0 hi mem0 mem : ByteArray} {hmem0 : mem0.size < USize.size}
    {ctx : SoaIterCtx ns k n linfo.sIdx dstIdx hi0 mem0 hmem0}
    {stBody stEnd : MemSoaSymState}
    (hwf : Prog.wf P = true)
    (hcode : ∀ j, j < slice.size → fn.entry.toNat + j < P.code.size ∧
      P.code[fn.entry.toNat + j]? = slice[j]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsym : stepMemSoaRotLatchSym linfo stBody = some stEnd)
    (hinv : MemSoaSymInv ctx stBody hi mem)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    {pc : USize} (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ MemSoaSymInv ctx stEnd hi' mem := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  obtain ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, hhi'Sz, hinc, hnone, hcmp⟩ :=
    matchMemRotLatch?_exec_raw hwf hcode hnsHi hhi hmem hm hsIdx hlimLt hcmpLt hpc
  refine ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, ?_⟩
  cases hincF : linfo.isIncJlt
  · cases hhc : linfo.hCmp?
    · rw [hnone hincF hhc]
      unfold stepMemSoaRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsym
      exact hsym ▸ hinv
    · rename_i hcSlot
      unfold stepMemSoaRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte] at hsym
      obtain ⟨_, hs1, hs2, _, hdi, hstr, hgS, hgW⟩ :=
        soaSetSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hsym
      have hag := hcmp hincF hcSlot hhc
      refine ⟨hs1, hs2, hhi'Sz.trans hinv.hiSz, hinv.memSz,
        fun s hs hunwr => ?_, fun s hs => ?_,
        fun di h => hinv.diConsistent di (hdi.symm.trans h),
        fun sfx hsfx => by rw [hstr] at hsfx ⊢; exact hinv.memInv sfx hsfx⟩
      · rw [hgW] at hunwr
        have hne : s ≠ hcSlot := fun h => by subst h; simp at hunwr
        simp only [show s.toNat ≠ hcSlot.toNat from fun h => hne (UInt16.toNat.inj h),
          ↓reduceIte] at hunwr
        rw [hag s hs (fun h => hne (Option.some.inj h).symm)]; exact hinv.unwr s hs hunwr
      · rw [hgS]
        by_cases heq : s.toNat = hcSlot.toNat
        · rw [if_true_eq heq]; trivial
        · simp only [heq, ↓reduceIte]
          rw [hag s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)]
          exact hinv.sem s hs
  · obtain ⟨_, hhi'Eq⟩ := hinc hincF
    rw [hhi'Eq]
    unfold stepMemSoaRotLatchSym at hsym; simp only [hincF, ↓reduceIte] at hsym
    split at hsym; rotate_left; · cases hsym
    rename_i hinit
    have hinitEq : stBody.slots.getD linfo.sIdx.toNat .unk = .init linfo.sIdx := by
      cases hv : stBody.slots.getD linfo.sIdx.toNat .unk with
      | init _ => rw [hv] at hinit; exact congrArg MemSoaSymVal.init (beq_iff_eq.mp hinit)
      | _ => rw [hv] at hinit; cases hinit
    have hA := hinv.sem linfo.sIdx hsIdx; rw [hinitEq] at hA
    exact memSoaSymInv_setSlot hns hhi0 hinv hsym
      (v := getSlotD hi linfo.sIdx + 1) ⟨hsIdx, by unfold stepMemIdx; simp [hA.2]⟩
/-! ## 4. Unpacking `execMemSoaHi`, Loop Induction, and Public Soundness (`<= std3`) -/
private def evalOptSlotSoaD (s? : Option Slot) (hi : ByteArray) : UInt64 :=
  match s? with | none => 0 | some s => getSlotD hi s
private theorem soaReadAddr_eq_getSlotD {hi : ByteArray} {hhi : hi.size < USize.size}
    {a : MemAddrSpec} (ha : SoaAddrSlotOk hi a) :
    soaReadBaseHi hi hhi a ha = getSlotD hi a.sBase ∧
    soaReadOffHi hi hhi a ha = evalOptSlotSoaD a.sOff? hi := by
  rcases a with ⟨sBase, sOff?, off32, disp⟩
  refine ⟨(getSlotD_eq ha.1 hhi).symm, ?_⟩
  cases sOff? with
  | none => rfl
  | some sO => exact (getSlotD_eq ha.2 hhi).symm
private theorem soaFinishHi_size {d : MemSoaDesc} {hi : ByteArray}
    {hhi : hi.size < USize.size} (hs : SoaDescSlotOk hi d) (iEnd dstIdx0 nU64 : UInt64) :
    (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64).size = hi.size := by
  rcases d with ⟨_, _, _, _, _, sDstIdx?, _, _, _, _, _, _, _⟩
  unfold soaFinishHi; dsimp only
  cases sDstIdx? with
  | none => exact Frame.set_size ..
  | some _ => exact (Frame.set_size ..).trans (Frame.set_size ..)
private theorem soaFinishHi_getSlotD {d : MemSoaDesc} {hi : ByteArray}
    {hhi : hi.size < USize.size} (hs : SoaDescSlotOk hi d) (iEnd dstIdx0 nU64 : UInt64)
    (hdstNe : ∀ sO, d.sDstIdx? = some sO → sO ≠ d.sIdx) (s : Slot) :
    getSlotD (soaFinishHi d hi hhi hs iEnd dstIdx0 nU64) s =
      if s = d.sIdx then iEnd
      else if d.sDstIdx? = some s then dstIdx0 + nU64
      else getSlotD hi s := by
  rcases d with ⟨_, _, _, _, sIdx, sDstIdx?, _, _, _, _, _, _, _⟩
  have hsz1 : (Frame.set hi sIdx iEnd hs.sIdxOk hhi).size = hi.size := Frame.set_size ..
  unfold soaFinishHi; dsimp only
  cases sDstIdx? with
  | none => dsimp only; rw [getSlotD_set hs.sIdxOk hhi]; simp
  | some sO =>
    dsimp only
    have hsO1 : Frame.SlotOk (Frame.set hi sIdx iEnd hs.sIdxOk hhi) sO := by
      unfold Frame.SlotOk; rw [hsz1]; exact hs.sDstOk
    rw [getSlotD_set hsO1 (hsz1 ▸ hhi), getSlotD_set hs.sIdxOk hhi]
    have hne := hdstNe sO rfl
    by_cases hs1 : s = sIdx
    · subst hs1; simp [Ne.symm hne]
    · by_cases hs2 : s = sO
      · subst hs2; simp [hs1]
      · simp [hs1, hs2, show (some sO = some s) = False from propext ⟨fun h => hs2
          (Option.some.inj h).symm, False.elim⟩]
private def SoaStreamRangeProp (memSize : Nat) (i0 dstIdx0 nU64 : UInt64) (hi : ByteArray)
    (s : SoaStreamDesc) (r : SoaResolved) : Prop :=
  r.w = s.width ∧
  ∃ (srcU dstU : UInt64),
    srcU.toNat = r.src ∧ dstU.toNat = r.dst ∧
    checkAddrRangeU64 memSize.toUInt64 s.width i0 nU64
      (getSlotD hi s.src.sBase) (evalOptSlotSoaD s.src.sOff? hi) s.src.disp
      s.src.sOff?.isSome s.src.off32 = some srcU ∧
    checkAddrRangeU64 memSize.toUInt64 s.width dstIdx0 nU64
      (getSlotD hi s.dst.sBase) (evalOptSlotSoaD s.dst.sOff? hi) s.dst.disp
      s.dst.sOff?.isSome s.dst.off32 = some dstU
private theorem unpack_one_stream {memSize : Nat} {i0 dstIdx0 nU64 srcU dstU : UInt64}
    {s : SoaStreamDesc} {hi : ByteArray} {hhi : hi.size < USize.size}
    {hs : SoaStreamSlotOk hi s} (hmem : memSize < USize.size)
    (hS : evalSoaSrcRange memSize.toUInt64 i0 nU64 s hi hhi hs = some srcU)
    (hD : evalSoaDstRange memSize.toUInt64 dstIdx0 nU64 s hi hhi hs = some dstU)
    (hself : soaSelfOkU64 dstU srcU (soaByteLenU64 nU64 s.width) = true) :
    let r : SoaResolved := ⟨s.width, srcU.toNat, dstU.toNat⟩
    r.src + nU64.toNat * r.w.bytes ≤ memSize ∧
    r.dst + nU64.toNat * r.w.bytes ≤ memSize ∧
    (r.dst = r.src ∨ r.dst + nU64.toNat * r.w.bytes ≤ r.src ∨
      r.src + nU64.toNat * r.w.bytes ≤ r.dst) ∧
    (soaByteLenU64 nU64 s.width).toNat = nU64.toNat * s.width.bytes ∧
    SoaStreamRangeProp memSize i0 dstIdx0 nU64 hi s r := by
  have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have hfS := checkAddrRangeU64_fit hmem hS
  have hfD := checkAddrRangeU64_fit hmem hD
  have hlen := soaByteLenU64_toNat nU64 s.width (by omega)
  have hsf := soaSelfOkU64_spec (by rw [hlen]; omega) (by rw [hlen]; omega) hself
  rw [hlen] at hsf
  obtain ⟨hbS, hoS⟩ := soaReadAddr_eq_getSlotD (hhi := hhi) hs.1
  obtain ⟨hbD, hoD⟩ := soaReadAddr_eq_getSlotD (hhi := hhi) hs.2
  unfold evalSoaSrcRange at hS; rw [hbS, hoS] at hS
  unfold evalSoaDstRange at hD; rw [hbD, hoD] at hD
  refine ⟨hfS, hfD, ?_, hlen, rfl, srcU, dstU, rfl, rfl, hS, hD⟩
  rcases hsf with rfl | hdisj
  · exact Or.inl rfl
  · exact Or.inr hdisj
private theorem unpack_pair_disj {n : Nat} {wA wB : MemWidth}
    {dA sA lA dB sB lB : UInt64} {memSize : Nat} (hmem : memSize < USize.size)
    (hlA : lA.toNat = n * wA.bytes) (hlB : lB.toNat = n * wB.bytes)
    (_hfDA : dA.toNat + n * wA.bytes ≤ memSize) (_hfSA : sA.toNat + n * wA.bytes ≤ memSize)
    (_hfDB : dB.toNat + n * wB.bytes ≤ memSize) (_hfSB : sB.toNat + n * wB.bytes ≤ memSize)
    (hp : soaPairOkU64 dA sA lA dB sB lB = true) :
    SoaPairDisj n ⟨wA, sA.toNat, dA.toNat⟩ ⟨wB, sB.toNat, dB.toNat⟩ := by
  have husz64 : USize.size ≤ 2 ^ 64 := USize.size_le
  have h := soaPairOkU64_spec (by rw [hlA]; omega) (by rw [hlA]; omega)
    (by rw [hlB]; omega) (by rw [hlB]; omega) hp
  rw [hlA, hlB] at h; exact h
private structure SoaExecUnpacked (d : MemSoaDesc) (hi mem hi' mem' : ByteArray)
    (nU64 iEnd : UInt64) : Prop where
  hmem   : mem.size < USize.size
  hi'Sz  : hi'.size = hi.size
  mem'Sz : mem'.size = mem.size
  tc     : computeTripCount? (getSlotD hi d.sIdx) (evalLimSlotD d.lim hi)
    d.inclusive d.idx32 d.isRotated = some (nU64, iEnd)
  cases  : (nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
    (nU64 ≠ 0 ∧ ∃ (dstIdx0 : UInt64) (rs : List SoaResolved),
      dstIdx0 = getSlotD hi (d.sDstIdx?.getD d.sIdx) ∧
      (d.sDstIdx? = none → dstIdx0 = getSlotD hi d.sIdx) ∧
      (∀ sO, d.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 d.idx32 = true) ∧
      d.streamsList.length = rs.length ∧
      SoaResolvedValid rs nU64.toNat mem.size ∧
      (∀ (idx : Nat) (h1 : idx < d.streamsList.length) (h2 : idx < rs.length),
        SoaStreamRangeProp mem.size (getSlotD hi d.sIdx) dstIdx0 nU64 hi
          (d.streamsList[idx]'h1) (rs[idx]'h2)) ∧
      (∀ j (hj : j < mem.size),
        mem'[j]'(by rw [mem'Sz]; exact hj) = soaTargetByte mem j hj (rs.map (·, nU64.toNat))) ∧
      ((∀ sO, d.sDstIdx? = some sO → sO ≠ d.sIdx) →
        ∀ s : Slot, getSlotD hi' s =
          if s = d.sIdx then iEnd
          else if d.sDstIdx? = some s then dstIdx0 + nU64
          else getSlotD hi s))
private theorem execMemSoaHi_unpack {d : MemSoaDesc} {hi mem hi' mem' : ByteArray}
    {hhi : hi.size < USize.size}
    (hrun : execMemSoaHi d hi mem hhi = .ok () hi' mem') :
    ∃ nU64 iEnd, SoaExecUnpacked d hi mem hi' mem' nU64 iEnd := by
  unfold execMemSoaHi at hrun
  split at hrun; rotate_left; · cases hrun
  rename_i hmem
  split at hrun; rotate_left; · cases hrun
  rename_i hsU
  have hs := soaDescSlotsOkU_props hhi hsU
  change execMemSoaHiCore d hi mem hhi hs = .ok () hi' mem' at hrun
  rcases d with ⟨s0, s1, s2?, s3?, sIdx, sDstIdx?, lim, inclusive, idx32, isRotated,
    hdrO, bodyO, exitO⟩
  have hi0Eq : Frame.get hi sIdx hs.sIdxOk hhi = getSlotD hi sIdx :=
    (getSlotD_eq hs.sIdxOk hhi).symm
  have hlimEq : soaReadLimHi hi hhi lim hs.limOk = evalLimSlotD lim hi := by
    cases lim with
    | imm _ => rfl
    | slot sL => exact (getSlotD_eq hs.limOk hhi).symm
  unfold execMemSoaHiCore at hrun; dsimp only at hrun
  cases htcRaw : computeTripCount? (Frame.get hi sIdx hs.sIdxOk hhi)
      (soaReadLimHi hi hhi lim hs.limOk) inclusive idx32 isRotated with
  | none => rw [htcRaw] at hrun; cases hrun
  | some p =>
    rcases p with ⟨nU64, iEnd⟩; rw [htcRaw] at hrun
    dsimp (config := { zeta := false }) only at hrun
    have htc : computeTripCount? (getSlotD hi sIdx) (evalLimSlotD lim hi)
        inclusive idx32 isRotated = some (nU64, iEnd) := by
      rw [← hi0Eq, ← hlimEq]; exact htcRaw
    by_cases hn0 : (nU64 == 0) = true
    · rw [if_true_eq hn0] at hrun
      injection hrun with _ hhiEq hmemEq
      exact ⟨nU64, iEnd, hmem, hhiEq ▸ rfl, hmemEq ▸ rfl, htc,
        Or.inl ⟨beq_iff_eq.mp hn0, hhiEq.symm, hmemEq.symm⟩⟩
    rw [if_false_eq hn0] at hrun
    have hnNe : nU64 ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
    let dstIdx0 := soaReadDstIdxHi hi hhi (Frame.get hi sIdx hs.sIdxOk hhi) sDstIdx? hs.sDstOk
    have hdi0Eq : dstIdx0 = getSlotD hi (sDstIdx?.getD sIdx) := by
      cases sDstIdx? with
      | none => exact hi0Eq
      | some sO => exact (getSlotD_eq hs.sDstOk hhi).symm
    have hdi0None : sDstIdx? = none → dstIdx0 = getSlotD hi sIdx := fun hN => by
      rw [hdi0Eq, hN]; rfl
    split at hrun; rotate_left; · cases hrun
    rename_i hwr
    have hwrapP : ∀ sO, sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 idx32 = true := by
      cases sDstIdx? with
      | none => intro _ h; cases h
      | some _ => intro _ _; exact hwr
    have hszEq : mem.usize.toUInt64 = mem.size.toUInt64 := mem_usize_toUInt64 hmem
    cases hS0 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi sIdx hs.sIdxOk hhi)
        nU64 s0 hi hhi hs.s0Ok with
    | none => rw [hS0] at hrun; cases hrun
    | some src0 =>
    rw [hS0] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hD0 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s0 hi hhi hs.s0Ok with
    | none => rw [hD0] at hrun; cases hrun
    | some dst0 =>
    rw [hD0] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hS1 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi sIdx hs.sIdxOk hhi)
        nU64 s1 hi hhi hs.s1Ok with
    | none => rw [hS1] at hrun; cases hrun
    | some src1 =>
    rw [hS1] at hrun; dsimp (config := { zeta := false }) only at hrun
    cases hD1 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s1 hi hhi hs.s1Ok with
    | none => rw [hD1] at hrun; cases hrun
    | some dst1 =>
      rw [hD1] at hrun; dsimp (config := { zeta := false }) only at hrun
      rw [hszEq, hi0Eq] at hS0 hS1; rw [hszEq] at hD0 hD1
      let dCur : MemSoaDesc :=
        ⟨s0, s1, s2?, s3?, sIdx, sDstIdx?, lim, inclusive, idx32, isRotated, hdrO, bodyO, exitO⟩
      have mkOut : ∀ (todo : List (SoaResolved × UInt64 × UInt64))
          (hhiEq : soaFinishHi dCur hi hhi hs iEnd dstIdx0 nU64 = hi')
          (hmEq : foldRunMemCpy todo nU64.toNat mem = mem')
          (hlen : dCur.streamsList.length = (todo.map Prod.fst).length)
          (hval : SoaResolvedValid (todo.map Prod.fst) nU64.toNat mem.size)
          (htodo : ∀ t ∈ todo, t.2.1.toNat = t.1.dst ∧ t.2.2.toNat = t.1.src)
          (hrp : ∀ (idx : Nat) (h1 : idx < dCur.streamsList.length)
              (h2 : idx < (todo.map Prod.fst).length),
            SoaStreamRangeProp mem.size (getSlotD hi sIdx) dstIdx0 nU64 hi
              (dCur.streamsList[idx]'h1) ((todo.map Prod.fst)[idx]'h2)),
          ∃ nU64 iEnd, SoaExecUnpacked dCur hi mem hi' mem' nU64 iEnd := by
        intro todo hhiEq hmEq hlen hval htodo hrp
        obtain ⟨hmSz, hbyte⟩ := foldRunMemCpy_soaTargetByte hmem hval todo rfl htodo
        subst hhiEq; subst hmEq
        exact ⟨nU64, iEnd, hmem, soaFinishHi_size hs iEnd dstIdx0 nU64, hmSz, htc,
          Or.inr ⟨hnNe, dstIdx0, todo.map Prod.fst, hdi0Eq, hdi0None, hwrapP, hlen, hval, hrp,
            hbyte, fun hne s => soaFinishHi_getSlotD hs iEnd dstIdx0 nU64 hne s⟩⟩
      cases s2? <;> cases s3? <;> dsimp (config := { zeta := false }) only at hrun
      case none.none =>
        split at hrun; rotate_left; · cases hrun
        rename_i hno; injection hrun with _ hhiEq hmEq
        unfold soaNoOverlap2U64 at hno; simp only [Bool.and_eq_true] at hno
        have u0 := unpack_one_stream hmem hS0 hD0 hno.1.1
        have u1 := unpack_one_stream hmem hS1 hD1 hno.1.2
        have pd01 := unpack_pair_disj hmem u0.2.2.2.1 u1.2.2.2.1 u0.2.1 u0.1 u1.2.1 u1.1 hno.2
        let r0 : SoaResolved := ⟨s0.width, src0.toNat, dst0.toNat⟩
        let r1 : SoaResolved := ⟨s1.width, src1.toNat, dst1.toNat⟩
        refine mkOut [(r0, dst0, src0), (r1, dst1, src1)] hhiEq hmEq rfl
          ⟨?_, .cons (fun _ hb => by rcases List.mem_singleton.mp hb with rfl; exact pd01)
            (.cons (fun _ hb => by cases hb) .nil)⟩
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl <;> exact ⟨rfl, rfl⟩)
          (fun idx h1 _ => ?_)
        · intro r hr; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨u0.1, u0.2.1, u0.2.2.1⟩
          · exact ⟨u1.1, u1.2.1, u1.2.2.1⟩
        · dsimp only [dCur, MemSoaDesc.streamsList, List.length] at h1
          rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl
          · exact u0.2.2.2.2
          · exact u1.2.2.2.2
      case none.some => cases hrun
      case some.none s2 =>
        cases hS2 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi sIdx hs.sIdxOk hhi)
            nU64 s2 hi hhi hs.s2Ok with
        | none => rw [hS2] at hrun; cases hrun
        | some src2 =>
        rw [hS2] at hrun; dsimp (config := { zeta := false }) only at hrun
        cases hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi hs.s2Ok with
        | none => rw [hD2] at hrun; cases hrun
        | some dst2 =>
          rw [hD2] at hrun; dsimp (config := { zeta := false }) only at hrun
          rw [hszEq, hi0Eq] at hS2; rw [hszEq] at hD2
          split at hrun; rotate_left; · cases hrun
          rename_i hno; injection hrun with _ hhiEq hmEq
          unfold soaNoOverlap3U64 soaNoOverlap2U64 at hno; simp only [Bool.and_eq_true] at hno
          rcases hno with ⟨⟨⟨⟨⟨hself0, hself1⟩, hp01⟩, hself2⟩, hp02⟩, hp12⟩
          have u0 := unpack_one_stream hmem hS0 hD0 hself0
          have u1 := unpack_one_stream hmem hS1 hD1 hself1
          have u2 := unpack_one_stream hmem hS2 hD2 hself2
          have pd01 := unpack_pair_disj hmem u0.2.2.2.1 u1.2.2.2.1 u0.2.1 u0.1 u1.2.1 u1.1 hp01
          have pd02 := unpack_pair_disj hmem u0.2.2.2.1 u2.2.2.2.1 u0.2.1 u0.1 u2.2.1 u2.1 hp02
          have pd12 := unpack_pair_disj hmem u1.2.2.2.1 u2.2.2.2.1 u1.2.1 u1.1 u2.2.1 u2.1 hp12
          let r0 : SoaResolved := ⟨s0.width, src0.toNat, dst0.toNat⟩
          let r1 : SoaResolved := ⟨s1.width, src1.toNat, dst1.toNat⟩
          let r2 : SoaResolved := ⟨s2.width, src2.toNat, dst2.toNat⟩
          refine mkOut [(r0, dst0, src0), (r1, dst1, src1), (r2, dst2, src2)] hhiEq hmEq rfl
            ⟨?_, .cons (fun _ hb => by
                simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl; exact pd01; exact pd02)
              (.cons (fun _ hb => by
                  simp only [List.map, List.mem_singleton] at hb; subst hb; exact pd12)
                (.cons (fun _ hb => by cases hb) .nil))⟩
            (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
            (fun idx h1 _ => ?_)
          · intro r hr; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ⟨u0.1, u0.2.1, u0.2.2.1⟩
            · exact ⟨u1.1, u1.2.1, u1.2.2.1⟩
            · exact ⟨u2.1, u2.2.1, u2.2.2.1⟩
          · dsimp only [dCur, MemSoaDesc.streamsList, List.length] at h1
            rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl
            · exact u0.2.2.2.2
            · exact u1.2.2.2.2
            · exact u2.2.2.2.2
      case some.some s2 s3 =>
        cases hS2 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi sIdx hs.sIdxOk hhi)
            nU64 s2 hi hhi hs.s2Ok with
        | none => rw [hS2] at hrun; cases hrun
        | some src2 =>
        rw [hS2] at hrun; dsimp (config := { zeta := false }) only at hrun
        cases hD2 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s2 hi hhi hs.s2Ok with
        | none => rw [hD2] at hrun; cases hrun
        | some dst2 =>
        rw [hD2] at hrun; dsimp (config := { zeta := false }) only at hrun
        cases hS3 : evalSoaSrcRange mem.usize.toUInt64 (Frame.get hi sIdx hs.sIdxOk hhi)
            nU64 s3 hi hhi hs.s3Ok with
        | none => rw [hS3] at hrun; cases hrun
        | some src3 =>
        rw [hS3] at hrun; dsimp (config := { zeta := false }) only at hrun
        cases hD3 : evalSoaDstRange mem.usize.toUInt64 dstIdx0 nU64 s3 hi hhi hs.s3Ok with
        | none => rw [hD3] at hrun; cases hrun
        | some dst3 =>
          rw [hD3] at hrun; dsimp (config := { zeta := false }) only at hrun
          rw [hszEq, hi0Eq] at hS2 hS3; rw [hszEq] at hD2 hD3
          split at hrun; rotate_left; · cases hrun
          rename_i hno; injection hrun with _ hhiEq hmEq
          unfold soaNoOverlap4U64 soaNoOverlap3U64 soaNoOverlap2U64 at hno
          simp only [Bool.and_eq_true] at hno
          rcases hno with
            ⟨⟨⟨⟨⟨⟨⟨⟨⟨hself0, hself1⟩, hp01⟩, hself2⟩, hp02⟩, hp12⟩, hself3⟩, hp03⟩, hp13⟩, hp23⟩
          have u0 := unpack_one_stream hmem hS0 hD0 hself0
          have u1 := unpack_one_stream hmem hS1 hD1 hself1
          have u2 := unpack_one_stream hmem hS2 hD2 hself2
          have u3 := unpack_one_stream hmem hS3 hD3 hself3
          have pd01 := unpack_pair_disj hmem u0.2.2.2.1 u1.2.2.2.1 u0.2.1 u0.1 u1.2.1 u1.1 hp01
          have pd02 := unpack_pair_disj hmem u0.2.2.2.1 u2.2.2.2.1 u0.2.1 u0.1 u2.2.1 u2.1 hp02
          have pd12 := unpack_pair_disj hmem u1.2.2.2.1 u2.2.2.2.1 u1.2.1 u1.1 u2.2.1 u2.1 hp12
          have pd03 := unpack_pair_disj hmem u0.2.2.2.1 u3.2.2.2.1 u0.2.1 u0.1 u3.2.1 u3.1 hp03
          have pd13 := unpack_pair_disj hmem u1.2.2.2.1 u3.2.2.2.1 u1.2.1 u1.1 u3.2.1 u3.1 hp13
          have pd23 := unpack_pair_disj hmem u2.2.2.2.1 u3.2.2.2.1 u2.2.1 u2.1 u3.2.1 u3.1 hp23
          let r0 : SoaResolved := ⟨s0.width, src0.toNat, dst0.toNat⟩
          let r1 : SoaResolved := ⟨s1.width, src1.toNat, dst1.toNat⟩
          let r2 : SoaResolved := ⟨s2.width, src2.toNat, dst2.toNat⟩
          let r3 : SoaResolved := ⟨s3.width, src3.toNat, dst3.toNat⟩
          refine mkOut [(r0, dst0, src0), (r1, dst1, src1), (r2, dst2, src2), (r3, dst3, src3)]
            hhiEq hmEq rfl
            ⟨?_, .cons (fun _ hb => by
                simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl | rfl; exact pd01; exact pd02; exact pd03)
              (.cons (fun _ hb => by
                  simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl; exact pd12; exact pd13)
                (.cons (fun _ hb => by
                    simp only [List.map, List.mem_singleton] at hb; subst hb; exact pd23)
                  (.cons (fun _ hb => by cases hb) .nil)))⟩
            (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
            (fun idx h1 _ => ?_)
          · intro r hr; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact ⟨u0.1, u0.2.1, u0.2.2.1⟩
            · exact ⟨u1.1, u1.2.1, u1.2.2.1⟩
            · exact ⟨u2.1, u2.2.1, u2.2.2.1⟩
            · exact ⟨u3.1, u3.2.1, u3.2.2.1⟩
          · dsimp only [dCur, MemSoaDesc.streamsList, List.length] at h1
            rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl
            · exact u0.2.2.2.2
            · exact u1.2.2.2.2
            · exact u2.2.2.2.2
            · exact u3.2.2.2.2
private theorem soaInv_slots_agree_addr {ns : Nat} {w : MemWidth} {addr : MemAddrSpec}
    {wr : Array Bool} {hiA hiB : ByteArray} (hinv : memAddrInvariant addr wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s)
    (idxVal : UInt64) : evalAddrSlotD w addr hiA idxVal = evalAddrSlotD w addr hiB idxVal := by
  unfold memAddrInvariant at hinv
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
  unfold evalAddrSlotD; rw [hag addr.sBase hinv.1.1 hinv.1.2]
  cases ho : addr.sOff? with
  | none => rfl
  | some sO =>
    rw [ho] at hinv; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
    dsimp only; rw [hag sO hinv.2.1 hinv.2.2]
private theorem soaInv_slots_agree_lim {ns : Nat} {lim : MemLim} {wr : Array Bool}
    {hiA hiB : ByteArray} (hinv : memLimInvariant lim wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s) : evalLimSlotD lim hiA = evalLimSlotD lim hiB := by
  cases lim with
  | imm _ => rfl
  | slot sL =>
    unfold memLimInvariant at hinv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
    exact hag sL hinv.1 hinv.2
private theorem byteArray_eq_of_size_getElem {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ j (hj : j < b.size), a[j]'(by rw [hsz]; exact hj) = b[j]'hj) : a = b := by
  rcases a with ⟨da⟩; rcases b with ⟨db⟩; congr 1
  apply Array.ext hsz; intro j _ hj2
  simpa only [ByteArray.getElem_eq_getElem_data] using hget j hj2
private structure SoaLoopData (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (desc : MemSoaDesc) (hiStart memStart : ByteArray)
    (i0 dstIdx0 nU64 : UInt64) (rs : List SoaResolved) : Prop where
  wf     : Prog.wf P = true
  code   : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
    P.code[fn.entry.toNat + k]? = slice[k]?
  ns     : fn.numSlots.toNat * 8 ≤ hiStart.size
  hiS    : hiStart.size < USize.size
  memS   : memStart.size < USize.size
  dst0Eq : desc.sDstIdx? = none → dstIdx0 = i0
  addI   : ∀ k, k < nU64.toNat → (i0 + UInt64.ofNat k).toNat = i0.toNat + k
  stepI  : ∀ k, k < nU64.toNat →
    stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)
  addD   : ∀ k, k < nU64.toNat → (dstIdx0 + UInt64.ofNat k).toNat = dstIdx0.toNat + k
  stepD  : ∀ sO, desc.sDstIdx? = some sO → ∀ k, k < nU64.toNat →
    stepMemIdx desc.idx32 (dstIdx0 + UInt64.ofNat k) = dstIdx0 + UInt64.ofNat (k + 1)
  lenEq  : desc.streamsList.length = rs.length
  valid  : SoaResolvedValid rs nU64.toNat memStart.size
  ranges : ∀ (idx : Nat) (h1 : idx < desc.streamsList.length) (h2 : idx < rs.length),
    SoaStreamRangeProp memStart.size i0 dstIdx0 nU64 hiStart (desc.streamsList[idx]'h1) (rs[idx]'h2)
private def mkSoaIterCtx {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemSoaDesc} {hiStart memStart hi : ByteArray}
    {i0 dstIdx0 nU64 : UInt64} {rs : List SoaResolved}
    {hdr bodyOff exitOff k : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive
      isRotated hCmp? stEnd desc)
    (hkLt : k < nU64.toNat)
    (hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
    (hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
    (hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi s = getSlotD hiStart s) :
    SoaIterCtx fn.numSlots.toNat k nU64.toNat sIdx (desc.sDstIdx?.getD sIdx)
      hi memStart ld.memS where
  allStreams := desc.streamsList
  allRes := rs
  valid := ld.valid
  kLt := hkLt
  lenEq := ld.lenEq
  streamMatch idx hs hr := by
    let s := desc.streamsList[idx]'hs
    let r := rs[idx]'hr
    have hsi := hv.streamsInv s (List.getElem_mem hs)
    unfold soaStreamInvariant at hsi; simp only [Bool.and_eq_true] at hsi
    obtain ⟨hrW, srcU, dstU, hsrcNat, hdstNat, hSrcChk, hDstChk⟩ := ld.ranges idx hs hr
    have hEs := checkAddrRangeU64_elem ld.memS hSrcChk hkLt (ld.addI k hkLt)
    have hEd := checkAddrRangeU64_elem ld.memS hDstChk hkLt (ld.addD k hkLt)
    have haS : evalAddrSlotD s.width s.src hi (getSlotD hi sIdx) =
        srcU + UInt64.ofNat (k * s.width.bytes) := by
      rw [← hv.sIdxEq, hidx, soaInv_slots_agree_addr (w := s.width) hsi.1 hinv0]; exact hEs.1
    have haD : evalAddrSlotD s.width s.dst hi (getSlotD hi (desc.sDstIdx?.getD sIdx)) =
        dstU + UInt64.ofNat (k * s.width.bytes) := by
      rw [← hv.sIdxEq, hdidx, soaInv_slots_agree_addr (w := s.width) hsi.2 hinv0]; exact hEd.1
    rw [hsrcNat, ← hrW] at hEs; rw [hdstNat, ← hrW] at hEd
    have hUs : (evalAddrSlotD s.width s.src hi (getSlotD hi sIdx)).toUSize =
        USize.ofNat (r.src + k * r.w.bytes) := by
      rw [haS, ← hrW, ← hEs.2.1]; exact usize_ofNat_eq_u64_toUSize (hEs.2.2.1.trans hEs.2.1.symm)
    have hUd : (evalAddrSlotD s.width s.dst hi (getSlotD hi (desc.sDstIdx?.getD sIdx))).toUSize =
        USize.ofNat (r.dst + k * r.w.bytes) := by
      rw [haD, ← hrW, ← hEd.2.1]; exact usize_ofNat_eq_u64_toUSize (hEd.2.2.1.trans hEd.2.1.symm)
    exact ⟨hrW, hUs, by rw [← hUs, haS, ← hrW]; exact hEs.2.2.1, hEs.2.2.2,
      hUd, by rw [← hUd, haD, ← hrW]; exact hEd.2.2.1, hEd.2.2.2⟩
private structure SoaIterPost (ns : Nat) (liveIn : Array (Array Bool)) (hdr exitOff k : Nat)
    (sIdx : Slot) (stEnd : MemSoaSymState) (desc : MemSoaDesc)
    (hiStart hi0 hi1 memStart mem1 : ByteArray) (i0 dstIdx0 : UInt64)
    (rs : List SoaResolved) : Prop where
  hiSz   : hi1.size = hi0.size
  memSz  : mem1.size = memStart.size
  i1     : getSlotD hi1 desc.sIdx = i0 + UInt64.ofNat (k + 1)
  d1     : getSlotD hi1 (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat (k + 1)
  unwr   : ∀ s : Slot, s.toNat < ns → stEnd.written.getD s.toNat false = false →
    getSlotD hi1 s = getSlotD hiStart s
  live   : ∀ s : Slot, s.toNat < ns →
    (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
    (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hi1 s = getSlotD hiStart s
  memInv : ∀ j (hj : j < memStart.size),
    mem1[j]'(by rw [memSz]; exact hj) = soaTargetByte memStart j hj (rs.map (·, k + 1))
private theorem soa_iter_post_step {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemSoaDesc} {hiStart memStart hi0 hi1 mem1 : ByteArray}
    {i0 dstIdx0 nU64 : UInt64} {rs : List SoaResolved}
    {hdr bodyOff exitOff k : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive
      isRotated hCmp? stEnd desc)
    (hkLt : k < nU64.toNat)
    (hidx0 : getSlotD hi0 desc.sIdx = i0 + UInt64.ofNat k)
    (hdidx0 : getSlotD hi0 (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
    (hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi0 s = getSlotD hiStart s)
    (hinvStep : MemSoaSymInv (mkSoaIterCtx ld hv hkLt hidx0 hdidx0 hinv0) stEnd hi1 mem1) :
    SoaIterPost fn.numSlots.toNat liveIn hdr exitOff k sIdx stEnd desc
      hiStart hi0 hi1 memStart mem1 i0 dstIdx0 rs := by
  have hI1 : getSlotD hi1 desc.sIdx = i0 + UInt64.ofNat (k + 1) := by
    have h := hinvStep.sem sIdx hv.sIdxLt; rw [hv.sIdxNext] at h
    dsimp only [MemSoaSymValSem] at h; rw [← hv.sIdxEq, hidx0] at h
    exact hv.sIdxEq.symm ▸ (h.2.trans (ld.stepI k hkLt))
  have hD1 : getSlotD hi1 (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat (k + 1) := by
    rcases hv.dstIdxProp with hN | ⟨sO, hS, _, hLt, hNx⟩
    · rw [hN, ld.dst0Eq hN]; exact hI1
    · rw [hS]
      have h := hinvStep.sem sO hLt; rw [hNx] at h; dsimp only [MemSoaSymValSem] at h
      rw [(by simpa [hS] using hdidx0 : getSlotD hi0 sO = dstIdx0 + UInt64.ofNat k)] at h
      exact h.2.trans (ld.stepD sO hS k hkLt)
  refine ⟨hinvStep.hiSz, hinvStep.memSz, hI1, hD1,
    fun s hs hu => (hinvStep.unwr s hs hu).trans (hinv0 s hs hu), ?_, ?_⟩
  · intro s hs hlv hneI hneO
    rcases hv.wrLiveOk s.toNat hs with hu | hi | ⟨sO, hO, hvO⟩ | ⟨_, hdE⟩
    · exact (hinvStep.unwr s hs hu).trans (hinv0 s hs hu)
    · exact absurd (UInt16.toNat.inj hi) (hv.sIdxEq ▸ hneI)
    · exact absurd (UInt16.toNat.inj hvO) (hneO sO hO)
    · rw [hv.exitEq] at hlv; rw [hlv] at hdE; cases hdE
  · intro j hj
    have hm := hinvStep.memInv [] (by dsimp only [mkSoaIterCtx]; rw [hv.streamsEq, List.append_nil])
      j hj
    have hlen : stEnd.streams.size = rs.length := by
      rw [← Array.length_toList, ← hv.streamsEq]; exact ld.lenEq
    simpa [mkSoaIterCtx, hlen] using hm
private structure SoaLoopPost (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : MemSoaDesc) (hiStart memStart : ByteArray) (i0 dstIdx0 nU64 : UInt64)
    (rs : List SoaResolved) (pc : USize) (hi mem : ByteArray) : Prop where
  res : ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray) (hMSz : memEnd.size = memStart.size),
    pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧ LocalSteps P pc hi mem pcEnd hiEnd memEnd ∧
    hiEnd.size = hiStart.size ∧
    getSlotD hiEnd desc.sIdx = i0 + UInt64.ofNat nU64.toNat ∧
    (∀ sO, desc.sDstIdx? = some sO → getSlotD hiEnd sO = dstIdx0 + UInt64.ofNat nU64.toNat) ∧
    (∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
      (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hiEnd s = getSlotD hiStart s) ∧
    (∀ j (hj : j < memStart.size),
      memEnd[j]'(by rw [hMSz]; exact hj) =
        soaTargetByte memStart j hj (rs.map (·, nU64.toNat)))
private theorem soaHcmp_dead_unrot {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {hinfo : MemHeaderInfo}
    {stEnd : MemSoaSymState} {desc : MemSoaDesc}
    (heval : evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
      hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc)
    {hc : Slot} (hC : hinfo.hCmp? = some hc) :
    (liveIn.getD desc.exitOff #[]).getD hc.toNat false = false := by
  obtain ⟨hcLt, hneI, hneO, _⟩ := hv.hCmpOk hc hC
  have hwrInit :
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).written.getD hc.toNat false = true := by
    unfold initMemSoaSymState; rw [hC]; simp only [hcLt, ↓reduceIte]
    simpa using array_getD_setBang (Array.replicate fn.numSlots.toNat false)
      hc.toNat hc.toNat true false (by simp [Array.size_replicate]; exact hcLt)
  have hinitSz :
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).slots.size = fn.numSlots.toNat ∧
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).written.size = fn.numSlots.toNat := by
    unfold initMemSoaSymState; rw [hC]; simp [hcLt, Array.size_ofFn, Array.size_replicate]
  have hwrEnd := (evalMemSoaBody_trace hinitSz heval).wrMono hc.toNat hwrInit
  rcases hv.wrLiveOk hc.toNat hcLt with hu | hi | ⟨sO, hO, hvO⟩ | ⟨_, hdE⟩
  · rw [hwrEnd] at hu; cases hu
  · exact absurd (UInt16.toNat.inj hi) hneI
  · exact absurd (UInt16.toNat.inj hvO) (hneO sO hO)
  · rw [hv.exitEq]; exact hdE
private theorem initMemSoaSymState_sz_lu (ns : Nat) (hCmp? : Option Slot) :
    (initMemSoaSymState ns hCmp?).slots.size = ns ∧
    (initMemSoaSymState ns hCmp?).written.size = ns ∧
    (initMemSoaSymState ns hCmp?).streams.toList = [] ∧
    LoadsUsedInStreams (initMemSoaSymState ns hCmp?) := by
  unfold initMemSoaSymState
  cases hCmp? with
  | none => exact ⟨Array.size_ofFn, Array.size_replicate, rfl, fun _ hi => by simp at hi⟩
  | some hc =>
    by_cases h : hc.toNat < ns
    · simp only [h, ↓reduceIte]
      exact ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_ofFn, h],
        by simp [Array.set!, Array.setIfInBounds, Array.size_replicate, h],
        by simp, fun _ hi => by simp at hi⟩
    · simp only [h, ↓reduceIte]
      exact ⟨Array.size_ofFn, Array.size_replicate, by simp, fun _ hi => by simp at hi⟩
private theorem memSoa_unrot_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemSoaDesc} {hiStart memStart : ByteArray}
    {i0 dstIdx0 nU64 : UInt64} {rs : List SoaResolved} {hdr : Nat}
    {hinfo : MemHeaderInfo} {stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (heval : evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
      hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k < nU64.toNat →
      loopCond hinfo.inclusive (i0 + UInt64.ofNat k) (evalLimSlotD hinfo.lim hiStart) = true)
    (hcondF : loopCond hinfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD hinfo.lim hiStart) = false) :
    ∀ (rem k : Nat) (_hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        stEnd.written.getD s.toNat false = false → getSlotD hi s = getSlotD hiStart s)
      (_hlive0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
        (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hi s = getSlotD hiStart s)
      (_hmemInv : ∀ j (hj : j < memStart.size),
        mem[j]'(by rw [hmemSz]; exact hj) = soaTargetByte memStart j hj (rs.map (·, k))),
      SoaLoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 nU64 rs pc hi mem := by
  have hinitP := initMemSoaSymState_sz_lu fn.numSlots.toNat hinfo.hCmp?
  have hldsEnd : ∀ i, i < stEnd.loads.size →
      let e := stEnd.loads.getD i (.w1, default, false)
      ∃ s ∈ desc.streamsList, s.width = e.1 ∧ s.src = e.2.1 := by
    have hlu := (evalMemSoaBody_trace ⟨hinitP.1, hinitP.2.1⟩ heval).luPres hinitP.2.2.2
    intro i hi; obtain ⟨s, hs, h1, h2⟩ := hlu i hi (hv.loadsUsed i hi)
    exact ⟨s, hv.streamsEq.symm ▸ hs, h1, h2⟩
  have hinitStr : (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?).streams.toList = [] :=
    hinitP.2.2.1
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hlive0 hmemInv
    have hkEq : k = nU64.toNat := by omega
    subst hkEq
    obtain ⟨_, _, _, pc', hi', hpc', hsteps, hhi'Sz, hag⟩ := matchMemHeaders?_exec ld.wf ld.code
      (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) (hmemSz.symm ▸ ld.memS) hmemL
      hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        false from by rw [← hv.sIdxEq, hidx, soaInv_slots_agree_lim hv.limInv hinv0]; exact hcondF]
      at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpc'
    refine ⟨⟨pc', hi', mem, hmemSz, hpc', hsteps, hhi'Sz.trans hhiSz,
      (hag desc.sIdx (hv.sIdxEq.symm ▸ hv.sIdxLt)
        (fun h => (hv.hCmpOk _ h).2.1 hv.sIdxEq)).trans hidx,
      fun sO hO => ?_,
      fun s hs hlv hneI hneO =>
        (hag s hs (fun h => by rw [soaHcmp_dead_unrot heval hv h] at hlv; cases hlv)).trans
          (hlive0 s hs hlv hneI hneO),
      hmemInv⟩⟩
    rcases hv.dstIdxProp with hN | ⟨_, hS, _, hL, _⟩
    · rw [hN] at hO; cases hO
    · rw [hS] at hO; cases Option.some.inj hO
      rw [hag sO hL (fun h => (hv.hCmpOk sO h).2.2.1 sO hS rfl)]; simpa [hS] using hdidx
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 _ hmemInv
    have hkLt : k < nU64.toNat := by omega
    obtain ⟨hhdrLt, _, _, pcB, hiB, hpcB, hstepH, hhiBSz, hagH⟩ := matchMemHeaders?_exec ld.wf
      ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) (hmemSz.symm ▸ ld.memS) hmemL
      hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        true from by
          rw [← hv.sIdxEq, hidx, soaInv_slots_agree_lim hv.limInv hinv0]; exact hcondT k hkLt]
      at hpcB
    simp only [↓reduceIte] at hpcB
    let ctx := mkSoaIterCtx ld hv hkLt hidx hdidx hinv0
    obtain ⟨pcNext, hiNext, memNext, hpcNext, hstepsB, hinvEnd⟩ :=
      evalMemSoaBody_exec ld.wf hhdrLt ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS)
        (initMemSoaSymState_inv ctx hv.nsLe hhiBSz hmemSz hagH hmemInv) heval
        hv.streamsEq hv.diEq hldsEnd ⟨desc.streamsList, by rw [hinitStr, List.nil_append]; rfl⟩
        pcB hpcB
    have hsteps1 : LocalSteps P pc hi mem pcNext hiNext memNext := by
      rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc; · exact hstepH
      exact .trans hstepH hloc
    have ip := soa_iter_post_step ld hv hkLt hidx hdidx hinv0 hinvEnd
    obtain ⟨pcE, hiE, memE, hmemE, hpcE, hstepsR, hhiE, hIE, hDE, hLE, hME⟩ :=
      (ih (k + 1) (by omega) pcNext hiNext memNext hpcNext (ip.hiSz.trans hhiSz) ip.memSz
        ip.i1 ip.d1 ip.unwr ip.live ip.memInv).res
    exact ⟨⟨pcE, hiE, memE, hmemE, hpcE, .trans hsteps1 hstepsR, hhiE, hIE, hDE, hLE, hME⟩⟩
private theorem memSoa_rot_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemSoaDesc} {hiStart memStart : ByteArray}
    {i0 dstIdx0 nU64 : UInt64} {rs : List SoaResolved} {hdr latch : Nat}
    {linfo : MemRotLatchInfo} {stBody stEnd : MemSoaSymState}
    (ld : SoaLoopData P fn slice desc hiStart memStart i0 dstIdx0 nU64 rs)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initMemSoaSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepMemSoaRotLatchSym linfo stBody = some stEnd)
    (hv : ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
      linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k + 1 < nU64.toNat →
      loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiStart) = true)
    (hcondF : loopCond linfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD linfo.lim hiStart) = false) :
    ∀ (rem k : Nat) (_hk : k + (rem + 1) = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        stEnd.written.getD s.toNat false = false → getSlotD hi s = getSlotD hiStart s)
      (_hmemInv : ∀ j (hj : j < memStart.size),
        mem[j]'(by rw [hmemSz]; exact hj) = soaTargetByte memStart j hj (rs.map (·, k))),
      SoaLoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 nU64 rs pc hi mem := by
  have hinitP := initMemSoaSymState_sz_lu fn.numSlots.toNat none
  have htrB := evalMemSoaBody_trace ⟨hinitP.1, hinitP.2.1⟩ heval
  have hbodyEq : stEnd.loads = stBody.loads ∧ stEnd.dstIdx? = stBody.dstIdx? ∧
      stEnd.streams = stBody.streams := by
    have fromSet : ∀ {s v}, stBody.setSlot s v = some stEnd →
        stEnd.loads = stBody.loads ∧ stEnd.dstIdx? = stBody.dstIdx? ∧
        stEnd.streams = stBody.streams := fun h => by
      obtain ⟨_, _, _, hld, hdi, hstr, _, _⟩ := soaSetSlot_props ⟨htrB.slSz, htrB.wrSz⟩ h
      exact ⟨hld, hdi, hstr⟩
    unfold stepMemSoaRotLatchSym at hsym; split at hsym
    · split at hsym; exact fromSet hsym; cases hsym
    · split at hsym
      · cases Option.some.inj hsym; exact ⟨rfl, rfl, rfl⟩
      · exact fromSet hsym
  have hldsBody : ∀ i, i < stBody.loads.size →
      let e := stBody.loads.getD i (.w1, default, false)
      ∃ s ∈ desc.streamsList, s.width = e.1 ∧ s.src = e.2.1 := by
    have hlu := (stepMemSoaRotLatchSym_trace ⟨htrB.slSz, htrB.wrSz⟩ hsym).luPres
      (htrB.luPres hinitP.2.2.2)
    intro i hi; have hiE : i < stEnd.loads.size := hbodyEq.1.symm ▸ hi
    obtain ⟨s, hs, h1, h2⟩ := hlu i hiE (hv.loadsUsed i hiE)
    dsimp only at h1 h2 ⊢; rw [hbodyEq.1] at h1 h2
    exact ⟨s, hv.streamsEq.symm ▸ hs, h1, h2⟩
  have hstreamsBody : desc.streamsList = stBody.streams.toList :=
    hv.streamsEq.trans (congrArg Array.toList hbodyEq.2.2)
  have hdiBody : stBody.dstIdx? = some (desc.sDstIdx?.getD linfo.sIdx) :=
    hbodyEq.2.1.symm.trans hv.diEq
  have hlatchLt := matchMemRotLatch?_latch_lt hm
  have hstepOne : ∀ (k : Nat) (hkLt : k < nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        stEnd.written.getD s.toNat false = false → getSlotD hi s = getSlotD hiStart s)
      (_hmemInv : ∀ j (hj : j < memStart.size),
        mem[j]'(by rw [hmemSz]; exact hj) = soaTargetByte memStart j hj (rs.map (·, k))),
      ∃ (pcNext : USize) (hiNext memNext : ByteArray),
        pcNext.toNat = fn.entry.toNat +
          (if loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiStart)
           then hdr else linfo.exitOff) ∧ LocalSteps P pc hi mem pcNext hiNext memNext ∧
        SoaIterPost fn.numSlots.toNat liveIn hdr linfo.exitOff k linfo.sIdx stEnd desc
          hiStart hi hiNext memStart memNext i0 dstIdx0 rs := by
    intro k hkLt pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    let ctx := mkSoaIterCtx ld hv hkLt hidx hdidx hinv0
    obtain ⟨pcL, hiL, memL, hpcL, hstepsB, hinvB⟩ :=
      evalMemSoaBody_exec ld.wf hlatchLt ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS)
        (initMemSoaSymState_inv ctx hv.nsLe rfl hmemSz (fun _ _ _ => rfl) hmemInv) heval
        hstreamsBody hdiBody hldsBody ⟨desc.streamsList, rfl⟩ pc hpc
    obtain ⟨_, _, _, pcNext, hiNext, hpcNext, hstepL, hinvEnd⟩ :=
      matchMemSoaRotLatch_exec ld.wf ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS)
        hm hsym hinvB hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpcL
    have ip := soa_iter_post_step ld hv hkLt hidx hdidx hinv0 hinvEnd
    have hI1L : getSlotD hiNext linfo.sIdx = i0 + UInt64.ofNat (k + 1) := hv.sIdxEq ▸ ip.i1
    rw [hI1L, soaInv_slots_agree_lim hv.limInv ip.unwr] at hpcNext
    refine ⟨pcNext, hiNext, memL, hpcNext, ?_, ip⟩
    rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc
    · exact hstepL
    · exact .trans hloc hstepL
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    have hk1 : k + 1 = nU64.toNat := by omega
    obtain ⟨pcE, hiE, memE, hpcE, hsteps1, ip⟩ :=
      hstepOne k (by omega) pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    rw [hk1, hcondF] at hpcE; simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcE
    refine ⟨⟨pcE, hiE, memE, ip.memSz, hpcE, hsteps1, ip.hiSz.trans hhiSz, hk1 ▸ ip.i1,
      fun sO hO => ?_, ip.live, fun j hj => hk1 ▸ ip.memInv j hj⟩⟩
    have hd := ip.d1; rw [hO, hk1] at hd; exact hd
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    obtain ⟨pcN, hiN, memN, hpcN, hsteps1, ip⟩ :=
      hstepOne k (by omega) pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hmemInv
    rw [hcondT k (by omega)] at hpcN; simp only [↓reduceIte] at hpcN
    obtain ⟨pcE, hiE, memE, hmemE, hpcE, hstepsR, hhiE, hIE, hDE, hLE, hME⟩ :=
      (ih (k + 1) (by omega) pcN hiN memN hpcN (ip.hiSz.trans hhiSz) ip.memSz
        ip.i1 ip.d1 ip.unwr ip.memInv).res
    exact ⟨⟨pcE, hiE, memE, hmemE, hpcE, .trans hsteps1 hstepsR, hhiE, hIE, hDE, hLE, hME⟩⟩
private theorem tryMemSoaHeaders_sound {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {cands : List MemHeaderInfo}
    {desc : MemSoaDesc} (ht : tryMemSoaHeaders fn slice liveIn hdr cands = some desc) :
    ∃ hinfo stEnd, hinfo ∈ cands ∧
      evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc := by
  induction cands with
  | nil => cases ht
  | cons hinfo rest ih =>
    unfold_op at ht; dsimp only at ht
    cases he : evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) with
    | none =>
      try rw [he] at ht
      dsimp only at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
      exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
    | some st =>
      try rw [he] at ht
      dsimp only at ht
      cases hv : validateMemSoaState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some d =>
        try rw [hv] at ht
        dsimp only at ht; cases Option.some.inj ht
        exact ⟨hinfo, st, List.mem_cons_self, he, validateMemSoaState_props hv⟩
      | none =>
        try rw [hv] at ht
        dsimp only at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
        exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
private theorem checkMemSoaAt_cases {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : MemSoaDesc}
    (hchk : checkMemSoaAt fns fn slice liveIn hdr = some desc) :
    (∃ hinfo stEnd, hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr ∧
      evalMemSoaBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSoaSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc) ∨
    (∃ latch linfo stBody stEnd, matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo ∧
      evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initMemSoaSymState fn.numSlots.toNat none) = some stBody ∧
      stepMemSoaRotLatchSym linfo stBody = some stEnd ∧
      ValidMemSoaDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
        linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc) := by
  unfold checkMemSoaAt at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  simp only [Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, ↓reduceIte] at hchk
  cases ht : tryMemSoaHeaders fn slice liveIn hdr (matchMemHeaders? fn.entry.toNat slice hdr) with
  | some d =>
    simp only [ht, Option.some.injEq] at hchk; subst hchk; exact Or.inl (tryMemSoaHeaders_sound ht)
  | none =>
    simp only [ht] at hchk
    cases hf : findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
    | none => simp [hf] at hchk
    | some linfo =>
      simp only [hf] at hchk
      cases he : evalMemSoaBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
          (initMemSoaSymState fn.numSlots.toNat none) with
      | none => simp [he] at hchk
      | some stBody =>
        simp only [he] at hchk
        cases hs : stepMemSoaRotLatchSym linfo stBody with
        | none => simp [hs] at hchk
        | some stEnd =>
          simp only [hs] at hchk
          obtain ⟨latch, hm⟩ := findMemRotLatchAux_sound hf
          exact Or.inr ⟨latch, linfo, stBody, stEnd, hm, he, hs, validateMemSoaState_props hchk⟩
/-- Main `LocalSteps` soundness theorem for `checkMemSoaAt` (`<= std3`): whenever `checkMemSoaAt`
accepts `desc` and `execMemSoaHi` returns `.ok () hi' mem'`, multi-step `LocalSteps` execution of
the original loop reaches `desc.exitOff` with identical memory `mem'` and `FrameLiveAgree` on all
exit-live slots. -/
public theorem checkMemSoaAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemSoaHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  have hcode := extractSlice_code_props hbound hslice
  obtain ⟨nU64, iEnd, hunp⟩ := execMemSoaHi_unpack hrun
  obtain ⟨_, _, hiEndEq, hstepI0, hUnrotTC, hRotTC⟩ := computeTripCount?_props hunp.tc
  have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
  have mkAgree : ∀ (hiEnd : ByteArray), hiEnd.size = hi.size →
      (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat →
      (∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD desc.exitOff #[]).getD s.toNat false = true →
        getSlotD hiEnd s = getSlotD hi' s) →
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
    fun hiEnd hESz hRowSz hag =>
      ⟨hRowSz, hESz.symm ▸ hns, hESz.symm ▸ hhi, hunp.hi'Sz.symm ▸ hns, hunp.hi'Sz.symm ▸ hhi,
        fun s hs hlv ha hb hza hzb => by
          rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hag s hs hlv).symm⟩
  have finishNonZero : ∀ {dstIdx0 : UInt64} {rs : List SoaResolved}
      (lp : SoaLoopPost P fn liveIn desc hi mem (getSlotD hi desc.sIdx) dstIdx0 nU64 rs pc hi mem)
      (hRowSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
      (hByte : ∀ j (hj : j < mem.size),
        mem'[j]'(by rw [hunp.mem'Sz]; exact hj) = soaTargetByte mem j hj (rs.map (·, nU64.toNat)))
      (hSlot : ∀ s : Slot, getSlotD hi' s =
        if s = desc.sIdx then iEnd
        else if desc.sDstIdx? = some s then dstIdx0 + nU64
        else getSlotD hi s),
      ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
        LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
        FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
        hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
    intro dstIdx0 rs lp hRowSz hByte hSlot
    obtain ⟨pcEnd, hiEnd, memEnd, hMSz, hpcEnd, hsteps, hESz, hIE, hDE, hLE, hME⟩ := lp.res
    have hmemEq : memEnd = mem' := byteArray_eq_of_size_getElem (hMSz.trans hunp.mem'Sz.symm)
      fun j hj => (hME j (hunp.mem'Sz ▸ hj)).trans (hByte j (hunp.mem'Sz ▸ hj)).symm
    subst hmemEq
    refine ⟨pcEnd, hiEnd, hpcEnd, hsteps, mkAgree hiEnd hESz hRowSz fun s hs hlv => ?_,
      hESz, hunp.hi'Sz, hunp.mem'Sz⟩
    rw [hSlot s]
    by_cases hs1 : s = desc.sIdx
    · subst hs1; simp [hIE, hofNatEq, hiEndEq]
    · by_cases hs2 : desc.sDstIdx? = some s
      · simp [hs1, hs2, hDE s hs2, hofNatEq]
      · simp only [hs1, hs2, ↓reduceIte]
        exact hLE s hs hlv hs1 (fun sO hO hEq => hs2 (hEq ▸ hO))
  have mkLD : ∀ {dstIdx0 : UInt64} {rs : List SoaResolved},
      (desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx) →
      (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) →
      desc.streamsList.length = rs.length →
      SoaResolvedValid rs nU64.toNat mem.size →
      (∀ (idx : Nat) (h1 : idx < desc.streamsList.length) (h2 : idx < rs.length),
        SoaStreamRangeProp mem.size (getSlotD hi desc.sIdx) dstIdx0 nU64 hi
          (desc.streamsList[idx]'h1) (rs[idx]'h2)) →
      SoaLoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) dstIdx0 nU64 rs :=
    fun {dstIdx0 rs} hdi0N hwrap hlen hval hrp =>
      let hstepD := fun sO hO k hk => (checkDstIdxWrap_elem (hwrap sO hO)).2.2 k hk
      ⟨hwf, hcode, hns, hhi, hunp.hmem, hdi0N,
        fun k hk => (hstepI0 k hk).1, fun k hk => (hstepI0 k hk).2,
        fun k hk => by
          cases hsd : desc.sDstIdx? with
          | none => rw [hdi0N hsd]; exact (hstepI0 k hk).1
          | some sO => exact (hstepD sO hsd k hk).1,
        fun sO hO k hk => (hstepD sO hO k hk).2, hlen, hval, hrp⟩
  rcases checkMemSoaAt_cases hchk with
    ⟨hinfo, stEnd, hmemL, heval, hv⟩ |
    ⟨latch, linfo, stBody, stEnd, hm, heval, hsym, hv⟩
  · rcases hunp.cases with ⟨hn0, hhiEq, hmemEq⟩ |
      ⟨hnNe, dstIdx0, rs, hdi0, hdi0N, hwrap, hlen, hval, hrp, hByte, hSlot⟩
    · subst hi'; subst mem'
      obtain ⟨hcond0, _⟩ := (hUnrotTC hv.rotEq).1 hn0
      obtain ⟨_, _, _, pcEnd, hiEnd, hpcEnd, hsteps, hESz, hagH⟩ := matchMemHeaders?_exec hwf hcode
        hns hhi hunp.hmem hmemL hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
      rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
          false from by rw [← hv.sIdxEq, ← hv.limEq, ← hv.inclEq]; exact hcond0] at hpcEnd
      simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcEnd
      exact ⟨pcEnd, hiEnd, hpcEnd, hsteps, mkAgree hiEnd hESz (hv.exitEq ▸ hv.exitLiveSz)
        (fun s hs hlv => hagH s hs
          (fun h => by rw [soaHcmp_dead_unrot heval hv h] at hlv; cases hlv)),
        hESz, rfl, rfl⟩
    · obtain ⟨hcondT0, hcondF0⟩ := (hUnrotTC hv.rotEq).2 hnNe
      have ld := mkLD hdi0N hwrap hlen hval hrp
      exact finishNonZero
        (memSoa_unrot_loop ld hmemL heval hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          nU64.toNat 0 (Nat.zero_add _) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp)
          (by simp [hdi0]) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
          (fun j hj => (soaTargetByte_zeros mem j hj rs).symm))
        (hv.exitEq ▸ hv.exitLiveSz) hByte (hSlot hv.dstIdx_ne)
  · obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC hv.rotEq
    rcases hunp.cases with ⟨rfl, _, _⟩ |
      ⟨_, dstIdx0, rs, hdi0, hdi0N, hwrap, hlen, hval, hrp, hByte, hSlot⟩
    · simp at hnPos
    · have ld := mkLD hdi0N hwrap hlen hval hrp
      obtain ⟨rem0, hrem0⟩ : ∃ rem0, nU64.toNat = rem0 + 1 := ⟨nU64.toNat - 1, by omega⟩
      exact finishNonZero
        (memSoa_rot_loop ld hm heval hsym hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          rem0 0 (by omega) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp) (by simp [hdi0])
          (fun _ _ _ => rfl) (fun j hj => (soaTargetByte_zeros mem j hj rs).symm))
        (hv.exitEq ▸ hv.exitLiveSz) hByte (hSlot hv.dstIdx_ne)
/-- Main Wave-2 `PackedStepRel` soundness theorem for `MemSoaKernel` (`<= std3`). -/
public theorem checkMemSoaAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
    {c : BankCfg} {hi' mem' : ByteArray} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execMemSoaHi desc c.hi c.mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size ∧ mem'.size = c.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemSoaAt_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz, hmem'Sz⟩
/-- Direct multi-step `VM.stepSafe` (`VMSafeSteps`) soundness theorem for `MemSoaKernel`
(`<= std3`). -/
public theorem checkMemSoaAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemSoaDesc}
    {s : VM.State} {hi' mem' : ByteArray} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemSoaAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execMemSoaHi desc s.hi s.mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, mem', s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size ∧ mem'.size = s.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemSoaAt_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz, hmem'Sz⟩
end LeanQbe.T.FastInterp
