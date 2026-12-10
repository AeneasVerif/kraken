/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.BasicMemCodec

/-!
# `BasicMem X86_64` → `RegFrameState` Simulation (`MiniRustSpec.BasicMemToReg`)

Proves the forward total-correctness simulation `regFuncWp_of_funcWp` (`<= std3`, `0` sorry,
`0` axiom) from trusted `Step.lean` stack-allocated `BasicMem X86_64` semantics (`FuncWp`)
to promoted-local `RegFrameState` semantics (`RegFuncWp`) for scalar-local functions
(`PureLocalScalarFn`):
- **`BasicSimReg`**: relates `FrameState X86_64` stack slots at `slotAddr 1 idx` (with live
  aligned byte buffers decoding via `decodeVal X86_64`) to `RegFrameState` local values.
- **`evalValue_eq_regEvalVal`**: proves successful `Step.lean` expression evaluation implies
  identical `regEvalVal` evaluation on `RegFrameState`.
- **`regSafeExec_of_safeExec` & `regFuncWp_of_funcWp`**: transfers Knaster-Tarski `SafeExec`
  and `initFrame` WP to `RegSafeExec` / `RegFuncWp`, instantiating demonic `BasicMemory.allocate`
  `pickInt` choices at `slotAddr 1 idx`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Tup Sym)

public section

/-! ## 1. Index Bounds & `NdResultM.wp` Monadic Inversion Helpers -/

theorem findLocalIdx_lt {locs : List (LocalName × STy)} {nm : LocalName}
    {idx : Nat} {s : STy} (h : findLocalIdx locs nm = some (idx, s)) :
    idx < locs.length := by
  have hget : (locs.map Prod.snd)[idx]? = some s := findLocalIdx_getElem_localSTys h
  have hlt : idx < (locs.map Prod.snd).length := (List.getElem?_eq_some_iff.mp hget).1
  simpa using hlt

private theorem valsRel_length :
    ∀ {tys : List STy} {vs : List (Value BasicProv)} {qvs : Tup QVal (flatTysList tys)},
      ValsRel tys vs qvs → tys.length = vs.length
  | [], [], (), _ => rfl
  | _ :: _, [], _, h => False.elim h
  | [], _ :: _, _, h => False.elim h
  | s :: rest, _ :: _, xs, h =>
      congrArg Nat.succ (valsRel_length (tys := rest) (qvs := (tupSplit s.flatTys xs).2) h.2)

private theorem specTree_wp_bind_inv {Prov A B : Type} {Q : B → Prop}
    {f : A → SpecTree Prov B} :
    ∀ {t : SpecTree Prov A},
      SpecTree.wp Q (ITree.bind t f) →
      SpecTree.wp (fun a => SpecTree.wp Q (f a)) t
  | .ret _, h => h
  | .vis (.panic _) _, h => False.elim h
  | .vis (.write _ _) k, h => specTree_wp_bind_inv (t := k ()) h
  | .vis (.pick _ _ _) k, h => fun x => specTree_wp_bind_inv (t := k x) (h x)
  | .vis (.predict _ _) k, ⟨x, hx⟩ => ⟨x, specTree_wp_bind_inv (t := k x) hx⟩

private theorem ndWp_bind_inv {α β : Type} {Q : β → Prop} {A : Prop}
    {m : NdResultM BasicProv α} {f : α → NdResultM BasicProv β}
    (h : NdResultM.wp Q A (m >>= f)) :
    NdResultM.wp (fun a => NdResultM.wp Q A (f a)) A m := by
  unfold NdResultM.wp at h ⊢
  have h1 := specTree_wp_bind_inv (t := m.run) h
  refine SpecTree.wp_mono ?_ h1
  intro r hr
  cases r with
  | ok a => exact hr
  | error e =>
      cases e with
      | Abort => exact hr
      | _ => exact hr

private theorem ndWp_lift_ok {α : Type} {Q : α → Prop} {A : Prop}
    {m : ResultPanicM α} {a : α} (hm : m.run = .ret (.ok a))
    (h : NdResultM.wp Q A (liftM m)) : Q a := by
  unfold NdResultM.wp at h
  change SpecTree.wp _ (ITree.liftPanic m.run) at h
  rw [hm] at h
  exact h

private theorem ndWp_allocate_slot
    {Q : ThinPointer BasicProv × BasicMem X86_64 → Prop} {A : Prop}
    {mm : BasicMem X86_64} {idx : Nat} {sz : Size} {al : Align}
    (hidx : idx < 1024) (hsz : sz.raw ≤ 8) (hal : al.log2 ≤ 3)
    (hlive : ∀ a ∈ mm.allocations, a.live = true →
      ∃ idx', idx' ≠ idx ∧ a.addr = slotAddr 1 idx' ∧ a.data.length ≤ 8)
    (h : NdResultM.wp Q A (mm.allocate (T := X86_64) .Stack sz al () ())) :
    Q (⟨slotAddr 1 idx, some (⟨Int.ofNat mm.allocations.length⟩, ())⟩,
       ⟨mm.allocations ++ [{
         data := List.replicate sz.raw .Uninit
         addr := slotAddr 1 idx
         align := al
         kind := .Stack
         live := true
         extra := () }]⟩) := by
  unfold BasicMemory.allocate at h
  cases hv : Target.validSize X86_64 sz with
  | false =>
      rw [hv] at h
      exact False.elim h
  | true =>
      rw [hv] at h
      dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have h1 := ndWp_bind_inv h
      have hvalid := basicMem_slotAddr_valid_disjoint hidx hsz hal hlive
      exact h1 ⟨slotAddr 1 idx, hvalid⟩

private def NoAbortTree {α : Type} : ITree PanicSig (Except TerminationInfo α) → Prop
  | .ret (.error .Abort) => False
  | .ret _ => True
  | .vis _ _ => True

private theorem noAbort_liftPanic {α : Type} (t : ITree PanicSig α) :
    NoAbortTree (liftM (m := ITree PanicSig) (n := ResultPanicM) t).run := by
  cases t with
  | ret _ => trivial
  | vis q _ => cases q; trivial

private theorem noAbort_bind {α β : Type} {m : ResultPanicM α} {f : α → ResultPanicM β}
    (hm : NoAbortTree m.run) (hf : ∀ a, NoAbortTree (f a).run) :
    NoAbortTree (m >>= f).run := by
  change NoAbortTree (ITree.bind m.run (ExceptT.bindCont f))
  cases hr : m.run with
  | vis q _ => cases q; trivial
  | ret r =>
      rw [hr] at hm
      cases r with
      | ok a => exact hf a
      | error e =>
          cases e with
          | Abort => exact False.elim hm
          | _ => trivial

private theorem noAbort_deallocate (m : BasicMem X86_64) (ptr : ThinPointer BasicProv)
    (kind : AllocationKind) (sz : Size) (al : Align) :
    NoAbortTree (m.deallocate ptr kind sz al).run := by
  unfold BasicMemory.deallocate
  cases ptr.provenance with
  | none => trivial
  | some _ =>
      refine noAbort_bind (noAbort_liftPanic _) fun alloc => ?_
      by_cases h1 : (!alloc.live) = true
      · simp only [h1, ↓reduceIte]; trivial
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (ptr.addr != alloc.addr) = true
        · simp only [h2, ↓reduceIte]; trivial
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (kind != alloc.kind) = true
          · simp only [h3, ↓reduceIte]; trivial
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : (sz != alloc.size) = true
            · simp only [h4, ↓reduceIte]; trivial
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : (al != alloc.align) = true
              · simp only [h5, ↓reduceIte]; trivial
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                exact noAbort_bind (noAbort_liftPanic _) fun _ => trivial

private theorem noAbort_freeAll (fn : Function) :
    ∀ (xs : List (LocalName × ThinPointer BasicProv)) (m : BasicMem X86_64),
      NoAbortTree (stepTerm.freeAll X86_64 fn m xs).run
  | [], _ => trivial
  | (nm, ptr) :: rest, m => by
      unfold stepTerm.freeAll
      cases fn.locals.get nm with
      | none => trivial
      | some ty =>
          dsimp only
          cases ty.layout? X86_64 with
          | none => trivial
          | some lay =>
              cases lay with
              | Sized sz al =>
                  exact noAbort_bind (noAbort_deallocate m ptr .Stack sz al)
                    (fun m' => noAbort_freeAll fn rest m')
              | _ => trivial

private theorem ndWp_lift_noAbort {α : Type} {Q : α → Prop} {A : Prop}
    {m : ResultPanicM α} (hna : NoAbortTree m.run)
    (h : NdResultM.wp Q A (liftM m)) : ∃ a, Q a := by
  unfold NdResultM.wp at h
  change SpecTree.wp _ (ITree.liftPanic m.run) at h
  cases hr : m.run with
  | vis q _ =>
      rw [hr] at h
      cases q; exact False.elim h
  | ret r =>
      rw [hr] at h hna
      cases r with
      | ok a => exact ⟨a, h⟩
      | error e =>
          cases e with
          | Abort => exact False.elim hna
          | _ => exact False.elim h

/-! ## 2. Frame Simulation Invariant (`LocalSlotSim`, `BasicSimReg`) & Transitions -/

/-- Single live local `nm` sits at `slotAddr 1 idx` in `stM` and decodes to `optV`. -/
def LocalSlotSim (pf : ParsedFn) (stM : FrameState X86_64) (nm : LocalName)
    (optV : Option (Value BasicProv)) : Prop :=
  ∃ (idx : Nat) (s : STy) (ty : Ty) (sz : Size) (al : Align) (k : Nat)
    (hk : k < stM.mem.allocations.length),
    findLocalIdx pf.localEntries nm = some (idx, s) ∧
    pf.fn.locals.get nm = some ty ∧
    ty.layout? X86_64 = some (.Sized sz al) ∧
    stM.locals.get nm = some ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
    (stM.mem.allocations[k]'hk).live = true ∧
    (stM.mem.allocations[k]'hk).addr = slotAddr 1 idx ∧
    (stM.mem.allocations[k]'hk).align = al ∧
    (stM.mem.allocations[k]'hk).kind = .Stack ∧
    (stM.mem.allocations[k]'hk).data.length = sz.raw ∧
    decodeVal X86_64 ty (stM.mem.allocations[k]'hk).data = optV

/-- Simulation invariant relating `Step.lean` `FrameState X86_64` to `RegFrameState`. -/
def BasicSimReg (pf : ParsedFn) (stM : FrameState X86_64) (stR : RegFrameState) : Prop :=
  stM.bb = stR.bb ∧
  stM.stmtIdx = stR.stmtIdx ∧
  LocalKeysSorted stM.locals ∧
  LocalKeysSorted stR.locals ∧
  (∀ nm,
    (stM.locals.get nm = none ∧ stR.locals.get nm = none) ∨
    (∃ optV, stR.locals.get nm = some optV ∧ LocalSlotSim pf stM nm optV)) ∧
  (∀ (k : Nat) (hk : k < stM.mem.allocations.length),
    (stM.mem.allocations[k]'hk).live = true →
    ∃ nm idx s,
      findLocalIdx pf.localEntries nm = some (idx, s) ∧
      stM.locals.get nm = some ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
      (stM.mem.allocations[k]'hk).addr = slotAddr 1 idx ∧
      (stM.mem.allocations[k]'hk).data.length ≤ 8)

private theorem BasicSimReg.congr_reg {pf : ParsedFn} {stM : FrameState X86_64}
    {stR1 stR2 : RegFrameState}
    (hsim : BasicSimReg pf stM stR1)
    (hbb : stR1.bb = stR2.bb) (hidx : stR1.stmtIdx = stR2.stmtIdx)
    (hsort : LocalKeysSorted stR2.locals)
    (hget : ∀ nm, stR1.locals.get nm = stR2.locals.get nm) :
    BasicSimReg pf stM stR2 := by
  obtain ⟨hb, hi, hsM, _, hlocs, hlive⟩ := hsim
  refine ⟨hb.trans hbb, hi.trans hidx, hsM, hsort, ?_, hlive⟩
  intro nm
  rcases hlocs nm with ⟨hm, hr⟩ | ⟨optV, hr, hsl⟩
  · exact Or.inl ⟨hm, (hget nm).symm.trans hr⟩
  · exact Or.inr ⟨optV, (hget nm).symm.trans hr, hsl⟩

private theorem BasicSimReg.set_pc {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState} (hsim : BasicSimReg pf stM stR)
    (bb : BbName) (idx : Nat) :
    BasicSimReg pf { stM with bb := bb, stmtIdx := idx }
      { stR with bb := bb, stmtIdx := idx } := by
  unfold BasicSimReg LocalSlotSim at hsim ⊢
  exact ⟨rfl, rfl, hsim.2.2⟩

private theorem BasicSimReg.inc_stmtIdx {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState} (hsim : BasicSimReg pf stM stR) :
    BasicSimReg pf { stM with stmtIdx := stM.stmtIdx + 1 }
      { stR with stmtIdx := stR.stmtIdx + 1 } := by
  unfold BasicSimReg LocalSlotSim at hsim ⊢
  exact ⟨hsim.1, congrArg (· + 1) hsim.2.1, hsim.2.2⟩

private theorem slot_index_ne_of_local_ne {pf : ParsedFn} {allocs : List (Allocation Unit Unit)}
    {nm1 nm2 : LocalName} (hne : nm2 ≠ nm1)
    {idx1 idx2 : Nat} {s1 s2 : STy} {k1 k2 : Nat}
    (hk1 : k1 < allocs.length) (hk2 : k2 < allocs.length)
    (hf1 : findLocalIdx pf.localEntries nm1 = some (idx1, s1))
    (hf2 : findLocalIdx pf.localEntries nm2 = some (idx2, s2))
    (ha1 : (allocs[k1]'hk1).addr = slotAddr 1 idx1)
    (ha2 : (allocs[k2]'hk2).addr = slotAddr 1 idx2) :
    k2 ≠ k1 := by
  intro heq
  subst heq
  have haddrEq : slotAddr 1 idx2 = slotAddr 1 idx1 := ha2.symm.trans ha1
  have hidxNe : idx2 ≠ idx1 := fun h => hne (findLocalIdx_inj (h ▸ hf2) hf1).1
  exact slotAddr_ne 1 hidxNe haddrEq

private theorem sim_remove_none {pf : ParsedFn} {stM : FrameState X86_64} {stR : RegFrameState}
    (hsim : BasicSimReg pf stM stR) {nm : LocalName}
    (hnone : stM.locals.get nm = none) :
    stR.locals.get nm = none ∧
    BasicSimReg pf stM { stR with locals := (stR.locals.remove nm).2 } ∧
    BasicSimReg pf { stM with locals := (stM.locals.remove nm).2 }
      { stR with locals := (stR.locals.remove nm).2 } := by
  obtain ⟨hbb, hsi, hsM, hsR, hlocs, hlive⟩ := hsim
  have hnoneR : stR.locals.get nm = none := by
    rcases hlocs nm with ⟨_, hr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩
    · exact hr
    · rw [hnone] at hm; cases hm
  have hgetM : ∀ nm', (stM.locals.remove nm).2.get nm' = stM.locals.get nm' := by
    intro nm'
    by_cases h : nm' = nm
    · subst h; rw [specMap_get_remove_self hsM, hnone]
    · exact specMap_get_remove_ne hsM h
  have hgetR : ∀ nm', (stR.locals.remove nm).2.get nm' = stR.locals.get nm' := by
    intro nm'
    by_cases h : nm' = nm
    · subst h; rw [specMap_get_remove_self hsR, hnoneR]
    · exact specMap_get_remove_ne hsR h
  have hsim1 : BasicSimReg pf stM { stR with locals := (stR.locals.remove nm).2 } := by
    refine BasicSimReg.congr_reg ⟨hbb, hsi, hsM, hsR, hlocs, hlive⟩ rfl rfl
      (localKeysSorted_remove hsR nm) (fun nm' => (hgetR nm').symm)
  refine ⟨hnoneR, hsim1, hbb, hsi, localKeysSorted_remove hsM nm,
    localKeysSorted_remove hsR nm, ?_, ?_⟩
  · intro nm'
    rcases hlocs nm' with ⟨hm, hr⟩ | ⟨optV, hr, hsl⟩
    · exact Or.inl ⟨(hgetM nm').trans hm, (hgetR nm').trans hr⟩
    · refine Or.inr ⟨optV, (hgetR nm').trans hr, ?_⟩
      obtain ⟨idx, s, ty, sz, al, k, hk, hf, hty, hlay, hm, hrest⟩ := hsl
      exact ⟨idx, s, ty, sz, al, k, hk, hf, hty, hlay, (hgetM nm').trans hm, hrest⟩
  · intro k0 hk0 hklive
    obtain ⟨nm', idx', s', hf', hm', ha', hlen'⟩ := hlive k0 hk0 hklive
    exact ⟨nm', idx', s', hf', (hgetM nm').trans hm', ha', hlen'⟩

private theorem sim_remove_some_dealloc {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState} (hsim : BasicSimReg pf stM stR)
    {nm : LocalName} {oldPtr : ThinPointer BasicProv}
    (hsome : stM.locals.get nm = some oldPtr) :
    ∃ ty sz al mem0,
      pf.fn.locals.get nm = some ty ∧
      ty.layout? X86_64 = some (.Sized sz al) ∧
      (stM.mem.deallocate oldPtr .Stack sz al).run = .ret (.ok mem0) ∧
      BasicSimReg pf { stM with locals := (stM.locals.remove nm).2, mem := mem0 }
        { stR with locals := (stR.locals.remove nm).2 } := by
  obtain ⟨hbb, hsi, hsM, hsR, hlocs, hlive⟩ := hsim
  have hsl : ∃ optV, stR.locals.get nm = some optV ∧ LocalSlotSim pf stM nm optV := by
    rcases hlocs nm with ⟨hm, _⟩ | h
    · rw [hsome] at hm; cases hm
    · exact h
  obtain ⟨_, _, idx, s, ty, sz, al, k, hk, hf, hty, hlay, hm,
    haLive, haAddr, haAlign, haKind, haLen, _⟩ := hsl
  rw [hsome] at hm
  have hptr : oldPtr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ := Option.some.inj hm
  subst hptr
  have hdealloc := basicMem_dealloc_at_slot hk haLive haKind haLen haAlign
  rw [haAddr] at hdealloc
  let deadAlloc := { (stM.mem.allocations[k]'hk) with live := false }
  let mem0 : BasicMem X86_64 := ⟨stM.mem.allocations.set k deadAlloc⟩
  refine ⟨ty, sz, al, mem0, hty, hlay, hdealloc, hbb, hsi,
    localKeysSorted_remove hsM nm, localKeysSorted_remove hsR nm, ?_, ?_⟩
  · intro nm'
    by_cases h : nm' = nm
    · subst h
      exact Or.inl ⟨specMap_get_remove_self hsM nm', specMap_get_remove_self hsR nm'⟩
    · rw [specMap_get_remove_ne hsR h]
      rcases hlocs nm' with ⟨hm', hr'⟩ | ⟨optV', hr', hsl'⟩
      · exact Or.inl ⟨(specMap_get_remove_ne hsM h).trans hm', hr'⟩
      · refine Or.inr ⟨optV', hr', ?_⟩
        obtain ⟨idx', s', ty', sz', al', k', hk', hf', hty', hlay', hm',
          hlv', had', hal', hkd', hln', hdc'⟩ := hsl'
        have hkNe : k' ≠ k := slot_index_ne_of_local_ne h hk hk' hf hf' haAddr had'
        have hk'2 : k' < mem0.allocations.length := by
          show k' < (stM.mem.allocations.set k deadAlloc).length
          rw [List.length_set]; exact hk'
        have helem : mem0.allocations[k']'hk'2 = stM.mem.allocations[k']'hk' :=
          List.getElem_set_ne hkNe.symm hk'2
        refine ⟨idx', s', ty', sz', al', k', hk'2, hf', hty', hlay',
          (specMap_get_remove_ne hsM h).trans hm', ?_⟩
        rw [helem]
        exact ⟨hlv', had', hal', hkd', hln', hdc'⟩
  · intro k0 hk0 hklive
    have hk0Orig : k0 < stM.mem.allocations.length := by
      have : (stM.mem.allocations.set k deadAlloc).length = stM.mem.allocations.length :=
        List.length_set
      exact this ▸ hk0
    by_cases hkEq : k0 = k
    · subst hkEq
      have hself : mem0.allocations[k0]'hk0 = deadAlloc := List.getElem_set_self hk0
      rw [hself] at hklive; cases hklive
    · have helem : mem0.allocations[k0]'hk0 = stM.mem.allocations[k0]'hk0Orig :=
        List.getElem_set_ne (Ne.symm hkEq) hk0
      rw [helem] at hklive ⊢
      obtain ⟨nm', idx', s', hf', hm', ha', hlen'⟩ := hlive k0 hk0Orig hklive
      have hnmNe : nm' ≠ nm := by
        intro hEq; subst hEq
        rw [hsome] at hm'
        have h1 := congrArg ThinPointer.provenance (Option.some.inj hm')
        have h2 : Int.ofNat k = Int.ofNat k0 :=
          congrArg (fun p => p.1.id) (Option.some.inj h1)
        exact hkEq (Int.ofNat.inj h2).symm
      exact ⟨nm', idx', s', hf', (specMap_get_remove_ne hsM hnmNe).trans hm', ha', hlen'⟩

private theorem sim_alloc_local {pf : ParsedFn} {stM : FrameState X86_64} {stR : RegFrameState}
    {Q : ThinPointer BasicProv × BasicMem X86_64 → Prop} {A : Prop}
    (hpure : PureLocalScalarFn pf) (hsim : BasicSimReg pf stM stR)
    {nm : LocalName} {ty : Ty} {sz : Size} {al : Align}
    (hnoneM : stM.locals.get nm = none)
    (hty : pf.fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hwp : NdResultM.wp Q A (stM.mem.allocate (T := X86_64) .Stack sz al () ())) :
    ∃ (idx : Nat) (s : STy) (k : Nat) (ptr : ThinPointer BasicProv)
      (mem' : BasicMem X86_64) (hk : k < mem'.allocations.length),
      findLocalIdx pf.localEntries nm = some (idx, s) ∧
      ptr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ ∧
      (mem'.allocations[k]'hk).live = true ∧
      (mem'.allocations[k]'hk).addr = slotAddr 1 idx ∧
      (mem'.allocations[k]'hk).align = al ∧
      (mem'.allocations[k]'hk).kind = .Stack ∧
      (mem'.allocations[k]'hk).data.length = sz.raw ∧
      Q (ptr, mem') ∧
      BasicSimReg pf { stM with locals := stM.locals.insertOnly nm ptr, mem := mem' }
        { stR with locals := stR.locals.insertOnly nm none } := by
  obtain ⟨idx, s, hf, _⟩ := hpure.1.1 nm ty hty
  have hidxLt : idx < 1024 := Nat.lt_trans (findLocalIdx_lt hf) hpure.2.1
  obtain ⟨_, sz', al', hlay', _, hsz8', hal3', _, _, hdecUninit⟩ := hpure.2.2.2.2 nm ty hty
  rw [hlay] at hlay'
  injection hlay' with hlayEq
  cases hlayEq
  obtain ⟨hbb, hsi, hsM, hsR, hlocs, hlive⟩ := hsim
  have hdisj : ∀ a ∈ stM.mem.allocations, a.live = true →
      ∃ idx', idx' ≠ idx ∧ a.addr = slotAddr 1 idx' ∧ a.data.length ≤ 8 := by
    intro a ha halive
    obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨nm', idx', s', hf', hm', ha', hlen'⟩ := hlive k0 hk0 halive
    have hidxNe : idx' ≠ idx := by
      intro hEq; subst hEq
      have hnmEq : nm' = nm := (findLocalIdx_inj hf' hf).1
      subst hnmEq; rw [hnoneM] at hm'; cases hm'
    exact ⟨idx', hidxNe, ha', hlen'⟩
  have hQ := ndWp_allocate_slot hidxLt hsz8' hal3' hdisj hwp
  let k := stM.mem.allocations.length
  let ptr : ThinPointer BasicProv := ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩
  let newAlloc : Allocation Unit Unit := {
    data := List.replicate sz.raw .Uninit
    addr := slotAddr 1 idx
    align := al
    kind := .Stack
    live := true
    extra := ()
  }
  let mem' : BasicMem X86_64 := ⟨stM.mem.allocations ++ [newAlloc]⟩
  have hk : k < mem'.allocations.length := by
    show k < (stM.mem.allocations ++ [newAlloc]).length
    rw [List.length_append]; exact Nat.lt_succ_self k
  have hgetNew : mem'.allocations[k]'hk = newAlloc := by
    show (stM.mem.allocations ++ [newAlloc])[k]'hk = newAlloc
    rw [List.getElem_append_right (Nat.le_refl k)]
    simp [k]
  have hlenNew : newAlloc.data.length = sz.raw := List.length_replicate
  refine ⟨idx, s, k, ptr, mem', hk, hf, rfl, ?_, ?_, ?_, ?_, ?_, hQ,
    hbb, hsi, localKeysSorted_insertOnly hsM nm ptr,
    localKeysSorted_insertOnly hsR nm none, ?_, ?_⟩
  · rw [hgetNew]
  · rw [hgetNew]
  · rw [hgetNew]
  · rw [hgetNew]
  · rw [hgetNew]; exact hlenNew
  · intro nm'
    by_cases h : nm' = nm
    · subst h
      refine Or.inr ⟨none, specMap_get_insertOnly_eq stR.locals nm' none,
        idx, s, ty, sz, al, k, hk, hf, hty, hlay,
        specMap_get_insertOnly_eq stM.locals nm' ptr, ?_⟩
      rw [hgetNew]
      exact ⟨rfl, rfl, rfl, rfl, hlenNew, hdecUninit⟩
    · rw [specMap_get_insertOnly_ne stM.locals h ptr,
          specMap_get_insertOnly_ne stR.locals h none]
      rcases hlocs nm' with ⟨hm', hr'⟩ | ⟨optV', hr', hsl'⟩
      · exact Or.inl ⟨hm', hr'⟩
      · refine Or.inr ⟨optV', hr', ?_⟩
        obtain ⟨idx', s', ty', sz', al', k', hk', hf', hty', hlay', hm', hrest⟩ := hsl'
        have hk'2 : k' < mem'.allocations.length := by
          show k' < (stM.mem.allocations ++ [newAlloc]).length
          rw [List.length_append]; exact Nat.lt_succ_of_lt hk'
        have helem : mem'.allocations[k']'hk'2 = stM.mem.allocations[k']'hk' :=
          List.getElem_append_left hk'
        refine ⟨idx', s', ty', sz', al', k', hk'2, hf', hty', hlay',
          (specMap_get_insertOnly_ne stM.locals h ptr).trans hm', ?_⟩
        rw [helem]; exact hrest
  · intro k0 hk0 hklive
    have hlenApp : mem'.allocations.length = k + 1 := by
      show (stM.mem.allocations ++ [newAlloc]).length = k + 1
      rw [List.length_append]; rfl
    by_cases hlt : k0 < k
    · have helem : mem'.allocations[k0]'hk0 = stM.mem.allocations[k0]'hlt :=
        List.getElem_append_left hlt
      rw [helem] at hklive ⊢
      obtain ⟨nm', idx', s', hf', hm', ha', hlen'⟩ := hlive k0 hlt hklive
      have hnmNe : nm' ≠ nm := by
        intro hEq; subst hEq; rw [hnoneM] at hm'; cases hm'
      exact ⟨nm', idx', s', hf',
        (specMap_get_insertOnly_ne stM.locals hnmNe ptr).trans hm', ha', hlen'⟩
    · have hk0' : k0 < k + 1 := hlenApp ▸ hk0
      have hkEq : k0 = k := by omega
      subst hkEq
      rw [hgetNew]
      exact ⟨nm, idx, s, hf, specMap_get_insertOnly_eq stM.locals nm ptr, rfl,
        hlenNew.symm ▸ hsz8'⟩

private theorem sim_update_slot_data {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState} (hsim : BasicSimReg pf stM stR)
    {nm : LocalName} {idx : Nat} {s : STy} {ty : Ty} {sz : Size} {al : Align}
    {k : Nat} (hk : k < stM.mem.allocations.length)
    {bs : List (AbstractByte BasicProv)} {optV' : Option (Value BasicProv)}
    (hf : findLocalIdx pf.localEntries nm = some (idx, s))
    (hty : pf.fn.locals.get nm = some ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hm : stM.locals.get nm = some ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩)
    (haLive : (stM.mem.allocations[k]'hk).live = true)
    (haAddr : (stM.mem.allocations[k]'hk).addr = slotAddr 1 idx)
    (haAlign : (stM.mem.allocations[k]'hk).align = al)
    (haKind : (stM.mem.allocations[k]'hk).kind = .Stack)
    (hbsLen : bs.length = sz.raw) (hsz8 : sz.raw ≤ 8)
    (hdec : decodeVal X86_64 ty bs = optV') :
    let upd := { (stM.mem.allocations[k]'hk) with data := bs }
    BasicSimReg pf { stM with mem := ⟨stM.mem.allocations.set k upd⟩ }
      { stR with locals := stR.locals.insertOnly nm optV' } := by
  intro upd
  obtain ⟨hbb, hsi, hsM, hsR, hlocs, hlive⟩ := hsim
  let mem' : BasicMem X86_64 := ⟨stM.mem.allocations.set k upd⟩
  have hk2 : k < mem'.allocations.length := by
    show k < (stM.mem.allocations.set k upd).length
    rw [List.length_set]; exact hk
  refine ⟨hbb, hsi, hsM, localKeysSorted_insertOnly hsR nm optV', ?_, ?_⟩
  · intro nm'
    by_cases h : nm' = nm
    · subst h
      refine Or.inr ⟨optV', specMap_get_insertOnly_eq stR.locals nm' optV',
        idx, s, ty, sz, al, k, hk2, hf, hty, hlay, hm, ?_⟩
      have hself : mem'.allocations[k]'hk2 = upd := List.getElem_set_self hk2
      rw [hself]
      exact ⟨haLive, haAddr, haAlign, haKind, hbsLen, hdec⟩
    · rw [specMap_get_insertOnly_ne stR.locals h optV']
      rcases hlocs nm' with ⟨hm', hr'⟩ | ⟨optV0, hr', hsl'⟩
      · exact Or.inl ⟨hm', hr'⟩
      · refine Or.inr ⟨optV0, hr', ?_⟩
        obtain ⟨idx', s', ty', sz', al', k', hk', hf', hty', hlay', hm',
          hlv', had', hal', hkd', hln', hdc'⟩ := hsl'
        have hkNe : k' ≠ k := slot_index_ne_of_local_ne h hk hk' hf hf' haAddr had'
        have hk'2 : k' < mem'.allocations.length := by
          show k' < (stM.mem.allocations.set k upd).length
          rw [List.length_set]; exact hk'
        have helem : mem'.allocations[k']'hk'2 = stM.mem.allocations[k']'hk' :=
          List.getElem_set_ne hkNe.symm hk'2
        refine ⟨idx', s', ty', sz', al', k', hk'2, hf', hty', hlay', hm', ?_⟩
        rw [helem]
        exact ⟨hlv', had', hal', hkd', hln', hdc'⟩
  · intro k0 hk0 hklive
    have hk0Orig : k0 < stM.mem.allocations.length := by
      have : (stM.mem.allocations.set k upd).length = stM.mem.allocations.length :=
        List.length_set
      exact this ▸ hk0
    by_cases hkEq : k0 = k
    · subst hkEq
      have hself : mem'.allocations[k0]'hk0 = upd := List.getElem_set_self hk0
      rw [hself]
      exact ⟨nm, idx, s, hf, hm, haAddr, hbsLen.symm ▸ hsz8⟩
    · have helem : mem'.allocations[k0]'hk0 = stM.mem.allocations[k0]'hk0Orig :=
        List.getElem_set_ne (Ne.symm hkEq) hk0
      rw [helem] at hklive ⊢
      exact hlive k0 hk0Orig hklive

/-! ## 3. Place & Value Expression Simulation (`evalValue_eq_regEvalVal`) -/

private theorem evalPlace_local (fn : Function)
    (locals : SpecMap LocalName (ThinPointer BasicProv)) (mem : BasicMem X86_64)
    (nm : LocalName) :
    evalPlace X86_64 fn locals mem (.Local nm) =
      match locals.get nm, fn.locals.get nm with
      | some ptr, some ty => some ⟨⟨ptr.widen none, true⟩, ty⟩
      | _, _ => none := by
  unfold evalPlace evalExprAux
  dsimp only [Bind.bind, Option.bind]
  cases locals.get nm with
  | none => rfl
  | some ptr =>
      cases fn.locals.get nm <;> rfl

theorem evalExprAux_eq_regEvalVal {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState}
    (hpure : PureLocalScalarFn pf) (hsim : BasicSimReg pf stM stR) :
    ∀ (fuelW fuelM : Nat) (ve : ValueExpr) {tv : TypedValue},
      CoreExprWf fuelW ve = true →
      evalExprAux X86_64 pf.fn stM.locals stM.mem fuelM (.inr ve) = some (.inr tv) →
      regEvalVal pf.fn stR.locals stR.mem ve = some tv
  | 0, _, _, _, hwf, _ => by cases hwf
  | _ + 1, 0, _, _, _, heval => by cases heval
  | _ + 1, _ + 1, .Constant c ty, _, hwf, heval => by
      cases c <;> cases ty <;> try cases heval
      · dsimp only [evalExprAux] at heval
        dsimp only [regEvalVal]
        split at heval
        · rename_i hrep; cases heval; simp [hrep]
        · cases heval
      · rfl
      · dsimp only [evalExprAux] at heval
        dsimp only [regEvalVal]
        have hps : Target.ptrSize X86_64 = Size.fromBytesConst 8 := rfl
        rw [hps] at heval
        split at heval
        · rename_i hinb; cases heval; simp [hinb]
        · cases heval
  | _ + 1, _ + 1, .Tuple elems ty, _, hwf, heval => by
      cases elems with
      | cons _ _ => cases hwf
      | nil =>
          dsimp only [CoreExprWf] at hwf
          have hsty : STy.ofTy ty = some .unit := beq_iff_eq.mp hwf
          dsimp only [evalExprAux, List.mapM, Option.map] at heval
          cases heval
          dsimp only [regEvalVal]
          rw [hsty]; rfl
  | _ + 1, fuelM + 1, .Load pe, _, hwf, heval => by
      cases pe with
      | Local nm =>
          cases fuelM with
          | zero => cases heval
          | succ _ =>
              dsimp only [evalExprAux] at heval
              cases hm : stM.locals.get nm with
              | none => rw [hm] at heval; cases heval
              | some ptr =>
                  rw [hm] at heval
                  rcases hsim.2.2.2.2.1 nm with ⟨hnone, _⟩ | ⟨optV, hr, hsl⟩
                  · rw [hm] at hnone; cases hnone
                  · obtain ⟨idx, _, ty, sz, al, k, hk, _, hty, hlay, hm',
                      haLive, haAddr, _, _, haLen, hdec⟩ := hsl
                    rw [hm] at hm'
                    have hptr : ptr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ :=
                      Option.some.inj hm'
                    subst hptr
                    rw [hty] at heval
                    dsimp only [Bind.bind, Option.bind] at heval
                    obtain ⟨_, sz', al', hlay', hszPos', _, hal3', _⟩ := hpure.2.2.2.2 nm ty hty
                    rw [hlay] at hlay'; injection hlay' with hlayEq; cases hlayEq
                    have halOk : al.isAligned (stM.mem.allocations[k]'hk).addr = true := by
                      rw [haAddr]; exact slotAddr_aligned 1 idx al hal3'
                    have hload := basicMem_load_at_slot hk hlay hszPos' haLive haLen halOk
                    rw [haAddr] at hload
                    dsimp only [ThinPointer.widen] at heval
                    rw [hload, hdec] at heval
                    cases optV with
                    | none => cases heval
                    | some v =>
                        cases heval
                        dsimp only [regEvalVal]
                        rw [hr]; dsimp only [Bind.bind, Option.bind]; rw [hty]
      | _ => cases hwf
  | fuelW + 1, fuelM + 1, .UnOp op arg, _, hwf, heval => by
      cases op with
      | Cast _ => cases hwf
      | Int iop =>
          cases iop with
          | BitNot => cases hwf
          | Neg =>
              dsimp only [evalExprAux] at heval
              cases harg : evalExprAux X86_64 pf.fn stM.locals stM.mem fuelM (.inr arg) with
              | none => rw [harg] at heval; cases heval
              | some s =>
                  rw [harg] at heval
                  cases s with
                  | inl _ => cases heval
                  | inr tvArg =>
                      dsimp only [Bind.bind, Option.bind] at heval
                      have hreg := evalExprAux_eq_regEvalVal hpure hsim fuelW fuelM arg hwf harg
                      dsimp only [regEvalVal]; rw [hreg]
                      rcases tvArg with ⟨av, aty⟩
                      cases av <;> cases aty <;> cases heval
                      rfl
  | fuelW + 1, fuelM + 1, .BinOp op lhs rhs, _, hwf, heval => by
      cases op with
      | IntWithOverflow _ | PtrOffset _ => cases hwf
      | Int iop =>
          dsimp only [CoreExprWf] at hwf
          simp only [Bool.and_eq_true] at hwf
          rcases hwf with ⟨⟨_, hwfL⟩, hwfR⟩
          dsimp only [evalExprAux] at heval
          cases hl : evalExprAux X86_64 pf.fn stM.locals stM.mem fuelM (.inr lhs) with
          | none => rw [hl] at heval; cases heval
          | some sl =>
              rw [hl] at heval
              cases sl with
              | inl _ => cases heval
              | inr lv =>
                  dsimp only [Bind.bind, Option.bind] at heval
                  cases hr : evalExprAux X86_64 pf.fn stM.locals stM.mem fuelM (.inr rhs) with
                  | none => rw [hr] at heval; cases heval
                  | some sr =>
                      rw [hr] at heval
                      cases sr with
                      | inl _ => cases heval
                      | inr rv =>
                          dsimp only [Bind.bind, Option.bind] at heval
                          have hregL :=
                            evalExprAux_eq_regEvalVal hpure hsim fuelW fuelM lhs hwfL hl
                          have hregR :=
                            evalExprAux_eq_regEvalVal hpure hsim fuelW fuelM rhs hwfR hr
                          dsimp only [regEvalVal]
                          rw [hregL]; dsimp only [Bind.bind, Option.bind]; rw [hregR]
                          dsimp only [Bind.bind, Option.bind]
                          rcases lv with ⟨lval, lty⟩; rcases rv with ⟨rval, rty⟩
                          cases lval <;> cases lty <;> cases rval <;> cases rty <;>
                            try cases heval
                          rename_i li it1 ri it2
                          cases heq : it2 == it1
                          · simp [bne, heq] at heval
                          · simp only [bne, heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              at heval ⊢
                            cases hres : evalIntBinOp iop it1 li ri <;>
                              rw [hres] at heval <;> cases heval
                            rfl
      | Rel rop =>
          dsimp only [CoreExprWf] at hwf
          simp only [Bool.and_eq_true] at hwf
          rcases hwf with ⟨hwfL, hwfR⟩
          dsimp only [evalExprAux] at heval
          cases hl : evalExprAux X86_64 pf.fn stM.locals stM.mem fuelM (.inr lhs) with
          | none => rw [hl] at heval; cases heval
          | some sl =>
              rw [hl] at heval
              cases sl with
              | inl _ => cases heval
              | inr lv =>
                  dsimp only [Bind.bind, Option.bind] at heval
                  cases hr : evalExprAux X86_64 pf.fn stM.locals stM.mem fuelM (.inr rhs) with
                  | none => rw [hr] at heval; cases heval
                  | some sr =>
                      rw [hr] at heval
                      cases sr with
                      | inl _ => cases heval
                      | inr rv =>
                          dsimp only [Bind.bind, Option.bind] at heval
                          have hregL :=
                            evalExprAux_eq_regEvalVal hpure hsim fuelW fuelM lhs hwfL hl
                          have hregR :=
                            evalExprAux_eq_regEvalVal hpure hsim fuelW fuelM rhs hwfR hr
                          dsimp only [regEvalVal]
                          rw [hregL]; dsimp only [Bind.bind, Option.bind]; rw [hregR]
                          dsimp only [Bind.bind, Option.bind]
                          rcases lv with ⟨lval, lty⟩; rcases rv with ⟨rval, rty⟩
                          cases lval <;> cases lty <;> cases rval <;> cases rty <;>
                            try cases heval
                          · rename_i li it1 ri it2
                            cases heq : it2 == it1
                            · simp [bne, heq] at heval
                            · simp only [bne, heq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                at heval ⊢
                              cases heval; rfl
                          · rfl
  | _ + 1, _ + 1, .Variant _ _ _, _, hwf, _ => by cases hwf
  | _ + 1, _ + 1, .GetDiscriminant _, _, hwf, _ => by cases hwf
  | _ + 1, _ + 1, .AddrOf _ _, _, hwf, _ => by cases hwf

theorem evalValue_eq_regEvalVal {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState} {fuelW : Nat} {ve : ValueExpr} {tv : TypedValue}
    (hpure : PureLocalScalarFn pf) (hsim : BasicSimReg pf stM stR)
    (hwf : CoreExprWf fuelW ve = true)
    (heval : evalValue X86_64 pf.fn stM.locals stM.mem ve = some tv) :
    regEvalVal pf.fn stR.locals stR.mem ve = some tv := by
  unfold evalValue at heval
  cases h : evalExprAux X86_64 pf.fn stM.locals stM.mem 64 (.inr ve) with
  | none => rw [h] at heval; cases heval
  | some s =>
      rw [h] at heval
      cases s with
      | inl _ => cases heval
      | inr tv' =>
          cases heval
          exact evalExprAux_eq_regEvalVal hpure hsim fuelW 64 ve hwf h

private theorem regEvalVal_int_ty {pf : ParsedFn} {stM : FrameState X86_64}
    {stR : RegFrameState}
    (hpure : PureLocalScalarFn pf) (hsim : BasicSimReg pf stM stR) :
    ∀ (fuel : Nat) (ve : ValueExpr) {i : Int} {ty : Ty},
      CoreExprWf fuel ve = true →
      regEvalVal pf.fn stR.locals stR.mem ve = some ⟨.Int i, ty⟩ →
      ∃ it, ty = .Int it
  | 0, _, _, _, hwf, _ => by cases hwf
  | _ + 1, .Constant c ty0, _, _, _, heval => by
      cases c <;> cases ty0 <;> try cases heval
      · dsimp only [regEvalVal] at heval
        split at heval <;> cases heval
        exact ⟨_, rfl⟩
      · dsimp only [regEvalVal] at heval
        split at heval <;> cases heval
  | _ + 1, .Tuple elems ty0, _, _, _, heval => by
      cases elems with
      | cons _ _ => cases heval
      | nil =>
          dsimp only [regEvalVal] at heval
          cases hs : STy.ofTy ty0 with
          | none => rw [hs] at heval; cases heval
          | some s => rw [hs] at heval; cases s <;> cases heval
  | _ + 1, .Load pe, _, _, hwf, heval => by
      cases pe with
      | Local nm =>
          dsimp only [regEvalVal] at heval
          cases hr : stR.locals.get nm with
          | none => rw [hr] at heval; cases heval
          | some optV =>
              rw [hr] at heval
              cases optV with
              | none => cases heval
              | some _ =>
                  dsimp only [Bind.bind, Option.bind] at heval
                  cases hty : pf.fn.locals.get nm with
                  | none => rw [hty] at heval; cases heval
                  | some ty0 =>
                      rw [hty] at heval; cases heval
                      rcases (hpure.2.2.2.2 nm _ hty).1 with rfl | rfl
                      · exact ⟨IntType.U64, rfl⟩
                      · rcases hsim.2.2.2.2.1 nm with ⟨_, hr0⟩ | ⟨_, hr', hsl⟩
                        · rw [hr] at hr0; cases hr0
                        · rw [hr] at hr'; cases hr'
                          obtain ⟨_, _, _, _, _, k, hk, _, hty', _, _, _, _, _, _, _, hdec⟩ := hsl
                          rw [hty] at hty'; cases hty'
                          unfold decodeVal decodeValAux at hdec
                          cases hbs : (stM.mem.allocations[k]'hk).data with
                          | nil => rw [hbs] at hdec; cases hdec
                          | cons b0 tl =>
                              rw [hbs] at hdec
                              cases b0 with
                              | Uninit => cases hdec
                              | Init u _ =>
                                  cases tl with
                                  | cons _ _ => cases hdec
                                  | nil =>
                                      by_cases h0 : (u == 0) = true
                                      · simp [h0] at hdec
                                      · by_cases h1 : (u == 1) = true
                                        · simp [h0, h1] at hdec
                                        · simp [h0, h1] at hdec
      | _ => cases hwf
  | _ + 1, .UnOp op arg, _, _, hwf, heval => by
      cases op with
      | Cast _ => cases hwf
      | Int iop =>
          cases iop with
          | BitNot => cases hwf
          | Neg =>
              dsimp only [regEvalVal] at heval
              cases harg : regEvalVal pf.fn stR.locals stR.mem arg with
              | none => rw [harg] at heval; cases heval
              | some tv =>
                  rw [harg] at heval
                  rcases tv with ⟨av, aty⟩
                  cases av <;> cases aty <;> cases heval
                  exact ⟨_, rfl⟩
  | _ + 1, .BinOp op lhs rhs, _, _, hwf, heval => by
      cases op with
      | IntWithOverflow _ | PtrOffset _ => cases hwf
      | Int iop =>
          dsimp only [regEvalVal] at heval
          cases hl : regEvalVal pf.fn stR.locals stR.mem lhs with
          | none => rw [hl] at heval; cases heval
          | some lv =>
              rw [hl] at heval
              cases hr : regEvalVal pf.fn stR.locals stR.mem rhs with
              | none => rw [hr] at heval; cases heval
              | some rv =>
                  rw [hr] at heval
                  rcases lv with ⟨lval, lty⟩; rcases rv with ⟨rval, rty⟩
                  cases lval <;> cases lty <;> cases rval <;> cases rty <;>
                    dsimp only [Bind.bind, Option.bind] at heval <;> try cases heval
                  split at heval
                  · cases hres : evalIntBinOp iop _ _ _ <;>
                      rw [hres] at heval <;> cases heval
                    exact ⟨_, rfl⟩
                  · cases heval
      | Rel rop =>
          dsimp only [regEvalVal] at heval
          cases hl : regEvalVal pf.fn stR.locals stR.mem lhs with
          | none => rw [hl] at heval; cases heval
          | some lv =>
              rw [hl] at heval
              cases hr : regEvalVal pf.fn stR.locals stR.mem rhs with
              | none => rw [hr] at heval; cases heval
              | some rv =>
                  rw [hr] at heval
                  rcases lv with ⟨lval, lty⟩; rcases rv with ⟨rval, rty⟩
                  cases lval <;> cases lty <;> cases rval <;> cases rty <;>
                    dsimp only [Bind.bind, Option.bind] at heval <;> try cases heval
                  split at heval <;> cases heval
  | _ + 1, .Variant _ _ _, _, _, hwf, _ => by cases hwf
  | _ + 1, .GetDiscriminant _, _, _, hwf, _ => by cases hwf
  | _ + 1, .AddrOf _ _, _, _, hwf, _ => by cases hwf

/-! ## 4. Statement, Step, `initFrame` & `regFuncWp_of_funcWp` Simulation -/

private theorem stepStmt_sim {pf : ParsedFn} {stM : FrameState X86_64} {stR : RegFrameState}
    {Inv : FrameState X86_64 → Prop} {A : Prop}
    (hpure : PureLocalScalarFn pf) (hsim : BasicSimReg pf stM stR)
    {s : Statement} (hwf : CoreStmtWf s = true)
    (hwp : NdResultM.wp Inv A (stepStmt X86_64 pf.fn stM s)) :
    ∃ stM' stR',
      regStepStmt pf.fn stR s = some stR' ∧
      BasicSimReg pf stM' stR' ∧
      Inv stM' := by
  cases s with
  | StorageLive nm =>
      dsimp only [stepStmt] at hwp
      cases hty : pf.fn.locals.get nm with
      | none =>
          rw [hty] at hwp; exact False.elim hwp
      | some ty =>
          rw [hty] at hwp; dsimp only at hwp
          obtain ⟨_, sz0, al0, hlay0, _⟩ := hpure.2.2.2.2 nm ty hty
          rw [hlay0] at hwp; dsimp only at hwp
          have hremEq : (stM.locals.remove nm).1 = stM.locals.get nm :=
            specMap_remove_fst_eq_get hsim.2.2.1 nm
          cases hrem : stM.locals.remove nm with
          | mk prev locs' =>
              rw [hrem] at hremEq hwp
              cases prev with
              | none =>
                  have hwp0 := ndWp_bind_inv hwp
                  have hwpAlloc := ndWp_bind_inv hwp0
                  obtain ⟨_, _, hsimRem⟩ := sim_remove_none hsim hremEq.symm
                  have hnoneRem : locs'.get nm = none := by
                    have : (stM.locals.remove nm).2 = locs' := congrArg Prod.snd hrem
                    rw [← this]; exact specMap_get_remove_self hsim.2.2.1 nm
                  have hrem2 : (stM.locals.remove nm).2 = locs' := congrArg Prod.snd hrem
                  rw [hrem2] at hsimRem
                  obtain ⟨_, _, _, ptr, mem', _, _, _, _, _, _, _, _, hInv, hsimAlloc⟩ :=
                    sim_alloc_local hpure hsimRem hnoneRem hty hlay0 hwpAlloc
                  have hsimFinal : BasicSimReg pf
                      { stM with
                        stmtIdx := stM.stmtIdx + 1
                        locals := locs'.insertOnly nm ptr
                        mem := mem' }
                      { stR with
                        stmtIdx := stR.stmtIdx + 1
                        locals := stR.locals.insertOnly nm none } := by
                    have hgetEq : ∀ nm',
                        ((stR.locals.remove nm).2.insertOnly nm none).get nm' =
                          (stR.locals.insertOnly nm none).get nm' := by
                      intro nm'
                      by_cases h : nm' = nm
                      · subst h; simp [specMap_get_insertOnly_eq]
                      · rw [specMap_get_insertOnly_ne _ h, specMap_get_insertOnly_ne _ h,
                            specMap_get_remove_ne hsim.2.2.2.1 h]
                    have hsim' : BasicSimReg pf
                        { stM with locals := locs'.insertOnly nm ptr, mem := mem' }
                        { stR with locals := stR.locals.insertOnly nm none } :=
                      BasicSimReg.congr_reg
                        (stR2 := { stR with locals := stR.locals.insertOnly nm none })
                        hsimAlloc rfl rfl
                        (localKeysSorted_insertOnly hsim.2.2.2.1 nm none) hgetEq
                    exact hsim'.inc_stmtIdx
                  refine ⟨_, _, ?_, hsimFinal, hInv⟩
                  dsimp only [regStepStmt]; rw [hty]; rfl
              | some oldPtr =>
                  obtain ⟨ty1, sz1, al1, mem0, hty1, hlay1, hdealloc, hsimRem⟩ :=
                    sim_remove_some_dealloc hsim hremEq.symm
                  rw [hty] at hty1; cases hty1
                  rw [hlay0] at hlay1; injection hlay1 with hEq; cases hEq
                  have hrem2 : (stM.locals.remove nm).2 = locs' := congrArg Prod.snd hrem
                  rw [hrem2] at hsimRem
                  have hwp1 := ndWp_lift_ok hdealloc (ndWp_bind_inv hwp)
                  have hwp2 := ndWp_bind_inv hwp1
                  have hwpAlloc := ndWp_bind_inv hwp2
                  have hnoneRem : locs'.get nm = none := by
                    rw [← hrem2]; exact specMap_get_remove_self hsim.2.2.1 nm
                  obtain ⟨_, _, _, ptr, mem', _, _, _, _, _, _, _, _, hInv, hsimAlloc⟩ :=
                    sim_alloc_local hpure hsimRem hnoneRem hty hlay0 hwpAlloc
                  have hsimFinal : BasicSimReg pf
                      { stM with
                        stmtIdx := stM.stmtIdx + 1
                        locals := locs'.insertOnly nm ptr
                        mem := mem' }
                      { stR with
                        stmtIdx := stR.stmtIdx + 1
                        locals := stR.locals.insertOnly nm none } := by
                    have hgetEq : ∀ nm',
                        ((stR.locals.remove nm).2.insertOnly nm none).get nm' =
                          (stR.locals.insertOnly nm none).get nm' := by
                      intro nm'
                      by_cases h : nm' = nm
                      · subst h; simp [specMap_get_insertOnly_eq]
                      · rw [specMap_get_insertOnly_ne _ h, specMap_get_insertOnly_ne _ h,
                            specMap_get_remove_ne hsim.2.2.2.1 h]
                    have hsim' : BasicSimReg pf
                        { stM with locals := locs'.insertOnly nm ptr, mem := mem' }
                        { stR with locals := stR.locals.insertOnly nm none } :=
                      BasicSimReg.congr_reg
                        (stR2 := { stR with locals := stR.locals.insertOnly nm none })
                        hsimAlloc rfl rfl
                        (localKeysSorted_insertOnly hsim.2.2.2.1 nm none) hgetEq
                    exact hsim'.inc_stmtIdx
                  refine ⟨_, _, ?_, hsimFinal, hInv⟩
                  dsimp only [regStepStmt]; rw [hty]; rfl
  | StorageDead nm =>
      dsimp only [stepStmt] at hwp
      have hremEq : (stM.locals.remove nm).1 = stM.locals.get nm :=
        specMap_remove_fst_eq_get hsim.2.2.1 nm
      cases hrem : stM.locals.remove nm with
      | mk prev locs' =>
          rw [hrem] at hremEq hwp
          cases prev with
          | none =>
              obtain ⟨_, hsim1, _⟩ := sim_remove_none hsim hremEq.symm
              refine ⟨{ stM with stmtIdx := stM.stmtIdx + 1 },
                { stR with stmtIdx := stR.stmtIdx + 1, locals := (stR.locals.remove nm).2 },
                rfl, hsim1.inc_stmtIdx, hwp⟩
          | some oldPtr =>
              obtain ⟨ty, sz, al, mem0, hty, hlay, hdealloc, hsimRem⟩ :=
                sim_remove_some_dealloc hsim hremEq.symm
              have hrem2 : (stM.locals.remove nm).2 = locs' := congrArg Prod.snd hrem
              rw [hrem2] at hsimRem
              rw [hty] at hwp; dsimp only at hwp
              rw [hlay] at hwp; dsimp only at hwp
              have hInv := ndWp_lift_ok hdealloc (ndWp_bind_inv hwp)
              refine ⟨{ stM with stmtIdx := stM.stmtIdx + 1, locals := locs', mem := mem0 },
                { stR with stmtIdx := stR.stmtIdx + 1, locals := (stR.locals.remove nm).2 },
                rfl, hsimRem.inc_stmtIdx, hInv⟩
  | PlaceMention pe =>
      cases pe with
      | Local nm =>
          dsimp only [stepStmt] at hwp
          rw [evalPlace_local] at hwp
          cases hm : stM.locals.get nm with
          | none => rw [hm] at hwp; exact False.elim hwp
          | some ptr =>
              rw [hm] at hwp
              rcases hsim.2.2.2.2.1 nm with ⟨hnone, _⟩ | ⟨optV, hr, hsl⟩
              · rw [hm] at hnone; cases hnone
              · obtain ⟨_, _, ty, _, _, _, _, _, hty, _⟩ := hsl
                rw [hty] at hwp; dsimp only at hwp
                have hck : stR.locals.containsKey nm = true := by
                  unfold SpecMap.containsKey; rw [hr]; rfl
                refine ⟨{ stM with stmtIdx := stM.stmtIdx + 1 },
                  { stR with stmtIdx := stR.stmtIdx + 1 }, ?_,
                  hsim.inc_stmtIdx, hwp⟩
                dsimp only [regStepStmt]; rw [hck]; rfl
      | _ => cases hwf
  | Validate pe _ =>
      cases pe with
      | Local nm =>
          dsimp only [stepStmt] at hwp
          rw [evalPlace_local] at hwp
          cases hm : stM.locals.get nm with
          | none => rw [hm] at hwp; exact False.elim hwp
          | some ptr =>
              rw [hm] at hwp
              rcases hsim.2.2.2.2.1 nm with ⟨hnone, _⟩ | ⟨optV, hr, hsl⟩
              · rw [hm] at hnone; cases hnone
              · obtain ⟨idx, _, ty, sz, al, k, hk, _, hty, hlay, hm',
                  haLive, haAddr, _, _, haLen, hdec⟩ := hsl
                rw [hm] at hm'
                have hptr : ptr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ :=
                  Option.some.inj hm'
                subst hptr
                rw [hty] at hwp; dsimp only at hwp
                obtain ⟨_, sz', al', hlay', hszPos', _, hal3', _⟩ := hpure.2.2.2.2 nm ty hty
                rw [hlay] at hlay'; injection hlay' with hEq; cases hEq
                have halOk : al.isAligned (stM.mem.allocations[k]'hk).addr = true := by
                  rw [haAddr]; exact slotAddr_aligned 1 idx al hal3'
                have hload := basicMem_load_at_slot hk hlay hszPos' haLive haLen halOk
                rw [haAddr] at hload
                dsimp only [ThinPointer.widen] at hwp
                rw [hload, hdec] at hwp
                cases optV with
                | none => exact False.elim hwp
                | some _ =>
                    refine ⟨{ stM with stmtIdx := stM.stmtIdx + 1 },
                      { stR with stmtIdx := stR.stmtIdx + 1 }, ?_,
                      hsim.inc_stmtIdx, hwp⟩
                    dsimp only [regStepStmt]; rw [hr]
      | _ => cases hwf
  | Deinit pe =>
      cases pe with
      | Local nm =>
          dsimp only [stepStmt] at hwp
          rw [evalPlace_local] at hwp
          cases hm : stM.locals.get nm with
          | none => rw [hm] at hwp; exact False.elim hwp
          | some ptr =>
              rw [hm] at hwp
              rcases hsim.2.2.2.2.1 nm with ⟨hnone, _⟩ | ⟨optV, hr, hsl⟩
              · rw [hm] at hnone; cases hnone
              · obtain ⟨idx, s, ty, sz, al, k, hk, hf, hty, hlay, hm',
                  haLive, haAddr, haAlign, haKind, haLen, _⟩ := hsl
                rw [hm] at hm'
                have hptr : ptr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ :=
                  Option.some.inj hm'
                subst hptr
                rw [hty] at hwp; dsimp only at hwp
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlay] at hwp
                obtain ⟨_, sz', al', hlay', hszPos', hsz8', hal3', _, _, hdecUninit⟩ :=
                  hpure.2.2.2.2 nm ty hty
                rw [hlay] at hlay'; injection hlay' with hEq; cases hEq
                have halOk : al.isAligned (stM.mem.allocations[k]'hk).addr = true := by
                  rw [haAddr]; exact slotAddr_aligned 1 idx al hal3'
                have hraw := basicMem_raw_store_at_slot hk hszPos'
                  (bs := List.replicate sz.raw .Uninit) List.length_replicate
                  haLive haLen halOk
                rw [haAddr] at hraw
                have hInv := ndWp_lift_ok hraw (ndWp_bind_inv hwp)
                have hsimUpd := sim_update_slot_data hsim hk hf hty hlay hm haLive haAddr
                  haAlign haKind (bs := List.replicate sz.raw .Uninit) List.length_replicate
                  hsz8' hdecUninit
                have hck : stR.locals.containsKey nm = true := by
                  unfold SpecMap.containsKey; rw [hr]; rfl
                refine ⟨_, _, ?_, hsimUpd.inc_stmtIdx, hInv⟩
                dsimp only [regStepStmt]; rw [hck]; rfl
      | _ => cases hwf
  | SetDiscriminant _ _ => cases hwf
  | Assign dst rhs =>
      cases dst with
      | Local nm =>
          dsimp only [CoreStmtWf] at hwf
          dsimp only [stepStmt] at hwp
          rw [evalPlace_local] at hwp
          cases hm : stM.locals.get nm with
          | none => rw [hm] at hwp; exact False.elim hwp
          | some ptr =>
              rw [hm] at hwp
              rcases hsim.2.2.2.2.1 nm with ⟨hnone, _⟩ | ⟨optV, hr, hsl⟩
              · rw [hm] at hnone; cases hnone
              · obtain ⟨idx, s, ty, sz, al, k, hk, hf, hty, hlay, hm',
                  haLive, haAddr, haAlign, haKind, haLen, _⟩ := hsl
                rw [hm] at hm'
                have hptr : ptr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ :=
                  Option.some.inj hm'
                subst hptr
                rw [hty] at hwp; dsimp only at hwp
                cases hev : evalValue X86_64 pf.fn stM.locals stM.mem rhs with
                | none => rw [hev] at hwp; exact False.elim hwp
                | some tv =>
                    rw [hev] at hwp; dsimp only at hwp
                    have hreg := evalValue_eq_regEvalVal hpure hsim hwf hev
                    obtain ⟨_, sz', al', hlay', hszPos', hsz8', hal3', htyBeq, hround, _⟩ :=
                      hpure.2.2.2.2 nm ty hty
                    rw [hlay] at hlay'; injection hlay' with hEq; cases hEq
                    cases hbeq : ty == tv.ty with
                    | false =>
                        have hbne : (ty != tv.ty) = true := by simp [bne, hbeq]
                        rw [hbne] at hwp; simp only [↓reduceIte] at hwp
                        exact False.elim hwp
                    | true =>
                        have hbne : (ty != tv.ty) = false := by simp [bne, hbeq]
                        rw [hbne] at hwp
                        simp only [Bool.false_eq_true, ↓reduceIte] at hwp
                        have htvTy : tv.ty = ty := (htyBeq tv.ty).mp hbeq
                        dsimp only [ThinPointer.widen] at hwp
                        cases hstore : memStoreVal X86_64 stM.mem
                            ⟨⟨⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩, none⟩, true⟩
                            ty tv.val with
                        | none => rw [hstore] at hwp; exact False.elim hwp
                        | some mem' =>
                            rw [hstore] at hwp; dsimp only at hwp
                            have henc : ∃ bs, encodeVal X86_64 ty tv.val = some bs := by
                              unfold memStoreVal at hstore
                              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlay,
                                Bind.bind, Option.bind] at hstore
                              cases he : encodeVal X86_64 ty tv.val with
                              | none => rw [he] at hstore; cases hstore
                              | some bs => exact ⟨bs, rfl⟩
                            obtain ⟨bs, hbs⟩ := henc
                            obtain ⟨hbsLen, hdecBs⟩ := hround tv.val bs hbs
                            have halOk :
                                al.isAligned (stM.mem.allocations[k]'hk).addr = true := by
                              rw [haAddr]; exact slotAddr_aligned 1 idx al hal3'
                            have hstSlot := basicMem_store_at_slot hk hlay hszPos' hbs hbsLen
                              haLive haLen halOk
                            rw [haAddr] at hstSlot
                            rw [hstSlot] at hstore
                            injection hstore with hmemEq
                            subst hmemEq
                            have hsimUpd := sim_update_slot_data hsim hk hf hty hlay hm haLive
                              haAddr haAlign haKind hbsLen hsz8' hdecBs
                            have hck : stR.locals.containsKey nm = true := by
                              unfold SpecMap.containsKey; rw [hr]; rfl
                            have hstyBne : (STy.ofTy tv.ty != STy.ofTy ty) = false := by
                              rw [htvTy]; exact bne_self_eq_false _
                            refine ⟨_, _, ?_, hsimUpd.inc_stmtIdx, hwp⟩
                            dsimp only [regStepStmt]
                            rw [hck]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              hty, hreg, Bind.bind, Option.bind, hstyBne]
      | _ => cases hwf

theorem regSafeExec_of_safeExec {pf : ParsedFn}
    (hpure : PureLocalScalarFn pf)
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop}
    {Amr : BasicMem X86_64 → Prop}
    {stM0 : FrameState X86_64} {stR0 : RegFrameState}
    (hsim0 : BasicSimReg pf stM0 stR0)
    (hSafe : SafeExec X86_64 (FnSpecEnv.empty X86_64) pf.fn Qmr Amr stM0) :
    RegSafeExec (FnSpecEnv.empty X86_64) pf.fn
      (fun v _ => ∃ m', Qmr v m') (fun _ => ∃ m', Amr m') stR0 := by
  let Qreg : Value BasicProv → BasicMem X86_64 → Prop := fun v _ => ∃ m', Qmr v m'
  let Areg : BasicMem X86_64 → Prop := fun _ => ∃ m', Amr m'
  let Inv : FrameState X86_64 → Prop := fun stM =>
    ∀ stR, BasicSimReg pf stM stR → RegSafeExec (FnSpecEnv.empty X86_64) pf.fn Qreg Areg stR
  refine hSafe Inv ?_ stR0 hsim0
  intro stM hstep stR hsim
  apply RegSafeExec.step_intro
  unfold step at hstep
  unfold regStep
  rw [← hsim.1, ← hsim.2.1]
  cases hblk : pf.fn.blocks.get stM.bb with
  | none => rw [hblk] at hstep; exact False.elim hstep
  | some blk =>
      rw [hblk] at hstep; dsimp only at hstep ⊢
      obtain ⟨bIdx, _, hgetBb⟩ := hpure.1.2.1 stM.bb blk hblk
      obtain ⟨hwfStmts, hwfTerm⟩ := hpure.1.2.2.1 (stM.bb, blk) (List.mem_of_getElem? hgetBb)
      cases hstmt : blk.statements[stM.stmtIdx]? with
      | some s =>
          rw [hstmt] at hstep; dsimp only at hstep ⊢
          have hwpStmt := ndWp_bind_inv hstep
          have hsWf : CoreStmtWf s = true := hwfStmts s (List.mem_of_getElem? hstmt)
          obtain ⟨stM', stR', hregStmt, hsim', hInv'⟩ :=
            stepStmt_sim hpure hsim hsWf hwpStmt
          rw [hregStmt]
          exact hInv' stR' hsim'
      | none =>
          rw [hstmt] at hstep; dsimp only at hstep ⊢
          cases ht : blk.terminator with
          | Goto target =>
              rw [ht] at hstep
              dsimp only [stepTerm] at hstep
              dsimp only [regStepTerm]
              exact hstep { stR with bb := target, stmtIdx := 0 }
                (hsim.set_pc target 0)
          | Unreachable =>
              rw [ht] at hstep
              dsimp only [stepTerm] at hstep
              exact False.elim hstep
          | Intrinsic intr args ret nextBb =>
              rw [ht] at hstep hwfTerm
              cases intr with
              | Abort =>
                  dsimp only [stepTerm] at hstep
                  dsimp only [regStepTerm]
                  exact ⟨stM.mem, hstep⟩
              | Assume =>
                  cases args with
                  | nil => cases hwfTerm
                  | cons cond rest =>
                      cases rest with
                      | cons _ _ => cases hwfTerm
                      | nil =>
                          cases nextBb with
                          | none => cases hwfTerm
                          | some nb =>
                              dsimp only [CoreTermWf] at hwfTerm
                              dsimp only [stepTerm] at hstep
                              cases hev : evalValue X86_64 pf.fn stM.locals stM.mem cond with
                              | none => rw [hev] at hstep; exact False.elim hstep
                              | some tv =>
                                  rw [hev] at hstep
                                  have hreg := evalValue_eq_regEvalVal hpure hsim hwfTerm hev
                                  rcases tv with ⟨cv, cty⟩
                                  cases cv with
                                  | Bool b =>
                                      cases cty with
                                      | Bool =>
                                          cases b with
                                          | false => exact False.elim hstep
                                          | true =>
                                              dsimp only [Bool.not_true, Bool.false_eq_true,
                                                ↓reduceIte] at hstep
                                              dsimp only [regStepTerm]
                                              rw [hreg]
                                              exact hstep { stR with bb := nb, stmtIdx := 0 }
                                                (hsim.set_pc nb 0)
                                      | _ => exact False.elim hstep
                                  | _ => exact False.elim hstep
          | Switch val cases fallback =>
              rw [ht] at hstep hwfTerm
              dsimp only [CoreTermWf] at hwfTerm
              dsimp only [stepTerm] at hstep
              cases hev : evalValue X86_64 pf.fn stM.locals stM.mem val with
              | none => rw [hev] at hstep; exact False.elim hstep
              | some tv =>
                  rw [hev] at hstep; dsimp only at hstep
                  have hreg := evalValue_eq_regEvalVal hpure hsim hwfTerm hev
                  rcases tv with ⟨dv, dty⟩
                  cases dv with
                  | Int i =>
                      obtain ⟨it, rfl⟩ := regEvalVal_int_ty hpure hsim 32 val hwfTerm hreg
                      dsimp only at hstep
                      dsimp only [regStepTerm]
                      rw [hreg]; dsimp only
                      have htargetEq : (cases.get i).getD fallback =
                          match cases.get i with | some bb => bb | none => fallback := by
                        cases cases.get i <;> rfl
                      rw [htargetEq]
                      exact hstep _ (hsim.set_pc _ 0)
                  | _ => exact False.elim hstep
          | Call _ _ _ _ _ => rw [ht] at hwfTerm; cases hwfTerm
          | Return =>
              rw [ht] at hstep
              dsimp only [stepTerm] at hstep
              cases hm : stM.locals.get pf.fn.ret with
              | none => rw [hm] at hstep; exact False.elim hstep
              | some retPtr =>
                  rw [hm] at hstep; dsimp only at hstep
                  rcases hsim.2.2.2.2.1 pf.fn.ret with ⟨hnone, _⟩ | ⟨optV, hr, hsl⟩
                  · rw [hm] at hnone; cases hnone
                  · obtain ⟨idx, _, retTy, sz, al, k, hk, _, hty, hlay, hm',
                      haLive, haAddr, _, _, haLen, hdec⟩ := hsl
                    rw [hm] at hm'
                    have hptr : retPtr = ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩ :=
                      Option.some.inj hm'
                    subst hptr
                    rw [hty] at hstep; dsimp only at hstep
                    obtain ⟨_, sz', al', hlay', hszPos', _, hal3', _⟩ :=
                      hpure.2.2.2.2 pf.fn.ret retTy hty
                    rw [hlay] at hlay'; injection hlay' with hEq; cases hEq
                    have halOk : al.isAligned (stM.mem.allocations[k]'hk).addr = true := by
                      rw [haAddr]; exact slotAddr_aligned 1 idx al hal3'
                    have hload := basicMem_load_at_slot hk hlay hszPos' haLive haLen halOk
                    rw [haAddr] at hload
                    dsimp only [ThinPointer.widen] at hstep
                    rw [hload, hdec] at hstep
                    cases optV with
                    | none => exact False.elim hstep
                    | some retVal =>
                        dsimp only at hstep
                        dsimp only [regStepTerm]
                        rw [hr]
                        have hwpFree := ndWp_bind_inv hstep
                        exact ndWp_lift_noAbort
                          (noAbort_freeAll pf.fn stM.locals.entries stM.mem) hwpFree

private theorem allocArgs_sim {pf : ParsedFn}
    {Q : SpecMap LocalName (ThinPointer BasicProv) × BasicMem X86_64 → Prop} {A : Prop}
    (hpure : PureLocalScalarFn pf) :
    ∀ (nms : List LocalName) (vs : List (Value BasicProv))
      (stM : FrameState X86_64) (stR : RegFrameState),
      nms.length = vs.length →
      nms.Nodup →
      (∀ x ∈ nms, stM.locals.get x = none) →
      BasicSimReg pf stM stR →
      NdResultM.wp Q A (initFrame.allocArgs X86_64 pf.fn stM.locals stM.mem nms vs) →
      ∃ locs1 mem1,
        Q (locs1, mem1) ∧
        BasicSimReg pf { stM with locals := locs1, mem := mem1 }
          { stR with locals :=
              (nms.zip vs).foldl (fun m (nm, v) => m.insertOnly nm (some v)) stR.locals }
  | [], [], stM, stR, _, _, _, hsim, hwp =>
      ⟨stM.locals, stM.mem, hwp, hsim⟩
  | [], _ :: _, _, _, hlen, _, _, _, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _, _, _, _ => by cases hlen
  | nm :: nms, v :: vs, stM, stR, hlen, hnodup, hfresh, hsim, hwp => by
      obtain ⟨hnmNotMem, hnodup'⟩ := List.nodup_cons.mp hnodup
      have hnoneM : stM.locals.get nm = none := hfresh nm (List.mem_cons_self ..)
      unfold initFrame.allocArgs at hwp
      cases hty : pf.fn.locals.get nm with
      | none => rw [hty] at hwp; exact False.elim hwp
      | some ty =>
          rw [hty] at hwp; dsimp only at hwp
          obtain ⟨_, sz, al, hlay, hszPos, hsz8, hal3, _, hround, _⟩ :=
            hpure.2.2.2.2 nm ty hty
          rw [hlay] at hwp; dsimp only at hwp
          have hwp1 := ndWp_bind_inv hwp
          obtain ⟨idx, s, k, ptr, m1, hk, hf, rfl, haLive, haAddr, haAlign, haKind, haLen,
            hwp2, hsim1⟩ := sim_alloc_local hpure hsim hnoneM hty hlay hwp1
          dsimp only [ThinPointer.widen] at hwp2
          cases hstore : memStoreVal X86_64 m1
              ⟨⟨⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩, none⟩, true⟩ ty v with
          | none => rw [hstore] at hwp2; exact False.elim hwp2
          | some m2 =>
              rw [hstore] at hwp2; dsimp only at hwp2
              have henc : ∃ bs, encodeVal X86_64 ty v = some bs := by
                unfold memStoreVal at hstore
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlay,
                  Bind.bind, Option.bind] at hstore
                cases he : encodeVal X86_64 ty v with
                | none => rw [he] at hstore; cases hstore
                | some bs => exact ⟨bs, rfl⟩
              obtain ⟨bs, hbs⟩ := henc
              obtain ⟨hbsLen, hdecBs⟩ := hround v bs hbs
              have halOk : al.isAligned (m1.allocations[k]'hk).addr = true := by
                rw [haAddr]; exact slotAddr_aligned 1 idx al hal3
              have hstSlot := basicMem_store_at_slot hk hlay hszPos hbs hbsLen
                haLive haLen halOk
              rw [haAddr] at hstSlot
              rw [hstSlot] at hstore
              injection hstore with hm2
              subst hm2
              have hsim2 := sim_update_slot_data hsim1 hk hf hty hlay
                (specMap_get_insertOnly_eq stM.locals nm _) haLive haAddr haAlign haKind
                hbsLen hsz8 hdecBs
              let newPtr : ThinPointer BasicProv :=
                ⟨slotAddr 1 idx, some (⟨Int.ofNat k⟩, ())⟩
              let newMem : BasicMem X86_64 :=
                ⟨m1.allocations.set k { (m1.allocations[k]'hk) with data := bs }⟩
              have hsim2' : BasicSimReg pf
                  { stM with locals := stM.locals.insertOnly nm newPtr, mem := newMem }
                  { stR with locals := stR.locals.insertOnly nm (some v) } := by
                refine BasicSimReg.congr_reg hsim2 rfl rfl
                  (localKeysSorted_insertOnly hsim.2.2.2.1 nm (some v)) ?_
                intro nm'
                by_cases h : nm' = nm
                · subst h; simp [specMap_get_insertOnly_eq]
                · simp [specMap_get_insertOnly_ne _ h]
              have hfresh' : ∀ x ∈ nms,
                  (stM.locals.insertOnly nm newPtr).get x = none := by
                intro x hx
                have hne : x ≠ nm := fun hEq => hnmNotMem (hEq ▸ hx)
                rw [specMap_get_insertOnly_ne _ hne]
                exact hfresh x (List.mem_cons_of_mem _ hx)
              exact allocArgs_sim hpure nms vs _ _ (Nat.succ.inj hlen) hnodup'
                hfresh' hsim2' hwp2

/-- Forward function-level simulation from `Step.lean` `FuncWp X86_64` to `RegFuncWp`. -/
theorem regFuncWp_of_funcWp {sym : Sym} {fn : Function} {pf : ParsedFn}
    (hparse : parseFn sym fn = some pf)
    (hpure : PureLocalScalarFn pf)
    {args : List (Value BasicProv)} {qArgs : Tup QVal (flatTysList pf.argSTys)}
    {Qmr : Value BasicProv → BasicMem X86_64 → Prop}
    {Amr : BasicMem X86_64 → Prop}
    (hArgsRel : ValsRel pf.argSTys args qArgs)
    (hFuncWp : FuncWp X86_64 (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new Qmr Amr) :
    RegFuncWp (FnSpecEnv.empty X86_64) pf.fn args BasicMemory.new
      (fun v _ => ∃ m', Qmr v m') (fun _ => ∃ m', Amr m') := by
  have hargsLen : pf.fn.args.length = args.length := by
    have hp := (parseFn_props hparse).2.1
    have hv := valsRel_length hArgsRel
    unfold ParsedFn.argSTys at hv
    rw [List.length_map] at hv
    exact hp.trans hv
  unfold FuncWp initFrame at hFuncWp
  cases hretTy : pf.fn.locals.get pf.fn.ret with
  | none => rw [hretTy] at hFuncWp; exact False.elim hFuncWp
  | some retTy =>
      rw [hretTy] at hFuncWp; dsimp only at hFuncWp
      obtain ⟨_, retSz, retAl, hretLay, _⟩ := hpure.2.2.2.2 pf.fn.ret retTy hretTy
      rw [hretLay] at hFuncWp; dsimp only at hFuncWp
      let stEmptyM : FrameState X86_64 := ⟨pf.fn.start, 0, SpecMap.empty, BasicMemory.new⟩
      let stEmptyR : RegFrameState := ⟨pf.fn.start, 0, SpecMap.empty, BasicMemory.new⟩
      have hsimEmpty : BasicSimReg pf stEmptyM stEmptyR :=
        ⟨rfl, rfl, localKeysSorted_empty, localKeysSorted_empty,
          fun _ => Or.inl ⟨rfl, rfl⟩, fun _ hk => nomatch hk⟩
      have hwpRet := ndWp_bind_inv hFuncWp
      obtain ⟨_, _, _, retPtr, mem0, _, _, _, _, _, _, _, _, hwpArgs0, hsimRet⟩ :=
        sim_alloc_local hpure hsimEmpty rfl hretTy hretLay hwpRet
      have hwpArgs := ndWp_bind_inv hwpArgs0
      have hfreshArgs : ∀ x ∈ pf.fn.args,
          (SpecMap.empty.insertOnly pf.fn.ret retPtr).get x = none := by
        intro x hx
        have hne : x ≠ pf.fn.ret := fun hEq => hpure.2.2.2.1 (hEq ▸ hx)
        exact specMap_get_insertOnly_ne SpecMap.empty hne retPtr
      obtain ⟨locs1, mem1, hSafe, hsimInit⟩ :=
        allocArgs_sim hpure pf.fn.args args _ _ hargsLen hpure.2.2.1 hfreshArgs hsimRet hwpArgs
      exact regSafeExec_of_safeExec hpure hsimInit hSafe

end

end LeanQbe.T.Frontend.MiniRustSpec
