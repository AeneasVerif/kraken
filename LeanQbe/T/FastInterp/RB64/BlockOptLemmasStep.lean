/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.BlockOptCheck
public import LeanQbe.T.FastInterp.RB64.ProgPassSim
public import LeanQbe.T.FastInterp.RB64.BlockOptLemmasSym

/-!
# Symbolic Step & Block-Runner Soundness (`RB64.BlockOptLemmasStep`)

Connects `RB64.step` / `RB64.runSteps` to the symbolic block evaluator in `RB64.BlockOptCheck`:
* `SymMatch`: invariant relating concrete `(frame, mem)` and event traces `(loads, divs, pures)`
  to `SymState`.
* `stepSym_spec`: unified forward + backward + trap soundness for every non-control instruction
  across all 4 families (`core | opt | amode | fbr`) via 6 compact combinator helpers.
* `stepSymBranch_spec`: unified soundness for all 15 conditional branch instructions (including
  `jvgt`/`jvge` memory loads and `incjlt` slot increments).
* `rebaseSlice0` target-rebasing bridges, `runSymSrcAux_sound`, `runSymDstAux_sound`, and
  `chaseToSync_sound`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T.FastInterp

/-! ## 1. Concrete-to-Symbolic State Matching Invariant (`SymMatch`) -/

/-- Concrete state `(f, m)` matches symbolic state `st` relative to initial block state `(f0, m0)`
and concrete event trace `(loads, divs, pures)`. -/
structure SymMatch (f0 : List UInt64) (sp roBase : UInt64) (m0 : Mem 64) (st : SymState)
    (f : List UInt64) (m : Mem 64) (loads divs pures : Array UInt64) : Prop where
  env_size : st.env.size = f.length
  loads_size : loads.size = st.numLoads
  divs_size : divs.size = st.numDivs
  pures_size : pures.size = st.numPures
  replay_ok :
    replayEvents f0 sp roBase m0 #[] #[] #[] st.events.toList = some (m, loads, divs, pures)
  slot_eq : ∀ v, v < f.length →
    f.getD v 0 = evalSym f0 sp loads divs pures (st.env.getD v (.imm 0))
  ids_ok : ∀ v, v < st.env.size →
    (st.env.getD v (.imm 0)).idsOk st.numLoads st.numDivs st.numPures

theorem SymMatch.frameGet_eq {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64} {st : SymState}
    {f : List UInt64} {m : Mem 64} {l d p : Array UInt64}
    (hm : SymMatch f0 sp roBase m0 st f m l d p) {r : Slot} (hr : r.toNat < f.length) :
    AVM.frameGet f r = evalSym f0 sp l d p (st.get r) :=
  hm.slot_eq r.toNat hr

theorem SymMatch.get_idsOk {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64} {st : SymState}
    {f : List UInt64} {m : Mem 64} {l d p : Array UInt64}
    (hm : SymMatch f0 sp roBase m0 st f m l d p) {r : Slot} (hr : r.toNat < f.length) :
    (st.get r).idsOk st.numLoads st.numDivs st.numPures :=
  hm.ids_ok r.toNat (hm.env_size ▸ hr)

theorem SymMatch.init {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    (hlt : f0.length < 2 ^ 16) :
    SymMatch f0 sp roBase m0 (SymState.init f0.length) f0 m0 #[] #[] #[] where
  env_size := by simp [SymState.init]
  loads_size := rfl
  divs_size := rfl
  pures_size := rfl
  replay_ok := rfl
  slot_eq := by
    intro v hv
    have hv16 : (UInt16.ofNat v).toNat = v := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hv hlt)]
    have hget : (SymState.init f0.length).env.getD v (.imm 0) = .slot (UInt16.ofNat v) := by
      unfold SymState.init
      have hsz : (Array.ofFn (n := f0.length) fun i => SymVal.slot (UInt16.ofNat i.1)).size =
          f0.length := Array.size_ofFn
      simp only [Array.getD, hsz, hv, ↓reduceDIte]
      exact Array.getElem_ofFn (h := by rw [hsz]; exact hv)
    rw [hget, evalSym, AVM.frameGet, hv16]
  ids_ok := by
    intro v hv
    have hv' : v < f0.length := by simpa [SymState.init] using hv
    have hget : (SymState.init f0.length).env.getD v (.imm 0) = .slot (UInt16.ofNat v) := by
      unfold SymState.init
      have hsz : (Array.ofFn (n := f0.length) fun i => SymVal.slot (UInt16.ofNat i.1)).size =
          f0.length := Array.size_ofFn
      simp only [Array.getD, hsz, hv', ↓reduceDIte]
      exact Array.getElem_ofFn (h := by rw [hsz]; exact hv')
    rw [hget]; trivial

/-! ## 2. Six Single-Step Combinator Helpers for `SymMatch` -/

private theorem array_setIfInBounds_getD_self {α : Type} (a : Array α) (i : Nat) (x d : α)
    (hi : i < a.size) : (a.setIfInBounds i x).getD i d = x := by
  have hsz : (a.setIfInBounds i x).size = a.size := Array.size_setIfInBounds
  simp only [Array.getD, hsz, hi, ↓reduceDIte]
  exact Array.getElem_setIfInBounds_self (by rw [hsz]; exact hi)

private theorem array_setIfInBounds_getD_ne {α : Type} (a : Array α) (i j : Nat) (x d : α)
    (hne : i ≠ j) : (a.setIfInBounds i x).getD j d = a.getD j d := by
  have hsz : (a.setIfInBounds i x).size = a.size := Array.size_setIfInBounds
  by_cases hj : j < a.size
  · simp only [Array.getD, hsz, hj, ↓reduceDIte]
    exact Array.getElem_setIfInBounds_ne hj hne
  · simp only [Array.getD, hsz, hj, ↓reduceDIte]

private theorem array_getD_push_self {α : Type} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  have hlt : a.size < (a.push x).size := by simp
  simp only [Array.getD, hlt, ↓reduceDIte]
  exact Array.getElem_push_eq

private theorem replayEvents_push {f0 : List UInt64} {sp roBase : UInt64} {m0 m : Mem 64}
    {evs : Array SymEvent} {ev : SymEvent} {l d p : Array UInt64}
    (hrep : replayEvents f0 sp roBase m0 #[] #[] #[] evs.toList = some (m, l, d, p)) :
    replayEvents f0 sp roBase m0 #[] #[] #[] (evs.push ev).toList =
      replayOneEvent f0 sp roBase m l d p ev := by
  rw [Array.toList_push, replayEvents_append, hrep]
  simp only [replayEvents]
  cases replayOneEvent f0 sp roBase m l d p ev <;> rfl

private theorem memLoad_mask_idem {m : Mem 64} {bytes : Nat} {addr mask v : UInt64}
    (h : AVM.memLoad m bytes false addr mask = some v) : v &&& mask = v := by
  unfold AVM.memLoad at h
  cases hli : m.loadInt addr.toBitVec bytes with
  | none => simp [hli] at h
  | some i =>
    simp only [hli, Option.bind_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    apply UInt64.eq_of_toBitVec_eq
    simp [BitVec.and_assoc]

private theorem stepSym_set1_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {dst : Slot} {e : SymVal} {v : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (hv : v = evalSym f0 sp l d p e)
    (hids : e.idsOk st.numLoads st.numDivs st.numPures) :
    SymMatch f0 sp roBase m0 (st.set1 dst e) (AVM.frameSet s.frame dst v) s.mem l d p where
  env_size := by simp [SymState.set1, hm.env_size, frameSet_length]
  loads_size := hm.loads_size
  divs_size := hm.divs_size
  pures_size := hm.pures_size
  replay_ok := hm.replay_ok
  slot_eq := by
    intro r hr
    rw [frameSet_length] at hr
    by_cases heq : dst.toNat = r
    · subst heq
      dsimp only [AVM.frameSet, SymState.set1]
      rw [list_getD_set_self s.frame v 0 hdst,
          array_setIfInBounds_getD_self st.env dst.toNat e (.imm 0) (hm.env_size ▸ hdst), hv]
    · dsimp only [AVM.frameSet, SymState.set1]
      rw [list_getD_set_ne s.frame v 0 heq,
          array_setIfInBounds_getD_ne st.env dst.toNat r e (.imm 0) heq]
      exact hm.slot_eq r hr
  ids_ok := by
    intro r hr
    dsimp only [SymState.set1] at hr ⊢
    rw [Array.size_setIfInBounds] at hr
    by_cases heq : dst.toNat = r
    · subst heq
      rw [array_setIfInBounds_getD_self st.env dst.toNat e (.imm 0) (hm.env_size ▸ hdst)]
      exact hids
    · rw [array_setIfInBounds_getD_ne st.env dst.toNat r e (.imm 0) heq]
      exact hm.ids_ok r hr

private theorem stepSym_load_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {bytes : Nat} {dst : Slot}
    {addrE : SymVal} {addr : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (haddr : addr = evalSym f0 sp l d p addrE) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.doLoad bytes dst addrE).events.toList with
    | none =>
      (match AVM.memLoad s.mem bytes false addr (bytesMask bytes) with
       | none => AVM.StepResult.trap
       | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }) = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        (match AVM.memLoad s.mem bytes false addr (bytesMask bytes) with
         | none => AVM.StepResult.trap
         | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }) =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.doLoad bytes dst addrE) f1 m1 l1 d1 p1 := by
  dsimp only [SymState.doLoad]
  rw [replayEvents_push hm.replay_ok]
  dsimp only [replayOneEvent]
  rw [← haddr]
  cases hld : AVM.memLoad s.mem bytes false addr (bytesMask bytes) with
  | none => rfl
  | some v =>
    refine ⟨AVM.frameSet s.frame dst v, rfl, ?_⟩
    have hvmask : v &&& bytesMask bytes = v := memLoad_mask_idem hld
    refine {
      env_size := by simp [hm.env_size, frameSet_length]
      loads_size := by simp [hm.loads_size]
      divs_size := hm.divs_size
      pures_size := hm.pures_size
      replay_ok := by
        rw [replayEvents_push hm.replay_ok]; dsimp only [replayOneEvent]; rw [← haddr, hld]
      slot_eq := ?_
      ids_ok := ?_
    }
    · intro r hr
      rw [frameSet_length] at hr
      dsimp only [AVM.frameSet]
      by_cases heq : dst.toNat = r
      · subst heq
        rw [list_getD_set_self s.frame v 0 hdst,
            array_setIfInBounds_getD_self st.env dst.toNat _ (.imm 0) (hm.env_size ▸ hdst),
            evalSym, ← hm.loads_size, array_getD_push_self, hvmask]
      · rw [list_getD_set_ne s.frame v 0 heq,
            array_setIfInBounds_getD_ne st.env dst.toNat r _ (.imm 0) heq,
            evalSym_push_load (by
              rw [hm.loads_size, hm.divs_size, hm.pures_size]
              exact hm.ids_ok r (hm.env_size ▸ hr))]
        exact hm.slot_eq r hr
    · intro r hr
      rw [Array.size_setIfInBounds] at hr
      by_cases heq : dst.toNat = r
      · subst heq
        rw [array_setIfInBounds_getD_self st.env dst.toNat _ (.imm 0) (hm.env_size ▸ hdst)]
        exact Nat.lt_succ_self _
      · rw [array_setIfInBounds_getD_ne st.env dst.toNat r _ (.imm 0) heq]
        exact SymVal.idsOk_mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) _ (hm.ids_ok r hr)

private theorem stepSym_store_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {bytes : Nat}
    {addrE valE : SymVal} {addr val : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (haddr : addr = evalSym f0 sp l d p addrE)
    (hval : val = evalSym f0 sp l d p valE) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.doStore bytes addrE valE).events.toList with
    | none =>
      (match AVM.memStore s.mem bytes addr val with
       | none => AVM.StepResult.trap
       | some m' => .next { s with pc := s.pc + 1, mem := m' }) = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        (match AVM.memStore s.mem bytes addr val with
         | none => AVM.StepResult.trap
         | some m' => .next { s with pc := s.pc + 1, mem := m' }) =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.doStore bytes addrE valE) f1 m1 l1 d1 p1 := by
  dsimp only [SymState.doStore]
  rw [replayEvents_push hm.replay_ok]
  dsimp only [replayOneEvent]
  rw [← haddr, memStore_storeValNorm, ← hval]
  cases hst : AVM.memStore s.mem bytes addr val with
  | none => rfl
  | some m' =>
    refine ⟨s.frame, rfl, ?_⟩
    exact {
      env_size := hm.env_size
      loads_size := hm.loads_size
      divs_size := hm.divs_size
      pures_size := hm.pures_size
      replay_ok := by
        rw [replayEvents_push hm.replay_ok]; dsimp only [replayOneEvent]
        rw [← haddr, memStore_storeValNorm, ← hval, hst]
      slot_eq := hm.slot_eq
      ids_ok := hm.ids_ok
    }

private theorem stepSym_div_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {kind : DivKind} {dst : Slot}
    {aE bE : SymVal} {va vb : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (hva : va = evalSym f0 sp l d p aE) (hvb : vb = evalSym f0 sp l d p bE) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.doDiv kind dst aE bE).events.toList with
    | none =>
      (match evalDivKind kind va vb with
       | none => AVM.StepResult.trap
       | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }) = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        (match evalDivKind kind va vb with
         | none => AVM.StepResult.trap
         | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }) =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.doDiv kind dst aE bE) f1 m1 l1 d1 p1 := by
  dsimp only [SymState.doDiv]
  rw [replayEvents_push hm.replay_ok]
  dsimp only [replayOneEvent]
  rw [← hva, ← hvb]
  cases hdv : evalDivKind kind va vb with
  | none => rfl
  | some v =>
    refine ⟨AVM.frameSet s.frame dst v, rfl, ?_⟩
    refine {
      env_size := by simp [hm.env_size, frameSet_length]
      loads_size := hm.loads_size
      divs_size := by simp [hm.divs_size]
      pures_size := hm.pures_size
      replay_ok := by
        rw [replayEvents_push hm.replay_ok]; dsimp only [replayOneEvent]
        rw [← hva, ← hvb, hdv]
      slot_eq := ?_
      ids_ok := ?_
    }
    · intro r hr
      rw [frameSet_length] at hr
      dsimp only [AVM.frameSet]
      by_cases heq : dst.toNat = r
      · subst heq
        rw [list_getD_set_self s.frame v 0 hdst,
            array_setIfInBounds_getD_self st.env dst.toNat _ (.imm 0) (hm.env_size ▸ hdst),
            evalSym, ← hm.divs_size, array_getD_push_self]
      · rw [list_getD_set_ne s.frame v 0 heq,
            array_setIfInBounds_getD_ne st.env dst.toNat r _ (.imm 0) heq,
            evalSym_push_div (by
              rw [hm.loads_size, hm.divs_size, hm.pures_size]
              exact hm.ids_ok r (hm.env_size ▸ hr))]
        exact hm.slot_eq r hr
    · intro r hr
      rw [Array.size_setIfInBounds] at hr
      by_cases heq : dst.toNat = r
      · subst heq
        rw [array_setIfInBounds_getD_self st.env dst.toNat _ (.imm 0) (hm.env_size ▸ hdst)]
        exact Nat.lt_succ_self _
      · rw [array_setIfInBounds_getD_ne st.env dst.toNat r _ (.imm 0) heq]
        exact SymVal.idsOk_mono (Nat.le_refl _) (Nat.le_succ _) (Nat.le_refl _) _ (hm.ids_ok r hr)

private theorem stepSym_pure1W_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {bytes : Nat} {dst : Slot}
    {ev : SymEvent} {v : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (hev : replayOneEvent f0 sp roBase s.mem l d p ev = some (s.mem, l, d, p.push v))
    (hvmask : v &&& bytesMask bytes = v) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.doPure1W bytes dst ev).events.toList with
    | none =>
      AVM.StepResult.next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v } = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        AVM.StepResult.next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v } =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.doPure1W bytes dst ev) f1 m1 l1 d1 p1 := by
  dsimp only [SymState.doPure1W]
  rw [replayEvents_push hm.replay_ok, hev]
  refine ⟨AVM.frameSet s.frame dst v, rfl, ?_⟩
  refine {
    env_size := by simp [hm.env_size, frameSet_length]
    loads_size := hm.loads_size
    divs_size := hm.divs_size
    pures_size := by simp [hm.pures_size]
    replay_ok := by rw [replayEvents_push hm.replay_ok, hev]
    slot_eq := ?_
    ids_ok := ?_
  }
  · intro r hr
    rw [frameSet_length] at hr
    dsimp only [AVM.frameSet]
    by_cases heq : dst.toNat = r
    · subst heq
      rw [list_getD_set_self s.frame v 0 hdst,
          array_setIfInBounds_getD_self st.env dst.toNat _ (.imm 0) (hm.env_size ▸ hdst),
          evalSym, ← hm.pures_size, array_getD_push_self, hvmask]
    · rw [list_getD_set_ne s.frame v 0 heq,
          array_setIfInBounds_getD_ne st.env dst.toNat r _ (.imm 0) heq,
          evalSym_push_pure (by
            rw [hm.loads_size, hm.divs_size, hm.pures_size]
            exact hm.ids_ok r (hm.env_size ▸ hr))]
      exact hm.slot_eq r hr
  · intro r hr
    rw [Array.size_setIfInBounds] at hr
    by_cases heq : dst.toNat = r
    · subst heq
      rw [array_setIfInBounds_getD_self st.env dst.toNat _ (.imm 0) (hm.env_size ▸ hdst)]
      exact Nat.lt_succ_self _
    · rw [array_setIfInBounds_getD_ne st.env dst.toNat r _ (.imm 0) heq]
      exact SymVal.idsOk_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_succ _) _ (hm.ids_ok r hr)

private theorem stepSym_pure1_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {dst : Slot}
    {ev : SymEvent} {v : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (hev : replayOneEvent f0 sp roBase s.mem l d p ev = some (s.mem, l, d, p.push v)) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.doPure1 dst ev).events.toList with
    | none =>
      AVM.StepResult.next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v } = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        AVM.StepResult.next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v } =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.doPure1 dst ev) f1 m1 l1 d1 p1 :=
  stepSym_pure1W_ok (bytes := 8) hm hdst hev (sym_u64_and_mask64 v)

private theorem stepSym_pure2_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {d0 d1 : Slot}
    {ev : SymEvent} {v0 v1 : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hd0 : d0.toNat < s.frame.length) (hd1 : d1.toNat < s.frame.length)
    (hev : replayOneEvent f0 sp roBase s.mem l d p ev = some (s.mem, l, d, (p.push v0).push v1)) :
    let f' := AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.doPure2 d0 d1 ev).events.toList with
    | none => AVM.StepResult.next { s with pc := s.pc + 1, frame := f' } = .trap
    | some (m1, l1, d1', p1) =>
      ∃ f1,
        AVM.StepResult.next { s with pc := s.pc + 1, frame := f' } =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.doPure2 d0 d1 ev) f1 m1 l1 d1' p1 := by
  dsimp only [SymState.doPure2]
  rw [replayEvents_push hm.replay_ok, hev]
  refine ⟨AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1, rfl, ?_⟩
  have hlen1 : (AVM.frameSet s.frame d0 v0).length = s.frame.length := frameSet_length ..
  have hlen2 : (AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1).length = s.frame.length := by
    rw [frameSet_length, hlen1]
  have hsz1 : (st.env.setIfInBounds d0.toNat (.pureRes st.numPures 8)).size = st.env.size :=
    Array.size_setIfInBounds
  refine {
    env_size := by simp [hlen2, hm.env_size]
    loads_size := hm.loads_size
    divs_size := hm.divs_size
    pures_size := by simp [hm.pures_size]
    replay_ok := by rw [replayEvents_push hm.replay_ok, hev]
    slot_eq := ?_
    ids_ok := ?_
  }
  · intro r hr
    rw [hlen2] at hr
    dsimp only [AVM.frameSet]
    by_cases h1 : d1.toNat = r
    · subst h1
      rw [list_getD_set_self _ v1 0 (hlen1 ▸ hd1),
          array_setIfInBounds_getD_self _ d1.toNat _ (SymVal.imm 0)
            (by rw [hsz1, hm.env_size]; exact hd1),
          evalSym, ← hm.pures_size]
      have hidx : (p.push v0).size = p.size + 1 := Array.size_push ..
      rw [← hidx, array_getD_push_self]
      exact (sym_u64_and_mask64 v1).symm
    · rw [list_getD_set_ne _ v1 0 h1,
          array_setIfInBounds_getD_ne _ d1.toNat r _ (SymVal.imm 0) h1]
      by_cases h0 : d0.toNat = r
      · subst h0
        rw [list_getD_set_self s.frame v0 0 hd0,
            array_setIfInBounds_getD_self st.env d0.toNat _ (SymVal.imm 0) (hm.env_size ▸ hd0),
            evalSym, ← hm.pures_size]
        have hlt : p.size < (p.push v0).size := by simp
        have hget : ((p.push v0).push v1).getD p.size 0 = (p.push v0).getD p.size 0 := by
          have hlt2 : p.size < ((p.push v0).push v1).size := by simp; omega
          simp only [Array.getD, hlt, hlt2, ↓reduceDIte]
          exact Array.getElem_push_lt hlt
        rw [hget, array_getD_push_self]
        exact (sym_u64_and_mask64 v0).symm
      · rw [list_getD_set_ne s.frame v0 0 h0,
            array_setIfInBounds_getD_ne st.env d0.toNat r _ (SymVal.imm 0) h0,
            evalSym_push_pure2 (by
              rw [hm.loads_size, hm.divs_size, hm.pures_size]
              exact hm.ids_ok r (hm.env_size ▸ hr))]
        exact hm.slot_eq r hr
  · intro r hr
    dsimp only at hr ⊢
    rw [Array.size_setIfInBounds, hsz1] at hr
    by_cases h1 : d1.toNat = r
    · subst h1
      rw [array_setIfInBounds_getD_self _ d1.toNat _ (SymVal.imm 0)
        (by rw [hsz1, hm.env_size]; exact hd1)]
      exact Nat.lt_succ_self _
    · rw [array_setIfInBounds_getD_ne _ d1.toNat r _ (SymVal.imm 0) h1]
      by_cases h0 : d0.toNat = r
      · subst h0
        rw [array_setIfInBounds_getD_self st.env d0.toNat _ (SymVal.imm 0) (hm.env_size ▸ hd0)]
        dsimp only [SymVal.idsOk]; omega
      · rw [array_setIfInBounds_getD_ne st.env d0.toNat r _ (SymVal.imm 0) h0]
        exact SymVal.idsOk_mono (Nat.le_refl _) (Nat.le_refl _) (by omega) _ (hm.ids_ok r hr)

private theorem u64_and_mask32_idem (x : UInt64) :
    (x &&& mask32) &&& 0xffffffff = x &&& mask32 := by
  dsimp only [mask32]; rw [u64_and_assoc]; rfl

private theorem evalSrazw_and_mask32 (a b : UInt64) :
    evalSrazw a b &&& 0xffffffff = evalSrazw a b :=
  u64_and_mask32_idem _

private theorem srli_bytesMask_idem (x : UInt64) (amt : UInt8) :
    (x >>> (amt &&& 63).toUInt64) &&& bytesMask (srliWidthBytes amt) =
      x >>> (amt &&& 63).toUInt64 := by
  let sh := amt &&& 63
  have hsh_lt : sh.toNat < 64 := by
    rw [UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hx_lt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hshr_n : (x >>> sh.toUInt64).toNat = x.toNat / 2 ^ sh.toNat := by
    change (x.toBitVec >>> (sh.toUInt64.toBitVec % 64).toNat).toNat = x.toNat / 2 ^ sh.toNat
    have hmod : (sh.toUInt64.toBitVec % 64).toNat = sh.toNat := by
      rw [BitVec.toNat_umod]
      change sh.toNat % 64 = sh.toNat
      exact Nat.mod_eq_of_lt hsh_lt
    rw [BitVec.toNat_ushiftRight, hmod, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]
  have mask_of_lt : ∀ (k : Nat) (m : UInt64), m.toNat = 2 ^ k - 1 →
      x.toNat / 2 ^ sh.toNat < 2 ^ k → (x >>> sh.toUInt64) &&& m = x >>> sh.toUInt64 := by
    intro k m hm hltK
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toBitVec_and, BitVec.toNat_and, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
        hm, Nat.and_two_pow_sub_one_eq_mod, hshr_n, Nat.mod_eq_of_lt hltK]
  unfold srliWidthBytes
  change (x >>> sh.toUInt64) &&&
      bytesMask (if 56 ≤ sh then 1 else if 48 ≤ sh then 2 else if 32 ≤ sh then 4 else 8) =
    x >>> sh.toUInt64
  by_cases h56 : 56 ≤ sh
  · simp only [h56, ↓reduceIte]
    have h56n : 56 ≤ sh.toNat := h56
    have hd : x.toNat / 2 ^ sh.toNat < 2 ^ 8 := by
      have hle : 2 ^ 56 ≤ 2 ^ sh.toNat := Nat.pow_le_pow_right (by decide) h56n
      have h1 : x.toNat / 2 ^ sh.toNat ≤ x.toNat / 2 ^ 56 := Nat.div_le_div_left hle (by decide)
      omega
    exact mask_of_lt 8 0xff (by decide) hd
  · simp only [h56, ↓reduceIte]
    by_cases h48 : 48 ≤ sh
    · simp only [h48, ↓reduceIte]
      have h48n : 48 ≤ sh.toNat := h48
      have hd : x.toNat / 2 ^ sh.toNat < 2 ^ 16 := by
        have hle : 2 ^ 48 ≤ 2 ^ sh.toNat := Nat.pow_le_pow_right (by decide) h48n
        have h1 : x.toNat / 2 ^ sh.toNat ≤ x.toNat / 2 ^ 48 := Nat.div_le_div_left hle (by decide)
        omega
      exact mask_of_lt 16 0xffff (by decide) hd
    · simp only [h48, ↓reduceIte]
      by_cases h32 : 32 ≤ sh
      · simp only [h32, ↓reduceIte]
        have h32n : 32 ≤ sh.toNat := h32
        have hd : x.toNat / 2 ^ sh.toNat < 2 ^ 32 := by
          have hle : 2 ^ 32 ≤ 2 ^ sh.toNat := Nat.pow_le_pow_right (by decide) h32n
          have h1 : x.toNat / 2 ^ sh.toNat ≤ x.toNat / 2 ^ 32 :=
            Nat.div_le_div_left hle (by decide)
          omega
        exact mask_of_lt 32 0xffffffff (by decide) hd
      · simp only [h32, ↓reduceIte]
        exact sym_u64_and_mask64 _

private theorem stepSym_pure1_then_andI32_ok {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {dst : Slot} {ev : SymEvent}
    {v : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (hev : replayOneEvent f0 sp roBase s.mem l d p ev = some (s.mem, l, d, p.push v)) :
    let st1 := st.doPure1 dst ev
    let st2 := st1.set1 dst (mkAndI (st1.get dst) 0xffffffff)
    match replayEvents f0 sp roBase m0 #[] #[] #[] st2.events.toList with
    | none =>
      AVM.StepResult.next
        { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst (v &&& mask32) } = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        AVM.StepResult.next
          { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst (v &&& mask32) } =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 st2 f1 m1 l1 d1 p1 := by
  intro st1 st2
  have h1 := stepSym_pure1_ok hm hdst hev
  have hevEq : st2.events = st1.events := rfl
  rw [hevEq]
  cases hrep1 : replayEvents f0 sp roBase m0 #[] #[] #[] st1.events.toList with
  | none => rw [hrep1] at h1; cases h1
  | some tup =>
    rcases tup with ⟨m1, l1, d1, p1⟩
    rw [hrep1] at h1
    rcases h1 with ⟨f1, hnext, hm1⟩
    have hf1 : f1 = AVM.frameSet s.frame dst v := by
      injection hnext with hsEq
      exact (congrArg AVM.State.frame hsEq).symm
    subst hf1
    have hdst1 : dst.toNat < (AVM.frameSet s.frame dst v).length := by
      rw [frameSet_length]; exact hdst
    have hv2 : v &&& mask32 = evalSym f0 sp l1 d1 p1 (mkAndI (st1.get dst) 0xffffffff) := by
      rw [evalSym_mkAndI, ← hm1.frameGet_eq hdst1, frameGet_frameSet_self s.frame dst v hdst]
      rfl
    have hm2 := stepSym_set1_ok (s := { s with frame := AVM.frameSet s.frame dst v, mem := m1 })
      hm1 hdst1 hv2 (idsOk_mkAndI 0xffffffff (hm1.get_idsOk hdst1))
    have hset2 : AVM.frameSet (AVM.frameSet s.frame dst v) dst (v &&& mask32) =
        AVM.frameSet s.frame dst (v &&& mask32) := by
      dsimp only [AVM.frameSet]; exact List.set_set v
    have hmEq : m1 = s.mem := by
      injection hnext with hsEq; exact (congrArg AVM.State.mem hsEq).symm
    subst hmEq
    rw [hset2] at hm2
    exact ⟨AVM.frameSet s.frame dst (v &&& mask32), rfl, hm2⟩

private theorem stepSym_set1_wrap {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {st : SymState} {s : AVM.State} {l d p : Array UInt64} {dst : Slot} {e : SymVal} {v : UInt64}
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p)
    (hdst : dst.toNat < s.frame.length)
    (hv : v = evalSym f0 sp l d p e)
    (hids : e.idsOk st.numLoads st.numDivs st.numPures) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (st.set1 dst e).events.toList with
    | none =>
      AVM.StepResult.next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v } = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        AVM.StepResult.next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v } =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (st.set1 dst e) f1 m1 l1 d1 p1 := by
  have hm' := stepSym_set1_ok hm hdst hv hids
  dsimp only [SymState.set1]
  rw [hm.replay_ok]
  exact ⟨AVM.frameSet s.frame dst v, rfl, hm'⟩

private theorem stepSymCore_spec {fns : Array FnInfo} {fn : FnInfo} {ins : CoreOp}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {st st' : SymState} {f0 : List UInt64} {m0 : Mem 64} {s : AVM.State} {l d p : Array UInt64}
    (hstep : stepSymCore ins st = some st') (hwf : ins.wf fns fn = true)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] st'.events.toList with
    | none => execCore fns ins s callTables sp roBase = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1, execCore fns ins s callTables sp roBase =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 st' f1 m1 l1 d1 p1 := by
  cases ins with
  | jmp _ | beqz _ _ | bnez _ _ | beq _ _ _ | bne _ _ _
  | bltu _ _ _ | bgeu _ _ _ | bcall _ _ _ | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _
  | bret _ | trap =>
    cases hstep
  | add dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1.1) ?_
      (idsOk_mkAdd (hm.get_idsOk (hlen ▸ hwf.1.2)) (hm.get_idsOk (hlen ▸ hwf.2)))
    dsimp only; rw [evalSym_mkAdd, hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | sub dst a b | and dst a b | or dst a b | xor dst a b
  | sll dst a b | srl dst a b | sra dst a b | mul dst a b | rol dst a b | ror dst a b
  | srlzw dst a b
  | udivz dst a b | sdivz dst a b _ =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1.1) ?_
    dsimp only [replayOneEvent, evalBinOp]
    simp only [hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | subzw dst a b | sllzw dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1W_ok (bytes := 4) hm (hlen ▸ hwf.1.1) ?_ (u64_and_mask32_idem _)
    dsimp only [replayOneEvent, evalBinOp]
    simp only [hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | srazw dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1W_ok (bytes := 4) hm (hlen ▸ hwf.1.1) ?_ (evalSrazw_and_mask32 _ _)
    dsimp only [replayOneEvent, evalBinOp]
    simp only [hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | mulzw dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_then_andI32_ok hm (hlen ▸ hwf.1.1) ?_
    dsimp only [replayOneEvent, evalBinOp]
    simp only [hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | addzw dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1.1) ?_
      ⟨hm.get_idsOk (hlen ▸ hwf.1.2), hm.get_idsOk (hlen ▸ hwf.2)⟩
    simp only [evalSym, hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | addi dst a imm =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1) ?_
      (idsOk_mkAdd (hm.get_idsOk (hlen ▸ hwf.2)) trivial)
    dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)]
  | andi dst a imm =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1) ?_
      (idsOk_mkAndI imm (hm.get_idsOk (hlen ▸ hwf.2)))
    dsimp only; rw [evalSym_mkAndI, hm.frameGet_eq (hlen ▸ hwf.2)]
  | ori dst a imm =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [stepSymCore] at hstep
    by_cases hz : (imm == 0) = true
    · have hz' : imm = 0 := beq_iff_eq.mp hz
      simp only [hz, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      refine stepSym_set1_wrap hm (hlen ▸ hwf.1) ?_ (hm.get_idsOk (hlen ▸ hwf.2))
      rw [hz', ← hm.frameGet_eq (hlen ▸ hwf.2)]
      apply UInt64.eq_of_toBitVec_eq; simp
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      refine stepSym_pure1_ok hm (hlen ▸ hwf.1) ?_
      dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
  | xori dst a imm =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [stepSymCore] at hstep
    by_cases hz : (imm == 0) = true
    · have hz' : imm = 0 := beq_iff_eq.mp hz
      simp only [hz, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
      refine stepSym_set1_wrap hm (hlen ▸ hwf.1) ?_ (hm.get_idsOk (hlen ▸ hwf.2))
      rw [hz', ← hm.frameGet_eq (hlen ▸ hwf.2)]
      apply UInt64.eq_of_toBitVec_eq; simp
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hm64 : (imm == 0xffffffffffffffff) = true
      · have hm64' : imm = 0xffffffffffffffff := beq_iff_eq.mp hm64
        simp only [hm64, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
        have hnot : AVM.frameGet s.frame a ^^^ imm = ~~~(AVM.frameGet s.frame a) := by
          rw [hm64']
          apply UInt64.eq_of_toBitVec_eq
          have : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := by decide
          rw [UInt64.toBitVec_xor, UInt64.toBitVec_not, this, BitVec.xor_allOnes]
        dsimp only [execCore]; rw [hnot]
        refine stepSym_pure1_ok hm (hlen ▸ hwf.1) ?_
        dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
      · simp only [hm64, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
        refine stepSym_pure1_ok hm (hlen ▸ hwf.1) ?_
        dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
  | neg dst a | not dst a
  | sextb dst a | sexth dst a | sextw dst a | clz dst a | ctz dst a | cpop dst a | rev8 dst a =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1) ?_
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
  | srli dst a amt =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1W_ok (bytes := srliWidthBytes amt) hm (hlen ▸ hwf.1.1) ?_
      (srli_bytesMask_idem _ amt)
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | sraiw dst a amt | srai dst a amt | rori dst a amt =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1.1) ?_
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | addizw dst a imm =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1) ?_ (hm.get_idsOk (hlen ▸ hwf.2))
    dsimp only; rw [evalSym_mkAddizw, hm.frameGet_eq (hlen ▸ hwf.2)]
  | sllizw dst a amt =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1.1) ?_ (hm.get_idsOk (hlen ▸ hwf.1.2))
    dsimp only [evalSym, evalElimUn]; rw [hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | slli dst a amt =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1.1) ?_
      (idsOk_mkShlI amt (hm.get_idsOk (hlen ▸ hwf.1.2)))
    dsimp only; rw [evalSym_mkShlI, hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | mov dst a =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_set1_wrap hm (hlen ▸ hwf.1) (hm.frameGet_eq (hlen ▸ hwf.2))
      (hm.get_idsOk (hlen ▸ hwf.2))
  | movi dst imm =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [decide_eq_true_eq] at hwf
    exact stepSym_set1_wrap hm (hlen ▸ hwf) rfl trivial
  | stackAddr dst off =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf) ?_ (idsOk_mkAdd trivial trivial)
    rw [evalSym_mkAdd, evalSym, evalSym]
  | roAddr dst off =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [decide_eq_true_eq] at hwf
    exact stepSym_pure1_ok hm (hlen ▸ hwf) rfl
  | zextw dst a =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1) ?_
      (idsOk_mkAndI 0xffffffff (hm.get_idsOk (hlen ▸ hwf.2)))
    dsimp only [zext32]; rw [evalSym_mkAndI, hm.frameGet_eq (hlen ▸ hwf.2)]; rfl
  | udivt dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hdiv := stepSym_div_ok (kind := .udiv) hm (hlen ▸ hwf.1.1)
      (hm.frameGet_eq (hlen ▸ hwf.1.2)) (hm.frameGet_eq (hlen ▸ hwf.2))
    dsimp only [execCore]
    by_cases hb0 : (AVM.frameGet s.frame b == 0) = true
    · simpa only [evalDivKind, hb0, ↓reduceIte] using hdiv
    · simpa only [evalDivKind, hb0, Bool.false_eq_true, ↓reduceIte] using hdiv
  | uremt dst a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have hdiv := stepSym_div_ok (kind := .urem) hm (hlen ▸ hwf.1.1)
      (hm.frameGet_eq (hlen ▸ hwf.1.2)) (hm.frameGet_eq (hlen ▸ hwf.2))
    dsimp only [execCore]
    by_cases hb0 : (AVM.frameGet s.frame b == 0) = true
    · simpa only [evalDivKind, hb0, ↓reduceIte] using hdiv
    · simpa only [evalDivKind, hb0, Bool.false_eq_true, ↓reduceIte] using hdiv
  | sdivt dst a b w =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_div_ok (kind := .sdiv w) hm (hlen ▸ hwf.1.1)
      (hm.frameGet_eq (hlen ▸ hwf.1.2)) (hm.frameGet_eq (hlen ▸ hwf.2))
  | sremt dst a b w =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_div_ok (kind := .srem w) hm (hlen ▸ hwf.1.1)
      (hm.frameGet_eq (hlen ▸ hwf.1.2)) (hm.frameGet_eq (hlen ▸ hwf.2))
  | lbu dst b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 1) hm (hlen ▸ hwf.1)
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)])
  | lhu dst b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 2) hm (hlen ▸ hwf.1.1)
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.1.2)])
  | lwu dst b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 4) hm (hlen ▸ hwf.1)
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)])
  | ld dst b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 8) hm (hlen ▸ hwf.1)
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)])
  | sb v b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 1) hm
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)])
      (hm.frameGet_eq (hlen ▸ hwf.1))
  | sh v b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 2) hm
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.1.2)])
      (hm.frameGet_eq (hlen ▸ hwf.1.1))
  | sw v b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 4) hm
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)])
      (hm.frameGet_eq (hlen ▸ hwf.1))
  | sd v b disp =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 8) hm
      (by dsimp only; rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.2)])
      (hm.frameGet_eq (hlen ▸ hwf.1))
  | select dst c a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1.1.1) ?_
    simp only [replayOneEvent, hm.frameGet_eq (hlen ▸ hwf.1.1.2),
      hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)]
  | addc d0 d1 a b c =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have h2 := stepSym_pure2_ok (d0 := d0) (d1 := d1) (ev := .addc (st.get a) (st.get b) (st.get c))
      (v0 := (evalAddc 64 mask64 (AVM.frameGet s.frame a)
        (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)).1)
      (v1 := (evalAddc 64 mask64 (AVM.frameGet s.frame a)
        (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)).2)
      hm (hlen ▸ hwf.1.1.1.1) (hlen ▸ hwf.1.1.1.2)
      (by simp only [replayOneEvent, hm.frameGet_eq (hlen ▸ hwf.1.1.2),
            hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)])
    exact h2
  | subb d0 d1 a b c =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have h2 := stepSym_pure2_ok (d0 := d0) (d1 := d1) (ev := .subb (st.get a) (st.get b) (st.get c))
      (v0 := (evalSubb mask64 (AVM.frameGet s.frame a)
        (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)).1)
      (v1 := (evalSubb mask64 (AVM.frameGet s.frame a)
        (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)).2)
      hm (hlen ▸ hwf.1.1.1.1) (hlen ▸ hwf.1.1.1.2)
      (by simp only [replayOneEvent, hm.frameGet_eq (hlen ▸ hwf.1.1.2),
            hm.frameGet_eq (hlen ▸ hwf.1.2), hm.frameGet_eq (hlen ▸ hwf.2)])
    exact h2
  | umulw d0 d1 a b =>
    cases hstep
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    have h2 := stepSym_pure2_ok (d0 := d0) (d1 := d1) (ev := .umulw (st.get a) (st.get b))
      (v0 := (umul64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)).1)
      (v1 := (umul64 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)).2)
      hm (hlen ▸ hwf.1.1.1) (hlen ▸ hwf.1.1.2)
      (by simp only [replayOneEvent, hm.frameGet_eq (hlen ▸ hwf.1.2),
            hm.frameGet_eq (hlen ▸ hwf.2)])
    exact h2

private theorem stepSymOpt_spec {fn : FnInfo} {ins : OptOp} {st : SymState}
    {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64} {s : AVM.State} {l d p : Array UInt64}
    (hwf : ins.wf fn = true) (hlen : s.frame.length = fn.numSlots.toNat)
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (stepSymOpt ins st).events.toList with
    | none => execOpt ins s = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1, execOpt ins s = .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (stepSymOpt ins st) f1 m1 l1 d1 p1 := by
  cases ins with
  | cmp o dst a b w =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1.1.1) ?_
      ⟨hm.get_idsOk (hlen ▸ hwf.1.1.2), hm.get_idsOk (hlen ▸ hwf.1.2)⟩
    simp only [evalSym, hm.frameGet_eq (hlen ▸ hwf.1.1.2), hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | cmpi o dst a imm w =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_set1_wrap hm (hlen ▸ hwf.1.1) ?_
      (idsOk_mkCmpI o w imm (hm.get_idsOk (hlen ▸ hwf.1.2)))
    dsimp only; rw [evalSym_mkCmpI, hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | muli dst a imm | subi dst a imm =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1) ?_
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
  | mulizw dst a imm | subizw dst a imm =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1W_ok (bytes := 4) hm (hlen ▸ hwf.1) ?_ (u64_and_mask32_idem _)
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
  | negzw dst a =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_then_andI32_ok hm (hlen ▸ hwf.1) ?_
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.2)]
  | clzw dst a sh | bswapw dst a sh =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1.1) ?_
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.1.2)]
  | ctzw dst a n =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine stepSym_pure1_ok hm (hlen ▸ hwf.1.1.1) ?_
    dsimp only [replayOneEvent, evalUnOp]; rw [hm.frameGet_eq (hlen ▸ hwf.1.1.2)]

private theorem stepSymAmode_spec {fn : FnInfo} {ins : AmodeOp} {st : SymState}
    {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64} {s : AVM.State} {l d p : Array UInt64}
    (hwf : ins.wf fn = true) (hlen : s.frame.length = fn.numSlots.toNat)
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] (stepSymAmode ins st).events.toList with
    | none => execAmode ins s = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1, execAmode ins s = .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 (stepSymAmode ins st) f1 m1 l1 d1 p1 := by
  have haddr : ∀ (b i : Slot) (sh : UInt8) (disp : UInt64),
      b.toNat < s.frame.length → i.toNat < s.frame.length → sh.toNat < 64 →
      AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sh.toUInt64) + disp =
        evalSym f0 sp l d p (mkAdd (mkAdd (st.get b) (mkShlI (st.get i) sh)) (.imm disp)) := by
    intro b i sh disp hb hi hsh
    rw [evalSym_mkAdd, evalSym_mkAdd, evalSym_mkShlI, evalSym,
        hm.frameGet_eq hb, hm.frameGet_eq hi]
    have hsh_and : sh &&& 63 = sh := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      rw [UInt8.toBitVec_and, BitVec.toNat_and,
          show (63 : UInt8).toBitVec.toNat = 2 ^ 6 - 1 by decide,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by simpa using hsh)]
    rw [hsh_and]
  cases ins with
  | ld1x dst b i disp =>
    dsimp only [AmodeOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 1) hm (hlen ▸ hwf.1.1)
      (haddr b i 0 disp (hlen ▸ hwf.1.2) (hlen ▸ hwf.2) (by decide))
  | st1x v b i disp =>
    dsimp only [AmodeOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 1) hm
      (haddr b i 0 disp (hlen ▸ hwf.1.2) (hlen ▸ hwf.2) (by decide))
      (hm.frameGet_eq (hlen ▸ hwf.1.1))
  | ld4x dst b i disp =>
    dsimp only [AmodeOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 4) hm (hlen ▸ hwf.1.1)
      (haddr b i 2 disp (hlen ▸ hwf.1.2) (hlen ▸ hwf.2) (by decide))
  | st4x v b i disp =>
    dsimp only [AmodeOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 4) hm
      (haddr b i 2 disp (hlen ▸ hwf.1.2) (hlen ▸ hwf.2) (by decide))
      (hm.frameGet_eq (hlen ▸ hwf.1.1))
  | ld8x dst b i disp =>
    dsimp only [AmodeOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_load_ok (bytes := 8) hm (hlen ▸ hwf.1.1)
      (haddr b i 3 disp (hlen ▸ hwf.1.2) (hlen ▸ hwf.2) (by decide))
  | st8x v b i disp =>
    dsimp only [AmodeOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact stepSym_store_ok (bytes := 8) hm
      (haddr b i 3 disp (hlen ▸ hwf.1.2) (hlen ▸ hwf.2) (by decide))
      (hm.frameGet_eq (hlen ▸ hwf.1.1))

/-- Unified forward + backward + trap soundness for any non-control `RB64.Instr`. -/
theorem stepSym_spec {fns : Array FnInfo} {fn : FnInfo} {ins : Instr} {st st' : SymState}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {f0 : List UInt64} {m0 : Mem 64} {s : AVM.State} {l d p : Array UInt64}
    (hstep : stepSym ins st = some st') (hwf : ins.wf fns fn = true)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] st'.events.toList with
    | none => execIns fns ins s callTables sp roBase = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1, execIns fns ins s callTables sp roBase =
          .next { s with pc := s.pc + 1, frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 st' f1 m1 l1 d1 p1 := by
  cases ins with
  | core c => exact stepSymCore_spec hstep hwf hlen hm
  | opt o =>
    dsimp only [stepSym] at hstep; cases hstep
    exact stepSymOpt_spec hwf hlen hm
  | amode a =>
    dsimp only [stepSym] at hstep; cases hstep
    exact stepSymAmode_spec hwf hlen hm
  | fbr _ => cases hstep

/-- Every `stepSym` transition only appends to `st.events`. -/
theorem stepSym_events_prefix {ins : Instr} {st st' : SymState}
    (hstep : stepSym ins st = some st') :
    ∃ suf, st'.events.toList = st.events.toList ++ suf := by
  cases ins with
  | core c =>
    cases c <;> dsimp only [stepSym, stepSymCore] at hstep <;>
      (try split at hstep) <;> (try split at hstep) <;> cases hstep
    all_goals try dsimp only [SymState.set1, SymState.doPure1, SymState.doPure1W]
    all_goals first
      | exact ⟨[], (List.append_nil _).symm⟩
      | exact ⟨_, Array.toList_push ..⟩
  | opt o =>
    dsimp only [stepSym] at hstep; cases hstep
    cases o <;> dsimp only [stepSymOpt, SymState.set1, SymState.doPure1, SymState.doPure1W]
    all_goals first
      | exact ⟨[], (List.append_nil _).symm⟩
      | exact ⟨_, Array.toList_push ..⟩
  | amode a =>
    dsimp only [stepSym] at hstep; cases hstep
    cases a <;> exact ⟨_, Array.toList_push ..⟩
  | fbr _ => cases hstep

/-- Every `stepSym` transition preserves `st.env.size`. -/
theorem stepSym_env_size {ins : Instr} {st st' : SymState}
    (hstep : stepSym ins st = some st') : st'.env.size = st.env.size := by
  cases ins with
  | core c =>
    cases c <;> dsimp only [stepSym, stepSymCore] at hstep <;>
      (try split at hstep) <;> (try split at hstep) <;> cases hstep
    all_goals simp [SymState.set1, SymState.doLoad, SymState.doStore,
      SymState.doDiv, SymState.doPure1, SymState.doPure1W, SymState.doPure2]
  | opt o =>
    dsimp only [stepSym] at hstep; cases hstep
    cases o <;> dsimp only [stepSymOpt] <;>
      simp [SymState.set1, SymState.doPure1, SymState.doPure1W]
  | amode a =>
    dsimp only [stepSym] at hstep; cases hstep
    cases a <;> dsimp only [stepSymAmode] <;> simp [SymState.doLoad, SymState.doStore]
  | fbr _ => cases hstep

/-- Every `stepSymBranch` transition preserves `st.env.size`. -/
theorem stepSymBranch_env_size {ins : Instr} {st st' : SymState} {c : SymCond} {t : Nat}
    (hbr : stepSymBranch ins st = some (st', c, t)) : st'.env.size = st.env.size := by
  cases ins with
  | core i =>
    cases i <;> dsimp only [stepSymBranch] at hbr <;> cases hbr <;> rfl
  | opt _ | amode _ => cases hbr
  | fbr i =>
    cases i with
    | jeqi _ imm _ | jnei _ imm _ =>
      dsimp only [stepSymBranch] at hbr
      by_cases hz : (imm == 0) = true <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at hbr <;>
        cases hbr <;> rfl
    | jtst _ _ _ | jntst _ _ _ | jsgt8 _ _ | jslt8 _ _ | jvgt _ _ _ | jvge _ _ _ =>
      cases hbr; rfl
    | incjlt _ _ _ =>
      cases hbr; simp [SymState.set1]

/-- Every `stepSymBranch` transition only appends to `st.events`. -/
theorem stepSymBranch_events_prefix {ins : Instr} {st st' : SymState} {c : SymCond} {t : Nat}
    (hbr : stepSymBranch ins st = some (st', c, t)) :
    ∃ suf, st'.events.toList = st.events.toList ++ suf := by
  cases ins with
  | core i =>
    cases i <;> dsimp only [stepSymBranch] at hbr <;> cases hbr <;> exact ⟨[], by simp⟩
  | opt _ | amode _ => cases hbr
  | fbr i =>
    cases i with
    | jeqi a imm tgt | jnei a imm tgt =>
      dsimp only [stepSymBranch] at hbr
      by_cases hz : (imm == 0) = true <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at hbr <;>
        cases hbr <;> exact ⟨[], by simp⟩
    | jtst _ _ _ | jntst _ _ _ | jsgt8 _ _ | jslt8 _ _ =>
      cases hbr; exact ⟨[], by simp⟩
    | incjlt _ _ _ =>
      cases hbr; exact ⟨[], by simp [SymState.set1]⟩
    | jvgt _ _ _ | jvge _ _ _ =>
      cases hbr; exact ⟨_, Array.toList_push ..⟩

/-! ## 4. `rebaseSlice0` Instruction & Target Bridges -/

/-- Rebase a single instruction's local branch target from `oldEntry` to `0`. -/
@[expose] def rebaseInstr0 (oldEntry len : Nat) (ins : Instr) : Instr :=
  if oldEntry == 0 then ins
  else
    let mapTgt (tgt : UInt32) : UInt32 :=
      if oldEntry ≤ tgt.toNat && tgt.toNat - oldEntry < len then
        UInt32.ofNat (tgt.toNat - oldEntry)
      else tgt
    match ins with
    | .core i => .core (i.remapTgt mapTgt)
    | .opt i => .opt i
    | .amode i => .amode i
    | .fbr i => .fbr (i.remapTgt mapTgt)

theorem rebaseSlice0_size (oldEntry len : Nat) (slice : Array Instr) :
    (rebaseSlice0 oldEntry len slice).size = slice.size := by
  unfold rebaseSlice0
  split <;> simp

theorem rebaseSlice0_getElem? (oldEntry len : Nat) (slice : Array Instr) (k : Nat) :
    (rebaseSlice0 oldEntry len slice)[k]? = (slice[k]?).map (rebaseInstr0 oldEntry len) := by
  unfold rebaseSlice0
  by_cases h0 : (oldEntry == 0) = true
  · simp only [h0, ↓reduceIte]
    cases slice[k]? with
    | none => rfl
    | some ins => simp [rebaseInstr0, h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Array.getElem?_map]
    cases slice[k]? with
    | none => rfl
    | some ins =>
      dsimp only [Option.map, rebaseInstr0]
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases ins <;> rfl

theorem rebaseInstr0_eq_of_stepSym {oldEntry len : Nat} {insG : Instr} {st st' : SymState}
    (hstep : stepSym (rebaseInstr0 oldEntry len insG) st = some st') :
    rebaseInstr0 oldEntry len insG = insG := by
  unfold rebaseInstr0 at hstep ⊢
  by_cases h0 : (oldEntry == 0) = true
  · simp [h0]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    cases insG with
    | core c =>
      cases c <;> try rfl
      all_goals dsimp only [CoreOp.remapTgt, stepSym, stepSymCore] at hstep; cases hstep
    | opt _ | amode _ => rfl
    | fbr _ => dsimp only [stepSym] at hstep; cases hstep

theorem rebaseInstr0_jmp_iff {oldEntry len : Nat} {fn : FnInfo} {fns : Array FnInfo}
    {insG : Instr} {tgt0 : UInt32}
    (hent : fn.entry.toNat = oldEntry) (hlen : fn.codeLen.toNat = len)
    (hwf : insG.wf fns fn = true)
    (h : rebaseInstr0 oldEntry len insG = .core (.jmp tgt0)) :
    ∃ tgtG, insG = .core (.jmp tgtG) ∧ tgtG.toNat = oldEntry + tgt0.toNat := by
  have hlt32 : len < 2 ^ 32 := hlen ▸ UInt32.toNat_lt fn.codeLen
  cases insG with
  | core c =>
    cases c with
    | jmp tgtG =>
      dsimp only [Instr.wf, CoreOp.wf, tgtInRange, FastInterp.tgtInRange] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq, hent, hlen] at hwf
      unfold rebaseInstr0 at h
      by_cases h0 : (oldEntry == 0) = true
      · have ho0 : oldEntry = 0 := beq_iff_eq.mp h0
        simp only [h0, ↓reduceIte, Instr.core.injEq, CoreOp.jmp.injEq] at h
        subst h; exact ⟨tgtG, rfl, by omega⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
        dsimp only [CoreOp.remapTgt] at h
        cases h
        have hcond : (oldEntry ≤ tgtG.toNat && tgtG.toNat - oldEntry < len) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        simp only [hcond, ↓reduceIte]
        refine ⟨tgtG, rfl, ?_⟩
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    | _ =>
      unfold rebaseInstr0 at h
      by_cases h0 : (oldEntry == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at h
         try dsimp only [CoreOp.remapTgt] at h
         cases h)
  | opt _ | amode _ | fbr _ =>
    unfold rebaseInstr0 at h
    by_cases h0 : (oldEntry == 0) = true <;> simp [h0] at h

theorem rebaseInstr0_bcall_eq {oldEntry len : Nat} {insG : Instr}
    {fnIdx : UInt32} {ab rb : Slot}
    (h : rebaseInstr0 oldEntry len insG = .core (.bcall fnIdx ab rb)) :
    insG = .core (.bcall fnIdx ab rb) := by
  cases insG with
  | core c =>
    cases c <;> unfold rebaseInstr0 at h <;>
      (by_cases h0 : (oldEntry == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at h
         try dsimp only [CoreOp.remapTgt] at h
         cases h; try rfl))
  | opt _ | amode _ | fbr _ =>
    unfold rebaseInstr0 at h
    by_cases h0 : (oldEntry == 0) = true <;> simp [h0] at h

theorem rebaseInstr0_bcallt_eq {oldEntry len : Nat} {insG : Instr}
    {ti : UInt32} {ix ab rb : Slot} {ar rc : UInt16}
    (h : rebaseInstr0 oldEntry len insG = .core (.bcallt ti ix ab rb ar rc)) :
    insG = .core (.bcallt ti ix ab rb ar rc) := by
  cases insG with
  | core c =>
    cases c <;> unfold rebaseInstr0 at h <;>
      (by_cases h0 : (oldEntry == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at h
         try dsimp only [CoreOp.remapTgt] at h
         cases h; try rfl))
  | opt _ | amode _ | fbr _ =>
    unfold rebaseInstr0 at h
    by_cases h0 : (oldEntry == 0) = true <;> simp [h0] at h

theorem rebaseInstr0_bcalli_eq {oldEntry len : Nat} {insG : Instr}
    {ptr ab rb : Slot} {ar rc : UInt16}
    (h : rebaseInstr0 oldEntry len insG = .core (.bcalli ptr ab rb ar rc)) :
    insG = .core (.bcalli ptr ab rb ar rc) := by
  cases insG with
  | core c =>
    cases c <;> unfold rebaseInstr0 at h <;>
      (by_cases h0 : (oldEntry == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at h
         try dsimp only [CoreOp.remapTgt] at h
         cases h; try rfl))
  | opt _ | amode _ | fbr _ =>
    unfold rebaseInstr0 at h
    by_cases h0 : (oldEntry == 0) = true <;> simp [h0] at h

theorem rebaseInstr0_bret_eq {oldEntry len : Nat} {insG : Instr} {rb : Slot}
    (h : rebaseInstr0 oldEntry len insG = .core (.bret rb)) :
    insG = .core (.bret rb) := by
  cases insG with
  | core c =>
    cases c <;> unfold rebaseInstr0 at h <;>
      (by_cases h0 : (oldEntry == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at h
         try dsimp only [CoreOp.remapTgt] at h
         cases h; try rfl))
  | opt _ | amode _ | fbr _ =>
    unfold rebaseInstr0 at h
    by_cases h0 : (oldEntry == 0) = true <;> simp [h0] at h

theorem rebaseInstr0_trap_eq {oldEntry len : Nat} {insG : Instr}
    (h : rebaseInstr0 oldEntry len insG = .core .trap) :
    insG = .core .trap := by
  cases insG with
  | core c =>
    cases c <;> unfold rebaseInstr0 at h <;>
      (by_cases h0 : (oldEntry == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at h
         try dsimp only [CoreOp.remapTgt] at h
         cases h; try rfl))
  | opt _ | amode _ | fbr _ =>
    unfold rebaseInstr0 at h
    by_cases h0 : (oldEntry == 0) = true <;> simp [h0] at h

private theorem tgt_rebase_eq {fn : FnInfo} {tgtG tgt0 : UInt32}
    (hrng : tgtInRange fn tgtG = true)
    (heq : (if (fn.entry.toNat == 0) = true then tgtG
            else if (fn.entry.toNat ≤ tgtG.toNat &&
                tgtG.toNat - fn.entry.toNat < fn.codeLen.toNat) = true
              then UInt32.ofNat (tgtG.toNat - fn.entry.toNat) else tgtG) = tgt0) :
    tgtG.toNat = fn.entry.toNat + tgt0.toNat := by
  unfold tgtInRange FastInterp.tgtInRange at hrng
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
  have hlt32 : fn.codeLen.toNat < 2 ^ 32 := UInt32.toNat_lt fn.codeLen
  by_cases h0 : (fn.entry.toNat == 0) = true
  · have ho0 : fn.entry.toNat = 0 := beq_iff_eq.mp h0
    simp only [h0, ↓reduceIte] at heq; subst heq; omega
  · have hcond : (fn.entry.toNat ≤ tgtG.toNat &&
        tgtG.toNat - fn.entry.toNat < fn.codeLen.toNat) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    simp only [h0, Bool.false_eq_true, ↓reduceIte, hcond] at heq
    subst heq
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

/-- Unified forward + backward + trap soundness for all 15 conditional branches
(rebased `0`-based `ins0` matched against global `insG`). -/
theorem stepSymBranch_spec {fns : Array FnInfo} {fn : FnInfo} {insG : Instr}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {st st' : SymState} {cond : SymCond} {trueRaw : Nat}
    {f0 : List UInt64} {m0 : Mem 64} {s : AVM.State} {l d p : Array UInt64}
    (hbr : stepSymBranch (rebaseInstr0 fn.entry.toNat fn.codeLen.toNat insG) st =
      some (st', cond, trueRaw))
    (hwf : insG.wf fns fn = true)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hm : SymMatch f0 sp roBase m0 st s.frame s.mem l d p) :
    match replayEvents f0 sp roBase m0 #[] #[] #[] st'.events.toList with
    | none => execIns fns insG s callTables sp roBase = .trap
    | some (m1, l1, d1, p1) =>
      ∃ f1,
        execIns fns insG s callTables sp roBase =
          .next { s with
            pc := if evalSymCond f0 sp l1 d1 p1 cond then
                            fn.entry.toNat + trueRaw else s.pc + 1
            frame := f1, mem := m1 } ∧
        SymMatch f0 sp roBase m0 st' f1 m1 l1 d1 p1 := by
  have hmapTgt : ∀ tgtG : UInt32, tgtInRange fn tgtG = true →
      tgtG.toNat = fn.entry.toNat +
        (if (fn.entry.toNat == 0) = true then tgtG
         else if (fn.entry.toNat ≤ tgtG.toNat &&
             tgtG.toNat - fn.entry.toNat < fn.codeLen.toNat) = true
           then UInt32.ofNat (tgtG.toNat - fn.entry.toNat) else tgtG).toNat :=
    fun tgtG hr => tgt_rebase_eq hr rfl
  cases insG with
  | opt _ | amode _ =>
    unfold rebaseInstr0 at hbr
    by_cases h0 : (fn.entry.toNat == 0) = true <;>
      (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr
       dsimp only [stepSymBranch] at hbr; cases hbr)
  | core c =>
    cases c with
    | beqz a tgtG =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execCore]
        rw [evalSymCond_neg, evalSymCond_mkCondOfNonZero, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
        cases hEq : (AVM.frameGet s.frame a == 0) <;> simp [bne, hEq]
    | bnez a tgtG =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execCore]
        rw [evalSymCond_mkCondOfNonZero, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | beq a b tgtG =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execCore]
        rw [evalSymCond_mkEq, ← hm.frameGet_eq (hlen ▸ hwf.1.1),
            ← hm.frameGet_eq (hlen ▸ hwf.1.2), ← ht]
    | bne a b tgtG =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execCore]
        rw [evalSymCond_mkNe, ← hm.frameGet_eq (hlen ▸ hwf.1.1),
            ← hm.frameGet_eq (hlen ▸ hwf.1.2), ← ht]
    | bltu a b tgtG =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execCore]
        rw [evalSymCond_mkUlt, ← hm.frameGet_eq (hlen ▸ hwf.1.1),
            ← hm.frameGet_eq (hlen ▸ hwf.1.2), ← ht]
    | bgeu a b tgtG =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execCore]
        rw [evalSymCond_mkUge, ← hm.frameGet_eq (hlen ▸ hwf.1.1),
            ← hm.frameGet_eq (hlen ▸ hwf.1.2), ← ht]
    | _ =>
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr
         dsimp only [CoreOp.remapTgt, stepSymBranch] at hbr; cases hbr)
  | fbr f =>
    cases f with
    | jeqi a imm tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr)
      all_goals
        by_cases himm : (imm == 0) = true
        · have hi0 : imm = 0 := beq_iff_eq.mp himm
          simp only [himm, ↓reduceIte] at hbr; cases hbr
          rw [hm.replay_ok]
          refine ⟨s.frame, ?_, hm⟩
          dsimp only [execIns, execFbr]
          rw [evalSymCond_neg, evalSymCond_mkCondOfNonZero, ← hm.frameGet_eq (hlen ▸ hwf.1),
              ← ht, hi0]
          cases hEq : (AVM.frameGet s.frame a == 0) <;> simp [bne, hEq]
        · simp only [himm, Bool.false_eq_true, ↓reduceIte] at hbr; cases hbr
          rw [hm.replay_ok]
          refine ⟨s.frame, ?_, hm⟩
          dsimp only [execIns, execFbr]
          rw [evalSymCond_mkEq, evalSym, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | jnei a imm tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr)
      all_goals
        by_cases himm : (imm == 0) = true
        · have hi0 : imm = 0 := beq_iff_eq.mp himm
          simp only [himm, ↓reduceIte] at hbr; cases hbr
          rw [hm.replay_ok]
          refine ⟨s.frame, ?_, hm⟩
          dsimp only [execIns, execFbr]
          rw [evalSymCond_mkCondOfNonZero, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht, hi0]
        · simp only [himm, Bool.false_eq_true, ↓reduceIte] at hbr; cases hbr
          rw [hm.replay_ok]
          refine ⟨s.frame, ?_, hm⟩
          dsimp only [execIns, execFbr]
          rw [evalSymCond_mkNe, evalSym, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | jtst a imm tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execFbr]
        rw [evalSymCond_mkNe, evalSym_mkAndI, evalSym, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | jntst a imm tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execFbr]
        rw [evalSymCond_mkEq, evalSym_mkAndI, evalSym, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | jsgt8 a tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execFbr]
        rw [evalSymCond, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | jslt8 a tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [hm.replay_ok]
        refine ⟨s.frame, ?_, hm⟩
        dsimp only [execIns, execFbr]
        rw [evalSymCond, ← hm.frameGet_eq (hlen ▸ hwf.1), ← ht]
    | jvgt b i tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [replayEvents_push hm.replay_ok]
        dsimp only [replayOneEvent, execIns, execFbr]
        rw [evalSym_mkAdd, ← hm.frameGet_eq (hlen ▸ hwf.1.1), ← hm.frameGet_eq (hlen ▸ hwf.1.2)]
        have hbm1 : bytesMask 1 = 0xff := rfl
        rw [hbm1]
        cases hld : AVM.memLoad s.mem 1 false
            (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
        | none => rfl
        | some v =>
          have hvm := memLoad_mask_idem hld
          have hget : (l.push v).getD st.numLoads 0 = v := by
            rw [← hm.loads_size]; exact array_getD_push_self l v 0
          refine ⟨s.frame, ?_, ?_⟩
          · dsimp only [evalSymCond, evalSym]
            congr 2
            simp only [hget, hbm1, hvm, ← ht]
          · exact {
              env_size := hm.env_size
              loads_size := by simp [hm.loads_size]
              divs_size := hm.divs_size
              pures_size := hm.pures_size
              replay_ok := by
                rw [replayEvents_push hm.replay_ok]
                dsimp only [replayOneEvent]
                rw [evalSym_mkAdd, ← hm.frameGet_eq (hlen ▸ hwf.1.1),
                    ← hm.frameGet_eq (hlen ▸ hwf.1.2), hbm1, hld]
              slot_eq := fun r hr => by
                rw [evalSym_push_load (by
                  rw [hm.loads_size, hm.divs_size, hm.pures_size]
                  exact hm.ids_ok r (hm.env_size ▸ hr))]
                exact hm.slot_eq r hr
              ids_ok := fun r hr =>
                SymVal.idsOk_mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) _ (hm.ids_ok r hr)
            }
    | jvge b i tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        rw [replayEvents_push hm.replay_ok]
        dsimp only [replayOneEvent, execIns, execFbr]
        rw [evalSym_mkAdd, ← hm.frameGet_eq (hlen ▸ hwf.1.1), ← hm.frameGet_eq (hlen ▸ hwf.1.2)]
        have hbm1 : bytesMask 1 = 0xff := rfl
        rw [hbm1]
        cases hld : AVM.memLoad s.mem 1 false
            (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
        | none => rfl
        | some v =>
          have hvm := memLoad_mask_idem hld
          have hget : (l.push v).getD st.numLoads 0 = v := by
            rw [← hm.loads_size]; exact array_getD_push_self l v 0
          refine ⟨s.frame, ?_, ?_⟩
          · dsimp only [evalSymCond, evalSym]
            congr 2
            simp only [hget, hbm1, hvm, ← ht]
          · exact {
              env_size := hm.env_size
              loads_size := by simp [hm.loads_size]
              divs_size := hm.divs_size
              pures_size := hm.pures_size
              replay_ok := by
                rw [replayEvents_push hm.replay_ok]
                dsimp only [replayOneEvent]
                rw [evalSym_mkAdd, ← hm.frameGet_eq (hlen ▸ hwf.1.1),
                    ← hm.frameGet_eq (hlen ▸ hwf.1.2), hbm1, hld]
              slot_eq := fun r hr => by
                rw [evalSym_push_load (by
                  rw [hm.loads_size, hm.divs_size, hm.pures_size]
                  exact hm.ids_ok r (hm.env_size ▸ hr))]
                exact hm.slot_eq r hr
              ids_ok := fun r hr =>
                SymVal.idsOk_mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _) _ (hm.ids_ok r hr)
            }
    | incjlt i lim tgtG =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      have ht := hmapTgt tgtG hwf.2
      unfold rebaseInstr0 at hbr
      by_cases h0 : (fn.entry.toNat == 0) = true <;>
        (simp only [h0, ↓reduceIte, Bool.false_eq_true] at hbr ht
         dsimp only [FbrOp.remapTgt, stepSymBranch] at hbr; cases hbr)
      all_goals
        have hvi : AVM.frameGet s.frame i + 1 =
            evalSym f0 sp l d p (mkAdd (st.get i) (.imm 1)) := by
          rw [evalSym_mkAdd, evalSym, hm.frameGet_eq (hlen ▸ hwf.1.1)]
        have hm' := stepSym_set1_ok hm (hlen ▸ hwf.1.1) hvi
          (idsOk_mkAdd (hm.get_idsOk (hlen ▸ hwf.1.1)) trivial)
        have hvlim : AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1)) lim =
            evalSym f0 sp l d p ((st.set1 i (mkAdd (st.get i) (.imm 1))).get lim) :=
          hm'.frameGet_eq (by rw [frameSet_length, hlen]; exact hwf.1.2)
        dsimp only [SymState.set1]
        rw [hm.replay_ok]
        refine ⟨AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1), ?_, hm'⟩
        dsimp only [execIns, execFbr]
        congr 2
        have hc : evalSymCond f0 sp l d p
            (mkUlt (mkAdd (st.get i) (.imm 1)) ((st.set1 i (mkAdd (st.get i) (.imm 1))).get lim)) =
          decide (AVM.frameGet s.frame i + 1 <
            AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s.frame i + 1)) lim) := by
          rw [evalSymCond_mkUlt, ← hvi, ← hvlim]
        dsimp only [SymState.set1] at hc
        simp only [hc, ← ht, decide_eq_true_eq]

/-! ## 5. Block-Runner Soundness (`runSymSrcAux_sound`, `runSymDstAux_sound`, `chaseToSync`) -/

/-- Source-side execution witness returned by `runSymSrcAux_sound`. -/
inductive SrcRunOutcome (P : Prog) (fn : FnInfo) (f0 : List UInt64) (sp : UInt64) (m0 : Mem 64)
    (s : AVM.State) (remFuel : Nat) : SymExit → Prop where
  | syncPt {kEnd : Nat} {stEnd : SymState} (steps : Nat) (hpos : 0 < steps) (hle : steps ≤ remFuel)
      (s1 : AVM.State) (l1 d1 p1 : Array UInt64)
      (hrun : runSteps P steps s = some s1)
      (hpc : s1.pc = fn.entry.toNat + kEnd)
      (hrc : s1.retCount = s.retCount) (hstk : s1.stk = s.stk)
      (hm : SymMatch f0 sp P.roBase m0 stEnd s1.frame s1.mem l1 d1 p1) :
      SrcRunOutcome P fn f0 sp m0 s remFuel (.syncPt kEnd stEnd)
  | branch {brOff : Nat} {stEnd : SymState} {cond : SymCond} {trueRaw falseRaw : Nat}
      (steps : Nat) (hpos : 0 < steps) (hle : steps ≤ remFuel)
      (s1 : AVM.State) (l1 d1 p1 : Array UInt64)
      (hrun : runSteps P steps s = some s1)
      (hpc : s1.pc = fn.entry.toNat +
        (if evalSymCond f0 sp l1 d1 p1 cond then trueRaw else falseRaw))
      (hrc : s1.retCount = s.retCount) (hstk : s1.stk = s.stk)
      (hm : SymMatch f0 sp P.roBase m0 stEnd s1.frame s1.mem l1 d1 p1) :
      SrcRunOutcome P fn f0 sp m0 s remFuel (.branch brOff stEnd cond trueRaw falseRaw)
  | call {callOff : Nat} {stEnd : SymState} {fnIdx : UInt32} {argBase retBase : Slot}
      (pref : Nat) (hle : pref < remFuel)
      (sA : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P pref s = some sA)
      (hpc : sA.pc = fn.entry.toNat + callOff)
      (hcode : P.code[sA.pc]? = some (.core (.bcall fnIdx argBase retBase)))
      (hrc : sA.retCount = s.retCount) (hstk : sA.stk = s.stk)
      (hm : SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA) :
      SrcRunOutcome P fn f0 sp m0 s remFuel (.call callOff stEnd fnIdx argBase retBase)
  | callTable {callOff : Nat} {stEnd : SymState} {tblIdx : UInt32}
      {idxSlot argBase retBase : Slot} {arity retCount : UInt16}
      (pref : Nat) (hle : pref < remFuel)
      (sA : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P pref s = some sA)
      (hpc : sA.pc = fn.entry.toNat + callOff)
      (hcode : P.code[sA.pc]? =
        some (.core (.bcallt tblIdx idxSlot argBase retBase arity retCount)))
      (hrc : sA.retCount = s.retCount) (hstk : sA.stk = s.stk)
      (hm : SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA) :
      SrcRunOutcome P fn f0 sp m0 s remFuel
        (.callTable callOff stEnd tblIdx idxSlot argBase retBase arity retCount)
  | callInd {callOff : Nat} {stEnd : SymState}
      {ptrSlot argBase retBase : Slot} {arity retCount : UInt16}
      (pref : Nat) (hle : pref < remFuel)
      (sA : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P pref s = some sA)
      (hpc : sA.pc = fn.entry.toNat + callOff)
      (hcode : P.code[sA.pc]? =
        some (.core (.bcalli ptrSlot argBase retBase arity retCount)))
      (hrc : sA.retCount = s.retCount) (hstk : sA.stk = s.stk)
      (hm : SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA) :
      SrcRunOutcome P fn f0 sp m0 s remFuel
        (.callInd callOff stEnd ptrSlot argBase retBase arity retCount)
  | ret {retOff : Nat} {stEnd : SymState} {resBase : Slot}
      (pref : Nat) (hle : pref < remFuel)
      (sA : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P pref s = some sA)
      (hpc : sA.pc = fn.entry.toNat + retOff)
      (hcode : P.code[sA.pc]? = some (.core (.bret resBase)))
      (hrc : sA.retCount = s.retCount) (hstk : sA.stk = s.stk)
      (hm : SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA) :
      SrcRunOutcome P fn f0 sp m0 s remFuel (.ret retOff stEnd resBase)

private theorem run_succ_of_done {P : Prog} {fuel : Nat} {s : AVM.State}
    {res : List UInt64} {m' : Mem 64}
    (hdone : run P fuel s = .done res m') :
    0 < fuel := by
  cases fuel with
  | zero => cases hdone
  | succ _ => exact Nat.zero_lt_succ _

private theorem code_get_of_rebase {P : Prog} {fn : FnInfo} {k : Nat} {ins0 : Instr}
    (hfit : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hwfR : wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true)
    (hget : (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn))[k]? =
      some ins0) :
    ∃ insG,
      k < fn.codeLen.toNat ∧
      P.code[fn.entry.toNat + k]? = some insG ∧
      insG.wf P.fns fn = true ∧
      ins0 = rebaseInstr0 fn.entry.toNat fn.codeLen.toNat insG := by
  rw [rebaseSlice0_getElem?] at hget
  have hk : k < fn.codeLen.toNat := by
    rcases Nat.lt_or_ge k fn.codeLen.toNat with h | h
    · exact h
    · have hnone : (extractSlice P.code fn)[k]? = none :=
        Array.getElem?_eq_none (by rw [extractSlice_size]; omega)
      simp [hnone] at hget
  have hex : (extractSlice P.code fn)[k]? = some ((extractSlice P.code fn).getD k .trap) := by
    have hlt : k < (extractSlice P.code fn).size := by rw [extractSlice_size]; exact hk
    rw [Array.getElem?_eq_getElem hlt]
    congr 1
    unfold Array.getD
    simp only [hlt, ↓reduceDIte]
    rfl
  have hcode : P.code[fn.entry.toNat + k]? = some ((extractSlice P.code fn).getD k .trap) :=
    extractSlice_getElem? P.code fn hk hfit
  rw [hex, Option.map_some, Option.some.injEq] at hget
  obtain ⟨insG, hcg, hwg⟩ :=
    (wfRange_iff P.code P.fns fn fn.entry.toNat fn.codeLen.toNat).mp hwfR k hk
  rw [hcode] at hcg
  have heq : insG = (extractSlice P.code fn).getD k .trap := Option.some.inj hcg.symm
  rw [← heq] at hcode hget
  exact ⟨insG, hk, hcode, hwg, hget.symm⟩

private theorem runSymSrcAux_sound_aux {P : Prog} {fn : FnInfo}
    {sync : Array (Option Nat)} {f0 : List UInt64} {sp : UInt64} {m0 : Mem 64}
    (hfit : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hwfR : wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true) :
    ∀ (fuel cur : Nat) (stepped : Bool) (st : SymState) (exit : SymExit)
      (s : AVM.State) (l d p : Array UInt64) (remFuel : Nat) (res : List UInt64) (m' : Mem 64),
      runSymSrcAux (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn))
        sync fuel cur stepped st = some exit →
      s.pc = fn.entry.toNat + cur →
      s.frame.length = fn.numSlots.toNat →
      (∀ pc, fn.entry.toNat ≤ pc → pc < fn.entry.toNat + fn.codeLen.toNat →
        P.evalSp pc (s.stk.map (·.pc)) = sp) →
      SymMatch f0 sp P.roBase m0 st s.frame s.mem l d p →
      run P remFuel s = .done res m' →
      (stepped = true →
        match exit with
        | .syncPt kEnd stEnd =>
          ∃ steps s1 l1 d1 p1, steps ≤ remFuel ∧ runSteps P steps s = some s1 ∧
            s1.pc = fn.entry.toNat + kEnd ∧ s1.retCount = s.retCount ∧ s1.stk = s.stk ∧
            SymMatch f0 sp P.roBase m0 stEnd s1.frame s1.mem l1 d1 p1
        | .branch _ stEnd cond trueRaw falseRaw =>
          ∃ steps s1 l1 d1 p1, 0 < steps ∧ steps ≤ remFuel ∧ runSteps P steps s = some s1 ∧
            s1.pc = fn.entry.toNat +
              (if evalSymCond f0 sp l1 d1 p1 cond then trueRaw else falseRaw) ∧
            s1.retCount = s.retCount ∧ s1.stk = s.stk ∧
            SymMatch f0 sp P.roBase m0 stEnd s1.frame s1.mem l1 d1 p1
        | .call callOff stEnd fnIdx ab rb =>
          ∃ pref sA lA dA pA, pref < remFuel ∧ runSteps P pref s = some sA ∧
            sA.pc = fn.entry.toNat + callOff ∧
            P.code[sA.pc]? = some (.core (.bcall fnIdx ab rb)) ∧
            sA.retCount = s.retCount ∧ sA.stk = s.stk ∧
            SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA
        | .callTable callOff stEnd ti ix ab rb ar rc =>
          ∃ pref sA lA dA pA, pref < remFuel ∧ runSteps P pref s = some sA ∧
            sA.pc = fn.entry.toNat + callOff ∧
            P.code[sA.pc]? = some (.core (.bcallt ti ix ab rb ar rc)) ∧
            sA.retCount = s.retCount ∧ sA.stk = s.stk ∧
            SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA
        | .callInd callOff stEnd ptr ab rb ar rc =>
          ∃ pref sA lA dA pA, pref < remFuel ∧ runSteps P pref s = some sA ∧
            sA.pc = fn.entry.toNat + callOff ∧
            P.code[sA.pc]? = some (.core (.bcalli ptr ab rb ar rc)) ∧
            sA.retCount = s.retCount ∧ sA.stk = s.stk ∧
            SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA
        | .ret retOff stEnd rb =>
          ∃ pref sA lA dA pA, pref < remFuel ∧ runSteps P pref s = some sA ∧
            sA.pc = fn.entry.toNat + retOff ∧
            P.code[sA.pc]? = some (.core (.bret rb)) ∧
            sA.retCount = s.retCount ∧ sA.stk = s.stk ∧
            SymMatch f0 sp P.roBase m0 stEnd sA.frame sA.mem lA dA pA
        | .trap => False) ∧
      (stepped = false → SrcRunOutcome P fn f0 sp m0 s remFuel exit)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hrun, _, _, _, _, _ => by cases hrun
  | fuel + 1, cur, stepped, st, exit, s, l, d, p, remFuel, res, m',
      hrun, hpc, hlen, hsp, hm, hdone => by
    unfold runSymSrcAux at hrun
    by_cases hstop : (stepped && (sync.getD cur none).isSome) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      simp only [Bool.and_eq_true] at hstop
      constructor
      · intro _
        exact ⟨0, s, l, d, p, Nat.zero_le _, rfl, hpc, rfl, rfl, hm⟩
      · intro hf; rw [hf] at hstop; cases hstop.1
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hget : (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat
          (extractSlice P.code fn))[cur]? with
      | none => rw [hget] at hrun; cases hrun
      | some ins0 =>
        rw [hget] at hrun; dsimp only at hrun
        obtain ⟨insG, hcur_lt, hcg, hwg, hins0⟩ := code_get_of_rebase hfit hwfR hget
        have hstep_eq : step P s = execIns P.fns insG s P.callTables sp P.roBase := by
          dsimp only [step]; rw [hpc, hcg, hsp (fn.entry.toNat + cur) (by omega) (by omega)]
        have hposFuel : 0 < remFuel := run_succ_of_done hdone
        have hrf : remFuel = (remFuel - 1) + 1 := by omega
        cases hss : stepSym ins0 st with
        | some st1 =>
          rw [hss] at hrun; dsimp only at hrun
          by_cases hnext : cur + 1 <
              (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)).size
          · simp only [hnext, ↓reduceIte] at hrun
            have hins_eq : ins0 = insG := by
              rw [hins0] at hss ⊢; exact rebaseInstr0_eq_of_stepSym hss
            rw [hins_eq] at hss
            have hspec := stepSym_spec (callTables := P.callTables) hss hwg hlen hm
            cases hrep : replayEvents f0 sp P.roBase m0 #[] #[] #[] st1.events.toList with
            | none =>
              rw [hrep] at hspec
              rw [hrf, run, hstep_eq, hspec] at hdone; cases hdone
            | some tup =>
              rcases tup with ⟨m1, l1, d1, p1⟩
              rw [hrep] at hspec
              rcases hspec with ⟨f1, hex1, hm1⟩
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1, mem := m1 }
              have hst1 : step P s = .next s1 := by rw [hstep_eq]; exact hex1
              have hdone1 : run P (remFuel - 1) s1 = .done res m' := by
                rw [hrf, run, hst1] at hdone; exact hdone
              have hlen1 : s1.frame.length = fn.numSlots.toNat := by
                have h1 := hm1.env_size
                have h0 := hm.env_size
                have hs : st1.env.size = st.env.size := stepSym_env_size hss
                dsimp only [s1]; omega
              have ih := (runSymSrcAux_sound_aux hfit hwfR fuel (cur + 1) true st1 exit s1 l1 d1 p1
                (remFuel - 1) res m' hrun (by dsimp only [s1]; omega) hlen1 hsp hm1 hdone1).1 rfl
              have lift : ∀ {n : Nat} {sEnd : AVM.State},
                  runSteps P n s1 = some sEnd → runSteps P (n + 1) s = some sEnd := by
                intro n sEnd hn
                rw [show n + 1 = 1 + n by omega]
                exact runSteps_add (runSteps_one hst1) hn
              cases exit with
              | syncPt kEnd stEnd =>
                rcases ih with ⟨stN, sE, lE, dE, pE, hleN, hrN, hpcE, hrcE, hstkE, hmE⟩
                exact ⟨fun _ => ⟨stN + 1, sE, lE, dE, pE, by omega,
                         lift hrN, hpcE, hrcE, hstkE, hmE⟩,
                       fun _ => .syncPt (stN + 1) (Nat.zero_lt_succ _) (by omega) sE lE dE pE
                         (lift hrN) hpcE hrcE hstkE hmE⟩
              | branch brOff stEnd cond trueRaw falseRaw =>
                rcases ih with ⟨stN, sE, lE, dE, pE, _, hleN, hrN, hpcE, hrcE, hstkE, hmE⟩
                exact ⟨fun _ => ⟨stN + 1, sE, lE, dE, pE, Nat.zero_lt_succ _, by omega,
                         lift hrN, hpcE, hrcE, hstkE, hmE⟩,
                       fun _ => .branch (stN + 1) (Nat.zero_lt_succ _) (by omega) sE lE dE pE
                         (lift hrN) hpcE hrcE hstkE hmE⟩
              | call callOff stEnd fnIdx ab rb =>
                rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                         lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                       fun _ => .call (pf + 1) (by omega) sA lA dA pA
                         (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
              | callTable callOff stEnd ti ix ab rb ar rc =>
                rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                         lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                       fun _ => .callTable (pf + 1) (by omega) sA lA dA pA
                         (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
              | callInd callOff stEnd ptr ab rb ar rc =>
                rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                         lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                       fun _ => .callInd (pf + 1) (by omega) sA lA dA pA
                         (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
              | ret retOff stEnd rb =>
                rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                         lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                       fun _ => .ret (pf + 1) (by omega) sA lA dA pA
                         (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
              | trap => exact ⟨fun _ => ih, fun _ => ih.elim⟩
          · simp only [hnext, ↓reduceIte] at hrun; cases hrun
        | none =>
          rw [hss] at hrun; dsimp only at hrun
          cases hins0C : ins0 with
          | core c =>
            cases c with
            | jmp tgt0 =>
              rw [hins0C] at hrun
              by_cases htlt : tgt0.toNat <
                  (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)).size
              · simp only [htlt, ↓reduceIte] at hrun
                obtain ⟨tgtG, hinsG_eq, htgt_eq⟩ :=
                  rebaseInstr0_jmp_iff rfl rfl hwg (hins0.symm.trans hins0C)
                let s1 : AVM.State := { s with pc := tgtG.toNat }
                have hst1 : step P s = .next s1 := by
                  rw [hstep_eq, hinsG_eq]; rfl
                have hdone1 : run P (remFuel - 1) s1 = .done res m' := by
                  rw [hrf, run, hst1] at hdone; exact hdone
                have ih := (runSymSrcAux_sound_aux hfit hwfR fuel tgt0.toNat true st exit s1 l d p
                  (remFuel - 1) res m' hrun htgt_eq hlen hsp hm hdone1).1 rfl
                have lift : ∀ {n : Nat} {sEnd : AVM.State},
                    runSteps P n s1 = some sEnd → runSteps P (n + 1) s = some sEnd := by
                  intro n sEnd hn
                  rw [show n + 1 = 1 + n by omega]
                  exact runSteps_add (runSteps_one hst1) hn
                cases exit with
                | syncPt kEnd stEnd =>
                  rcases ih with ⟨stN, sE, lE, dE, pE, hleN, hrN, hpcE, hrcE, hstkE, hmE⟩
                  exact ⟨fun _ => ⟨stN + 1, sE, lE, dE, pE, by omega,
                           lift hrN, hpcE, hrcE, hstkE, hmE⟩,
                         fun _ => .syncPt (stN + 1) (Nat.zero_lt_succ _) (by omega) sE lE dE pE
                           (lift hrN) hpcE hrcE hstkE hmE⟩
                | branch brOff stEnd cond trueRaw falseRaw =>
                  rcases ih with ⟨stN, sE, lE, dE, pE, _, hleN, hrN, hpcE, hrcE, hstkE, hmE⟩
                  exact ⟨fun _ => ⟨stN + 1, sE, lE, dE, pE, Nat.zero_lt_succ _, by omega,
                           lift hrN, hpcE, hrcE, hstkE, hmE⟩,
                         fun _ => .branch (stN + 1) (Nat.zero_lt_succ _) (by omega) sE lE dE pE
                           (lift hrN) hpcE hrcE hstkE hmE⟩
                | call callOff stEnd fnIdx ab rb =>
                  rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                  exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                           lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                         fun _ => .call (pf + 1) (by omega) sA lA dA pA
                           (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
                | callTable callOff stEnd ti ix ab rb ar rc =>
                  rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                  exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                           lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                         fun _ => .callTable (pf + 1) (by omega) sA lA dA pA
                           (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
                | callInd callOff stEnd ptr ab rb ar rc =>
                  rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                  exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                           lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                         fun _ => .callInd (pf + 1) (by omega) sA lA dA pA
                           (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
                | ret retOff stEnd rb =>
                  rcases ih with ⟨pf, sA, lA, dA, pA, hltP, hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩
                  exact ⟨fun _ => ⟨pf + 1, sA, lA, dA, pA, by omega,
                           lift hrP, hpcA, hcdA, hrcA, hstkA, hmA⟩,
                         fun _ => .ret (pf + 1) (by omega) sA lA dA pA
                           (lift hrP) hpcA hcdA hrcA hstkA hmA⟩
                | trap => exact ⟨fun _ => ih, fun _ => ih.elim⟩
              · simp only [htlt, ↓reduceIte] at hrun; cases hrun
            | bcall fnIdx ab rb =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P.code[s.pc]? = some (.core (.bcall fnIdx ab rb)) := by
                rw [hpc, hcg, rebaseInstr0_bcall_eq (hins0.symm.trans hins0C)]
              exact ⟨fun _ => ⟨0, s, l, d, p, hposFuel, rfl, hpc, hcg', rfl, rfl, hm⟩,
                     fun _ => .call 0 hposFuel s l d p rfl hpc hcg' rfl rfl hm⟩
            | bcallt ti ix ab rb ar rc =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P.code[s.pc]? = some (.core (.bcallt ti ix ab rb ar rc)) := by
                rw [hpc, hcg, rebaseInstr0_bcallt_eq (hins0.symm.trans hins0C)]
              exact ⟨fun _ => ⟨0, s, l, d, p, hposFuel, rfl, hpc, hcg', rfl, rfl, hm⟩,
                     fun _ => .callTable 0 hposFuel s l d p rfl hpc hcg' rfl rfl hm⟩
            | bcalli ptr ab rb ar rc =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P.code[s.pc]? = some (.core (.bcalli ptr ab rb ar rc)) := by
                rw [hpc, hcg, rebaseInstr0_bcalli_eq (hins0.symm.trans hins0C)]
              exact ⟨fun _ => ⟨0, s, l, d, p, hposFuel, rfl, hpc, hcg', rfl, rfl, hm⟩,
                     fun _ => .callInd 0 hposFuel s l d p rfl hpc hcg' rfl rfl hm⟩
            | bret rb =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P.code[s.pc]? = some (.core (.bret rb)) := by
                rw [hpc, hcg, rebaseInstr0_bret_eq (hins0.symm.trans hins0C)]
              exact ⟨fun _ => ⟨0, s, l, d, p, hposFuel, rfl, hpc, hcg', rfl, rfl, hm⟩,
                     fun _ => .ret 0 hposFuel s l d p rfl hpc hcg' rfl rfl hm⟩
            | trap =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have htrap : execIns P.fns insG s P.callTables sp P.roBase = .trap := by
                rw [rebaseInstr0_trap_eq (hins0.symm.trans hins0C)]; rfl
              rw [hrf, run, hstep_eq, htrap] at hdone; cases hdone
            | _ =>
              rw [hins0C] at hrun
              cases hbr : stepSymBranch (.core _) st with
              | none => rw [hbr] at hrun; cases hrun
              | some brTup =>
                rcases brTup with ⟨st1, cond, trueRaw⟩
                rw [hbr] at hrun
                by_cases hnext : cur + 1 <
              (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)).size
                · simp only [hnext, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
                  have hbr' : stepSymBranch (rebaseInstr0 fn.entry.toNat fn.codeLen.toNat insG) st =
                      some (st1, cond, trueRaw) := by rw [← hins0, hins0C]; exact hbr
                  have hspec := stepSymBranch_spec (callTables := P.callTables) hbr' hwg hlen hm
                  cases hrep : replayEvents f0 sp P.roBase m0 #[] #[] #[] st1.events.toList with
                  | none =>
                    rw [hrep] at hspec; rw [hrf, run, hstep_eq, hspec] at hdone; cases hdone
                  | some tup =>
                    rcases tup with ⟨m1, l1, d1, p1⟩
                    rw [hrep] at hspec; rcases hspec with ⟨f1, hex1, hm1⟩
                    let s1 : AVM.State :=
                      { s with
                        pc := if evalSymCond f0 sp l1 d1 p1 cond then
                            fn.entry.toNat + trueRaw else s.pc + 1
                        frame := f1, mem := m1 }
                    have hst1 : step P s = .next s1 := by rw [hstep_eq]; exact hex1
                    have hpc1 : s1.pc = fn.entry.toNat +
                        (if evalSymCond f0 sp l1 d1 p1 cond then trueRaw else cur + 1) := by
                      dsimp only [s1]
                      cases evalSymCond f0 sp l1 d1 p1 cond <;> simp [hpc, Nat.add_assoc]
                    exact ⟨fun _ => ⟨1, s1, l1, d1, p1, Nat.zero_lt_one, hposFuel,
                             runSteps_one hst1, hpc1, rfl, rfl, hm1⟩,
                           fun _ => .branch 1 Nat.zero_lt_one hposFuel s1 l1 d1 p1
                             (runSteps_one hst1) hpc1 rfl rfl hm1⟩
                · simp only [hnext, ↓reduceIte] at hrun; cases hrun
          | opt _ | amode _ =>
            rw [hins0C] at hss; simp [stepSym] at hss
          | fbr f =>
            rw [hins0C] at hrun
            cases hbr : stepSymBranch (.fbr f) st with
            | none => rw [hbr] at hrun; cases hrun
            | some brTup =>
              rcases brTup with ⟨st1, cond, trueRaw⟩
              rw [hbr] at hrun
              by_cases hnext : cur + 1 <
                  (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)).size
              · simp only [hnext, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
                have hbr' : stepSymBranch (rebaseInstr0 fn.entry.toNat fn.codeLen.toNat insG) st =
                    some (st1, cond, trueRaw) := by rw [← hins0, hins0C]; exact hbr
                have hspec := stepSymBranch_spec (callTables := P.callTables) hbr' hwg hlen hm
                cases hrep : replayEvents f0 sp P.roBase m0 #[] #[] #[] st1.events.toList with
                | none =>
                  rw [hrep] at hspec; rw [hrf, run, hstep_eq, hspec] at hdone; cases hdone
                | some tup =>
                  rcases tup with ⟨m1, l1, d1, p1⟩
                  rw [hrep] at hspec; rcases hspec with ⟨f1, hex1, hm1⟩
                  let s1 : AVM.State :=
                    { s with
                      pc := if evalSymCond f0 sp l1 d1 p1 cond then
                            fn.entry.toNat + trueRaw else s.pc + 1
                      frame := f1, mem := m1 }
                  have hst1 : step P s = .next s1 := by rw [hstep_eq]; exact hex1
                  have hpc1 : s1.pc = fn.entry.toNat +
                      (if evalSymCond f0 sp l1 d1 p1 cond then trueRaw else cur + 1) := by
                    dsimp only [s1]
                    cases evalSymCond f0 sp l1 d1 p1 cond <;> simp [hpc, Nat.add_assoc]
                  exact ⟨fun _ => ⟨1, s1, l1, d1, p1, Nat.zero_lt_one, hposFuel,
                           runSteps_one hst1, hpc1, rfl, rfl, hm1⟩,
                         fun _ => .branch 1 Nat.zero_lt_one hposFuel s1 l1 d1 p1
                           (runSteps_one hst1) hpc1 rfl rfl hm1⟩
              · simp only [hnext, ↓reduceIte] at hrun; cases hrun

/-- Top-level soundness of `runSymSrcAux` starting from a sync point (`stepped = false`). -/
theorem runSymSrcAux_sound {P : Prog} {fn : FnInfo} {sync : Array (Option Nat)}
    {fuel cur remFuel : Nat} {exit : SymExit} {sp : UInt64}
    {s : AVM.State} {res : List UInt64} {m' : Mem 64}
    (hfit : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hwfR : wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true)
    (hrun : runSymSrcAux (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn))
      sync fuel cur false (SymState.init fn.numSlots.toNat) = some exit)
    (hpc : s.pc = fn.entry.toNat + cur)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (hsp : ∀ pc, fn.entry.toNat ≤ pc → pc < fn.entry.toNat + fn.codeLen.toNat →
      P.evalSp pc (s.stk.map (·.pc)) = sp)
    (hdone : run P remFuel s = .done res m') :
    SrcRunOutcome P fn s.frame sp s.mem s remFuel exit := by
  have hlt16 : s.frame.length < 2 ^ 16 := hlen ▸ UInt16.toNat_lt fn.numSlots
  have hm0 : SymMatch s.frame sp P.roBase s.mem (SymState.init fn.numSlots.toNat)
      s.frame s.mem #[] #[] #[] :=
    hlen ▸ SymMatch.init hlt16
  exact (runSymSrcAux_sound_aux hfit hwfR fuel cur false (SymState.init fn.numSlots.toNat)
    exit s #[] #[] #[] remFuel res m' hrun hpc hlen hsp hm0 hdone).2 rfl

/-- Extract `st.events` prefix relationship from `runSymDstAux`. -/
theorem runSymDstAux_events_prefix {dst : Array Instr} {dstLeaders : Array Bool} :
    ∀ (fuel cur : Nat) (stepped : Bool) (st : SymState) (exit : SymExit),
      runSymDstAux dst dstLeaders fuel cur stepped st = some exit →
      match exit with
      | .syncPt _ stEnd | .branch _ stEnd _ _ _ | .call _ stEnd _ _ _
      | .callTable _ stEnd _ _ _ _ _ _ | .callInd _ stEnd _ _ _ _ _ | .ret _ stEnd _ =>
        ∃ suf, stEnd.events.toList = st.events.toList ++ suf
      | .trap => True
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, cur, stepped, st, exit, h => by
    unfold runSymDstAux at h
    by_cases hstop : (stepped && dstLeaders.getD cur false) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨[], by simp⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at h
      cases hget : dst[cur]? with
      | none => rw [hget] at h; cases h
      | some ins =>
        rw [hget] at h; dsimp only at h
        cases hss : stepSym ins st with
        | some st1 =>
          rw [hss] at h; dsimp only at h
          by_cases hnext : cur + 1 < dst.size
          · simp only [hnext, ↓reduceIte] at h
            obtain ⟨suf1, hsuf1⟩ := stepSym_events_prefix hss
            have ih := runSymDstAux_events_prefix fuel (cur + 1) true st1 exit h
            cases exit with
            | trap => trivial
            | syncPt _ stEnd | branch _ stEnd _ _ _ | call _ stEnd _ _ _
            | callTable _ stEnd _ _ _ _ _ _ | callInd _ stEnd _ _ _ _ _ | ret _ stEnd _ =>
              rcases ih with ⟨suf2, hsuf2⟩
              exact ⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩
          · simp only [hnext, ↓reduceIte] at h; cases h
        | none =>
          rw [hss] at h; dsimp only at h
          cases ins with
          | core c =>
            cases c with
            | jmp tgt =>
              by_cases ht : tgt.toNat < dst.size
              · simp only [ht, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨[], by simp⟩
              · simp only [ht, ↓reduceIte] at h; cases h
            | bcall _ _ _ | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ | bret _ =>
              simp only [Option.some.injEq] at h; subst h; exact ⟨[], by simp⟩
            | trap => simp only [Option.some.injEq] at h; subst h; trivial
            | _ =>
              cases hbr : stepSymBranch (.core _) st with
              | none => rw [hbr] at h; cases h
              | some brTup =>
                rcases brTup with ⟨st1, cond, trueRaw⟩
                rw [hbr] at h
                by_cases hnext : cur + 1 < dst.size
                · simp only [hnext, ↓reduceIte, Option.some.injEq] at h; subst h
                  exact stepSymBranch_events_prefix hbr
                · simp only [hnext, ↓reduceIte] at h; cases h
          | opt _ | amode _ => simp [stepSym] at hss
          | fbr f =>
            cases hbr : stepSymBranch (.fbr f) st with
            | none => rw [hbr] at h; cases h
            | some brTup =>
              rcases brTup with ⟨st1, cond, trueRaw⟩
              rw [hbr] at h
              by_cases hnext : cur + 1 < dst.size
              · simp only [hnext, ↓reduceIte, Option.some.injEq] at h; subst h
                exact stepSymBranch_events_prefix hbr
              · simp only [hnext, ↓reduceIte] at h; cases h

/-- Target-side execution witness returned by `runSymDstAux_sound`. -/
inductive DstRunOutcome (P' : Prog) (fn' : FnInfo) (f0' : List UInt64) (sp : UInt64) (m0 : Mem 64)
    (s' : AVM.State) : SymExit → Prop where
  | syncPt {jEnd : Nat} {stEnd : SymState} (steps : Nat) (s1' : AVM.State)
      (l1 d1 p1 : Array UInt64)
      (hrun : runSteps P' steps s' = some s1')
      (hpc : s1'.pc = fn'.entry.toNat + jEnd)
      (hrc : s1'.retCount = s'.retCount) (hstk : s1'.stk = s'.stk)
      (hm : SymMatch f0' sp P'.roBase m0 stEnd s1'.frame s1'.mem l1 d1 p1) :
      DstRunOutcome P' fn' f0' sp m0 s' (.syncPt jEnd stEnd)
  | branch {brOff : Nat} {stEnd : SymState} {cond : SymCond} {jTrue jFalse : Nat}
      (steps : Nat) (s1' : AVM.State) (l1 d1 p1 : Array UInt64)
      (hrun : runSteps P' steps s' = some s1')
      (hpc : s1'.pc = fn'.entry.toNat +
        (if evalSymCond f0' sp l1 d1 p1 cond then jTrue else jFalse))
      (hrc : s1'.retCount = s'.retCount) (hstk : s1'.stk = s'.stk)
      (hm : SymMatch f0' sp P'.roBase m0 stEnd s1'.frame s1'.mem l1 d1 p1) :
      DstRunOutcome P' fn' f0' sp m0 s' (.branch brOff stEnd cond jTrue jFalse)
  | call {callOff : Nat} {stEnd : SymState} {fnIdx : UInt32} {argBase retBase : Slot}
      (pref : Nat) (s'A : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P' pref s' = some s'A)
      (hpc : s'A.pc = fn'.entry.toNat + callOff)
      (hcode : P'.code[s'A.pc]? = some (.core (.bcall fnIdx argBase retBase)))
      (hrc : s'A.retCount = s'.retCount) (hstk : s'A.stk = s'.stk)
      (hm : SymMatch f0' sp P'.roBase m0 stEnd s'A.frame s'A.mem lA dA pA) :
      DstRunOutcome P' fn' f0' sp m0 s' (.call callOff stEnd fnIdx argBase retBase)
  | callTable {callOff : Nat} {stEnd : SymState} {tblIdx : UInt32}
      {idxSlot argBase retBase : Slot} {arity retCount : UInt16}
      (pref : Nat) (s'A : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P' pref s' = some s'A)
      (hpc : s'A.pc = fn'.entry.toNat + callOff)
      (hcode : P'.code[s'A.pc]? =
        some (.core (.bcallt tblIdx idxSlot argBase retBase arity retCount)))
      (hrc : s'A.retCount = s'.retCount) (hstk : s'A.stk = s'.stk)
      (hm : SymMatch f0' sp P'.roBase m0 stEnd s'A.frame s'A.mem lA dA pA) :
      DstRunOutcome P' fn' f0' sp m0 s'
        (.callTable callOff stEnd tblIdx idxSlot argBase retBase arity retCount)
  | callInd {callOff : Nat} {stEnd : SymState}
      {ptrSlot argBase retBase : Slot} {arity retCount : UInt16}
      (pref : Nat) (s'A : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P' pref s' = some s'A)
      (hpc : s'A.pc = fn'.entry.toNat + callOff)
      (hcode : P'.code[s'A.pc]? =
        some (.core (.bcalli ptrSlot argBase retBase arity retCount)))
      (hrc : s'A.retCount = s'.retCount) (hstk : s'A.stk = s'.stk)
      (hm : SymMatch f0' sp P'.roBase m0 stEnd s'A.frame s'A.mem lA dA pA) :
      DstRunOutcome P' fn' f0' sp m0 s'
        (.callInd callOff stEnd ptrSlot argBase retBase arity retCount)
  | ret {retOff : Nat} {stEnd : SymState} {resBase : Slot}
      (pref : Nat) (s'A : AVM.State) (lA dA pA : Array UInt64)
      (hrun : runSteps P' pref s' = some s'A)
      (hpc : s'A.pc = fn'.entry.toNat + retOff)
      (hcode : P'.code[s'A.pc]? = some (.core (.bret resBase)))
      (hrc : s'A.retCount = s'.retCount) (hstk : s'A.stk = s'.stk)
      (hm : SymMatch f0' sp P'.roBase m0 stEnd s'A.frame s'A.mem lA dA pA) :
      DstRunOutcome P' fn' f0' sp m0 s' (.ret retOff stEnd resBase)

/-- Replay events helper: if `replayEvents ... (es1 ++ es2) = some _`, then `replayEvents ... es1`
is `some _`. -/
private theorem replayEvents_prefix_some {f0 : List UInt64} {sp roBase : UInt64} {m0 : Mem 64}
    {es1 es2 : List SymEvent} {res : Mem 64 × Array UInt64 × Array UInt64 × Array UInt64}
    (h : replayEvents f0 sp roBase m0 #[] #[] #[] (es1 ++ es2) = some res) :
    ∃ r1, replayEvents f0 sp roBase m0 #[] #[] #[] es1 = some r1 := by
  rw [replayEvents_append] at h
  cases h1 : replayEvents f0 sp roBase m0 #[] #[] #[] es1 with
  | none => rw [h1] at h; cases h
  | some r1 => exact ⟨r1, rfl⟩

private theorem runSymDstAux_sound_aux {P' : Prog} {fn' : FnInfo}
    {dstLeaders : Array Bool} {f0' : List UInt64} {sp : UInt64} {m0 : Mem 64}
    (hfit : fn'.entry.toNat + fn'.codeLen.toNat ≤ P'.code.size)
    (hwfR : wfRange P'.code P'.fns fn' fn'.entry.toNat fn'.codeLen.toNat = true) :
    ∀ (fuel cur : Nat) (stepped : Bool) (st : SymState) (exit : SymExit)
      (s' : AVM.State) (l d p : Array UInt64)
      (endRes : Mem 64 × Array UInt64 × Array UInt64 × Array UInt64),
      runSymDstAux (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn'))
        dstLeaders fuel cur stepped st = some exit →
      s'.pc = fn'.entry.toNat + cur →
      s'.frame.length = fn'.numSlots.toNat →
      (∀ pc, fn'.entry.toNat ≤ pc → pc < fn'.entry.toNat + fn'.codeLen.toNat →
        P'.evalSp pc (s'.stk.map (·.pc)) = sp) →
      SymMatch f0' sp P'.roBase m0 st s'.frame s'.mem l d p →
      (match exit with
       | .syncPt _ stEnd | .branch _ stEnd _ _ _ | .call _ stEnd _ _ _
       | .callTable _ stEnd _ _ _ _ _ _ | .callInd _ stEnd _ _ _ _ _ | .ret _ stEnd _ =>
         replayEvents f0' sp P'.roBase m0 #[] #[] #[] stEnd.events.toList = some endRes
       | .trap => False) →
      DstRunOutcome P' fn' f0' sp m0 s' exit
  | 0, _, _, _, _, _, _, _, _, _, hrun, _, _, _, _, _ => by cases hrun
  | fuel + 1, cur, stepped, st, exit, s', l, d, p, endRes,
      hrun, hpc, hlen, hsp, hm, hrepEnd => by
    unfold runSymDstAux at hrun
    by_cases hstop : (stepped && dstLeaders.getD cur false) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
      exact .syncPt 0 s' l d p rfl hpc rfl rfl hm
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hget : (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat
          (extractSlice P'.code fn'))[cur]? with
      | none => rw [hget] at hrun; cases hrun
      | some ins0 =>
        rw [hget] at hrun; dsimp only at hrun
        obtain ⟨insG, hcur_lt, hcg, hwg, hins0⟩ := code_get_of_rebase hfit hwfR hget
        have hstep_eq : step P' s' = execIns P'.fns insG s' P'.callTables sp P'.roBase := by
          dsimp only [step]; rw [hpc, hcg, hsp (fn'.entry.toNat + cur) (by omega) (by omega)]
        cases hss : stepSym ins0 st with
        | some st1 =>
          rw [hss] at hrun; dsimp only at hrun
          by_cases hnext : cur + 1 <
              (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')).size
          · simp only [hnext, ↓reduceIte] at hrun
            have hins_eq : ins0 = insG := by
              rw [hins0] at hss ⊢; exact rebaseInstr0_eq_of_stepSym hss
            rw [hins_eq] at hss
            have hpref := runSymDstAux_events_prefix fuel (cur + 1) true st1 exit hrun
            have hrep1 :
                ∃ r1, replayEvents f0' sp P'.roBase m0 #[] #[] #[] st1.events.toList = some r1 := by
              cases exit with
              | trap => exact hrepEnd.elim
              | syncPt _ stEnd | branch _ stEnd _ _ _ | call _ stEnd _ _ _
              | callTable _ stEnd _ _ _ _ _ _ | callInd _ stEnd _ _ _ _ _ | ret _ stEnd _ =>
                dsimp only at hpref hrepEnd
                rcases hpref with ⟨suf, hsuf⟩
                rw [hsuf] at hrepEnd
                exact replayEvents_prefix_some hrepEnd
            rcases hrep1 with ⟨⟨m1, l1, d1, p1⟩, hrep1⟩
            have hspec := stepSym_spec (callTables := P'.callTables) hss hwg hlen hm
            rw [hrep1] at hspec
            rcases hspec with ⟨f1, hex1, hm1⟩
            let s1' : AVM.State := { s' with pc := s'.pc + 1, frame := f1, mem := m1 }
            have hst1 : step P' s' = .next s1' := by rw [hstep_eq]; exact hex1
            have hlen1 : s1'.frame.length = fn'.numSlots.toNat := by
              have h1 := hm1.env_size
              have h0 := hm.env_size
              have hs : st1.env.size = st.env.size := stepSym_env_size hss
              dsimp only [s1']; omega
            have ih := runSymDstAux_sound_aux hfit hwfR fuel (cur + 1) true st1 exit s1' l1 d1 p1
              endRes hrun (by dsimp only [s1']; omega) hlen1 hsp hm1 hrepEnd
            have lift : ∀ {n : Nat} {sE : AVM.State},
                runSteps P' n s1' = some sE → runSteps P' (n + 1) s' = some sE := by
              intro n sE hn
              rw [show n + 1 = 1 + n by omega]
              exact runSteps_add (runSteps_one hst1) hn
            cases ih with
            | syncPt n sE lE dE pE hrN hpcE hrcE hstkE hmE =>
              exact .syncPt (n + 1) sE lE dE pE (lift hrN) hpcE hrcE hstkE hmE
            | branch n sE lE dE pE hrN hpcE hrcE hstkE hmE =>
              exact .branch (n + 1) sE lE dE pE (lift hrN) hpcE hrcE hstkE hmE
            | call pf s'A lA dA pA hrP hpcA hcdA hrcA hstkA hmA =>
              exact .call (pf + 1) s'A lA dA pA (lift hrP) hpcA hcdA hrcA hstkA hmA
            | callTable pf s'A lA dA pA hrP hpcA hcdA hrcA hstkA hmA =>
              exact .callTable (pf + 1) s'A lA dA pA (lift hrP) hpcA hcdA hrcA hstkA hmA
            | callInd pf s'A lA dA pA hrP hpcA hcdA hrcA hstkA hmA =>
              exact .callInd (pf + 1) s'A lA dA pA (lift hrP) hpcA hcdA hrcA hstkA hmA
            | ret pf s'A lA dA pA hrP hpcA hcdA hrcA hstkA hmA =>
              exact .ret (pf + 1) s'A lA dA pA (lift hrP) hpcA hcdA hrcA hstkA hmA
          · simp only [hnext, ↓reduceIte] at hrun; cases hrun
        | none =>
          rw [hss] at hrun; dsimp only at hrun
          cases hins0C : ins0 with
          | core c =>
            cases c with
            | jmp tgt0 =>
              rw [hins0C] at hrun
              by_cases htlt : tgt0.toNat <
                  (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')).size
              · simp only [htlt, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
                obtain ⟨tgtG, hinsG_eq, htgt_eq⟩ :=
                  rebaseInstr0_jmp_iff rfl rfl hwg (hins0.symm.trans hins0C)
                let s1' : AVM.State := { s' with pc := tgtG.toNat }
                have hst1 : step P' s' = .next s1' := by rw [hstep_eq, hinsG_eq]; rfl
                exact .syncPt 1 s1' l d p (runSteps_one hst1) htgt_eq rfl rfl hm
              · simp only [htlt, ↓reduceIte] at hrun; cases hrun
            | bcall fnIdx ab rb =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P'.code[s'.pc]? = some (.core (.bcall fnIdx ab rb)) := by
                rw [hpc, hcg, rebaseInstr0_bcall_eq (hins0.symm.trans hins0C)]
              exact .call 0 s' l d p rfl hpc hcg' rfl rfl hm
            | bcallt ti ix ab rb ar rc =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P'.code[s'.pc]? = some (.core (.bcallt ti ix ab rb ar rc)) := by
                rw [hpc, hcg, rebaseInstr0_bcallt_eq (hins0.symm.trans hins0C)]
              exact .callTable 0 s' l d p rfl hpc hcg' rfl rfl hm
            | bcalli ptr ab rb ar rc =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P'.code[s'.pc]? = some (.core (.bcalli ptr ab rb ar rc)) := by
                rw [hpc, hcg, rebaseInstr0_bcalli_eq (hins0.symm.trans hins0C)]
              exact .callInd 0 s' l d p rfl hpc hcg' rfl rfl hm
            | bret rb =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              have hcg' : P'.code[s'.pc]? = some (.core (.bret rb)) := by
                rw [hpc, hcg, rebaseInstr0_bret_eq (hins0.symm.trans hins0C)]
              exact .ret 0 s' l d p rfl hpc hcg' rfl rfl hm
            | trap =>
              rw [hins0C] at hrun; simp only [Option.some.injEq] at hrun; subst hrun
              exact hrepEnd.elim
            | _ =>
              rw [hins0C] at hrun
              cases hbr : stepSymBranch (.core _) st with
              | none => rw [hbr] at hrun; cases hrun
              | some brTup =>
                rcases brTup with ⟨st1, cond, trueRaw⟩
                rw [hbr] at hrun
                by_cases hnext : cur + 1 <
              (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')).size
                · simp only [hnext, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
                  have hbr' : stepSymBranch
                      (rebaseInstr0 fn'.entry.toNat fn'.codeLen.toNat insG) st =
                      some (st1, cond, trueRaw) := by rw [← hins0, hins0C]; exact hbr
                  have hspec := stepSymBranch_spec (callTables := P'.callTables) hbr' hwg hlen hm
                  rcases endRes with ⟨m1, l1, d1, p1⟩
                  rw [hrepEnd] at hspec; rcases hspec with ⟨f1, hex1, hm1⟩
                  let s1' : AVM.State :=
                    { s' with
                      pc := if evalSymCond f0' sp l1 d1 p1 cond then
                          fn'.entry.toNat + trueRaw else s'.pc + 1
                      frame := f1, mem := m1 }
                  have hst1 : step P' s' = .next s1' := by rw [hstep_eq]; exact hex1
                  have hpc1 : s1'.pc = fn'.entry.toNat +
                      (if evalSymCond f0' sp l1 d1 p1 cond then trueRaw else cur + 1) := by
                    dsimp only [s1']
                    cases evalSymCond f0' sp l1 d1 p1 cond <;> simp [hpc, Nat.add_assoc]
                  exact .branch 1 s1' l1 d1 p1 (runSteps_one hst1) hpc1 rfl rfl hm1
                · simp only [hnext, ↓reduceIte] at hrun; cases hrun
          | opt _ | amode _ =>
            rw [hins0C] at hss; simp [stepSym] at hss
          | fbr f =>
            rw [hins0C] at hrun
            cases hbr : stepSymBranch (.fbr f) st with
            | none => rw [hbr] at hrun; cases hrun
            | some brTup =>
              rcases brTup with ⟨st1, cond, trueRaw⟩
              rw [hbr] at hrun
              by_cases hnext : cur + 1 <
                  (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn')).size
              · simp only [hnext, ↓reduceIte, Option.some.injEq] at hrun; subst hrun
                have hbr' : stepSymBranch
                      (rebaseInstr0 fn'.entry.toNat fn'.codeLen.toNat insG) st =
                    some (st1, cond, trueRaw) := by rw [← hins0, hins0C]; exact hbr
                have hspec := stepSymBranch_spec (callTables := P'.callTables) hbr' hwg hlen hm
                rcases endRes with ⟨m1, l1, d1, p1⟩
                rw [hrepEnd] at hspec; rcases hspec with ⟨f1, hex1, hm1⟩
                let s1' : AVM.State :=
                  { s' with
                    pc := if evalSymCond f0' sp l1 d1 p1 cond then
                          fn'.entry.toNat + trueRaw else s'.pc + 1
                    frame := f1, mem := m1 }
                have hst1 : step P' s' = .next s1' := by rw [hstep_eq]; exact hex1
                have hpc1 : s1'.pc = fn'.entry.toNat +
                    (if evalSymCond f0' sp l1 d1 p1 cond then trueRaw else cur + 1) := by
                  dsimp only [s1']
                  cases evalSymCond f0' sp l1 d1 p1 cond <;> simp [hpc, Nat.add_assoc]
                exact .branch 1 s1' l1 d1 p1 (runSteps_one hst1) hpc1 rfl rfl hm1
              · simp only [hnext, ↓reduceIte] at hrun; cases hrun

/-- Top-level soundness of `runSymDstAux` starting from `(s', j)`. -/
theorem runSymDstAux_sound {P' : Prog} {fn' : FnInfo} {dstLeaders : Array Bool}
    {fuel cur : Nat} {exit : SymExit} {sp : UInt64} {s' : AVM.State}
    {endRes : Mem 64 × Array UInt64 × Array UInt64 × Array UInt64}
    (hfit : fn'.entry.toNat + fn'.codeLen.toNat ≤ P'.code.size)
    (hwfR : wfRange P'.code P'.fns fn' fn'.entry.toNat fn'.codeLen.toNat = true)
    (hrun : runSymDstAux (rebaseSlice0 fn'.entry.toNat fn'.codeLen.toNat (extractSlice P'.code fn'))
      dstLeaders fuel cur false (SymState.init fn'.numSlots.toNat) = some exit)
    (hpc : s'.pc = fn'.entry.toNat + cur)
    (hlen : s'.frame.length = fn'.numSlots.toNat)
    (hsp : ∀ pc, fn'.entry.toNat ≤ pc → pc < fn'.entry.toNat + fn'.codeLen.toNat →
      P'.evalSp pc (s'.stk.map (·.pc)) = sp)
    (hrepEnd : match exit with
       | .syncPt _ stEnd | .branch _ stEnd _ _ _ | .call _ stEnd _ _ _
       | .callTable _ stEnd _ _ _ _ _ _ | .callInd _ stEnd _ _ _ _ _ | .ret _ stEnd _ =>
         replayEvents s'.frame sp P'.roBase s'.mem #[] #[] #[] stEnd.events.toList = some endRes
       | .trap => False) :
    DstRunOutcome P' fn' s'.frame sp s'.mem s' exit := by
  have hlt16 : s'.frame.length < 2 ^ 16 := hlen ▸ UInt16.toNat_lt fn'.numSlots
  have hm0 : SymMatch s'.frame sp P'.roBase s'.mem (SymState.init fn'.numSlots.toNat)
      s'.frame s'.mem #[] #[] #[] :=
    hlen ▸ SymMatch.init hlt16
  exact runSymDstAux_sound_aux hfit hwfR fuel cur false (SymState.init fn'.numSlots.toNat)
    exit s' #[] #[] #[] endRes hrun hpc hlen hsp hm0 (by cases exit <;> exact hrepEnd)

/-- Soundness of `chaseToSync`: executes `hops` unconditional `.jmp` steps in `P` without modifying
`frame`, `mem`, `retCount`, or `stk`, landing on `kEnd` with `sync[kEnd] = some dstTgt`. -/
theorem chaseToSync_sound {P : Prog} {fn : FnInfo} {sync : Array (Option Nat)} {dstTgt : Nat}
    (hfit : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hwfR : wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true) :
    ∀ (fuel cur kEnd remFuel : Nat) (s : AVM.State) (res : List UInt64) (m' : Mem 64),
      chaseToSync (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn))
        sync dstTgt fuel cur = some kEnd →
      s.pc = fn.entry.toNat + cur →
      run P remFuel s = .done res m' →
      sync.getD kEnd none = some dstTgt ∧
      ∃ hops, hops ≤ remFuel ∧
        runSteps P hops s = some { s with pc := fn.entry.toNat + kEnd }
  | 0, cur, kEnd, remFuel, s, _, _, hch, hpc, _ => by
    unfold chaseToSync at hch
    by_cases hs : (sync.getD cur none == some dstTgt) = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hch; subst hch
      refine ⟨beq_iff_eq.mp hs, 0, Nat.zero_le _, ?_⟩
      simp [runSteps, ← hpc]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hch; cases hch
  | fuel + 1, cur, kEnd, remFuel, s, res, m', hch, hpc, hdone => by
    unfold chaseToSync at hch
    by_cases hs : (sync.getD cur none == some dstTgt) = true
    · simp only [hs, ↓reduceIte, Option.some.injEq] at hch; subst hch
      refine ⟨beq_iff_eq.mp hs, 0, Nat.zero_le _, ?_⟩
      simp [runSteps, ← hpc]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hch
      cases hget : (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat
          (extractSlice P.code fn))[cur]? with
      | none => rw [hget] at hch; cases hch
      | some ins0 =>
        rw [hget] at hch
        cases ins0 with
        | core c =>
          cases c with
          | jmp tgt0 =>
            by_cases ht : tgt0.toNat <
                (rebaseSlice0 fn.entry.toNat fn.codeLen.toNat (extractSlice P.code fn)).size
            · simp only [ht, ↓reduceIte] at hch
              obtain ⟨insG, _, hcg, hwg, hins0⟩ := code_get_of_rebase hfit hwfR hget
              obtain ⟨tgtG, hinsG_eq, htgt_eq⟩ := rebaseInstr0_jmp_iff rfl rfl hwg hins0.symm
              have hposFuel : 0 < remFuel := run_succ_of_done hdone
              have hrf : remFuel = (remFuel - 1) + 1 := by omega
              let s1 : AVM.State := { s with pc := tgtG.toNat }
              have hst1 : step P s = .next s1 := by
                dsimp only [step]; rw [hpc, hcg, hinsG_eq]; rfl
              have hdone1 : run P (remFuel - 1) s1 = .done res m' := by
                rw [hrf, run, hst1] at hdone; exact hdone
              obtain ⟨hsync, hops, hle, hrun1⟩ :=
                chaseToSync_sound hfit hwfR fuel tgt0.toNat kEnd
                  (remFuel - 1) s1 res m' hch htgt_eq hdone1
              refine ⟨hsync, hops + 1, by omega, ?_⟩
              rw [show hops + 1 = 1 + hops by omega]
              have h := runSteps_add (runSteps_one hst1) hrun1
              simpa [s1] using h
            · simp only [ht, ↓reduceIte] at hch; cases hch
          | _ => cases hch
        | opt _ | amode _ | fbr _ => cases hch

end LeanQbe.T.FastInterp.RB64
