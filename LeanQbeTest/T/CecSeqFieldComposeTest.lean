/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cec.Seq.Model
import LeanQbe.T.Examples.Cec.Seq.StepMiter
import LeanQbe.T.Examples.Cec.Seq.Compose
import LeanQbe.T.Examples.Cec.Seq.FieldCompose
import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Tests & Axiom Audits for Field-Level Hierarchical CEC (`Cec.Seq.FieldCompose`)

Exercises:
1. 3-submodule valid/ready handshake pipeline (`src ↔ pipe ↔ sink`) with `1024`-bit data
   buses (`6,152` total port bits, bidirectional module-level edges, acyclic per-field
   edges), discharging `checkFieldAcyclic = true` by `rfl` and proving `TraceEquiv` via
   `compose_equiv_of_fieldAcyclic`, plus a non-vacuous multi-cycle trace witness.
2. Batch manifest & instance-reuse composition (`compose_equiv_of_manifest` and
   `compose_reuse_identical_of_fieldAcyclic`) plus `listedFieldDep_lifts_subDep` on a
   3-slot (`2` replicated `1024`-bit lanes + `1` `1024`-bit aggregator) system.
3. `10,000`-bit / `50`-field layout & dependency scale test checked by `rfl`.
4. Kernel `#print axioms` checks (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecSeqFieldComposeTest

open LeanQbe.T.Examples.Cec.Seq

section

/-! ## 1. 3-Submodule `1024`-Bit Valid/Ready Handshake Pipeline (`compose_equiv_of_fieldAcyclic`) -/

/-- Width of the wide data bus in the handshake pipeline. -/
abbrev busW : Nat := 1024

/-- Slot interfaces for `k = 3`:
- Slot 0 (`src`): inputs `[in_ready(1), in_data(1024)]`, outputs `[out_valid(1), out_data(1024)]`.
- Slot 1 (`pipe`): inputs `[up_valid(1), up_data(1024), dn_ready(1)]`,
  outputs `[up_ready(1), dn_valid(1), dn_data(1024)]`.
- Slot 2 (`sink`): inputs `[in_valid(1), in_data(1024)]`,
  outputs `[in_ready(1), obs_data(1024)]`. -/
abbrev hsIfaces : Fin 3 → BlackboxIface
  | ⟨0, _⟩ => ⟨1 + busW, 1 + busW⟩
  | ⟨1, _⟩ => ⟨1 + busW + 1, 1 + 1 + busW⟩
  | ⟨2, _⟩ => ⟨1 + busW, 1 + busW⟩

abbrev srcInLayout : PortLayout (hsIfaces 0).nIn :=
  PortLayout.ofContiguous (1 + busW) #[⟨0, 1⟩, ⟨1, busW⟩] rfl

abbrev srcOutLayout : PortLayout (hsIfaces 0).nOut :=
  PortLayout.ofContiguous (1 + busW) #[⟨0, 1⟩, ⟨1, busW⟩] rfl

abbrev pipeInLayout : PortLayout (hsIfaces 1).nIn :=
  PortLayout.ofContiguous (1 + busW + 1) #[⟨0, 1⟩, ⟨1, busW⟩, ⟨1 + busW, 1⟩] (by decide)

abbrev pipeOutLayout : PortLayout (hsIfaces 1).nOut :=
  PortLayout.ofContiguous (1 + 1 + busW) #[⟨0, 1⟩, ⟨1, 1⟩, ⟨2, busW⟩] rfl

abbrev sinkInLayout : PortLayout (hsIfaces 2).nIn :=
  PortLayout.ofContiguous (1 + busW) #[⟨0, 1⟩, ⟨1, busW⟩] rfl

abbrev sinkOutLayout : PortLayout (hsIfaces 2).nOut :=
  PortLayout.ofContiguous (1 + busW) #[⟨0, 1⟩, ⟨1, busW⟩] rfl

abbrev hsInLayouts : (s : Fin 3) → PortLayout (hsIfaces s).nIn
  | ⟨0, _⟩ => srcInLayout
  | ⟨1, _⟩ => pipeInLayout
  | ⟨2, _⟩ => sinkInLayout

abbrev hsOutLayouts : (s : Fin 3) → PortLayout (hsIfaces s).nOut
  | ⟨0, _⟩ => srcOutLayout
  | ⟨1, _⟩ => pipeOutLayout
  | ⟨2, _⟩ => sinkOutLayout

/-- Golden `src`: `st[0]` = `valid`, `st[1..1024]` = `data`.
When `in_ready` (`inp 0`) is high (or `!valid`), captures `in_data` and sets `valid := true`. -/
abbrev srcGold : SeqCircuit where
  nIn := 1 + busW
  nOut := 1 + busW
  nReg := 1 + busW
  nextState := fun inp st i =>
    let accept := inp 0 || !(st 0)
    if i.val = 0 then (if accept then true else st 0)
    else (if accept then inp i else st i)
  outFn := fun _ st j => st j

/-- Transformed `src`: inverted `valid` flop (`!st[0]`) and bitwise-inverted `data` flops. -/
abbrev srcImpl : SeqCircuit where
  nIn := 1 + busW
  nOut := 1 + busW
  nReg := 1 + busW
  nextState := fun inp st i =>
    let accept := inp 0 || st 0
    if i.val = 0 then (if accept then false else st 0)
    else (if accept then !(inp i) else st i)
  outFn := fun _ st j => !(st j)

abbrev srcCorr : RegCorr (1 + busW) (1 + busW) where
  bitMap i := .goldBit i true

theorem src_stepMiter :
    StepMiterHolds srcGold srcImpl rfl rfl srcCorr.Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hInp : inpI = inp := rfl
  rw [hInp]
  have hInv : ∀ idx : Fin (1 + busW), sI idx = !(sG idx) := by
    intro idx
    simpa [RegCorr.Rel, srcCorr] using hR.1 idx
  have h0 : sI 0 = !(sG 0) := hInv 0
  refine ⟨?_, ⟨?_, trivial⟩, trivial⟩
  · funext j
    simp [hInv j]
  · intro i
    dsimp only [srcCorr, RegCorr.Rel]
    by_cases hi0 : i.val = 0
    · have hiFin : i = 0 := Fin.ext hi0
      subst hiFin
      cases inp 0 <;> cases hs0 : sG 0 <;> simp [h0, hs0]
    · simp only [hi0, ↓reduceIte, Bool.bne_true]
      cases inp 0 <;> cases hs0 : sG 0 <;> simp [h0, hs0, hInv i]

abbrev pipeDnReadyIdx : Fin (1 + busW + 1) := ⟨1 + busW, by decide⟩

/-- Golden `pipe`: 1-entry skid/bypass buffer (`st[0]` = `full`, `st[1..1024]` = `buf_data`).
- `up_ready` (`out[0]`) = `!full || dn_ready` (combinational backward ready path)
- `dn_valid` (`out[1]`) = `full || up_valid` (combinational forward valid path)
- `dn_data` (`out[2..1025]`) = `if full then buf_data else up_data` (combinational forward data)
- Captures incoming beat when `up_valid && up_ready && !dn_ready`; drains when `dn_ready`. -/
abbrev pipeGold : SeqCircuit where
  nIn := 1 + busW + 1
  nOut := 1 + 1 + busW
  nReg := 1 + busW
  nextState := fun inp st i =>
    let upValid := inp 0
    let dnReady := inp pipeDnReadyIdx
    let full := st 0
    let enq := upValid && (!full || dnReady) && !dnReady
    let nextFull := (full && !dnReady) || enq
    if i.val = 0 then nextFull
    else if h : i.val < 1 + busW then
      if enq then inp ⟨i.val, by omega⟩ else st i
    else false
  outFn := fun inp st j =>
    let upValid := inp 0
    let dnReady := inp pipeDnReadyIdx
    let full := st 0
    if j.val = 0 then (!full || dnReady)
    else if j.val = 1 then (full || upValid)
    else
      let dIdx := j.val - 1
      if h : dIdx < 1 + busW then
        if full then st ⟨dIdx, h⟩ else inp ⟨dIdx, by omega⟩
      else false

/-- Transformed `pipe`: De Morgan rewrites on combinational paths + inverted `full` flop. -/
abbrev pipeImpl : SeqCircuit where
  nIn := 1 + busW + 1
  nOut := 1 + 1 + busW
  nReg := 1 + busW
  nextState := fun inp st i =>
    let upValid := inp 0
    let dnReady := inp pipeDnReadyIdx
    let full := !(st 0)
    let enq := upValid && !(full && !dnReady) && !dnReady
    let nextFull := (full && !dnReady) || enq
    if i.val = 0 then !nextFull
    else if h : i.val < 1 + busW then
      if enq then inp ⟨i.val, by omega⟩ else st i
    else false
  outFn := fun inp st j =>
    let upValid := inp 0
    let dnReady := inp pipeDnReadyIdx
    let full := !(st 0)
    if j.val = 0 then !(full && !dnReady)
    else if j.val = 1 then !(!full && !upValid)
    else
      let dIdx := j.val - 1
      if h : dIdx < 1 + busW then
        if full then st ⟨dIdx, h⟩ else inp ⟨dIdx, by omega⟩
      else false

abbrev pipeCorr : RegCorr (1 + busW) (1 + busW) where
  bitMap i := if i.val = 0 then .goldBit 0 true else .goldBit i false

theorem pipe_stepMiter :
    StepMiterHolds pipeGold pipeImpl rfl rfl pipeCorr.Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hInp : inpI = inp := rfl
  rw [hInp]
  have h0 : sI 0 = !(sG 0) := by simpa [RegCorr.Rel, pipeCorr] using hR.1 0
  have hData : ∀ i : Fin (1 + busW), i.val ≠ 0 → sI i = sG i := by
    intro i hi
    simpa [RegCorr.Rel, pipeCorr, hi] using hR.1 i
  refine ⟨?_, ⟨?_, trivial⟩, trivial⟩
  · funext j
    dsimp only [pipeGold, pipeImpl, Bits.cast, Fin.cast]
    by_cases hj0 : j.val = 0
    · rw [h0]; cases sG 0 <;> cases inp pipeDnReadyIdx <;> simp [hj0]
    · by_cases hj1 : j.val = 1
      · rw [h0]; cases sG 0 <;> cases inp 0 <;> simp [hj1]
      · have hjLt : j.val < 1 + 1 + busW := j.isLt
        have hlt : j.val - 1 < 1 + busW := by omega
        have hd0 : j.val - 1 ≠ 0 := by omega
        simp only [hj0, hj1, ↓reduceIte, h0, Bool.not_not, hlt, ↓reduceDIte]
        cases sG 0 <;> simp [hData ⟨j.val - 1, hlt⟩ hd0]
  · intro i
    dsimp only [pipeCorr, RegCorr.Rel, pipeGold, pipeImpl, Bits.cast, Fin.cast]
    by_cases hi0 : i.val = 0
    · have hiFin : i = 0 := Fin.ext hi0
      subst hiFin
      simp only [Fin.val_zero, ↓reduceIte, Bool.bne_true, h0, Bool.not_not]
      cases hs0 : sG 0 <;> cases hup : inp 0 <;> cases hdn : inp pipeDnReadyIdx <;> simp
    · simp only [hi0, ↓reduceIte, Bool.bne_false, h0, Bool.not_not,
        Bool.not_and, i.isLt, ↓reduceDIte]
      cases hs0 : sG 0 <;> cases hup : inp 0 <;> cases hdn : inp pipeDnReadyIdx <;>
        simp [hData i hi0]

/-- Golden `sink`: `st[0]` = `busy` (ready = `!busy`), `st[1..1024]` = `acc`. -/
abbrev sinkGold : SeqCircuit where
  nIn := 1 + busW
  nOut := 1 + busW
  nReg := 1 + busW
  nextState := fun inp st i =>
    let accept := inp 0 && !(st 0)
    if i.val = 0 then !(st 0)
    else if i.val < 1 + busW then
      if accept then inp i else st i
    else false
  outFn := fun _ st j =>
    if j.val = 0 then !(st 0) else st j

/-- Transformed `sink`: inverted `busy` flop (`st[0] = ready`). -/
abbrev sinkImpl : SeqCircuit where
  nIn := 1 + busW
  nOut := 1 + busW
  nReg := 1 + busW
  nextState := fun inp st i =>
    let accept := inp 0 && st 0
    if i.val = 0 then !(st 0)
    else if i.val < 1 + busW then
      if accept then inp i else st i
    else false
  outFn := fun _ st j => st j

abbrev sinkCorr : RegCorr (1 + busW) (1 + busW) where
  bitMap i := if i.val = 0 then .goldBit 0 true else .goldBit i false

theorem sink_stepMiter :
    StepMiterHolds sinkGold sinkImpl rfl rfl sinkCorr.Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hInp : inpI = inp := rfl
  rw [hInp]
  have h0 : sI 0 = !(sG 0) := by simpa [RegCorr.Rel, sinkCorr] using hR.1 0
  have hData : ∀ i : Fin (1 + busW), i.val ≠ 0 → sI i = sG i := by
    intro i hi
    simpa [RegCorr.Rel, sinkCorr, hi] using hR.1 i
  refine ⟨?_, ⟨?_, trivial⟩, trivial⟩
  · funext j
    by_cases hj0 : j.val = 0
    · have hjFin : j = 0 := Fin.ext hj0
      subst hjFin
      simp [h0]
    · simp [hj0, hData j hj0]
  · intro i
    dsimp only [sinkCorr, RegCorr.Rel]
    by_cases hi0 : i.val = 0
    · have hiFin : i = 0 := Fin.ext hi0
      subst hiFin
      simp [h0]
    · simp only [hi0, ↓reduceIte, Bool.bne_false, h0]
      cases hs0 : sG 0 <;> cases inp 0 <;> simp [hData i hi0]

/-- Top-level glue wiring `src ↔ pipe ↔ sink` in a bidirectional handshake:
- `src.in_ready` ← `pipe.up_ready`
- `src.in_data` ← primary inputs `inp`
- `pipe.up_valid` ← `src.out_valid`, `pipe.up_data` ← `src.out_data`,
  `pipe.dn_ready` ← `sink.in_ready`
- `sink.in_valid` ← `pipe.dn_valid`, `sink.in_data` ← `pipe.dn_data`
- Top-level outputs = `[sink.in_ready, sink.obs_data]`. -/
abbrev hsGlue : GlueCircuit 3 hsIfaces where
  nIn := busW
  nOut := 1 + busW
  nReg := 0
  nextState := fun _ gSt _ => gSt
  outFn := fun _ _ subOut j => subOut 2 j
  subInFn := fun inp _ subOut s =>
    match s with
    | ⟨0, _⟩ => fun i =>
      have hi : i.val < 1 + busW := i.isLt
      if h0 : i.val = 0 then subOut 1 0 else inp ⟨i.val - 1, by omega⟩
    | ⟨1, _⟩ => fun i =>
      if h0 : i.val = 0 then subOut 0 0
      else if h1 : i.val < 1 + busW then subOut 0 ⟨i.val, h1⟩
      else subOut 2 0
    | ⟨2, _⟩ => fun i =>
      have hi : i.val < 1 + busW := i.isLt
      subOut 1 ⟨i.val + 1, by show i.val + 1 < 1 + 1 + busW; omega⟩

private abbrev hsInFields (s : Fin 3) : Nat := (hsInLayouts s).fields.size
private abbrev hsOutFields (s : Fin 3) : Nat := (hsOutLayouts s).fields.size

/-- Compact 9-edge field-level dependency graph for the `6,152`-bit handshake pipeline:
- Inside `pipe` (slot 1): `dn_ready(f=2) → up_ready(g=0)`, `up_valid(f=0) → dn_valid(g=1)`,
  `up_data(f=1) → dn_data(g=2)`.
- Glue forward channel: `src.out_valid(0,0) → pipe.up_valid(1,0)`,
  `src.out_data(0,1) → pipe.up_data(1,1)`, `pipe.dn_valid(1,1) → sink.in_valid(2,0)`,
  `pipe.dn_data(1,2) → sink.in_data(2,1)`.
- Glue backward ready channel: `sink.in_ready(2,0) → pipe.dn_ready(1,2)`,
  `pipe.up_ready(1,0) → src.in_ready(0,0)`. -/
abbrev hsFieldEdges : Array FieldEdge := #[
  FieldEdge.sub hsInFields hsOutFields 1 ⟨2, by decide⟩ ⟨0, by decide⟩,
  FieldEdge.sub hsInFields hsOutFields 1 ⟨0, by decide⟩ ⟨1, by decide⟩,
  FieldEdge.sub hsInFields hsOutFields 1 ⟨1, by decide⟩ ⟨2, by decide⟩,
  FieldEdge.glue hsInFields hsOutFields 0 ⟨0, by decide⟩ 1 ⟨0, by decide⟩,
  FieldEdge.glue hsInFields hsOutFields 0 ⟨1, by decide⟩ 1 ⟨1, by decide⟩,
  FieldEdge.glue hsInFields hsOutFields 1 ⟨1, by decide⟩ 2 ⟨0, by decide⟩,
  FieldEdge.glue hsInFields hsOutFields 1 ⟨2, by decide⟩ 2 ⟨1, by decide⟩,
  FieldEdge.glue hsInFields hsOutFields 2 ⟨0, by decide⟩ 1 ⟨2, by decide⟩,
  FieldEdge.glue hsInFields hsOutFields 1 ⟨0, by decide⟩ 0 ⟨0, by decide⟩
]

/-- Topological ranks for all 14 field nodes (`inFields` `0..6`, `outFields` `7..13`):
- Forward channel: `src.out_{valid,data} (0) → pipe.up_{valid,data} (1) →
  pipe.dn_{valid,data} (2) → sink.in_{valid,data} (3)`
- Backward channel: `sink.in_ready (0) → pipe.dn_ready (1) → pipe.up_ready (2) →
  src.in_ready (3)`. -/
abbrev hsFieldRanks : Array Nat := #[
  3, 0, 1, 1, 1, 3, 3,
  0, 0, 2, 2, 2, 0, 0
]

/-- Discharged in milliseconds by `rfl` on 9 edges instead of `6,152² ≈ 3.8×10⁷` bit pairs! -/
theorem hsFieldAcyclic_rfl : checkFieldAcyclic hsFieldEdges hsFieldRanks = true := rfl

private theorem hsSubsRespectsField (src pipe sink : SeqCircuit)
    (hSrcIn : src.nIn = (hsIfaces 0).nIn) (hSrcOut : src.nOut = (hsIfaces 0).nOut)
    (hPipeIn : pipe.nIn = (hsIfaces 1).nIn) (hPipeOut : pipe.nOut = (hsIfaces 1).nOut)
    (hSinkIn : sink.nIn = (hsIfaces 2).nIn) (hSinkOut : sink.nOut = (hsIfaces 2).nOut)
    (hSrcConst : ∀ inp1 inp2 st, src.outFn inp1 st = src.outFn inp2 st)
    (hSinkConst : ∀ inp1 inp2 st, sink.outFn inp1 st = sink.outFn inp2 st)
    (hPipeResp : RespectsFieldOutDeps pipe hPipeIn hPipeOut pipeInLayout pipeOutLayout
      ((FieldDep.ofEdges hsInFields hsOutFields hsFieldEdges).subDep 1)) :
    ∀ s : Fin 3, RespectsFieldOutDeps
      (match s.val with | 0 => src | 1 => pipe | _ => sink)
      (by rcases s with ⟨_ | _ | _ | _, hs⟩
          · exact hSrcIn
          · exact hPipeIn
          · exact hSinkIn
          · omega)
      (by rcases s with ⟨_ | _ | _ | _, hs⟩
          · exact hSrcOut
          · exact hPipeOut
          · exact hSinkOut
          · omega)
      (hsInLayouts s) (hsOutLayouts s)
      ((FieldDep.ofEdges hsInFields hsOutFields hsFieldEdges).subDep s) := by
  intro s
  rcases s with ⟨sv, hs⟩
  match sv with
  | 0 =>
    intro g inp1 inp2 st _ j _
    exact congrFun (hSrcConst _ _ st) _
  | 1 => exact hPipeResp
  | 2 =>
    intro g inp1 inp2 st _ j _
    exact congrFun (hSinkConst _ _ st) _
  | _ + 3 => omega

private theorem pipeGold_respectsField :
    RespectsFieldOutDeps pipeGold rfl rfl pipeInLayout pipeOutLayout
      ((FieldDep.ofEdges hsInFields hsOutFields hsFieldEdges).subDep 1) := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  dsimp only [pipeGold, Bits.cast, Fin.cast]
  rcases g with ⟨_ | _ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by change 0 ≤ j.val ∧ j.val < 0 + 1 at hjCont; omega
    have hDnReady : AgreeOnField pipeInLayout.fields[2] inp1 inp2 :=
      hAgree ⟨2, by decide⟩ rfl
    have hBit := AgreeOnField.bit hDnReady (by decide : 1 + busW < (hsIfaces 1).nIn)
    simp [hj0, hBit]
  · have hj1 : j.val = 1 := by change 1 ≤ j.val ∧ j.val < 1 + 1 at hjCont; omega
    have hUpValid : AgreeOnField pipeInLayout.fields[0] inp1 inp2 :=
      hAgree ⟨0, by decide⟩ rfl
    have hBit : inp1 0 = inp2 0 :=
      AgreeOnField.bit hUpValid (by decide : 0 < (hsIfaces 1).nIn)
    simp [hj1, hBit]
  · have hjRng : 2 ≤ j.val ∧ j.val < 2 + busW := by
      change 2 ≤ j.val ∧ j.val < 2 + busW at hjCont; exact hjCont
    have hUpData : AgreeOnField pipeInLayout.fields[1] inp1 inp2 :=
      hAgree ⟨1, by decide⟩ rfl
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    have hd : j.val - 1 < 1 + busW := by omega
    have hBit := AgreeOnField.get hUpData ⟨j.val - 1, by show j.val - 1 < 1 + busW + 1; omega⟩
      (by change 1 ≤ j.val - 1; omega) (by change j.val - 1 < 1 + busW; omega)
    simp only [hj0, hj1, ↓reduceIte, hd, ↓reduceDIte]
    cases st 0
    · exact hBit
    · rfl
  · change _ < 3 at hg; omega

private theorem pipeImpl_respectsField :
    RespectsFieldOutDeps pipeImpl rfl rfl pipeInLayout pipeOutLayout
      ((FieldDep.ofEdges hsInFields hsOutFields hsFieldEdges).subDep 1) := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  dsimp only [pipeImpl, Bits.cast, Fin.cast]
  rcases g with ⟨_ | _ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by change 0 ≤ j.val ∧ j.val < 0 + 1 at hjCont; omega
    have hDnReady : AgreeOnField pipeInLayout.fields[2] inp1 inp2 :=
      hAgree ⟨2, by decide⟩ rfl
    have hBit := AgreeOnField.bit hDnReady (by decide : 1 + busW < (hsIfaces 1).nIn)
    simp [hj0, hBit]
  · have hj1 : j.val = 1 := by change 1 ≤ j.val ∧ j.val < 1 + 1 at hjCont; omega
    have hUpValid : AgreeOnField pipeInLayout.fields[0] inp1 inp2 :=
      hAgree ⟨0, by decide⟩ rfl
    have hBit : inp1 0 = inp2 0 :=
      AgreeOnField.bit hUpValid (by decide : 0 < (hsIfaces 1).nIn)
    simp [hj1, hBit]
  · have hjRng : 2 ≤ j.val ∧ j.val < 2 + busW := by
      change 2 ≤ j.val ∧ j.val < 2 + busW at hjCont; exact hjCont
    have hUpData : AgreeOnField pipeInLayout.fields[1] inp1 inp2 :=
      hAgree ⟨1, by decide⟩ rfl
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ 1 := by omega
    have hd : j.val - 1 < 1 + busW := by omega
    have hBit := AgreeOnField.get hUpData ⟨j.val - 1, by show j.val - 1 < 1 + busW + 1; omega⟩
      (by change 1 ≤ j.val - 1; omega) (by change j.val - 1 < 1 + busW; omega)
    simp only [hj0, hj1, ↓reduceIte, hd, ↓reduceDIte]
    cases st 0
    · rfl
    · exact hBit
  · change _ < 3 at hg; omega

private theorem hsGlue_respectsField :
    RespectsFieldGlueDeps hsGlue hsInLayouts hsOutLayouts
      (FieldDep.ofEdges hsInFields hsOutFields hsFieldEdges).glueDep := by
  intro s' f' inp gSt out1 out2 hAgree i hiCont
  rw [FieldSpan.contains_iff] at hiCont
  dsimp only [hsGlue]
  rcases s' with ⟨_ | _ | _ | _, hs'⟩
  · dsimp only [hsInLayouts, srcInLayout] at hiCont
    rcases f' with ⟨_ | _ | _, hf'⟩
    · have hi0 : i.val = 0 := by change 0 ≤ i.val ∧ i.val < 0 + 1 at hiCont; omega
      have hPipeReady : AgreeOnField pipeOutLayout.fields[0] (out1 1) (out2 1) :=
        hAgree 1 ⟨0, by decide⟩ rfl
      have hBit := AgreeOnField.bit hPipeReady (by decide : 0 < (hsIfaces 1).nOut)
      simp only [hi0, ↓reduceDIte]
      exact hBit
    · have hiPos : i.val ≠ 0 := by change 1 ≤ i.val ∧ i.val < 1 + busW at hiCont; omega
      simp [hiPos]
    · change _ < 2 at hf'; omega
  · dsimp only [hsInLayouts, pipeInLayout] at hiCont
    rcases f' with ⟨_ | _ | _ | _, hf'⟩
    · have hi0 : i.val = 0 := by change 0 ≤ i.val ∧ i.val < 0 + 1 at hiCont; omega
      have hSrcValid : AgreeOnField srcOutLayout.fields[0] (out1 0) (out2 0) :=
        hAgree 0 ⟨0, by decide⟩ rfl
      have hBit := AgreeOnField.bit hSrcValid (by decide : 0 < (hsIfaces 0).nOut)
      simp only [hi0, ↓reduceDIte]
      exact hBit
    · have hiRng : 1 ≤ i.val ∧ i.val < 1 + busW := by
        change 1 ≤ i.val ∧ i.val < 1 + busW at hiCont; exact hiCont
      have hSrcData : AgreeOnField srcOutLayout.fields[1] (out1 0) (out2 0) :=
        hAgree 0 ⟨1, by decide⟩ rfl
      have hi0 : i.val ≠ 0 := by omega
      have hiLt : i.val < 1 + busW := by omega
      have hBit := AgreeOnField.get hSrcData ⟨i.val, hiLt⟩
        (by change 1 ≤ i.val; omega) (by change i.val < 1 + busW; omega)
      simp only [hi0, ↓reduceDIte, hiLt]
      exact hBit
    · have hiRng : 1 + busW ≤ i.val ∧ i.val < 1 + busW + 1 := by
        change 1 + busW ≤ i.val ∧ i.val < 1 + busW + 1 at hiCont; exact hiCont
      have hSinkReady : AgreeOnField sinkOutLayout.fields[0] (out1 2) (out2 2) :=
        hAgree 2 ⟨0, by decide⟩ rfl
      have hBit := AgreeOnField.bit hSinkReady (by decide : 0 < (hsIfaces 2).nOut)
      have hi0 : i.val ≠ 0 := by omega
      have hiNotLt : ¬(i.val < 1 + busW) := by omega
      simp only [hi0, ↓reduceDIte, hiNotLt]
      exact hBit
    · change _ < 3 at hf'; omega
  · dsimp only [hsInLayouts, sinkInLayout] at hiCont
    rcases f' with ⟨_ | _ | _, hf'⟩
    · have hi0 : i.val = 0 := by change 0 ≤ i.val ∧ i.val < 0 + 1 at hiCont; omega
      have hPipeValid : AgreeOnField pipeOutLayout.fields[1] (out1 1) (out2 1) :=
        hAgree 1 ⟨1, by decide⟩ rfl
      have hBit := AgreeOnField.bit hPipeValid (by decide : 1 < (hsIfaces 1).nOut)
      simp only [hi0]
      exact hBit
    · have hiRng : 1 ≤ i.val ∧ i.val < 1 + busW := by
        change 1 ≤ i.val ∧ i.val < 1 + busW at hiCont; exact hiCont
      have hPipeData : AgreeOnField pipeOutLayout.fields[2] (out1 1) (out2 1) :=
        hAgree 1 ⟨2, by decide⟩ rfl
      have hBit := AgreeOnField.get hPipeData
        ⟨i.val + 1, by show i.val + 1 < 1 + 1 + busW; omega⟩
        (by change 2 ≤ i.val + 1; omega) (by change i.val + 1 < 2 + busW; omega)
      exact hBit
    · change _ < 2 at hf'; omega
  · omega

abbrev hsSpecGold : FieldHierSpec 3 hsIfaces :=
  FieldHierSpec.ofEdges hsInLayouts hsOutLayouts hsGlue
    (fun s => match s.val with | 0 => srcGold | 1 => pipeGold | _ => sinkGold)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    hsFieldEdges hsFieldRanks
    (hsSubsRespectsField srcGold pipeGold sinkGold rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) pipeGold_respectsField)
    hsGlue_respectsField

abbrev hsSpecImpl : FieldHierSpec 3 hsIfaces :=
  FieldHierSpec.ofEdges hsInLayouts hsOutLayouts hsGlue
    (fun s => match s.val with | 0 => srcImpl | 1 => pipeImpl | _ => sinkImpl)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    hsFieldEdges hsFieldRanks
    (hsSubsRespectsField srcImpl pipeImpl sinkImpl rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) pipeImpl_respectsField)
    hsGlue_respectsField

private theorem hsSub_nReg_eq (src pipe sink : SeqCircuit)
    (h0 : src.nReg = 1 + busW) (h1 : pipe.nReg = 1 + busW) (h2 : sink.nReg = 1 + busW)
    (s : Fin 3) :
    (match s.val with | 0 => src | 1 => pipe | _ => sink).nReg = 1 + busW := by
  rcases s with ⟨_ | _ | _ | _, hs⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

abbrev hsSubR (s : Fin 3)
    (stG : Bits (hsSpecGold.subs s).nReg) (stI : Bits (hsSpecImpl.subs s).nReg) : Prop :=
  let corr := match s.val with | 0 => srcCorr | 1 => pipeCorr | _ => sinkCorr
  corr.Rel
    (Bits.cast (hsSub_nReg_eq srcGold pipeGold sinkGold rfl rfl rfl s) stG)
    (Bits.cast (hsSub_nReg_eq srcImpl pipeImpl sinkImpl rfl rfl rfl s) stI)

/-- Core End-to-End Theorem: `1024`-bit valid/ready handshake pipeline `TraceEquiv` proved
via `compose_equiv_of_fieldAcyclic` with `hsFieldAcyclic_rfl` (`rfl`). -/
theorem hs_composed_traceEquiv :
    TraceEquiv
      (composeCircuit (hsSpecGold.toHierSystem hsFieldAcyclic_rfl))
      (composeCircuit (hsSpecImpl.toHierSystem hsFieldAcyclic_rfl)) rfl rfl
      (fun stG stI =>
        ProdStateRel (hsSpecGold.toHierSystem hsFieldAcyclic_rfl)
          (hsSpecImpl.toHierSystem hsFieldAcyclic_rfl) (fun _ _ => True) hsSubR stG stI ∧
        ProdStateRel (hsSpecGold.toHierSystem hsFieldAcyclic_rfl)
          (hsSpecImpl.toHierSystem hsFieldAcyclic_rfl) (fun _ _ => True)
          (fun _ _ _ => True) stG stI) := by
  refine compose_equiv_of_fieldAcyclic hsSpecGold hsSpecImpl
    hsFieldAcyclic_rfl hsFieldAcyclic_rfl rfl rfl
    (fun _ _ => True) (fun _ _ => True) hsSubR (fun _ _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ => ⟨rfl, trivial, trivial, fun _ => ⟨rfl, trivial⟩⟩)
    (fun s => ?_)
    (fun s _ _ _ => by rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial)
    (fun s _ _ _ => by rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial)
  rcases s with ⟨sv, hs⟩
  match sv with
  | 0 => exact src_stepMiter
  | 1 => exact pipe_stepMiter
  | 2 => exact sink_stepMiter
  | _ + 3 => omega

/-- Non-vacuity witness: initialize `src` invalid (`0`), `pipe` empty (`0`), `sink` ready (`0`),
drive `in_data` = `all-ones` at cycle 0 (`src` captures), and verify cycle-for-cycle output
agreement across all cycles `t`. -/
abbrev hsGoldS0 : Bits (composeCircuit (hsSpecGold.toHierSystem hsFieldAcyclic_rfl)).nReg :=
  Bits.zero _

abbrev hsImplS0 : Bits (composeCircuit (hsSpecImpl.toHierSystem hsFieldAcyclic_rfl)).nReg :=
  fun idx =>
    if idx.val < 1 + busW then true
    else if idx.val = 1 + busW then true
    else if idx.val = 2 * (1 + busW) then true
    else false

abbrev hsTr (t : Nat) : Bits hsGlue.nIn := fun _ => t = 0

theorem hs_nonvacuous_agree (t : Nat) :
    (runTrace (composeCircuit (hsSpecImpl.toHierSystem hsFieldAcyclic_rfl))
      hsImplS0 hsTr t).2 =
    (runTrace (composeCircuit (hsSpecGold.toHierSystem hsFieldAcyclic_rfl))
      hsGoldS0 hsTr t).2 := by
  refine hs_composed_traceEquiv hsGoldS0 hsImplS0
    ⟨trivial, fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial⟩
    ⟨trivial, fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial⟩
    ?_ hsTr
    (fun _ => ⟨trivial, fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial⟩)
    (fun _ => ⟨trivial, fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial⟩) t
  refine ⟨⟨trivial, fun s => ?_⟩, ⟨trivial, fun _ => trivial⟩⟩
  rcases s with ⟨sv, hs⟩
  match sv with
  | 0 =>
    refine ⟨fun i => ?_, trivial⟩
    simp [srcCorr, hsGoldS0, hsImplS0, unpackSub, prefixSum, hsSpecImpl,
      FieldHierSpec.toHierSystem, FieldHierSpec.ofEdges, Bits.cast, Fin.cast, Bits.zero]
  | 1 =>
    refine ⟨fun i => ?_, trivial⟩
    simp only [pipeCorr, hsGoldS0, hsImplS0, unpackSub, prefixSum, hsSpecImpl,
      FieldHierSpec.toHierSystem, FieldHierSpec.ofEdges, Bits.cast, Fin.cast, Bits.zero]
    have hGe : ¬((1 + busW + i.val) < 1 + busW) := by omega
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · have hNe2 : (1 + busW + i.val) ≠ 2 * (1 + busW) := by omega
      simp [hi0, hGe, hNe2]
  | 2 =>
    refine ⟨fun i => ?_, trivial⟩
    simp only [sinkCorr, hsGoldS0, hsImplS0, unpackSub, prefixSum, hsSpecImpl,
      FieldHierSpec.toHierSystem, FieldHierSpec.ofEdges, Bits.cast, Fin.cast, Bits.zero]
    have hGe : ¬(1 + busW + (1 + busW) + i.val < 1 + busW) := by omega
    have hNe1 : 1 + busW + (1 + busW) + i.val ≠ 1 + busW := by omega
    by_cases hi0 : i.val = 0
    · simp [hi0]; omega
    · have hNe2 : (1 + busW + (1 + busW) + i.val) ≠ 2 * (1 + busW) := by omega
      simp [hi0, hGe, hNe1, hNe2]
  | _ + 3 => omega

/-! ## 2. Batch Manifest & Instance-Reuse (`compose_equiv_of_manifest` & `listedFieldDep`) -/

/-- `1024`-bit lane module: `nIn = 1 + busW` (`[en, data]`), `nOut = 1 + busW` (`[vld, out]`).
Proved equivalent ONCE and reused at two slots via `compose_equiv_of_manifest`. -/
abbrev laneIface : BlackboxIface := ⟨1 + busW, 1 + busW⟩
abbrev aggIface : BlackboxIface := ⟨2 * (1 + busW), 1 + busW⟩

abbrev laneGold : SeqCircuit where
  nIn := 1 + busW
  nOut := 1 + busW
  nReg := 1
  nextState := fun inp st _ => inp 0 || st 0
  outFn := fun inp st j =>
    if j.val = 0 then inp 0 && st 0 else inp j

abbrev laneImpl : SeqCircuit where
  nIn := 1 + busW
  nOut := 1 + busW
  nReg := 1
  nextState := fun inp st _ => !(!inp 0 && !st 0)
  outFn := fun inp st j =>
    if j.val = 0 then !(!inp 0 || !st 0) else inp j

theorem lane_stepMiter_once :
    StepMiterHolds laneGold laneImpl rfl rfl (RegCorr.id 1).Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hInp : inpI = inp := rfl
  rw [hInp]
  have hEq : sI = sG := (RegCorr.id_rel sG sI).mp hR
  subst hEq
  refine ⟨?_, ?_, trivial⟩
  · funext j
    dsimp only [laneGold, laneImpl, Bits.cast]
    by_cases hj0 : j.val = 0
    · cases inp 0 <;> cases sI 0 <;> simp [hj0]
    · simp [hj0]
  · rw [RegCorr.id_rel]
    funext i
    cases inp 0 <;> cases sI 0 <;> simp

/-- 1024-bit aggregator combining two lanes by XORing their data buses when both are valid. -/
abbrev aggGold : SeqCircuit where
  nIn := 2 * (1 + busW)
  nOut := 1 + busW
  nReg := 1
  nextState := fun inp st _ => st 0 || (inp 0 && inp ⟨1 + busW, by decide⟩)
  outFn := fun inp st j =>
    if j.val = 0 then st 0 && inp 0 && inp ⟨1 + busW, by decide⟩
    else inp ⟨j.val, by omega⟩ ^^ inp ⟨(1 + busW) + j.val, by omega⟩

abbrev aggImpl : SeqCircuit where
  nIn := 2 * (1 + busW)
  nOut := 1 + busW
  nReg := 1
  nextState := fun inp st _ => !(!st 0 && !(inp 0 && inp ⟨1 + busW, by decide⟩))
  outFn := fun inp st j =>
    if j.val = 0 then !(!st 0 || !inp 0 || !inp ⟨1 + busW, by decide⟩)
    else !(!(inp ⟨j.val, by omega⟩ ^^ inp ⟨(1 + busW) + j.val, by omega⟩))

theorem agg_stepMiter :
    StepMiterHolds aggGold aggImpl rfl rfl (RegCorr.id 1).Rel (fun _ _ => True) := by
  intro inp sG sI inpI _ _ hR _
  have hInp : inpI = inp := rfl
  rw [hInp]
  have hEq : sI = sG := (RegCorr.id_rel sG sI).mp hR
  subst hEq
  refine ⟨?_, ?_, trivial⟩
  · funext j
    dsimp only [aggGold, aggImpl, Bits.cast]
    by_cases hj0 : j.val = 0
    · cases sI 0 <;> cases inp 0 <;> cases inp ⟨1 + busW, by decide⟩ <;> simp [hj0]
    · simp [hj0]
  · rw [RegCorr.id_rel]
    funext i
    cases sI 0 <;> cases inp 0 <;> cases inp ⟨1 + busW, by decide⟩ <;> simp

abbrev batchManifest : List LeafEquivEntry := [
  { name := "lane_1024"
    iface := laneIface
    gold := laneGold
    impl := laneImpl
    hInG := rfl, hOutG := rfl, hInI := rfl, hOutI := rfl
    R := (RegCorr.id 1).Rel
    stepOk := lane_stepMiter_once
    domG := fun _ _ _ => trivial
    domI := fun _ _ _ => trivial },
  { name := "agg_1024"
    iface := aggIface
    gold := aggGold
    impl := aggImpl
    hInG := rfl, hOutG := rfl, hInI := rfl, hOutI := rfl
    R := (RegCorr.id 1).Rel
    stepOk := agg_stepMiter
    domG := fun _ _ _ => trivial
    domI := fun _ _ _ => trivial }
]

abbrev batchIfaces : Fin 3 → BlackboxIface
  | ⟨0, _⟩ => laneIface
  | ⟨1, _⟩ => laneIface
  | ⟨2, _⟩ => aggIface

abbrev batchShareMap : Fin 3 → Fin batchManifest.length
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

abbrev laneInLayout : PortLayout laneIface.nIn :=
  PortLayout.ofContiguous (1 + busW) #[⟨0, 1⟩, ⟨1, busW⟩] rfl

abbrev laneOutLayout : PortLayout laneIface.nOut :=
  PortLayout.ofContiguous (1 + busW) #[⟨0, 1⟩, ⟨1, busW⟩] rfl

abbrev aggInLayout : PortLayout aggIface.nIn :=
  PortLayout.ofContiguous (2 * (1 + busW))
    #[⟨0, 1⟩, ⟨1, busW⟩, ⟨1 + busW, 1⟩, ⟨1 + busW + 1, busW⟩] (by decide)

abbrev batchInLayouts : (s : Fin 3) → PortLayout (batchIfaces s).nIn
  | ⟨0, _⟩ => laneInLayout
  | ⟨1, _⟩ => laneInLayout
  | ⟨2, _⟩ => aggInLayout

abbrev batchOutLayouts : (s : Fin 3) → PortLayout (batchIfaces s).nOut
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => laneOutLayout

private abbrev bInF (s : Fin 3) : Nat := (batchInLayouts s).fields.size
private abbrev bOutF (s : Fin 3) : Nat := (batchOutLayouts s).fields.size

abbrev batchGlue : GlueCircuit 3 batchIfaces where
  nIn := 2 * (1 + busW)
  nOut := 1 + busW
  nReg := 0
  nextState := fun _ gSt _ => gSt
  outFn := fun _ _ subOut j => subOut 2 j
  subInFn := fun inp _ subOut s =>
    match s with
    | ⟨0, _⟩ => fun i =>
      have hi : i.val < 1 + busW := i.isLt
      inp ⟨i.val, by omega⟩
    | ⟨1, _⟩ => fun i =>
      have hi : i.val < 1 + busW := i.isLt
      inp ⟨(1 + busW) + i.val, by omega⟩
    | ⟨2, _⟩ => fun i =>
      have hi : i.val < 2 * (1 + busW) := i.isLt
      if h : i.val < 1 + busW then subOut 0 ⟨i.val, h⟩
      else subOut 1 ⟨i.val - (1 + busW), by show i.val - (1 + busW) < 1 + busW; omega⟩

abbrev batchFieldEdges : Array FieldEdge := #[
  FieldEdge.sub bInF bOutF 0 ⟨0, by decide⟩ ⟨0, by decide⟩,
  FieldEdge.sub bInF bOutF 0 ⟨1, by decide⟩ ⟨1, by decide⟩,
  FieldEdge.sub bInF bOutF 1 ⟨0, by decide⟩ ⟨0, by decide⟩,
  FieldEdge.sub bInF bOutF 1 ⟨1, by decide⟩ ⟨1, by decide⟩,
  FieldEdge.sub bInF bOutF 2 ⟨0, by decide⟩ ⟨0, by decide⟩,
  FieldEdge.sub bInF bOutF 2 ⟨2, by decide⟩ ⟨0, by decide⟩,
  FieldEdge.sub bInF bOutF 2 ⟨1, by decide⟩ ⟨1, by decide⟩,
  FieldEdge.sub bInF bOutF 2 ⟨3, by decide⟩ ⟨1, by decide⟩,
  FieldEdge.glue bInF bOutF 0 ⟨0, by decide⟩ 2 ⟨0, by decide⟩,
  FieldEdge.glue bInF bOutF 0 ⟨1, by decide⟩ 2 ⟨1, by decide⟩,
  FieldEdge.glue bInF bOutF 1 ⟨0, by decide⟩ 2 ⟨2, by decide⟩,
  FieldEdge.glue bInF bOutF 1 ⟨1, by decide⟩ 2 ⟨3, by decide⟩
]

abbrev batchRanks : Array Nat := #[
  0, 0, 0, 0, 2, 2, 2, 2,
  1, 1, 1, 1, 3, 3
]

theorem batchFieldAcyclic_rfl : checkFieldAcyclic batchFieldEdges batchRanks = true := rfl

private theorem lane_respectsField (lane : SeqCircuit)
    (hIn : lane.nIn = laneIface.nIn) (hOut : lane.nOut = laneIface.nOut)
    (hOut0 : ∀ inp1 inp2 st, inp1 0 = inp2 0 →
      lane.outFn (Bits.cast hIn.symm inp1) st ⟨0, by rw [hOut]; decide⟩ =
        lane.outFn (Bits.cast hIn.symm inp2) st ⟨0, by rw [hOut]; decide⟩)
    (hOutData : ∀ inp st (j : Fin laneIface.nOut), j.val ≠ 0 →
      lane.outFn (Bits.cast hIn.symm inp) st (j.cast hOut.symm) = inp j) :
    RespectsFieldOutDeps lane hIn hOut laneInLayout laneOutLayout
      ((FieldDep.ofEdges bInF bOutF batchFieldEdges).subDep 0) := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by change 0 ≤ j.val ∧ j.val < 0 + 1 at hjCont; omega
    have hjFin : j = 0 := Fin.ext hj0
    subst hjFin
    have hBit := AgreeOnField.bit (hAgree ⟨0, by decide⟩ rfl) (by decide : 0 < laneIface.nIn)
    exact hOut0 inp1 inp2 st hBit
  · have hjRng : 1 ≤ j.val ∧ j.val < 1 + busW := by
      change 1 ≤ j.val ∧ j.val < 1 + busW at hjCont; exact hjCont
    have hj0 : j.val ≠ 0 := by omega
    have hBit := AgreeOnField.get (hAgree ⟨1, by decide⟩ rfl) j hjRng.1 hjRng.2
    dsimp only
    rw [hOutData inp1 st j hj0, hOutData inp2 st j hj0, hBit]
  · change _ < 2 at hg; omega

private theorem lane1_respectsField (lane : SeqCircuit)
    (hIn : lane.nIn = laneIface.nIn) (hOut : lane.nOut = laneIface.nOut)
    (hOut0 : ∀ inp1 inp2 st, inp1 0 = inp2 0 →
      lane.outFn (Bits.cast hIn.symm inp1) st ⟨0, by rw [hOut]; decide⟩ =
        lane.outFn (Bits.cast hIn.symm inp2) st ⟨0, by rw [hOut]; decide⟩)
    (hOutData : ∀ inp st (j : Fin laneIface.nOut), j.val ≠ 0 →
      lane.outFn (Bits.cast hIn.symm inp) st (j.cast hOut.symm) = inp j) :
    RespectsFieldOutDeps lane hIn hOut laneInLayout laneOutLayout
      ((FieldDep.ofEdges bInF bOutF batchFieldEdges).subDep 1) := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by change 0 ≤ j.val ∧ j.val < 0 + 1 at hjCont; omega
    have hjFin : j = 0 := Fin.ext hj0
    subst hjFin
    have hBit := AgreeOnField.bit (hAgree ⟨0, by decide⟩ rfl) (by decide : 0 < laneIface.nIn)
    exact hOut0 inp1 inp2 st hBit
  · have hjRng : 1 ≤ j.val ∧ j.val < 1 + busW := by
      change 1 ≤ j.val ∧ j.val < 1 + busW at hjCont; exact hjCont
    have hj0 : j.val ≠ 0 := by omega
    have hBit := AgreeOnField.get (hAgree ⟨1, by decide⟩ rfl) j hjRng.1 hjRng.2
    dsimp only
    rw [hOutData inp1 st j hj0, hOutData inp2 st j hj0, hBit]
  · change _ < 2 at hg; omega

private theorem agg_respectsField (agg : SeqCircuit)
    (hIn : agg.nIn = aggIface.nIn) (hOut : agg.nOut = laneIface.nOut)
    (h0 : ∀ inp1 inp2 st,
      inp1 0 = inp2 0 →
      inp1 ⟨1 + busW, by decide⟩ = inp2 ⟨1 + busW, by decide⟩ →
      agg.outFn (Bits.cast hIn.symm inp1) st ⟨0, by rw [hOut]; decide⟩ =
        agg.outFn (Bits.cast hIn.symm inp2) st ⟨0, by rw [hOut]; decide⟩)
    (hData : ∀ inp1 inp2 st (j : Fin laneIface.nOut), j.val ≠ 0 →
      have _hj : j.val < 1 + busW := j.isLt
      inp1 ⟨j.val, by show j.val < 2 * (1 + busW); omega⟩ =
        inp2 ⟨j.val, by show j.val < 2 * (1 + busW); omega⟩ →
      inp1 ⟨(1 + busW) + j.val, by show (1 + busW) + j.val < 2 * (1 + busW); omega⟩ =
        inp2 ⟨(1 + busW) + j.val, by show (1 + busW) + j.val < 2 * (1 + busW); omega⟩ →
      agg.outFn (Bits.cast hIn.symm inp1) st (j.cast hOut.symm) =
        agg.outFn (Bits.cast hIn.symm inp2) st (j.cast hOut.symm)) :
    RespectsFieldOutDeps agg hIn hOut aggInLayout laneOutLayout
      ((FieldDep.ofEdges bInF bOutF batchFieldEdges).subDep 2) := by
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by change 0 ≤ j.val ∧ j.val < 0 + 1 at hjCont; omega
    have hjFin : j = 0 := Fin.ext hj0
    subst hjFin
    have hF0 := AgreeOnField.bit (hAgree ⟨0, by decide⟩ rfl) (by decide : 0 < aggIface.nIn)
    have hF2 := AgreeOnField.bit (hAgree ⟨2, by decide⟩ rfl)
      (by decide : 1 + busW < aggIface.nIn)
    exact h0 inp1 inp2 st hF0 hF2
  · have hjRng : 1 ≤ j.val ∧ j.val < 1 + busW := by
      change 1 ≤ j.val ∧ j.val < 1 + busW at hjCont; exact hjCont
    have hj0 : j.val ≠ 0 := by omega
    have hF1 := AgreeOnField.get (hAgree ⟨1, by decide⟩ rfl)
      ⟨j.val, by show j.val < 2 * (1 + busW); omega⟩
      (by change 1 ≤ j.val; omega) (by change j.val < 1 + busW; omega)
    have hF3 := AgreeOnField.get (hAgree ⟨3, by decide⟩ rfl)
      ⟨(1 + busW) + j.val, by show (1 + busW) + j.val < 2 * (1 + busW); omega⟩
      (by change 1 + busW + 1 ≤ (1 + busW) + j.val; omega)
      (by change (1 + busW) + j.val < 1 + busW + 1 + busW; omega)
    exact hData inp1 inp2 st j hj0 hF1 hF3
  · change _ < 2 at hg; omega

private theorem batchGlue_respectsField :
    RespectsFieldGlueDeps batchGlue batchInLayouts batchOutLayouts
      (FieldDep.ofEdges bInF bOutF batchFieldEdges).glueDep := by
  intro s' f' inp gSt out1 out2 hAgree i hiCont
  rw [FieldSpan.contains_iff] at hiCont
  dsimp only [batchGlue]
  rcases s' with ⟨_ | _ | _ | _, hs'⟩
  · rfl
  · rfl
  · dsimp only [batchInLayouts, aggInLayout] at hiCont
    rcases f' with ⟨_ | _ | _ | _ | _, hf'⟩
    · have hi0 : i.val = 0 := by change 0 ≤ i.val ∧ i.val < 0 + 1 at hiCont; omega
      have hBit := AgreeOnField.bit (hAgree 0 ⟨0, by decide⟩ rfl)
        (by decide : 0 < laneIface.nOut)
      simp only [hi0]
      exact hBit
    · have hiRng : 1 ≤ i.val ∧ i.val < 1 + busW := by
        change 1 ≤ i.val ∧ i.val < 1 + busW at hiCont; exact hiCont
      have hBit := AgreeOnField.get (hAgree 0 ⟨1, by decide⟩ rfl)
        ⟨i.val, by show i.val < 1 + busW; omega⟩ hiRng.1 hiRng.2
      simp only [hiRng.2, ↓reduceDIte]
      exact hBit
    · have hiRng : 1 + busW ≤ i.val ∧ i.val < 1 + busW + 1 := by
        change 1 + busW ≤ i.val ∧ i.val < 1 + busW + 1 at hiCont; exact hiCont
      have hiNotLt : ¬(i.val < 1 + busW) := by omega
      have hBit := AgreeOnField.bit (hAgree 1 ⟨0, by decide⟩ rfl)
        (by decide : 0 < laneIface.nOut)
      have hSub : i.val - (1 + busW) = 0 := by omega
      simp only [hiNotLt, ↓reduceDIte, hSub]
      exact hBit
    · have hiRng : 1 + busW + 1 ≤ i.val ∧ i.val < 1 + busW + 1 + busW := by
        change 1 + busW + 1 ≤ i.val ∧ i.val < 1 + busW + 1 + busW at hiCont; exact hiCont
      have hiNotLt : ¬(i.val < 1 + busW) := by omega
      have hBit := AgreeOnField.get (hAgree 1 ⟨1, by decide⟩ rfl)
        ⟨i.val - (1 + busW), by show i.val - (1 + busW) < 1 + busW; omega⟩
        (by change 1 ≤ i.val - (1 + busW); omega)
        (by change i.val - (1 + busW) < 1 + busW; omega)
      simp only [hiNotLt, ↓reduceDIte]
      exact hBit
    · change _ < 4 at hf'; omega
  · omega

abbrev batchSpecGold : FieldHierSpec 3 batchIfaces :=
  FieldHierSpec.ofEdges batchInLayouts batchOutLayouts batchGlue
    (fun s => match s.val with | 0 | 1 => laneGold | _ => aggGold)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    batchFieldEdges batchRanks
    (fun s => by
      rcases s with ⟨_ | _ | _ | _, hs⟩
      · exact lane_respectsField laneGold rfl rfl
          (fun inp1 inp2 st h => by simp [laneGold, h])
          (fun inp st j hj0 => by simp [laneGold, hj0])
      · exact lane1_respectsField laneGold rfl rfl
          (fun inp1 inp2 st h => by simp [laneGold, h])
          (fun inp st j hj0 => by simp [laneGold, hj0])
      · exact agg_respectsField aggGold rfl rfl
          (fun inp1 inp2 st h1 h2 => by simp [aggGold, h1, h2])
          (fun inp1 inp2 st j hj0 h1 h2 => by simp [aggGold, hj0, h1, h2])
      · omega)
    batchGlue_respectsField

abbrev batchSpecImpl : FieldHierSpec 3 batchIfaces :=
  FieldHierSpec.ofEdges batchInLayouts batchOutLayouts batchGlue
    (fun s => match s.val with | 0 | 1 => laneImpl | _ => aggImpl)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    batchFieldEdges batchRanks
    (fun s => by
      rcases s with ⟨_ | _ | _ | _, hs⟩
      · exact lane_respectsField laneImpl rfl rfl
          (fun inp1 inp2 st h => by simp [laneImpl, h])
          (fun inp st j hj0 => by simp [laneImpl, hj0])
      · exact lane1_respectsField laneImpl rfl rfl
          (fun inp1 inp2 st h => by simp [laneImpl, h])
          (fun inp st j hj0 => by simp [laneImpl, hj0])
      · exact agg_respectsField aggImpl rfl rfl
          (fun inp1 inp2 st h1 h2 => by simp [aggImpl, h1, h2])
          (fun inp1 inp2 st j hj0 h1 h2 => by simp [aggImpl, hj0, h1, h2])
      · omega)
    batchGlue_respectsField

/-- Batch-equivalence proof via `compose_equiv_of_manifest` reusing `lane_1024` across 2 slots. -/
theorem batch_manifest_traceEquiv :
    TraceEquiv
      (composeCircuit (batchSpecGold.toHierSystem batchFieldAcyclic_rfl))
      (composeCircuit (batchSpecImpl.toHierSystem batchFieldAcyclic_rfl)) rfl rfl
      (fun stG stI =>
        ProdStateRel (batchSpecGold.toHierSystem batchFieldAcyclic_rfl)
          (batchSpecImpl.toHierSystem batchFieldAcyclic_rfl) (fun _ _ => True)
          (fun s stGs stIs =>
            (batchManifest[batchShareMap s]).R
              (Bits.cast (congrArg SeqCircuit.nReg (by
                rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)) stGs)
              (Bits.cast (congrArg SeqCircuit.nReg (by
                rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)) stIs)) stG stI ∧
        ProdStateRel (batchSpecGold.toHierSystem batchFieldAcyclic_rfl)
          (batchSpecImpl.toHierSystem batchFieldAcyclic_rfl) (fun _ _ => True)
          (fun s stGs stIs =>
            (batchManifest[batchShareMap s]).Inv
              (Bits.cast (congrArg SeqCircuit.nReg (by
                rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)) stGs)
              (Bits.cast (congrArg SeqCircuit.nReg (by
                rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)) stIs)) stG stI) := by
  exact compose_equiv_of_manifest batchManifest batchShareMap
    batchSpecGold batchSpecImpl batchFieldAcyclic_rfl batchFieldAcyclic_rfl rfl rfl
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun s => by rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl; rfl; omega)
    (fun _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ _ _ _ _ =>
      ⟨rfl, trivial, trivial, fun s => ⟨rfl, by
        rcases s with ⟨_ | _ | _ | _, hs⟩
        · exact trivial
        · exact trivial
        · exact trivial
        · omega⟩⟩)

private theorem batchSub_nReg_eq1 (lane agg : SeqCircuit) (hL : lane.nReg = 1)
    (hA : agg.nReg = 1) (s : Fin 3) :
    (match s.val with | 0 | 1 => lane | _ => agg).nReg = 1 := by
  rcases s with ⟨_ | _ | _ | _, hs⟩; exact hL; exact hL; exact hA; omega

abbrev batchOtherR (s : Fin 3)
    (stGs : Bits (batchSpecGold.subs s).nReg)
    (stIs : Bits (batchSpecImpl.subs s).nReg) : Prop :=
  if s.val = 2 then
    (RegCorr.id 1).Rel
      (Bits.cast (batchSub_nReg_eq1 laneGold aggGold rfl rfl s) stGs)
      (Bits.cast (batchSub_nReg_eq1 laneImpl aggImpl rfl rfl s) stIs)
  else True

/-- Instance-reuse equivalence via `compose_reuse_identical_of_fieldAcyclic`. -/
theorem batch_reuse_identical_traceEquiv :
    TraceEquiv
      (composeCircuit (batchSpecGold.toHierSystem batchFieldAcyclic_rfl))
      (composeCircuit (batchSpecImpl.toHierSystem batchFieldAcyclic_rfl)) rfl rfl
      (fun stG stI =>
        ProdStateRel (batchSpecGold.toHierSystem batchFieldAcyclic_rfl)
          (batchSpecImpl.toHierSystem batchFieldAcyclic_rfl) (fun _ _ => True)
          (fun s stGs stIs =>
            if _h : s.val < 2 then
              (RegCorr.id 1).Rel
                (Bits.cast (batchSub_nReg_eq1 laneGold aggGold rfl rfl s) stGs)
                (Bits.cast (batchSub_nReg_eq1 laneImpl aggImpl rfl rfl s) stIs)
            else batchOtherR s stGs stIs) stG stI ∧
        ProdStateRel (batchSpecGold.toHierSystem batchFieldAcyclic_rfl)
          (batchSpecImpl.toHierSystem batchFieldAcyclic_rfl) (fun _ _ => True)
          (fun s _ _ => if _h : s.val < 2 then True else True) stG stI) := by
  have h := compose_reuse_identical_of_fieldAcyclic (nRep := 2) (nOther := 1)
    batchSpecGold batchSpecImpl batchFieldAcyclic_rfl batchFieldAcyclic_rfl rfl rfl
    laneIface laneGold laneImpl rfl rfl rfl rfl
    (fun s h => by
      rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl
      all_goals (dsimp at h; omega))
    (fun s h => by
      rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl
      all_goals (dsimp at h; omega))
    (fun s h => by
      rcases s with ⟨_ | _ | _ | _, hs⟩; rfl; rfl
      all_goals (dsimp at h; omega))
    (RegCorr.id 1).Rel (fun _ _ => True) (fun _ => True)
    lane_stepMiter_once (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ => True) (fun _ _ => True)
    batchOtherR
    (fun _ _ _ => True) (fun _ _ => True)
    (fun s h => by
      rcases s with ⟨_ | _ | _ | _, hs⟩
      · dsimp at h; omega
      · dsimp at h; omega
      · intro inp stGs stIs inpI hAG hAI hR hI
        dsimp only [batchOtherR, ↓reduceIte, Bits.cast_rfl] at hR ⊢
        exact agg_stepMiter inp stGs stIs hAG hAI hR hI
      · omega)
    (fun s h _ _ _ => by
      rcases s with ⟨_ | _ | _ | _, hs⟩
      · dsimp at h; omega
      · dsimp at h; omega
      · exact trivial
      · omega)
    (fun s h _ _ _ => by
      rcases s with ⟨_ | _ | _ | _, hs⟩
      · dsimp at h; omega
      · dsimp at h; omega
      · exact trivial
      · omega)
    (fun _ _ _ _ _ _ _ _ => ⟨rfl, trivial, trivial, fun s => ⟨rfl, by
      rcases s with ⟨_ | _ | _ | _, hs⟩ <;> exact trivial⟩⟩)
  exact h

/-- Listed-input-fields lifting sanity check on `laneGold`. -/
theorem laneGold_listedSubDep :
    RespectsOutDeps laneGold (iface := laneIface) rfl rfl
      (fun j i =>
        ((fun g : Fin laneOutLayout.fields.size =>
          [⟨g.val, by show g.val < 2; exact g.isLt⟩])
          (ownerField laneOutLayout j)).contains (ownerField laneInLayout i)) := by
  apply listedFieldDep_lifts_subDep laneInLayout laneOutLayout
    (deps := fun g : Fin laneOutLayout.fields.size =>
      [⟨g.val, by show g.val < 2; exact g.isLt⟩])
  intro g inp1 inp2 st hAgree j hjCont
  rw [FieldSpan.contains_iff] at hjCont
  rcases g with ⟨_ | _ | _, hg⟩
  · have hj0 : j.val = 0 := by change 0 ≤ j.val ∧ j.val < 1 at hjCont; omega
    have hjFin : j = 0 := Fin.ext hj0
    subst hjFin
    have hBit : inp1 0 = inp2 0 :=
      AgreeOnField.bit (hAgree ⟨0, by decide⟩ List.mem_cons_self)
        (by decide : 0 < laneIface.nIn)
    simp [laneGold, hBit]
  · have hjRng : 1 ≤ j.val ∧ j.val < 1 + busW := by
      change 1 ≤ j.val ∧ j.val < 1 + busW at hjCont; exact hjCont
    have hj0 : j.val ≠ 0 := by omega
    have hBit := AgreeOnField.get (hAgree ⟨1, by decide⟩ List.mem_cons_self) j hjRng.1 hjRng.2
    simp [laneGold, hj0, hBit]
  · change _ < 2 at hg; omega

/-! ## 3. `10,000`-Bit / `50`-Field SoC Scale Test (`rfl` in Milliseconds) -/

/-- `10,000`-bit port vector partitioned into `50` contiguous `200`-bit bus fields. -/
abbrev bigWidths : List Nat := List.replicate 50 200

theorem bigWidths_pos : ∀ w ∈ bigWidths, 0 < w := by
  intro w hw
  have := List.eq_of_mem_replicate hw
  omega

abbrev bigLayout : PortLayout bigWidths.sum := PortLayout.ofWidths bigWidths bigWidths_pos

theorem bigLayout_totalBits : bigWidths.sum = 10000 := rfl
theorem bigLayout_numFields : bigLayout.fields.size = 50 := rfl

private def mkBigEdgesAux (rem idx : Nat) (acc : Array FieldEdge) : Array FieldEdge :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let e : FieldEdge := if idx < 25 then ⟨idx, 25 + idx⟩ else ⟨idx, 50 + (idx - 25)⟩
    mkBigEdgesAux rem' (idx + 1) (acc.push e)

private def mkBigRanksAux (rem idx : Nat) (acc : Array Nat) : Array Nat :=
  match rem with
  | 0 => acc
  | rem' + 1 =>
    let r : Nat := if idx < 25 then 0 else if idx < 50 then 1 else 2
    mkBigRanksAux rem' (idx + 1) (acc.push r)

/-- `50`-edge layered DAG (`0..24` → `25..49` → `50..74`), checked by `rfl` instead of
`10,000² = 10⁸` bit pairs! -/
abbrev bigEdges : Array FieldEdge := mkBigEdgesAux 50 0 #[]
abbrev bigRanks : Array Nat := mkBigRanksAux 75 0 #[]

theorem bigFieldAcyclic_rfl : checkFieldAcyclic bigEdges bigRanks = true := rfl

/-! ## 4. Kernel `#print axioms` Checks (`<= std3`) -/

#assert_std3 LeanQbe.T.Examples.Cec.Seq.fieldRank_lifts_portAcyclic
#assert_std3 LeanQbe.T.Examples.Cec.Seq.fieldCheck_lifts_portAcyclic
#assert_std3 LeanQbe.T.Examples.Cec.Seq.fieldDep_lifts_subDep
#assert_std3 LeanQbe.T.Examples.Cec.Seq.listedFieldDep_lifts_subDep
#assert_std3 LeanQbe.T.Examples.Cec.Seq.fieldDep_lifts_glueDep
#assert_std3 LeanQbe.T.Examples.Cec.Seq.compose_equiv_of_fieldAcyclic
#assert_std3 LeanQbe.T.Examples.Cec.Seq.compose_reuse_identical_of_fieldAcyclic
#assert_std3 LeanQbe.T.Examples.Cec.Seq.compose_equiv_of_manifest
#assert_std3 hs_composed_traceEquiv
#assert_std3 hs_nonvacuous_agree
#assert_std3 batch_manifest_traceEquiv
#assert_std3 batch_reuse_identical_traceEquiv
#assert_std3 laneGold_listedSubDep
#assert_std3 bigFieldAcyclic_rfl

end

end LeanQbeTest.T.CecSeqFieldComposeTest
