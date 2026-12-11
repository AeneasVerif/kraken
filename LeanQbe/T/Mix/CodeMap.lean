/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.RoSpec
public import LeanQbe.T.Native.ByteSemRoCommon
public import LeanQbe.T.Target
import LeanQbe.T.Logic.MemLemmas

/-!
# Harvard Multi-Segment `RoCodeMap` & Separation-Logic `W^X` `WxStep` (`LeanQbe.T.Mix.CodeMap`)

Pure, architecture-free (`0` ISA imports, `0` `@[extern]`/`unsafe`, `<= std3`) foundation
generalizing single-image NX `stepBRoCore` (`LeanQbe.T.Native.ByteSemRoCommon`) to monotone
multi-segment Harvard executable memory with separation-logic `W^X` publication (`sealRX`):

* `CodeSeg`, `CodeSeg.Disjoint`, `RoCodeMap`, `RoCodeMap.Sub`, `RoCodeMap.roState`:
  pairwise-disjoint 4 KiB-aligned immutable executable+`.rodata` segments.
* `stepMultiBRoCore`: arch-free multi-segment NX-gated step (`stepMultiBRoCore_singleton`,
  `stepMultiBRoCore_nx_fault`, `stepMultiBRoCore_done_of_ra_outside`,
  `multiBRo_eventually_sound_at_ra`).
* `eventually_multiBRo_mono`: Harvard monotonicity theorem (`<= std3`): any safe terminating trace
  in `C₁` targeting `ra` outside `C₂` executes identically in every extension `C₂ ⊇ C₁`.
* `WxStep` & `WxSteps`: separation-logic `W^X` publish transition (`WxStep.cpu` + `WxStep.sealRX`)
  atomically consuming writable `bytes base img.text` from `dmem`, validating `RoImageOk`,
  removing executable `[0, rodataOff)` from writable `dmem` (`WxStep.wx_code_removed`),
  retaining immutable `.rodata` (`Eq (img.roMemAt base)`), and sealing `newSeg` into `C' ⊇ C`
  (`WxStep.codeMap_sub`, `WxStep.nx_fault`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Mix

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native

/-! ## 1. `CodeSeg` and Multi-Segment Harvard `RoCodeMap` -/

/-- One sealed, immutable, 4 KiB page-aligned executable+`.rodata` segment in a Harvard
`RoCodeMap`. -/
public structure CodeSeg where
  base : Int64
  img : RoCodeImage
  aligned4k : base.toUInt64.toNat % 4096 = 0
  noWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64
  valid : RoImageOk img (img.entries.map Prod.fst)

/-- Pairwise address-disjointness of two loaded code segments. -/
@[expose] public def CodeSeg.Disjoint (s₁ s₂ : CodeSeg) : Prop :=
  s₁.base.toUInt64.toNat + s₁.img.text.size ≤ s₂.base.toUInt64.toNat ∨
  s₂.base.toUInt64.toNat + s₂.img.text.size ≤ s₁.base.toUInt64.toNat

public theorem CodeSeg.Disjoint.symm {s₁ s₂ : CodeSeg} (h : s₁.Disjoint s₂) : s₂.Disjoint s₁ :=
  h.elim Or.inr Or.inl

/-- Decidable range membership predicate: `pc ∈ [seg.base, seg.base + seg.img.text.size)`. -/
@[expose] public def CodeSeg.inRange (pc : Int64) (seg : CodeSeg) : Bool :=
  decide (seg.base.toUInt64.toNat ≤ pc.toUInt64.toNat ∧
    pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.text.size)

public theorem CodeSeg.inRange_eq_true_iff {pc : Int64} {seg : CodeSeg} :
    seg.inRange pc = true ↔
      seg.base.toUInt64.toNat ≤ pc.toUInt64.toNat ∧
      pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.text.size := by
  simp [CodeSeg.inRange]

public theorem CodeSeg.not_disjoint_of_inRange {pc : Int64} {s₁ s₂ : CodeSeg}
    (h₁ : s₁.inRange pc = true) (h₂ : s₂.inRange pc = true) : ¬ s₁.Disjoint s₂ := by
  rw [CodeSeg.inRange_eq_true_iff] at h₁ h₂
  rintro (hd | hd) <;> omega

public theorem CodeSeg.inRange_eq_false_of_raOutside {seg : CodeSeg} {ra : Int64}
    (hra : RaOutsideImage seg.base seg.img.text.size ra) : seg.inRange ra = false := by
  rw [Bool.eq_false_iff, ne_eq, CodeSeg.inRange_eq_true_iff]
  intro h
  rcases hra with hlt | hgt <;> omega

/-- Multi-segment Harvard code memory: pairwise-disjoint immutable `CodeSeg`s. -/
public structure RoCodeMap where
  segs : List CodeSeg
  disjoint : segs.Pairwise CodeSeg.Disjoint

/-- Empty multi-segment Harvard code map. -/
@[expose] public def RoCodeMap.empty : RoCodeMap where
  segs := []
  disjoint := List.Pairwise.nil

/-- Single-segment Harvard code map (embedding existing single-image `ByteSemRo` proofs). -/
@[expose] public def RoCodeMap.singleton (seg : CodeSeg) : RoCodeMap where
  segs := [seg]
  disjoint := List.pairwise_singleton _ _

/-- Prepend a fresh segment disjoint from every existing segment in `C`. -/
@[expose] public def RoCodeMap.cons (seg : CodeSeg) (C : RoCodeMap)
    (hdisj : ∀ s ∈ C.segs, seg.Disjoint s) : RoCodeMap where
  segs := seg :: C.segs
  disjoint := List.pairwise_cons.mpr ⟨hdisj, C.disjoint⟩

/-- Monotone extension (`C₁ ⊆ C₂`): every segment in `C₁` remains identically mapped in `C₂`. -/
@[expose] public def RoCodeMap.Sub (C₁ C₂ : RoCodeMap) : Prop :=
  ∀ s ∈ C₁.segs, s ∈ C₂.segs

public theorem RoCodeMap.Sub.refl (C : RoCodeMap) : C.Sub C :=
  fun _ h => h

public theorem RoCodeMap.Sub.trans {C₁ C₂ C₃ : RoCodeMap}
    (h12 : C₁.Sub C₂) (h23 : C₂.Sub C₃) : C₁.Sub C₃ :=
  fun s hs => h23 s (h12 s hs)

public theorem RoCodeMap.sub_cons (seg : CodeSeg) (C : RoCodeMap)
    (hdisj : ∀ s ∈ C.segs, seg.Disjoint s) : C.Sub (C.cons seg hdisj) :=
  fun _ hs => List.mem_cons_of_mem seg hs

/-- Resolve an arbitrary exported function symbol `sym` inside `seg` to its 64-bit virtual entry
address `seg.base + off` (valid across static, external, and dynamically JIT-sealed segments). -/
@[expose] public def CodeSeg.entryAddr? (seg : CodeSeg) (sym : Sym) : Option (BitVec 64) :=
  (seg.img.entry? sym).map fun off => seg.base.toBitVec + BitVec.ofNat 64 off

/-- Any exported entry resolved by `seg.entryAddr?` lies strictly within the executable prefix
`[seg.base, seg.base + seg.img.codeSize)` (and therefore strictly in range of `seg`). -/
public theorem CodeSeg.entryAddr?_bounds {seg : CodeSeg} {sym : Sym} {p : BitVec 64}
    (hmem : sym ∈ seg.img.entries.map Prod.fst) (haddr : seg.entryAddr? sym = some p) :
    seg.base.toUInt64.toNat ≤ p.toNat ∧ p.toNat < seg.base.toUInt64.toNat + seg.img.codeSize := by
  unfold CodeSeg.entryAddr? at haddr
  cases hoff : seg.img.entry? sym with
  | none => rw [hoff] at haddr; cases haddr
  | some off =>
    rw [hoff] at haddr; simp only [Option.map_some, Option.some.injEq] at haddr
    obtain ⟨off', hoff', hlt⟩ := seg.valid.entry_ok sym hmem
    rw [hoff] at hoff'; cases hoff'
    have hcle : seg.img.codeSize ≤ seg.img.text.size :=
      Nat.le_trans seg.valid.code_le_ro seg.valid.ro_le_size
    have hnw := seg.noWrap
    have hb : seg.base.toBitVec.toNat = seg.base.toUInt64.toNat := rfl
    rw [← haddr]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- Resolve an arbitrary symbol `sym` across all static/external/JIT segments in `C` to its
64-bit virtual entry address (returns the first matching segment's entry). -/
@[expose] public def RoCodeMap.entryAddr? (C : RoCodeMap) (sym : Sym) : Option (BitVec 64) :=
  C.segs.findSome? fun seg => seg.entryAddr? sym

/-- Witness that `C` maps symbol `sym` at segment `seg ∈ C.segs` to 64-bit entry address `p`. -/
@[expose] public def RoCodeMap.HasEntry (C : RoCodeMap) (sym : Sym) (p : BitVec 64) : Prop :=
  ∃ seg ∈ C.segs, sym ∈ seg.img.entries.map Prod.fst ∧ seg.entryAddr? sym = some p

/-- Monotonicity of multi-segment symbol resolution: any resolved 64-bit code pointer in `C₁`
remains identically mapped in every extension `C₂ ⊇ C₁`. -/
public theorem RoCodeMap.HasEntry.mono {C₁ C₂ : RoCodeMap} (hsub : C₁.Sub C₂)
    {sym : Sym} {p : BitVec 64} (h : C₁.HasEntry sym p) : C₂.HasEntry sym p := by
  rcases h with ⟨seg, hmem, hexp, haddr⟩
  exact ⟨seg, hsub seg hmem, hexp, haddr⟩

/-- Arch-free 64-bit code-pointer contract environment (`Δ`) for indirect calls (`Expr.callInd`,
BoringSSL method structs, and JIT `RtVtable` callbacks), indexed by raw 64-bit code address. -/
public abbrev CodePtrEnv : Type := BitVec 64 → (as bs : List Ty) → Spec as bs

/-- Pointwise entailment ordering on `CodePtrEnv`. -/
@[expose] public def CodePtrEnv.le (Δ₁ Δ₂ : CodePtrEnv) : Prop :=
  ∀ p as bs xs m Q X, Δ₁ p as bs xs m Q X → Δ₂ p as bs xs m Q X

/-- Combined immutable SLRO state of all sealed segments in `C` plus external `RoBuf`s `roExt`. -/
@[expose] public def RoCodeMap.roState (C : RoCodeMap) (roExt : RoState) : RoState :=
  C.segs.foldl (fun acc seg =>
    let r := seg.img.roStateAt seg.base
    { addr := fun sym => (acc.addr sym).or (r.addr sym)
      mem := acc.mem.union r.mem }) roExt

private theorem find?_eq_some_of_mem_pairwise {pc : Int64} :
    ∀ {segs : List CodeSeg}, segs.Pairwise CodeSeg.Disjoint →
      ∀ {seg : CodeSeg}, seg ∈ segs → seg.inRange pc = true →
      segs.find? (CodeSeg.inRange pc) = some seg
  | [], _, _, hm, _ => nomatch hm
  | s :: rest, hpw, seg, hm, hin => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    simp only [List.find?]
    rcases List.mem_cons.mp hm with rfl | hmem
    · simp [hin]
    · have hfalse : s.inRange pc = false := by
        cases hs : s.inRange pc with
        | false => rfl
        | true => exact False.elim (CodeSeg.not_disjoint_of_inRange hs hin (hhead seg hmem))
      simp only [hfalse]
      exact find?_eq_some_of_mem_pairwise htail hmem hin

public theorem RoCodeMap.find?_eq_some_of_mem {C : RoCodeMap} {seg : CodeSeg} {pc : Int64}
    (hmem : seg ∈ C.segs) (hin : seg.inRange pc = true) :
    C.segs.find? (CodeSeg.inRange pc) = some seg :=
  find?_eq_some_of_mem_pairwise C.disjoint hmem hin

public theorem RoCodeMap.find?_eq_none_of_raOutside {C : RoCodeMap} {ra : Int64}
    (hra : ∀ s ∈ C.segs, RaOutsideImage s.base s.img.text.size ra) :
    C.segs.find? (CodeSeg.inRange ra) = none := by
  rw [List.find?_eq_none]
  intro s hs htrue
  have hfalse := CodeSeg.inRange_eq_false_of_raOutside (hra s hs)
  rw [hfalse] at htrue
  cases htrue

/-! ## 2. Multi-Segment NX-Gated Step (`stepMultiBRoCore`) & Harvard Monotonicity -/

/-- Arch-free multi-segment NX-gated step (`stepMultiBRoCore`):
- Inside `[seg.base, seg.base + seg.img.codeSize)` for unique `seg ∈ C`: runs `execCode`.
- Inside `[seg.base + seg.img.codeSize, seg.base + seg.img.text.size)`: NX fault (`.unimplemented`).
- Outside every `seg ∈ C`: stutters (`ret st`), matching `stepBRoCore` for top-level `ra`. -/
@[expose] public def stepMultiBRoCore {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String) (C : RoCodeMap) (st : Kraken.MachineState Data)
    (ret : Kraken.MachineState Data → Kraken.Effects Data addrW) : Kraken.Effects Data addrW :=
  match C.segs.find? (CodeSeg.inRange st.pc) with
  | none => ret st
  | some seg => stepBRoCore execCode nxMsg seg.img seg.base st ret

/-- Single-segment compatibility: `stepMultiBRoCore` on `RoCodeMap.singleton seg` equals
`stepBRoCore` on `(seg.img, seg.base)` at every state `st`. -/
public theorem stepMultiBRoCore_singleton {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String) (seg : CodeSeg) (st : Kraken.MachineState Data)
    (ret : Kraken.MachineState Data → Kraken.Effects Data addrW) :
    stepMultiBRoCore execCode nxMsg (RoCodeMap.singleton seg) st ret =
      stepBRoCore execCode nxMsg seg.img seg.base st ret := by
  unfold stepMultiBRoCore RoCodeMap.singleton
  simp only [List.find?]
  cases hr : seg.inRange st.pc with
  | true => rfl
  | false =>
    rw [Bool.eq_false_iff, ne_eq, CodeSeg.inRange_eq_true_iff] at hr
    have hcle : seg.img.codeSize ≤ seg.img.text.size :=
      Nat.le_trans seg.valid.code_le_ro seg.valid.ro_le_size
    have hnot1 : ¬ (seg.base.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
        st.pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.codeSize) := by omega
    have hnot2 : ¬ (seg.base.toUInt64.toNat + seg.img.codeSize ≤ st.pc.toUInt64.toNat ∧
        st.pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.text.size) := by omega
    simp [stepBRoCore, hnot1, hnot2]

/-- Multi-segment formal NX enforcement: any instruction fetch from the `.rodata` tail
`[seg.base + seg.img.codeSize, seg.base + seg.img.text.size)` of any segment `seg ∈ C.segs`
faults (`.unimplemented`), so `Effects.All` is provably `False`. -/
public theorem stepMultiBRoCore_nx_fault {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {C : RoCodeMap} {seg : CodeSeg} (hmem : seg ∈ C.segs)
    {st : Kraken.MachineState Data} {Q : Kraken.MachineState Data → Prop}
    (hge : seg.base.toUInt64.toNat + seg.img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.text.size) :
    ¬ (stepMultiBRoCore execCode nxMsg C st .done).All Q := by
  have hin : seg.inRange st.pc = true :=
    CodeSeg.inRange_eq_true_iff.mpr ⟨by omega, hlt⟩
  unfold stepMultiBRoCore
  rw [C.find?_eq_some_of_mem hmem hin]
  exact stepBRoCore_nx_fault hge hlt

/-- Stutter outside all segments: when `st.pc = ra` lies strictly outside every segment of `C`,
`stepMultiBRoCore` returns `.done st`. -/
public theorem stepMultiBRoCore_done_of_ra_outside {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {C : RoCodeMap} {ra : Int64}
    (hra : ∀ s ∈ C.segs, RaOutsideImage s.base s.img.text.size ra)
    {st : Kraken.MachineState Data} (hpc : st.pc = ra) :
    stepMultiBRoCore execCode nxMsg C st .done = .done st := by
  unfold stepMultiBRoCore
  rw [hpc, C.find?_eq_none_of_raOutside hra]

public theorem multiBRo_stepRel_stutter_of_ra_outside {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {C : RoCodeMap} {ra : Int64}
    (hra : ∀ s ∈ C.segs, RaOutsideImage s.base s.img.text.size ra) :
    ∀ (st st' : Kraken.MachineState Data), st.pc = ra →
      (effectsReach st' (stepMultiBRoCore execCode nxMsg C st .done) ↔ st' = st) := by
  intro st st' hpc
  rw [stepMultiBRoCore_done_of_ra_outside hra hpc]
  rfl

public theorem multiBRo_eventually_sound_at_ra {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {C : RoCodeMap} {ra : Int64}
    (hra : ∀ s ∈ C.segs, RaOutsideImage s.base s.img.text.size ra)
    {P : Kraken.MachineState Data → Prop} {st₀ st' : Kraken.MachineState Data}
    (hev : Eventually (fun st post => (stepMultiBRoCore execCode nxMsg C st .done).All post)
      (fun st => st.pc = ra ∧ P st) st₀)
    (hsteps : Steps
      (fun (_ : Unit) st s' => effectsReach s' (stepMultiBRoCore execCode nxMsg C st .done))
      () st₀ st')
    (hpc : st'.pc = ra) : P st' :=
  eventually_sound_at_ra (e := ())
    (step1 := fun _ st post => (stepMultiBRoCore execCode nxMsg C st .done).All post)
    (stepRel := fun _ st s' => effectsReach s' (stepMultiBRoCore execCode nxMsg C st .done))
    (pc := Kraken.MachineState.pc)
    (fun hs hr => effectsReach_sound _ hs hr)
    (multiBRo_stepRel_stutter_of_ra_outside hra) hev hsteps hpc

/-- **Harvard Monotonicity Theorem (`<= std3`):** Any safe terminating trace in `C₁` targeting
`ra` (outside every segment in `C₂`) executes identically in every extension `C₂ ⊇ C₁`.
Every already-verified C0++ or JIT function in `C₁` remains valid unchanged whenever new code
segments are sealed into `C₂`. -/
public theorem eventually_multiBRo_mono {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {C₁ C₂ : RoCodeMap} (hsub : C₁.Sub C₂)
    {ra : Int64} (hra₂ : ∀ s ∈ C₂.segs, RaOutsideImage s.base s.img.text.size ra)
    {P : Kraken.MachineState Data → Prop} {st₀ : Kraken.MachineState Data}
    (hclosed : Eventually (fun st post => (stepMultiBRoCore execCode nxMsg C₁ st .done).All post)
      (fun st => st.pc = ra ∧ P st) st₀) :
    Eventually (fun st post => (stepMultiBRoCore execCode nxMsg C₂ st .done).All post)
      (fun st => st.pc = ra ∧ P st) st₀ := by
  induction hclosed with
  | done st hp => exact .done st hp
  | step st Q hs hcont ih =>
    have heq : stepMultiBRoCore execCode nxMsg C₂ st .done =
        stepMultiBRoCore execCode nxMsg C₁ st .done := by
      unfold stepMultiBRoCore
      cases hfind : C₁.segs.find? (CodeSeg.inRange st.pc) with
      | some seg =>
        have hmem₁ : seg ∈ C₁.segs := List.mem_of_find?_eq_some hfind
        have hin : seg.inRange st.pc = true := List.find?_some hfind
        rw [C₂.find?_eq_some_of_mem (hsub seg hmem₁) hin]
      | none =>
        have hstepDone : stepMultiBRoCore execCode nxMsg C₁ st .done = .done st := by
          unfold stepMultiBRoCore; rw [hfind]
        have hpc : st.pc = ra :=
          eventually_pc_eq_of_step_done (pc := Kraken.MachineState.pc) (fun _ hp => hp.1)
            (.step st Q hs hcont) (fun {Q'} hq => by rw [hstepDone] at hq; exact hq)
        rw [hpc, C₂.find?_eq_none_of_raOutside hra₂]
    exact .step st Q (heq ▸ hs) ih

/-! ## 3. Separation-Logic `W^X` Publish Transition (`WxStep` & `WxSteps`) -/

/-- **Separation-Logic `W^X` Publish Transition (`WxStep`):**
Extends `stepMultiBRoCore` at a single reserved stub address `sealPc` (outside every segment)
by atomically consuming writable `[base, base + img.text.size)` from `dmem`, validating `img`
(`RoImageOk` + 4 KiB alignment + non-wrap + disjointness from `C`), removing the executable
prefix `[0, rodataOff)` from writable `dmem` (enforcing W^X mathematically via separation logic),
retaining `.rodata` as read-only `Eq (img.roMemAt base)`, and sealing `newSeg` into `C' ⊇ C`. -/
public inductive WxStep {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String)
    (dmemOf : Data → Mem 64) (setDmem : Data → Mem 64 → Data)
    (sealPc : Int64) (parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)) :
    (RoCodeMap × Kraken.MachineState Data) → (RoCodeMap × Kraken.MachineState Data) → Prop
  | cpu {C st st'} :
      st.pc ≠ sealPc →
      effectsReach st' (stepMultiBRoCore execCode nxMsg C st .done) →
      WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C, st')
  | sealRX {C st base img ra dataRet F_rest dmem'} :
      st.pc = sealPc →
      parseSealArgs st.data = some (base, img, ra, dataRet) →
      (hAlign : base.toUInt64.toNat % 4096 = 0) →
      (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64) →
      (hValid : RoImageOk img (img.entries.map Prod.fst)) →
      (hDisj : ∀ s ∈ C.segs, CodeSeg.Disjoint ⟨base, img, hAlign, hNoWrap, hValid⟩ s) →
      (dmemOf st.data =⋆ bytes base.toBitVec img.text.data.toList ⋆ F_rest) →
      (dmem' =⋆ Eq (img.roMemAt base) ⋆ F_rest) →
      WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs
        (C, st) (C.cons ⟨base, img, hAlign, hNoWrap, hValid⟩ hDisj, ⟨setDmem dataRet dmem', ra⟩)

/-- Every single `WxStep` transition monotonically extends the Harvard `RoCodeMap` (`C ⊆ C'`). -/
public theorem WxStep.codeMap_sub {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    (h : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st')) :
    C.Sub C' := by
  cases h with
  | cpu _ _ => exact RoCodeMap.Sub.refl C
  | sealRX _ _ _ _ _ hDisj _ _ => exact RoCodeMap.sub_cons _ C hDisj

/-- Reflexive-transitive closure of `WxStep` (multi-step execution interleaved with dynamic
`W^X` `sealRX` publications). -/
public abbrev WxSteps {Data : Type} {addrW : Nat}
    (execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW)
    (nxMsg : Nat → String)
    (dmemOf : Data → Mem 64) (setDmem : Data → Mem 64 → Data)
    (sealPc : Int64) (parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)) :
    (RoCodeMap × Kraken.MachineState Data) → (RoCodeMap × Kraken.MachineState Data) → Prop :=
  Steps (fun (_ : Unit) => WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs) ()

/-- Multi-step `WxSteps` monotonicity: `RoCodeMap` only ever grows across arbitrary interleaved
CPU execution and `sealRX` publications. -/
public theorem WxSteps.codeMap_sub {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {p₁ p₂ : RoCodeMap × Kraken.MachineState Data}
    (h : WxSteps execCode nxMsg dmemOf setDmem sealPc parseSealArgs p₁ p₂) :
    p₁.1.Sub p₂.1 := by
  induction h with
  | refl s => exact RoCodeMap.Sub.refl s.1
  | step hs _ ih => exact (WxStep.codeMap_sub hs).trans ih

/-- **Mathematical W^X Enforcement:** Every byte address in the executable prefix
`[base, base + img.rodataOff)` is strictly absent from `img.roMemAt base` (so after `WxStep.sealRX`,
executable code pages are no longer owned in writable `dmem`, preventing self-modifying code). -/
public theorem roMemAt_not_mem_codePrefix {img : RoCodeImage} {base : Int64}
    (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hRoLe : img.rodataOff ≤ img.text.size)
    {off : Nat} (hoff : off < img.rodataOff) :
    (base.toBitVec + BitVec.ofNat 64 off) ∉ img.roMemAt base := by
  intro hmem
  unfold RoCodeImage.roMemAt RoCodeImage.rodataList RoCodeImage.rodataBytes at hmem
  rw [mem_At_iff] at hmem
  obtain ⟨i, hi, heq⟩ := hmem
  have hlen : (img.text.extract img.rodataOff img.text.size).data.toList.length =
      img.text.size - img.rodataOff := by
    change (img.text.extract img.rodataOff img.text.size).size = img.text.size - img.rodataOff
    rw [ByteArray.size_extract]
    omega
  rw [hlen] at hi
  have hnat := congrArg BitVec.toNat heq
  have hbNat : base.toBitVec.toNat = base.toUInt64.toNat := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

/-- Post-`sealRX` NX enforcement: any instruction fetch into `[base + img.codeSize,
base + img.text.size)` of a newly sealed segment faults with `.unimplemented`. -/
public theorem sealRX_nx_fault {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {C : RoCodeMap} {base : Int64} {img : RoCodeImage}
    (hAlign : base.toUInt64.toNat % 4096 = 0)
    (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hValid : RoImageOk img (img.entries.map Prod.fst))
    (hDisj : ∀ s ∈ C.segs, CodeSeg.Disjoint ⟨base, img, hAlign, hNoWrap, hValid⟩ s)
    {st : Kraken.MachineState Data} {Q : Kraken.MachineState Data → Prop}
    (hge : base.toUInt64.toNat + img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < base.toUInt64.toNat + img.text.size) :
    ¬ (stepMultiBRoCore execCode nxMsg
        (C.cons ⟨base, img, hAlign, hNoWrap, hValid⟩ hDisj) st .done).All Q :=
  stepMultiBRoCore_nx_fault (C := C.cons ⟨base, img, hAlign, hNoWrap, hValid⟩ hDisj)
    (seg := ⟨base, img, hAlign, hNoWrap, hValid⟩) List.mem_cons_self hge hlt

end LeanQbe.T.Mix
