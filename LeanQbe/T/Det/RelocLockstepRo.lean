/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Logic.MemLemmas

/-!
# Unified Lock-Step Relocation Soundness over `interpCoreRo` (`RelocLockstepRo`)

Extends `RelocLockstep` from `interpFlat` to the unified `FlatInterpRo.interpCoreRo` engine,
covering simultaneously:
* `.roAddr sym k` via `RoRelocCfg.roSyms` and `RoCodeRel.roSymAddr`,
* `.fnAddr sym k` via `FnSigLookup` and `RoCodeRel.fnAddrAgree`,
* `.callInd fn bs args k` via `ValRel (.codePtr ...)` + `RoCodeRel.symOfAddrAgree`,
* `.load` over `roLoadMem ro.mem m` and `.store` rejecting `readOnlyRegions`,
* `.stackalloc size align ts body k` via fresh non-escaping lexical region `rStk := cfg.numRegions`,
  extending `MemRel` on entry and reclaiming via `freeMemRange` on `.done` / `.ok` exit.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap

public section

/-! ## 1. Extended `RoCodeRel` & Callee Certificate Predicates -/

/-- Compatibility between two `(ro, cm)` runtime environments and `(rc, sigs, fnSigs, ρ₁, ρ₂)`. -/
structure RoCodeRel (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (ρ₁ ρ₂ : Placement) (ro₁ ro₂ : RoState) (cm₁ cm₂ : RoCodeMap) : Prop where
  /-- Every declared `.rodata` symbol resolves to `(ρ.base r + off)` in both placements. -/
  roSymAddr : ∀ sym r off, rc.lookupRoSym sym = some (r, off) →
    r < rc.cfg.numRegions ∧
    ro₁.addr sym = some (ρ₁.base r + BitVec.ofNat 64 off) ∧
    ro₂.addr sym = some (ρ₂.base r + BitVec.ofNat 64 off) ∧
    off ≤ ρ₁.size r + relocSlack
  /-- `.rodata` memory preserves `MemRel` under `roLoadMem` for any mutable memories disjoint from
  `.rodata`. -/
  roMemRel : ∀ m₁ m₂,
    m₁.inter ro₁.mem = ∅ → m₂.inter ro₂.mem = ∅ →
    MemRel rc.cfg ρ₁ ρ₂ m₁ m₂ →
    MemRel rc.cfg ρ₁ ρ₂ (roLoadMem ro₁.mem m₁) (roLoadMem ro₂.mem m₂)
  /-- `.fnAddr` symbols agree with `(ρ₁.fnAddr, ρ₂.fnAddr)` and carry their declared `fnSig`. -/
  fnAddrAgree : ∀ sym as bs sig, fnSigs sym = some (as, bs, sig) →
    ∀ p₁ p₂, cm₁.addrOfSym sym = some p₁ → cm₂.addrOfSym sym = some p₂ →
      ρ₁.fnAddr sym = some p₁ ∧ ρ₂.fnAddr sym = some p₂ ∧
      ρ₁.code.fnSig sym = some (as, bs, sig) ∧ ρ₂.code.fnSig sym = some (as, bs, sig)
  /-- `cm.symOfAddr` agrees with `ρ.fnAddr` on mapped code pointers. -/
  symOfAddrAgree₁ : ∀ f p₁, ρ₁.fnAddr f = some p₁ → cm₁.symOfAddr p₁ = some f
  symOfAddrAgree₂ : ∀ f p₂, ρ₂.fnAddr f = some p₂ → cm₂.symOfAddr p₂ = some f
  /-- Every symbol with a `fnSig` in `ρ₁.code` is registered in `sigs` with that `RelocSig`. -/
  codeSigAgree : ∀ f as bs sig, ρ₁.code.fnSig f = some (as, bs, sig) → sigs f = some sig

/-- Every callable function in `M` with a signature in `sigs` passes unified `Func.relocCheckRo`. -/
@[expose] def CalleeRelocCheckedRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (M : Module) : Prop :=
  ∀ (f : Sym) (as bs : List Ty) (body : Func as bs) (sig : RelocSig),
    lookupFn M f as bs = some body →
    sigs f = some sig →
    ∃ hints, body.relocCheckRo rc sigs fnSigs hints sig = true

/-- Every struct slot in `cfg` references only regions `< cfg.numRegions`. -/
@[expose] def RelocCfg.slotsInBounds (cfg : RelocCfg) : Prop :=
  ∀ r < cfg.numRegions, ∀ sd, cfg.struct? r = some sd →
    ∀ q, (RKind.ofCellKind (sd.slotKind q)).mentionsRegion cfg.numRegions = false

/-- Push a fresh scalar stack region at index `rStk` with base `p` and byte size `sz`. -/
@[expose] def Placement.pushStack (ρ : Placement) (rStk : RegionId) (p : BitVec 64) (sz : Nat) :
    Placement where
  base := fun r => if r = rStk then p else ρ.base r
  size := fun r => if r = rStk then sz else ρ.size r
  code := ρ.code

/-- Extend `RoRelocCfg` with one fresh 16-byte-aligned scalar stack region. -/
@[expose] def RoRelocCfg.pushStack (rc : RoRelocCfg) : RoRelocCfg :=
  { rc with cfg := ⟨rc.cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩ }

/-- Stack-step admissibility for `.stackalloc`s staying inside explicit non-null stack arenas
`[spLo₁, sp₁)` and `[spLo₂, sp₂)`: for any `size < 2 ^ 31` whose aligned bump lands in-arena on
both runs, the extended placements form a `GoodPair`, satisfy headroom for `totalCap`, and
preserve `RoCodeRel` and `CalleeRelocCheckedRo`. -/
@[expose] def StackAllocStepOk (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (M : Module) (ρ₁ ρ₂ : Placement) (ro₁ ro₂ : RoState) (cm₁ cm₂ : RoCodeMap)
    (spLo₁ sp₁ spLo₂ sp₂ : Nat) : Prop :=
  rc.cfg.slotsInBounds ∧
  ∀ (size : Nat) (sp₁' sp₂' : Nat) (p₁ p₂ : BitVec 64),
    size < 2 ^ 31 →
    nextGuestSp sp₁ size = some (sp₁', p₁) →
    nextGuestSp sp₂ size = some (sp₂', p₂) →
    spLo₁ ≤ sp₁' →
    spLo₂ ≤ sp₂' →
    let rStk := rc.cfg.numRegions
    let rc' := rc.pushStack
    let ρ₁' := ρ₁.pushStack rStk p₁ size
    let ρ₂' := ρ₂.pushStack rStk p₂ size
    GoodPair rc'.cfg ρ₁' ρ₂' ∧
    p₁.toNat + totalRegionSize rc.cfg ρ₁ + 1 < 2 ^ 64 ∧
    p₂.toNat + totalRegionSize rc.cfg ρ₂ + 1 < 2 ^ 64 ∧
    RoCodeRel rc' sigs fnSigs ρ₁' ρ₂' ro₁ ro₂ cm₁ cm₂ ∧
    CalleeRelocCheckedRo rc' sigs fnSigs M

/-- Execution-trace guard certifying that every `.stackalloc` executed along run 1 stays inside
`[spLo₁, sp₁)` / `[spLo₂, sp₂)`, requires `allowStk = true`, and executes no nested `.stackalloc`
inside its body. -/
@[expose] def CoreStackBounds (M : Module) (ro₁ : RoState) (cm₁ : RoCodeMap)
    (spLo₁ sp₁ spLo₂ sp₂ : Nat) :
    Nat → Option (List Ty) → {rs : List Ty} →
    List (GroupFrame rs) → List ((t : Ty) × Val t) → TFlat rs → Mem 64 → Bool → Prop
  | 0, _, _, _, _, _, _, _ => True
  | fuel + 1, doneSig?, _, ls₁, vs₁, tf, m₁, allowStk =>
    match tf with
    | .let_ op k =>
      match evalOp vs₁ op with
      | some r =>
          CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ (pushTup r vs₁) k m₁
            allowStk
      | none => True
    | .roAddr sym k =>
      match ro₁.addr sym with
      | some p =>
          CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ (⟨i64, p⟩ :: vs₁) k m₁
            allowStk
      | none => True
    | .fnAddr sym k =>
      match cm₁.addrOfSym sym with
      | some p =>
          CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ (⟨i64, p⟩ :: vs₁) k m₁
            allowStk
      | none => True
    | .load t a k =>
      match evalArg vs₁ a with
      | some a₁ =>
        match loadVal (roLoadMem ro₁.mem m₁) t a₁ with
        | some v =>
            CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ (⟨t, v⟩ :: vs₁) k m₁
              allowStk
        | none => True
      | none => True
    | .store (t := t) v a k =>
      match evalArg vs₁ v, evalArg vs₁ a with
      | some v₁, some a₁ =>
        match m₁.loadInt a₁ t.bytes with
        | some _ =>
            CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ vs₁ k
              (storeMem m₁ t a₁ v₁) allowStk
        | none => True
      | _, _ => True
    | .call f (as := as) bs args k _ =>
      match evalArgs vs₁ args with
      | some vargs =>
        match lookupFn M f as bs with
        | some calleeBody =>
          CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel none [] (pushTup vargs [])
            (reifyFunc calleeBody) m₁ allowStk ∧
          match interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup vargs [])
              (reifyFunc calleeBody) m₁ with
          | .ok rets m_mid =>
              CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁
                (pushTup rets vs₁) k m_mid allowStk
          | _ => True
        | none => True
      | none => True
    | .callTable tbl (as := as) bs idx args k =>
      match evalArg vs₁ idx, evalArgs vs₁ args with
      | some vidx, some vargs =>
        match tbl.targets[vidx.toNat]? with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel none [] (pushTup vargs [])
              (reifyFunc calleeBody) m₁ allowStk ∧
            match interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup vargs [])
                (reifyFunc calleeBody) m₁ with
            | .ok rets m_mid =>
                CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁
                  (pushTup rets vs₁) k m_mid allowStk
            | _ => True
          | none => True
        | none => True
      | _, _ => True
    | .callInd fn (as := as) bs args k =>
      match evalArg vs₁ fn, evalArgs vs₁ args with
      | some pc, some vargs =>
        match cm₁.symOfAddr pc with
        | some f =>
          match lookupFn M f as bs with
          | some calleeBody =>
            CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel none [] (pushTup vargs [])
              (reifyFunc calleeBody) m₁ allowStk ∧
            match interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup vargs [])
                (reifyFunc calleeBody) m₁ with
            | .ok rets m_mid =>
                CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁
                  (pushTup rets vs₁) k m_mid allowStk
            | _ => True
          | none => True
        | none => True
      | _, _ => True
    | .stackalloc size align ts body k =>
      if checkStackAllocOk size align then
        match nextGuestSp sp₁ size, nextGuestSp sp₂ size with
        | some (sp₁', p₁), some (sp₂', _) =>
          if memRangeFree m₁ p₁ size && memRangeFree ro₁.mem p₁ size then
            let m_all := m₁.union ((List.replicate size (0 : UInt8)).At p₁)
            allowStk = true ∧
            spLo₁ ≤ sp₁' ∧
            spLo₂ ≤ sp₂' ∧
            CoreStackBounds M ro₁ cm₁ spLo₁ sp₁' spLo₂ sp₂' fuel (some ts) []
              (⟨i64, p₁⟩ :: vs₁) body m_all false ∧
            match interpCoreRo M ro₁ cm₁ sp₁' fuel (some ts) [] (⟨i64, p₁⟩ :: vs₁) body m_all with
            | .done ts' vargs m_out =>
              match listTyDecEq ts' ts with
              | isTrue hts =>
                  CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁
                    (pushTup (hts ▸ vargs) vs₁) k (freeMemRange m_out p₁ size) allowStk
              | isFalse _ => True
            | _ => True
          else True
        | _, _ => True
      else True
    | .jnz c t e =>
      match evalArg vs₁ c with
      | some true =>
          CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ vs₁ t m₁ allowStk
      | some false =>
          CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls₁ vs₁ e m₁ allowStk
      | none => True
    | .jump (ts := ts) j args =>
      match evalArgs vs₁ args with
      | some vargs =>
        match lookupLabel ls₁ j with
        | some ⟨ts', b, vs_tgt, ls_tgt⟩ =>
          match listTyDecEq ts' ts with
          | isTrue hts =>
              CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig? ls_tgt
                (pushTup (hts ▸ vargs) vs_tgt) b m₁ allowStk
          | isFalse _ => True
        | none => True
      | none => True
    | .ret _ | .exit _ _ | .hlt => True
    | .group bodies k =>
        CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel doneSig?
          (⟨pushTBlocks bodies [], vs₁⟩ :: ls₁) vs₁ k m₁ allowStk

/-- Function-level stack-bounds witness over `interpFuncRoFull`. -/
abbrev FnStackBounds (M : Module) (ro₁ : RoState) (cm₁ : RoCodeMap)
    (spLo₁ sp₁ spLo₂ sp₂ : Nat) (fuel : Nat) (fn : Fn) (args₁ : Tup Val fn.as)
    (m₁ : Mem 64) (allowStk : Bool) : Prop :=
  CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel none [] (pushTup args₁ [])
    (reifyFunc fn.body) m₁ allowStk

private theorem StackAllocStepOk.slotsOk {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {M : Module} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat}
    (h : StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂) :
    rc.cfg.slotsInBounds :=
  h.1

private theorem StackAllocStepOk.step {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {M : Module} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat}
    (h : StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂)
    (size : Nat) (sp₁' sp₂' : Nat) (p₁ p₂ : BitVec 64)
    (hsz31 : size < 2 ^ 31)
    (h1 : nextGuestSp sp₁ size = some (sp₁', p₁))
    (h2 : nextGuestSp sp₂ size = some (sp₂', p₂))
    (hlo1 : spLo₁ ≤ sp₁') (hlo2 : spLo₂ ≤ sp₂') :
    let rStk := rc.cfg.numRegions
    let rc' := rc.pushStack
    let ρ₁' := ρ₁.pushStack rStk p₁ size
    let ρ₂' := ρ₂.pushStack rStk p₂ size
    GoodPair rc'.cfg ρ₁' ρ₂' ∧
    p₁.toNat + totalRegionSize rc.cfg ρ₁ + 1 < 2 ^ 64 ∧
    p₂.toNat + totalRegionSize rc.cfg ρ₂ + 1 < 2 ^ 64 ∧
    RoCodeRel rc' sigs fnSigs ρ₁' ρ₂' ro₁ ro₂ cm₁ cm₂ ∧
    CalleeRelocCheckedRo rc' sigs fnSigs M :=
  h.2 size sp₁' sp₂' p₁ p₂ hsz31 h1 h2 hlo1 hlo2

/-! ## 2. Stack-Region Lift / Drop Lemmas (`ValRel`, `RelocEnvRel`, `MemRel`) -/

theorem totalRegionSize_pushStack (cfg : RelocCfg) (ρ : Placement)
    (p : BitVec 64) (sz : Nat) :
    totalRegionSize ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ.pushStack cfg.numRegions p sz) = totalRegionSize cfg ρ + sz := by
  unfold totalRegionSize RelocCfg.numRegions
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]
  have hmap : (List.range cfg.regions.length).map (ρ.pushStack cfg.regions.length p sz).size =
      (List.range cfg.regions.length).map ρ.size := by
    refine List.map_congr_left fun r hr => ?_
    have hlt : r < cfg.regions.length := List.mem_range.mp hr
    simp [Placement.pushStack, Nat.ne_of_lt hlt]
  rw [hmap]
  simp [Placement.pushStack]

private theorem scalRel_pushStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz : Nat}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hp1 : p₁.toNat + totalRegionSize cfg ρ₁ + 1 < 2 ^ 64)
    (hp2 : p₂.toNat + totalRegionSize cfg ρ₂ + 1 < 2 ^ 64)
    {s : ScalInfo} {t : Ty} {v : Val t}
    (h : ScalRel cfg ρ₁ ρ₂ s t v) :
    ScalRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz) s t v := by
  have hnum : (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).numRegions =
      cfg.numRegions + 1 := by simp [RelocCfg.numRegions]
  have htot_eq : totalRegionSize cfg ρ₁ = totalRegionSize cfg ρ₂ := by
    unfold totalRegionSize
    congr 1
    exact List.map_congr_left fun r hr => hsz r (List.mem_range.mp hr)
  cases s with
  | any => exact h
  | range _ _ _ => cases t <;> exact h
  | regCap r lo =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨hr, hlo, hhi⟩
        refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, hlo, ?_⟩
        simpa [Placement.pushStack, Nat.ne_of_lt hr] using hhi
      · simp [ScalRel, h64]
    | _ => exact h
  | totalCap lo =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨hlo, hhi, h1, h2⟩
        refine ⟨hlo, by rw [totalRegionSize_pushStack]; omega, ?_, ?_⟩
        · intro r hr; rw [hnum] at hr
          by_cases hlt : r < cfg.numRegions
          · simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1 r hlt
          · have rfl_r : r = cfg.numRegions := by omega
            subst rfl_r; simp only [Placement.pushStack, ↓reduceIte]; omega
        · intro r hr; rw [hnum] at hr
          by_cases hlt : r < cfg.numRegions
          · simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2 r hlt
          · have rfl_r : r = cfg.numRegions := by omega
            subst rfl_r; simp only [Placement.pushStack, ↓reduceIte]; omega
      · simp [ScalRel, h64]
    | _ => exact h
  | invTotalCap =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨x, hx, hv, h1, h2⟩
        refine ⟨x, by rw [totalRegionSize_pushStack]; omega, hv, ?_, ?_⟩
        · intro r hr; rw [hnum] at hr
          by_cases hlt : r < cfg.numRegions
          · simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1 r hlt
          · have rfl_r : r = cfg.numRegions := by omega
            subst rfl_r; simp only [Placement.pushStack, ↓reduceIte]; omega
        · intro r hr; rw [hnum] at hr
          by_cases hlt : r < cfg.numRegions
          · simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2 r hlt
          · have rfl_r : r = cfg.numRegions := by omega
            subst rfl_r; simp only [Placement.pushStack, ↓reduceIte]; omega
      · simp [ScalRel, h64]
    | _ => exact h
  | baseCap r lo =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨hr, hlo, hhi, h1, h2⟩
        refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, hlo,
          by rw [totalRegionSize_pushStack]; omega, ?_, ?_⟩
        · simpa [Placement.pushStack, Nat.ne_of_lt hr] using h1
        · simpa [Placement.pushStack, Nat.ne_of_lt hr] using h2
      · simp [ScalRel, h64]
    | _ => exact h
  | invBaseCap r =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨hr, x, hx, hv, h1, h2⟩
        refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, x,
          by rw [totalRegionSize_pushStack]; omega, hv, ?_, ?_⟩
        · simpa [Placement.pushStack, Nat.ne_of_lt hr] using h1
        · simpa [Placement.pushStack, Nat.ne_of_lt hr] using h2
      · simp [ScalRel, h64]
    | _ => exact h

theorem valRel_pushStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz : Nat}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hp1 : p₁.toNat + totalRegionSize cfg ρ₁ + 1 < 2 ^ 64)
    (hp2 : p₂.toNat + totalRegionSize cfg ρ₂ + 1 < 2 ^ 64)
    {k : RKind} {t : Ty} {v₁ v₂ : Val t}
    (h : ValRel cfg ρ₁ ρ₂ k t v₁ v₂) :
    ValRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz) k t v₁ v₂ := by
  have hnum : (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).numRegions =
      cfg.numRegions + 1 := by simp [RelocCfg.numRegions]
  cases k with
  | scal s => exact ⟨h.1, scalRel_pushStack hsz hp1 hp2 h.2⟩
  | ptr r b =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    cases b with
    | unbnd =>
      rcases h with ⟨hr, h2⟩
      refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, ?_⟩
      simpa [Placement.delta, Placement.pushStack, Nat.ne_of_lt hr] using h2
    | bnd lo sl =>
      rcases h with ⟨hr, hsl, off, hlo, hhi, h1, h2⟩
      refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, hsl, off, hlo, ?_, ?_, ?_⟩ <;>
        simpa [Placement.pushStack, Nat.ne_of_lt hr] using (by assumption)
    | strictInReg =>
      rcases h with ⟨hr, off, hoff, h1, h2⟩
      refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, off, ?_, ?_, ?_⟩ <;>
        simpa [Placement.pushStack, Nat.ne_of_lt hr] using (by assumption)
  | hdr r lo hi step =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, off, hlo, hhi, hd, hsl, h1, h2⟩
    refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, off, hlo, hhi, hd, ?_, ?_, ?_⟩ <;>
      simpa [Placement.pushStack, Nat.ne_of_lt hr] using (by assumption)
  | optPtr r b =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, h0 | ⟨off, hoff, h1, h2⟩⟩
    · exact ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, Or.inl h0⟩
    · refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, Or.inr ⟨off, ?_, ?_, ?_⟩⟩ <;>
        simpa [Placement.pushStack, Nat.ne_of_lt hr] using (by assumption)
  | optHdr r off =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, h0 | ⟨hoff, h1, h2⟩⟩
    · exact ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, Or.inl h0⟩
    · refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, Or.inr ⟨?_, ?_, ?_⟩⟩ <;>
        simpa [Placement.pushStack, Nat.ne_of_lt hr] using (by assumption)
  | optPtrOff r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, h1 | h2⟩
    · exact ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, Or.inl h1⟩
    · refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, Or.inr ?_⟩
      simpa [Placement.delta, Placement.pushStack, Nat.ne_of_lt hr] using h2
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    rcases h with ⟨hr, h1, h2⟩
    refine ⟨by rw [hnum]; exact Nat.lt_succ_of_lt hr, ?_, ?_⟩ <;>
      simpa [Placement.pushStack, Nat.ne_of_lt hr] using (by assumption)
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    exact h

private theorem valRel_dropStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz : Nat} {k : RKind} {t : Ty} {v₁ v₂ : Val t}
    (hnm : k.mentionsRegion cfg.numRegions = false)
    (h : ValRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz) k t v₁ v₂) :
    ValRel cfg ρ₁ ρ₂ k t v₁ v₂ := by
  have hnum : (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).numRegions =
      cfg.numRegions + 1 := by simp [RelocCfg.numRegions]
  cases k with
  | scal s =>
    refine ⟨h.1, ?_⟩
    have hs := h.2
    cases s with
    | any => exact hs
    | range _ _ _ => cases t <;> exact hs
    | totalCap _ | invTotalCap | baseCap _ _ | invBaseCap _ => cases hnm
    | regCap r lo =>
      have hne : cfg.numRegions ≠ r := by
        simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
      cases t with
      | bits n =>
        by_cases h64 : n = 64
        · subst h64; rcases hs with ⟨hr, hlo, hhi⟩
          rw [hnum] at hr
          have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
          refine ⟨hlt, hlo, ?_⟩
          simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hhi
        · simp [ScalRel, h64]
      | _ => exact hs
  | ptr r b =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    have hne : cfg.numRegions ≠ r := by simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
    cases b with
    | unbnd =>
      rcases h with ⟨hr, h2⟩; rw [hnum] at hr
      have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
      exact ⟨hlt, by simpa [Placement.delta, Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩
    | bnd lo sl =>
      rcases h with ⟨hr, hsl, off, hlo, hhi, h1, h2⟩; rw [hnum] at hr
      have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
      exact ⟨hlt, hsl, off, hlo,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hhi,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩
    | strictInReg =>
      rcases h with ⟨hr, off, hoff, h1, h2⟩; rw [hnum] at hr
      have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
      exact ⟨hlt, off,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hoff,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩
  | hdr r lo hi step =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    have hne : cfg.numRegions ≠ r := by simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
    rcases h with ⟨hr, off, hlo, hhi, hd, hsl, h1, h2⟩; rw [hnum] at hr
    have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
    exact ⟨hlt, off, hlo, hhi, hd,
      by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hsl,
      by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1,
      by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩
  | optPtr r b =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    have hne : cfg.numRegions ≠ r := by simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
    rcases h with ⟨hr, hrest⟩; rw [hnum] at hr
    have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
    rcases hrest with h0 | ⟨off, hoff, h1, h2⟩
    · exact ⟨hlt, Or.inl h0⟩
    · exact ⟨hlt, Or.inr ⟨off,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hoff,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩⟩
  | optHdr r off =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    have hne : cfg.numRegions ≠ r := by simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
    rcases h with ⟨hr, hrest⟩; rw [hnum] at hr
    have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
    rcases hrest with h0 | ⟨hoff, h1, h2⟩
    · exact ⟨hlt, Or.inl h0⟩
    · exact ⟨hlt, Or.inr ⟨
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using hoff,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1,
        by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩⟩
  | optPtrOff r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    have hne : cfg.numRegions ≠ r := by simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
    rcases h with ⟨hr, hrest⟩; rw [hnum] at hr
    have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
    rcases hrest with h1 | h2
    · exact ⟨hlt, Or.inl h1⟩
    · exact ⟨hlt, Or.inr (by
        simpa [Placement.delta, Placement.pushStack, Nat.ne_of_lt hlt] using h2)⟩
  | wrapLimit r =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    have hne : cfg.numRegions ≠ r := by simpa [RKind.mentionsRegion, beq_iff_eq] using hnm
    rcases h with ⟨hr, h1, h2⟩; rw [hnum] at hr
    have hlt : r < cfg.numRegions := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hne.symm
    exact ⟨hlt,
      by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h1,
      by simpa [Placement.pushStack, Nat.ne_of_lt hlt] using h2⟩
  | codePtr _ _ _ _ | optCodePtr _ _ _ _ =>
    have ht := valRel_bits64_of_nonScal rfl h; subst ht
    exact h

private theorem tupValRel_dropStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz : Nat} :
    ∀ {ks : List RKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      RKind.listMentionsRegion cfg.numRegions ks = false →
      TupValRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
        (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz) ks ts xs₁ xs₂ →
      TupValRel cfg ρ₁ ρ₂ ks ts xs₁ xs₂
  | [], [], (), (), _, _ => trivial
  | _ :: _, _ :: _, (_, _), (_, _), hnm, ⟨hv, htl⟩ => by
      simp only [RKind.listMentionsRegion, Bool.or_eq_false_iff] at hnm
      exact ⟨valRel_dropStack hnm.1 hv, tupValRel_dropStack hnm.2 htl⟩

private theorem branchRefHolds_pushStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz nv : Nat} {vs₁ vs₂ : List ((t : Ty) × Val t)} {ref : BranchRef}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hp1 : p₁.toNat + totalRegionSize cfg ρ₁ + 1 < 2 ^ 64)
    (hp2 : p₂.toNat + totalRegionSize cfg ρ₂ + 1 < 2 ^ 64)
    (h : BranchRefHolds cfg ρ₁ ρ₂ nv vs₁ vs₂ ref) :
    BranchRefHolds ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz) nv vs₁ vs₂ ref := by
  have hnum : (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).numRegions =
      cfg.numRegions + 1 := by simp [RelocCfg.numRegions]
  cases ref with
  | scalLe _ _ | scalGe _ _ | codePtrNonNull _ _ _ _ _ => exact h
  | ptrNonNull lvl r bnd =>
    have hlt := h.2.1
    have hnm : (RKind.optPtr r bnd).mentionsRegion cfg.numRegions = false := by
      simp [RKind.mentionsRegion, Nat.ne_of_gt hlt]
    exact ⟨h.1, by rw [hnum]; exact Nat.lt_succ_of_lt hlt, fun v₁ v₂ h1 h2 hvr =>
      valRel_pushStack hsz hp1 hp2 (h.2.2 v₁ v₂ h1 h2 (valRel_dropStack hnm hvr))⟩
  | hdrNonNull lvl r off =>
    have hlt := h.2.1
    have hnm : (RKind.optHdr r off).mentionsRegion cfg.numRegions = false := by
      simp [RKind.mentionsRegion, Nat.ne_of_gt hlt]
    exact ⟨h.1, by rw [hnum]; exact Nat.lt_succ_of_lt hlt, fun v₁ v₂ h1 h2 hvr =>
      valRel_pushStack hsz hp1 hp2 (h.2.2 v₁ v₂ h1 h2 (valRel_dropStack hnm hvr))⟩
  | ptrStrictInReg lvl r =>
    have hlt := h.2.1
    exact ⟨h.1, by rw [hnum]; exact Nat.lt_succ_of_lt hlt, fun v₁ v₂ h1 h2 ⟨b, hvr⟩ =>
      valRel_pushStack hsz hp1 hp2 (h.2.2 v₁ v₂ h1 h2 ⟨b, valRel_dropStack
        (by simp [RKind.mentionsRegion, Nat.ne_of_gt hlt]) hvr⟩)⟩
  | ptrGeLo lvl r lo =>
    have hlt := h.2.1
    exact ⟨h.1, by rw [hnum]; exact Nat.lt_succ_of_lt hlt, fun v₁ v₂ h1 h2 lo' sl hvr =>
      valRel_pushStack hsz hp1 hp2 (h.2.2 v₁ v₂ h1 h2 lo' sl (valRel_dropStack
        (by simp [RKind.mentionsRegion, Nat.ne_of_gt hlt]) hvr))⟩

private theorem relocEnvRel_pushStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz nv : Nat} {env : Trie VarInfo}
    {vs₁ vs₂ : List ((t : Ty) × Val t)}
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hp1 : p₁.toNat + totalRegionSize cfg ρ₁ + 1 < 2 ^ 64)
    (hp2 : p₂.toNat + totalRegionSize cfg ρ₂ + 1 < 2 ^ 64)
    (henv : RelocEnvRel cfg ρ₁ ρ₂ nv env vs₁ vs₂) :
    RelocEnvRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz)
      nv env vs₁ vs₂ where
  len₁ := henv.len₁
  len₂ := henv.len₂
  entry := fun lvl hlvl vi hfind => by
    obtain ⟨t, v₁, v₂, hg1, hg2, hvr, hbr⟩ := henv.entry lvl hlvl vi hfind
    refine ⟨t, v₁, v₂, hg1, hg2, valRel_pushStack hsz hp1 hp2 hvr, fun hb => ?_⟩
    obtain ⟨ht, hf, hkb⟩ := hbr hb
    exact ⟨fun h1 ref hr => branchRefHolds_pushStack hsz hp1 hp2 (ht h1 ref hr),
      fun h1 ref hr => branchRefHolds_pushStack hsz hp1 hp2 (hf h1 ref hr), hkb⟩

theorem get?_freeMemRange_eq (m : Mem 64) (p a : BitVec 64) :
    ∀ (sz : Nat),
      (freeMemRange m p sz).get? a =
        if ∃ i < sz, a = p + BitVec.ofNat 64 i then none else m.get? a
  | 0 => by simp [freeMemRange]
  | n + 1 => by
    dsimp only [freeMemRange]
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase]
    by_cases heq : p + BitVec.ofNat 64 n = a
    · subst heq
      have hex : ∃ i < n + 1, p + BitVec.ofNat 64 n = p + BitVec.ofNat 64 i :=
        ⟨n, Nat.lt_succ_self n, rfl⟩
      simp only [beq_self_eq_true, hex, ↓reduceIte]
    · have hbeq : (p + BitVec.ofNat 64 n == a) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [← Std.ExtHashMap.get?_eq_getElem?, get?_freeMemRange_eq m p a n]
      by_cases hex : ∃ i < n, a = p + BitVec.ofNat 64 i
      · have hex' : ∃ i < n + 1, a = p + BitVec.ofNat 64 i :=
          let ⟨i, hi, h⟩ := hex; ⟨i, Nat.lt_succ_of_lt hi, h⟩
        simp only [hex, hex', ↓reduceIte]
      · have hnex : ¬∃ i < n + 1, a = p + BitVec.ofNat 64 i := by
          rintro ⟨i, hi, h⟩
          by_cases hlt : i < n
          · exact hex ⟨i, hlt, h⟩
          · have rfl_i : i = n := by omega
            exact heq (rfl_i ▸ h.symm)
        simp only [hex, hnex, ↓reduceIte]

theorem struct?_pushStack_lt {cfg : RelocCfg} {r : RegionId} (hr : r < cfg.numRegions) :
    (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).struct? r =
      cfg.struct? r := by
  unfold RelocCfg.struct? RelocCfg.regionSpec
  rw [listGet?_append_left cfg.regions _ r hr]

theorem struct?_pushStack_eq (cfg : RelocCfg) :
    (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).struct? cfg.numRegions =
      none := by
  unfold RelocCfg.struct? RelocCfg.regionSpec
  rw [listGet?_append_right cfg.regions _ cfg.numRegions (Nat.le_refl _)]
  simp [RelocCfg.numRegions, listGet?]

theorem isScalarByte_pushStack_lt {cfg : RelocCfg} {r : RegionId}
    (hr : r < cfg.numRegions) (off : Nat) :
    (RelocCfg.mk (cfg.regions ++ [{ alignLog2 := 4, struct? := none }])).isScalarByte r off =
      cfg.isScalarByte r off := by
  unfold RelocCfg.isScalarByte; rw [struct?_pushStack_lt hr]

private theorem memRel_pushStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz : Nat} {m₁ m₂ : Mem 64}
    (hg' : GoodPair ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz))
    (hsz : ∀ r < cfg.numRegions, ρ₁.size r = ρ₂.size r)
    (hp1 : p₁.toNat + totalRegionSize cfg ρ₁ + 1 < 2 ^ 64)
    (hp2 : p₂.toNat + totalRegionSize cfg ρ₂ + 1 < 2 ^ 64)
    (hm : MemRel cfg ρ₁ ρ₂ m₁ m₂) :
    MemRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz)
      (m₁.union ((List.replicate sz (0 : UInt8)).At p₁))
      (m₂.union ((List.replicate sz (0 : UInt8)).At p₂)) := by
  let cfg' : RelocCfg := ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
  let ρ₁' := ρ₁.pushStack cfg.numRegions p₁ sz
  let ρ₂' := ρ₂.pushStack cfg.numRegions p₂ sz
  have hnum : cfg'.numRegions = cfg.numRegions + 1 := by simp [cfg', RelocCfg.numRegions]
  have hsz_lt64 : sz ≤ 2 ^ 64 := by
    have hfit := hg'.valid₁.fits cfg.numRegions (by rw [hnum]; omega)
    simp only [Placement.pushStack, ↓reduceIte] at hfit; omega
  have hnot_at : ∀ {ρ : Placement} {p : BitVec 64}
      (hV' : ValidPlacement cfg' (ρ.pushStack cfg.numRegions p sz))
      (r : RegionId) (hr : r < cfg.numRegions) (off : Nat) (hoff : off < ρ.size r),
      (((List.replicate sz (0 : UInt8)).At p).get? (ρ.base r + BitVec.ofNat 64 off)) = none := by
    intro ρ p hV' r hr off hoff
    rw [Std.ExtHashMap.get?_eq_getElem?]
    apply Std.ExtHashMap.getElem?_eq_none
    intro hmem
    obtain ⟨i, hi, heq⟩ := (mem_At_iff _ p _).mp hmem
    rw [List.length_replicate] at hi
    have h1 : inRegion (ρ.pushStack cfg.numRegions p sz) r (ρ.base r + BitVec.ofNat 64 off) :=
      ⟨off, by simpa [Placement.pushStack, Nat.ne_of_lt hr] using hoff,
        by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
    have h2 : inRegion (ρ.pushStack cfg.numRegions p sz) cfg.numRegions
        (ρ.base r + BitVec.ofNat 64 off) :=
      ⟨i, by simp [Placement.pushStack, hi], by simp [Placement.pushStack, heq]⟩
    exact hV'.disjoint r (by rw [hnum]; exact Nat.lt_succ_of_lt hr) cfg.numRegions
      (by rw [hnum]; exact Nat.lt_succ_self _) (Nat.ne_of_lt hr) _ h1 h2
  have hunion_old₁ : ∀ r < cfg.numRegions, ∀ off < ρ₁.size r,
      (m₁.union ((List.replicate sz (0 : UInt8)).At p₁)).get? (ρ₁.base r + BitVec.ofNat 64 off) =
        m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) := by
    intro r hr off hoff
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?, hnot_at hg'.valid₁ r hr off hoff, Option.none_or,
      ← Std.ExtHashMap.get?_eq_getElem?]
  have hunion_old₂ : ∀ r < cfg.numRegions, ∀ off < ρ₂.size r,
      (m₂.union ((List.replicate sz (0 : UInt8)).At p₂)).get? (ρ₂.base r + BitVec.ofNat 64 off) =
        m₂.get? (ρ₂.base r + BitVec.ofNat 64 off) := by
    intro r hr off hoff
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?, hnot_at hg'.valid₂ r hr off hoff, Option.none_or,
      ← Std.ExtHashMap.get?_eq_getElem?]
  have hunion_stk₁ : ∀ off < sz,
      (m₁.union ((List.replicate sz (0 : UInt8)).At p₁)).get? (p₁ + BitVec.ofNat 64 off) =
        some 0 := by
    intro off hoff
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?,
      get?_At_idx _ p₁ off (by omega)
        (by rw [List.length_replicate]; exact hsz_lt64),
      List.getElem?_replicate, ite_eq_left_iff.mpr fun hn => absurd hoff hn]; rfl
  have hunion_stk₂ : ∀ off < sz,
      (m₂.union ((List.replicate sz (0 : UInt8)).At p₂)).get? (p₂ + BitVec.ofNat 64 off) =
        some 0 := by
    intro off hoff
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      ← Std.ExtHashMap.get?_eq_getElem?,
      get?_At_idx _ p₂ off (by omega)
        (by rw [List.length_replicate]; exact hsz_lt64),
      List.getElem?_replicate, ite_eq_left_iff.mpr fun hn => absurd hoff hn]; rfl
  refine {
    dom₁ := fun q hq => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
        at hq
      cases hq2 : ((List.replicate sz (0 : UInt8)).At p₁)[q]? with
      | some _ =>
        have hmem : q ∈ (List.replicate sz (0 : UInt8)).At p₁ :=
          Std.ExtHashMap.getElem?_eq_some_iff.mp hq2 |>.1
        obtain ⟨i, hi, heq⟩ := (mem_At_iff _ p₁ _).mp hmem
        rw [List.length_replicate] at hi
        exact ⟨cfg.numRegions, by rw [hnum]; omega, i, by simp [Placement.pushStack, hi],
          by simp [Placement.pushStack, heq]⟩
      | none =>
        rw [hq2, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hq
        obtain ⟨r, hr, off, hoff, rfl⟩ := hm.dom₁ q hq
        exact ⟨r, by rw [hnum]; omega, off,
          by simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hr] using hoff,
          by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
    dom₂ := fun q hq => by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
        at hq
      cases hq2 : ((List.replicate sz (0 : UInt8)).At p₂)[q]? with
      | some _ =>
        have hmem : q ∈ (List.replicate sz (0 : UInt8)).At p₂ :=
          Std.ExtHashMap.getElem?_eq_some_iff.mp hq2 |>.1
        obtain ⟨i, hi, heq⟩ := (mem_At_iff _ p₂ _).mp hmem
        rw [List.length_replicate] at hi
        exact ⟨cfg.numRegions, by rw [hnum]; omega, i, by simp [Placement.pushStack, hi],
          by simp [Placement.pushStack, heq]⟩
      | none =>
        rw [hq2, Option.none_or, ← Std.ExtHashMap.get?_eq_getElem?] at hq
        obtain ⟨r, hr, off, hoff, rfl⟩ := hm.dom₂ q hq
        exact ⟨r, by rw [hnum]; omega, off,
          by simpa [ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using hoff,
          by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
    mappedEq := fun r hr off hoff => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hoff ⊢
        rw [hunion_old₁ r hlt off hoff, hunion_old₂ r hlt off ((hsz r hlt) ▸ hoff)]
        exact hm.mappedEq r hlt off hoff
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; simp only [Placement.pushStack, ↓reduceIte] at hoff ⊢
        rw [hunion_stk₁ off hoff, hunion_stk₂ off hoff]
    scalarBytes := fun r hr off hoff hsc => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hoff ⊢
        rw [isScalarByte_pushStack_lt hlt] at hsc
        rw [hunion_old₁ r hlt off hoff, hunion_old₂ r hlt off ((hsz r hlt) ▸ hoff)]
        exact hm.scalarBytes r hlt off hoff hsc
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; simp only [Placement.pushStack, ↓reduceIte] at hoff ⊢
        rw [hunion_stk₁ off hoff, hunion_stk₂ off hoff]
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · rw [struct?_pushStack_lt hlt] at hsd
        simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hl₁ hl₂
        have hsd_le : sd.size ≤ ρ₁.size r := by
          have := hg'.valid₁.structSize r (by rw [hnum]; omega) sd
            (by rw [struct?_pushStack_lt hlt]; exact hsd)
          simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hlt] using this
        have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
        have hl₁' : loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some v₁ := by
          obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₁
          have hbs' : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 (8 * q)) 8 = some bs := by
            rw [loadBytes_eq_some_iff] at hbs ⊢
            refine ⟨hbs.1, fun i hi => ?_⟩
            have h1 := hbs.2 i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
            rwa [hunion_old₁ r hlt (8 * q + i) (by omega)] at h1
          have := loadVal_i64_of_loadBytes hbs'
          have hbe : BitVec.ofInt 64 (Int.ofBytes bs) = v₁ := by
            have := loadVal_i64_of_loadBytes hbs; rw [hl₁] at this
            exact (Option.some.inj this).symm
          rwa [hbe] at this
        have hl₂' : loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some v₂ := by
          obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₂
          have hbs' : m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 (8 * q)) 8 = some bs := by
            rw [loadBytes_eq_some_iff] at hbs ⊢
            refine ⟨hbs.1, fun i hi => ?_⟩
            have h2 := hbs.2 i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
            rwa [hunion_old₂ r hlt (8 * q + i) (by rw [← hsz r hlt]; omega)] at h2
          have := loadVal_i64_of_loadBytes hbs'
          have hbe : BitVec.ofInt 64 (Int.ofBytes bs) = v₂ := by
            have := loadVal_i64_of_loadBytes hbs; rw [hl₂] at this
            exact (Option.some.inj this).symm
          rwa [hbe] at this
        exact valRel_pushStack hsz hp1 hp2 (hm.ptrSlots r hlt sd hsd q hq v₁ v₂ hl₁' hl₂')
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
    fieldRanges₁ := fun r hr sd hsd fr hfr hbd bs hbs => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · rw [struct?_pushStack_lt hlt] at hsd
        simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hbs
        have hsd_le : sd.size ≤ ρ₁.size r := by
          have := hg'.valid₁.structSize r (by rw [hnum]; omega) sd
            (by rw [struct?_pushStack_lt hlt]; exact hsd)
          simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hlt] using this
        have hbs' : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
          rw [loadBytes_eq_some_iff] at hbs ⊢
          refine ⟨hbs.1, fun i hi => ?_⟩
          have h1 := hbs.2 i hi
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
          rwa [hunion_old₁ r hlt (fr.off + i) (by omega)] at h1
        exact hm.fieldRanges₁ r hlt sd hsd fr hfr hbd bs hbs'
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
    fieldRanges₂ := fun r hr sd hsd fr hfr hbd bs hbs => by
      rw [hnum] at hr
      by_cases hlt : r < cfg.numRegions
      · rw [struct?_pushStack_lt hlt] at hsd
        simp only [Placement.pushStack, Nat.ne_of_lt hlt, ↓reduceIte] at hbs
        have hsd_le : sd.size ≤ ρ₂.size r := by
          have := hg'.valid₂.structSize r (by rw [hnum]; omega) sd
            (by rw [struct?_pushStack_lt hlt]; exact hsd)
          simpa [ρ₂', Placement.pushStack, Nat.ne_of_lt hlt] using this
        have hbs' : m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
          rw [loadBytes_eq_some_iff] at hbs ⊢
          refine ⟨hbs.1, fun i hi => ?_⟩
          have h2 := hbs.2 i hi
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
          rwa [hunion_old₂ r hlt (fr.off + i) (by omega)] at h2
        exact hm.fieldRanges₂ r hlt sd hsd fr hfr hbd bs hbs'
      · have rfl_r : r = cfg.numRegions := by omega
        subst rfl_r; rw [struct?_pushStack_eq] at hsd; cases hsd
  }

theorem memRel_freeStack {cfg : RelocCfg} {ρ₁ ρ₂ : Placement}
    {p₁ p₂ : BitVec 64} {sz : Nat} {m₁ m₂ : Mem 64}
    (hg' : GoodPair ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz))
    (hslots : cfg.slotsInBounds)
    (hm : MemRel ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
      (ρ₁.pushStack cfg.numRegions p₁ sz) (ρ₂.pushStack cfg.numRegions p₂ sz) m₁ m₂) :
    MemRel cfg ρ₁ ρ₂ (freeMemRange m₁ p₁ sz) (freeMemRange m₂ p₂ sz) := by
  let cfg' : RelocCfg := ⟨cfg.regions ++ [{ alignLog2 := 4, struct? := none }]⟩
  let ρ₁' := ρ₁.pushStack cfg.numRegions p₁ sz
  let ρ₂' := ρ₂.pushStack cfg.numRegions p₂ sz
  have hnum : cfg'.numRegions = cfg.numRegions + 1 := by simp [cfg', RelocCfg.numRegions]
  have hfree_old : ∀ {m : Mem 64} {ρ : Placement} {p : BitVec 64}
      (hV' : ValidPlacement cfg' (ρ.pushStack cfg.numRegions p sz))
      (r : RegionId) (hr : r < cfg.numRegions) (off : Nat) (hoff : off < ρ.size r),
      (freeMemRange m p sz).get? (ρ.base r + BitVec.ofNat 64 off) =
        m.get? (ρ.base r + BitVec.ofNat 64 off) := by
    intro m ρ p hV' r hr off hoff
    rw [get?_freeMemRange_eq]
    have hnex : ¬∃ i < sz, ρ.base r + BitVec.ofNat 64 off = p + BitVec.ofNat 64 i := by
      rintro ⟨i, hi, heq⟩
      have h1 : inRegion (ρ.pushStack cfg.numRegions p sz) r (ρ.base r + BitVec.ofNat 64 off) :=
        ⟨off, by simpa [Placement.pushStack, Nat.ne_of_lt hr] using hoff,
          by simp [Placement.pushStack, Nat.ne_of_lt hr]⟩
      have h2 : inRegion (ρ.pushStack cfg.numRegions p sz) cfg.numRegions
          (ρ.base r + BitVec.ofNat 64 off) :=
        ⟨i, by simp [Placement.pushStack, hi], by simp [Placement.pushStack, heq]⟩
      exact hV'.disjoint r (by rw [hnum]; exact Nat.lt_succ_of_lt hr) cfg.numRegions
        (by rw [hnum]; exact Nat.lt_succ_self _) (Nat.ne_of_lt hr) _ h1 h2
    simp only [hnex, ↓reduceIte]
  refine {
    dom₁ := fun q hq => by
      rw [get?_freeMemRange_eq] at hq
      by_cases hex : ∃ i < sz, q = p₁ + BitVec.ofNat 64 i
      · simp only [hex, ↓reduceIte] at hq; cases hq
      · simp only [hex, ↓reduceIte] at hq
        obtain ⟨r, hr, off, hoff, rfl⟩ := hm.dom₁ q hq
        rw [hnum] at hr
        by_cases hlt : r < cfg.numRegions
        · exact ⟨r, hlt, off,
            by simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hlt] using hoff,
            by simp [Placement.pushStack, Nat.ne_of_lt hlt]⟩
        · have rfl_r : r = cfg.numRegions := by omega
          subst rfl_r; simp only [Placement.pushStack, ↓reduceIte] at hoff ⊢
          exact absurd ⟨off, hoff, by simp [Placement.pushStack]⟩ hex
    dom₂ := fun q hq => by
      rw [get?_freeMemRange_eq] at hq
      by_cases hex : ∃ i < sz, q = p₂ + BitVec.ofNat 64 i
      · simp only [hex, ↓reduceIte] at hq; cases hq
      · simp only [hex, ↓reduceIte] at hq
        obtain ⟨r, hr, off, hoff, rfl⟩ := hm.dom₂ q hq
        rw [hnum] at hr
        by_cases hlt : r < cfg.numRegions
        · exact ⟨r, hlt, off,
            by simpa [ρ₂', Placement.pushStack, Nat.ne_of_lt hlt] using hoff,
            by simp [Placement.pushStack, Nat.ne_of_lt hlt]⟩
        · have rfl_r : r = cfg.numRegions := by omega
          subst rfl_r; simp only [Placement.pushStack, ↓reduceIte] at hoff ⊢
          exact absurd ⟨off, hoff, by simp [Placement.pushStack]⟩ hex
    mappedEq := fun r hr off hoff => by
      have hsz_r : ρ₁.size r = ρ₂.size r := by
        have := hg'.sameSize r (by rw [hnum]; omega)
        simpa [ρ₁', ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using this
      rw [hfree_old hg'.valid₁ r hr off hoff, hfree_old hg'.valid₂ r hr off (hsz_r ▸ hoff)]
      have hme := hm.mappedEq r (by rw [hnum]; omega) off
        (by simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hr] using hoff)
      simpa [ρ₁', ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using hme
    scalarBytes := fun r hr off hoff hsc => by
      have hsz_r : ρ₁.size r = ρ₂.size r := by
        have := hg'.sameSize r (by rw [hnum]; omega)
        simpa [ρ₁', ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using this
      rw [hfree_old hg'.valid₁ r hr off hoff, hfree_old hg'.valid₂ r hr off (hsz_r ▸ hoff)]
      have hsb := hm.scalarBytes r (by rw [hnum]; omega) off
        (by simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hr] using hoff)
        (by rw [isScalarByte_pushStack_lt hr]; exact hsc)
      simpa [ρ₁', ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using hsb
    ptrSlots := fun r hr sd hsd q hq v₁ v₂ hl₁ hl₂ => by
      have hsd_le₁ : sd.size ≤ ρ₁.size r := by
        have := hg'.valid₁.structSize r (by rw [hnum]; omega) sd
          (by rw [struct?_pushStack_lt hr]; exact hsd)
        simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hr] using this
      have hsd_le₂ : sd.size ≤ ρ₂.size r := by
        have := hg'.valid₂.structSize r (by rw [hnum]; omega) sd
          (by rw [struct?_pushStack_lt hr]; exact hsd)
        simpa [ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using this
      have hq_bd := StructDesc.slotKind_ne_scal_bounds hq
      have hl₁' : loadVal m₁ i64 (ρ₁'.base r + BitVec.ofNat 64 (8 * q)) = some v₁ := by
        simp only [ρ₁', Placement.pushStack, Nat.ne_of_lt hr, ↓reduceIte]
        obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₁
        have hbs' : m₁.loadBytes (ρ₁.base r + BitVec.ofNat 64 (8 * q)) 8 = some bs := by
          rw [loadBytes_eq_some_iff] at hbs ⊢
          refine ⟨hbs.1, fun i hi => ?_⟩
          have h1 := hbs.2 i hi
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
          rwa [hfree_old hg'.valid₁ r hr (8 * q + i) (by omega)] at h1
        have := loadVal_i64_of_loadBytes hbs'
        have hbe : BitVec.ofInt 64 (Int.ofBytes bs) = v₁ := by
          have := loadVal_i64_of_loadBytes hbs; rw [hl₁] at this; exact (Option.some.inj this).symm
        rwa [hbe] at this
      have hl₂' : loadVal m₂ i64 (ρ₂'.base r + BitVec.ofNat 64 (8 * q)) = some v₂ := by
        simp only [ρ₂', Placement.pushStack, Nat.ne_of_lt hr, ↓reduceIte]
        obtain ⟨bs, hbs⟩ := loadVal_some_loadBytes hl₂
        have hbs' : m₂.loadBytes (ρ₂.base r + BitVec.ofNat 64 (8 * q)) 8 = some bs := by
          rw [loadBytes_eq_some_iff] at hbs ⊢
          refine ⟨hbs.1, fun i hi => ?_⟩
          have h2 := hbs.2 i hi
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
          rwa [hfree_old hg'.valid₂ r hr (8 * q + i) (by omega)] at h2
        have := loadVal_i64_of_loadBytes hbs'
        have hbe : BitVec.ofInt 64 (Int.ofBytes bs) = v₂ := by
          have := loadVal_i64_of_loadBytes hbs; rw [hl₂] at this; exact (Option.some.inj this).symm
        rwa [hbe] at this
      exact valRel_dropStack (hslots r hr sd hsd q)
        (hm.ptrSlots r (by rw [hnum]; omega) sd (by rw [struct?_pushStack_lt hr]; exact hsd)
          q hq v₁ v₂ hl₁' hl₂')
    fieldRanges₁ := fun r hr sd hsd fr hfr hbd bs hbs => by
      have hsd_le : sd.size ≤ ρ₁.size r := by
        have := hg'.valid₁.structSize r (by rw [hnum]; omega) sd
          (by rw [struct?_pushStack_lt hr]; exact hsd)
        simpa [ρ₁', Placement.pushStack, Nat.ne_of_lt hr] using this
      have hbs' : m₁.loadBytes (ρ₁'.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        simp only [ρ₁', Placement.pushStack, Nat.ne_of_lt hr, ↓reduceIte]
        rw [loadBytes_eq_some_iff] at hbs ⊢
        refine ⟨hbs.1, fun i hi => ?_⟩
        have h1 := hbs.2 i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1 ⊢
        rwa [hfree_old hg'.valid₁ r hr (fr.off + i) (by omega)] at h1
      exact hm.fieldRanges₁ r (by rw [hnum]; omega) sd (by rw [struct?_pushStack_lt hr]; exact hsd)
        fr hfr hbd bs hbs'
    fieldRanges₂ := fun r hr sd hsd fr hfr hbd bs hbs => by
      have hsd_le : sd.size ≤ ρ₂.size r := by
        have := hg'.valid₂.structSize r (by rw [hnum]; omega) sd
          (by rw [struct?_pushStack_lt hr]; exact hsd)
        simpa [ρ₂', Placement.pushStack, Nat.ne_of_lt hr] using this
      have hbs' : m₂.loadBytes (ρ₂'.base r + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        simp only [ρ₂', Placement.pushStack, Nat.ne_of_lt hr, ↓reduceIte]
        rw [loadBytes_eq_some_iff] at hbs ⊢
        refine ⟨hbs.1, fun i hi => ?_⟩
        have h2 := hbs.2 i hi
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h2 ⊢
        rwa [hfree_old hg'.valid₂ r hr (fr.off + i) (by omega)] at h2
      exact hm.fieldRanges₂ r (by rw [hnum]; omega) sd (by rw [struct?_pushStack_lt hr]; exact hsd)
        fr hfr hbd bs hbs'
  }

/-! ## 3. Unified Label-Frame Stack Invariant (`RelocEntriesRelRo`, `RelocFramesRelRo`) -/

private inductive RelocEntriesRelRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (hints : BlockHints) (retKinds : List RKind) (doneSpec? : Option LabelSpec) {rs : List Ty}
    (ls_chk : List (List LabelSpec)) (nv_f : Nat) (env_f : Trie VarInfo) :
    List ((_ts : List Ty) × TFlat rs) → List LabelSpec → Prop
  | nil : RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f [] []
  | cons {ts : List Ty} (b : TFlat rs) (ks : List RKind)
      {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List LabelSpec} :
      ks.length = ts.length →
      (∃ hid_b hid_b',
        relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk (nv_f + ts.length)
          (insertRKinds env_f nv_f ks) hid_b b false rc.roSyms rc.readOnlyRegions fnSigs
          doneSpec? true = some hid_b') →
      RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f entries specs →
      RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f
        (⟨ts, b⟩ :: entries) ((ts, ks) :: specs)

private inductive RelocFramesRelRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (hints : BlockHints) (retKinds : List RKind) (doneSpec? : Option LabelSpec)
    (ρ₁ ρ₂ : Placement) {rs : List Ty} :
    List (GroupFrame rs) → List (GroupFrame rs) → List (List LabelSpec) → Prop
  | nil : RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ [] [] []
  | cons (entries : List ((_ts : List Ty) × TFlat rs))
      (vs₁ vs₂ : List ((t : Ty) × Val t))
      (specs : List LabelSpec)
      (rest₁ rest₂ : List (GroupFrame rs)) (rest_chk : List (List LabelSpec))
      (nv_f : Nat) (env_f : Trie VarInfo) :
      RelocEnvRel rc.cfg ρ₁ ρ₂ nv_f env_f vs₁ vs₂ →
      RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? (specs :: rest_chk) nv_f env_f
        entries specs →
      RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ rest₁ rest₂ rest_chk →
      RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) (specs :: rest_chk)

private theorem RelocEntriesRelRo.length {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {hints : BlockHints} {retKinds : List RKind} {doneSpec? : Option LabelSpec} {rs : List Ty}
    {ls_chk : List (List LabelSpec)} {nv_f : Nat} {env_f : Trie VarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List LabelSpec}
    (h : RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f
      entries specs) :
    entries.length = specs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

private theorem RelocEntriesRelRo.append {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {hints : BlockHints} {retKinds : List RKind} {doneSpec? : Option LabelSpec} {rs : List Ty}
    {ls_chk : List (List LabelSpec)} {nv_f : Nat} {env_f : Trie VarInfo}
    {e1 e2 : List ((_ts : List Ty) × TFlat rs)} {s1 s2 : List LabelSpec}
    (h1 : RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f e1 s1)
    (h2 : RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f e2 s2) :
    RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f
      (e1 ++ e2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b ks hlen hchk _ ih =>
    simp only [List.cons_append]
    exact .cons b ks hlen hchk ih

private theorem RelocEntriesRelRo.listGet? {rc : RoRelocCfg} {sigs : SigLookup}
    {fnSigs : FnSigLookup} {hints : BlockHints} {retKinds : List RKind}
    {doneSpec? : Option LabelSpec} {rs : List Ty} {ls_chk : List (List LabelSpec)}
    {nv_f : Nat} {env_f : Trie VarInfo}
    {entries : List ((_ts : List Ty) × TFlat rs)} {specs : List LabelSpec}
    (h : RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv_f env_f
      entries specs) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List RKind},
      listGet? specs idx = some (ts, ks) →
      ∃ b : TFlat rs, listGet? entries idx = some ⟨ts, b⟩ ∧
        ks.length = ts.length ∧
        ∃ hid_b hid_b',
          relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk (nv_f + ts.length)
            (insertRKinds env_f nv_f ks) hid_b b false rc.roSyms rc.readOnlyRegions fnSigs
            doneSpec? true = some hid_b' := by
  induction h with
  | nil => intro idx _ _ hg; cases idx <;> cases hg
  | cons b ks hlen hchk _ ih =>
    intro idx ts' ks' hg
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      exact ⟨b, rfl, hlen, hchk⟩
    | succ j => exact ih hg

private theorem relocCheckBlocksAux_entriesRelRo {rc : RoRelocCfg} {sigs : SigLookup}
    {fnSigs : FnSigLookup} {hints : BlockHints} {retKinds : List RKind}
    {doneSpec? : Option LabelSpec} {rs : List Ty}
    {ls_chk : List (List LabelSpec)} {nv : Nat} {env : Trie VarInfo} :
    ∀ {sig : List (List Ty)} {bodies : TBlocks rs sig}
      {frame : List LabelSpec} {hid curHid hid' : Nat},
      pushLabelSpecs hints sig hid [] = some frame →
      relocCheckBlocksAux rc.cfg sigs hints retKinds ls_chk nv env hid curHid bodies
        false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true = some hid' →
      RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv env
        (pushTBlocks bodies []) frame
  | [], .nil, _, _, _, _, hps, _ => by
      dsimp only [pushLabelSpecs] at hps; cases hps; exact .nil
  | ts :: rest, .cons b bs, frame, hid, curHid, hid', hps, hb => by
      dsimp only [pushLabelSpecs] at hps
      simp only [relocCheckBlocksAux] at hb
      have hstep : ∀ (ks : List RKind),
          (if (ks.length == ts.length) = true then
            pushLabelSpecs hints rest (hid + 1) [(ts, ks)] else none) = some frame →
          (if (ks.length == ts.length) = true then
            match relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk (nv + ts.length)
                (insertRKinds env nv ks) curHid b false rc.roSyms rc.readOnlyRegions fnSigs
                doneSpec? true with
            | some nextHid =>
                relocCheckBlocksAux rc.cfg sigs hints retKinds ls_chk nv env (hid + 1) nextHid bs
                  false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true
            | none => none
          else none) = some hid' →
          RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv env
            (pushTBlocks (TBlocks.cons (ts := ts) b bs) []) frame := by
        intro ks hps' hb'
        split at hps'
        · next hlen =>
          simp only [hlen, ↓reduceIte] at hb'
          rw [pushLabelSpecs_acc hints rest (hid + 1) [(ts, ks)]] at hps'
          cases hps0 : pushLabelSpecs hints rest (hid + 1) [] with
          | none => rw [hps0] at hps'; cases hps'
          | some frame0 =>
            rw [hps0] at hps'
            simp only [Option.map_some, Option.some.injEq] at hps'
            subst hps'
            cases hb1 : relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk (nv + ts.length)
                (insertRKinds env nv ks) curHid b false rc.roSyms rc.readOnlyRegions fnSigs
                doneSpec? true with
            | none => rw [hb1] at hb'; cases hb'
            | some nextHid =>
              rw [hb1] at hb'
              have hih := relocCheckBlocksAux_entriesRelRo hps0 hb'
              change RelocEntriesRelRo rc sigs fnSigs hints retKinds doneSpec? ls_chk nv env
                (pushTBlocks bs [⟨ts, b⟩]) (frame0 ++ [(ts, ks)])
              rw [pushTBlocks_append bs [⟨ts, b⟩]]
              exact hih.append (.cons b ks (beq_iff_eq.mp hlen) ⟨curHid, nextHid, hb1⟩ .nil)
        · cases hps'
      cases hfd : hints.find? hid with
      | some ks => rw [hfd] at hps hb; exact hstep ks hps hb
      | none => rw [hfd] at hps hb; exact hstep (ts.map fun _ => .scal .any) hps hb

private theorem RelocFramesRelRo.lookup {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {hints : BlockHints} {retKinds : List RKind} {doneSpec? : Option LabelSpec}
    {ρ₁ ρ₂ : Placement} {rs : List Ty}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_chk : List (List LabelSpec)}
    (hfr : RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk) :
    ∀ {j : Nat} {ts : List Ty} {ks : List RKind},
      lookupLabelSpec ls_chk j = some (ts, ks) →
      ∃ (b : TFlat rs) (vs_tgt₁ vs_tgt₂ : List ((t : Ty) × Val t))
        (ls_tgt₁ ls_tgt₂ : List (GroupFrame rs)) (ls_tgt_chk : List (List LabelSpec))
        (nv_f : Nat) (env_f : Trie VarInfo) (hid_b hid_b' : Nat),
        lookupLabel ls₁ j = some ⟨ts, b, vs_tgt₁, ls_tgt₁⟩ ∧
        lookupLabel ls₂ j = some ⟨ts, b, vs_tgt₂, ls_tgt₂⟩ ∧
        ks.length = ts.length ∧
        RelocEnvRel rc.cfg ρ₁ ρ₂ nv_f env_f vs_tgt₁ vs_tgt₂ ∧
        RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂
          ls_tgt₁ ls_tgt₂ ls_tgt_chk ∧
        relocCheckFlatAux rc.cfg sigs hints retKinds ls_tgt_chk (nv_f + ts.length)
          (insertRKinds env_f nv_f ks) hid_b b false rc.roSyms rc.readOnlyRegions fnSigs
          doneSpec? true = some hid_b' := by
  induction hfr with
  | nil => intro j _ _ hlk; cases hlk
  | cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest ih =>
    intro j ts ks hlk
    have hlen := hent.length
    dsimp only [lookupLabelSpec] at hlk
    dsimp only [lookupLabel]
    rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      obtain ⟨b, hget, hklen, hid_b, hid_b', hbchk⟩ := hent.listGet? hlk
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, specs :: rest_chk,
        nv_f, env_f, hid_b, hid_b', rfl, rfl, hklen, henv_f,
        .cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f henv_f hent hrest, hbchk⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      exact ih hlk

private theorem RelocFramesRelRo.lookup_none_and_count {rc : RoRelocCfg} {sigs : SigLookup}
    {fnSigs : FnSigLookup} {hints : BlockHints} {retKinds : List RKind}
    {doneSpec? : Option LabelSpec} {ρ₁ ρ₂ : Placement} {rs : List Ty}
    {ls₁ ls₂ : List (GroupFrame rs)} {ls_chk : List (List LabelSpec)}
    (hfr : RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk) :
    frameEntriesCount ls₁ = labelSpecCount ls_chk ∧
    frameEntriesCount ls₂ = labelSpecCount ls_chk ∧
    ∀ j, lookupLabelSpec ls_chk j = none →
      lookupLabel ls₁ j = none ∧ lookupLabel ls₂ j = none := by
  induction hfr with
  | nil => exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons entries vs₁ vs₂ specs rest₁ rest₂ rest_chk nv_f env_f _ hent _ ih =>
    have hlen := hent.length
    refine ⟨by simp [frameEntriesCount, labelSpecCount, hlen, ih.1],
      by simp [frameEntriesCount, labelSpecCount, hlen, ih.2.1], fun j hj => ?_⟩
    dsimp only [lookupLabelSpec] at hj
    dsimp only [lookupLabel]
    rw [hlen]
    by_cases hlt : j < specs.length
    · simp only [hlt, ↓reduceIte] at hj
      have hsome : (listGet? specs j).isSome := by
        clear hlen ih hent hj
        induction specs generalizing j with
        | nil => simp at hlt
        | cons _ tl iht =>
          cases j with
          | zero => rfl
          | succ j' => exact iht j' (Nat.lt_of_succ_lt_succ hlt)
      rw [hj] at hsome; cases hsome
    · simp only [hlt, ↓reduceIte] at hj ⊢
      exact ih.2.2 (j - specs.length) hj

/-! ## 4. Unified Same-Fuel Lock-Step Simulation over `interpCoreRo` -/

/-- Outcome relation matching two `CoreResult`s (`.ok` or `.done`) under `retKinds`/`doneSpec?`. -/
private def CoreResultRel (cfg : RelocCfg) (ρ₁ ρ₂ : Placement) (retKinds : List RKind)
    (doneSpec? : Option LabelSpec) {rs : List Ty} :
    CoreResult rs → CoreResult rs → Prop
  | .ok r₁ m₁', .ok r₂ m₂' =>
      TupValRel cfg ρ₁ ρ₂ retKinds rs r₁ r₂ ∧ MemRel cfg ρ₁ ρ₂ m₁' m₂'
  | .done ts₁ v₁ m₁', .done ts₂ v₂ m₂' =>
      ∃ (heq : ts₁ = ts₂) (ks : List RKind),
        doneSpec? = some (ts₁, ks) ∧
        TupValRel cfg ρ₁ ρ₂ ks ts₁ v₁ (heq ▸ v₂) ∧
        MemRel cfg ρ₁ ρ₂ m₁' m₂'
  | _, _ => False

/-- Memory disjointness preservation across `.ok` / `.done` outcomes (`P0-2`). -/
private def CoreResultDisj (ro₁ ro₂ : RoState) {rs : List Ty} :
    CoreResult rs → CoreResult rs → Prop
  | .ok _ m₁', .ok _ m₂' => m₁'.inter ro₁.mem = ∅ ∧ m₂'.inter ro₂.mem = ∅
  | .done _ _ m₁', .done _ _ m₂' => m₁'.inter ro₁.mem = ∅ ∧ m₂'.inter ro₂.mem = ∅
  | _, _ => False

private theorem memRangeFree_iff_lockstep (m : Mem 64) (p : BitVec 64) :
    ∀ n : Nat, memRangeFree m p n = true ↔ ∀ i < n, p + BitVec.ofNat 64 i ∉ m
  | 0 => by simp [memRangeFree]
  | n + 1 => by
    have hnot (k : BitVec 64) : (!m.contains k) = true ↔ k ∉ m := by
      rw [Std.ExtHashMap.mem_iff_contains]
      cases m.contains k <;> decide
    simp only [memRangeFree, Bool.and_eq_true, hnot, memRangeFree_iff_lockstep m p n]
    constructor
    · rintro ⟨hn, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hn
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

private theorem union_at_inter_empty {m roMem : Mem 64} {p : BitVec 64} {size : Nat}
    (hdisj : m.inter roMem = ∅) (hfree : memRangeFree roMem p size = true) :
    (m.union ((List.replicate size (0 : UInt8)).At p)).inter roMem = ∅ := by
  have hnot := (memRangeFree_iff_lockstep roMem p size).mp hfree
  apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.mem_union_iff] at ha
  rcases ha with ⟨hm | hat, hro⟩
  · have : a ∈ m.inter roMem := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hm, hro⟩
    rw [hdisj] at this; exact Std.ExtHashMap.not_mem_empty this
  · rw [mem_At_iff, List.length_replicate] at hat
    obtain ⟨i, hi, rfl⟩ := hat
    exact hnot i hi hro

theorem freeMemRange_inter_empty {m roMem : Mem 64} {p : BitVec 64} {size : Nat}
    (hdisj : m.inter roMem = ∅) :
    (freeMemRange m p size).inter roMem = ∅ := by
  apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at ha
  rcases ha with ⟨hf, hro⟩
  cases hget : (freeMemRange m p size).get? a with
  | none =>
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_some_getElem hf] at hget
    cases hget
  | some v =>
    rw [get?_freeMemRange_eq] at hget
    by_cases hex : ∃ i < size, a = p + BitVec.ofNat 64 i
    · simp only [hex, ↓reduceIte] at hget; cases hget
    · simp only [hex, ↓reduceIte, Std.ExtHashMap.get?_eq_getElem?] at hget
      have hm : a ∈ m := (Std.ExtHashMap.getElem?_eq_some_iff.mp hget).1
      have : a ∈ m.inter roMem := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hm, hro⟩
      rw [hdisj] at this; exact Std.ExtHashMap.not_mem_empty this

private theorem storeMem_inter_empty {m roMem : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    {i : Int} (hdisj : m.inter roMem = ∅) (hs : m.loadInt a t.bytes = some i) :
    (storeMem m t a v).inter roMem = ∅ := by
  rw [mem_loadInt_def] at hs
  cases hbs : m.loadBytes a t.bytes with
  | none => rw [hbs] at hs; cases hs
  | some bs =>
    obtain ⟨hbs_len, hget⟩ := loadBytes_eq_some_iff.mp hbs
    apply Std.ExtHashMap.eq_empty_iff_forall_not_mem.mpr
    intro p hp
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hp
    rcases hp with ⟨hst, hro⟩
    unfold storeMem at hst
    rw [mem_storeInt_def, mem_storeBytes_def, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.mem_union_iff] at hst
    have hm : p ∈ m := by
      rcases hst with hm | hat
      · exact hm
      · rw [mem_At_iff, Int.toBytes_length] at hat
        obtain ⟨k, hk, rfl⟩ := hat
        have hmk := hget k hk
        rw [Std.ExtHashMap.get?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hmk
        exact (Std.ExtHashMap.getElem?_eq_some_iff.mp hmk).1
    have : p ∈ m.inter roMem := by
      rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hm, hro⟩
    rw [hdisj] at this; exact Std.ExtHashMap.not_mem_empty this

private def LockstepRoAt (sigs : SigLookup) (fnSigs : FnSigLookup) (M : Module)
    (fuel : Nat) : Prop :=
  ∀ {rc : RoRelocCfg} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat} {allowStk : Bool}
    {rs : List Ty} {retKinds : List RKind} {doneSpec? : Option LabelSpec}
    {hints : BlockHints} {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {hid hid' : Nat} {tf : TFlat rs} {m₁ m₂ : Mem 64} {res₁ : CoreResult rs},
    GoodPair rc.cfg ρ₁ ρ₂ →
    RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ →
    CalleeRelocCheckedRo rc sigs fnSigs M →
    (allowStk = true →
      StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂) →
    RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk →
    RelocEnvRel rc.cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
    MemRel rc.cfg ρ₁ ρ₂ m₁ m₂ →
    m₁.inter ro₁.mem = ∅ →
    m₂.inter ro₂.mem = ∅ →
    CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₁ vs₁ tf m₁
      allowStk →
    relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk nv env hid tf
      false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true = some hid' →
    interpCoreRo M ro₁ cm₁ sp₁ fuel (doneSpec?.map Prod.fst) ls₁ vs₁ tf m₁ = res₁ →
    (∃ r₁ m₁', res₁ = .ok r₁ m₁') ∨ (∃ ts₁ v₁ m₁', res₁ = .done ts₁ v₁ m₁') →
    interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂ vs₂ tf m₂ ≠ .ub →
    interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂ vs₂ tf m₂ ≠ .outOfFuel →
    ∃ res₂,
      interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂ vs₂ tf m₂ = res₂ ∧
      CoreResultRel rc.cfg ρ₁ ρ₂ retKinds doneSpec? res₁ res₂ ∧
      CoreResultDisj ro₁ ro₂ res₁ res₂

private theorem coreResult_ne_ub {rs : List Ty} {r : CoreResult rs}
    (hr : (∃ r₁ m₁', r = .ok r₁ m₁') ∨ (∃ ts₁ v₁ m₁', r = .done ts₁ v₁ m₁')) : r ≠ .ub := by
  intro h; subst h; rcases hr with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h

private theorem lockstepRo_callTable_step {sigs : SigLookup} {fnSigs : FnSigLookup} {M : Module}
    {fuel : Nat} (ih : LockstepRoAt sigs fnSigs M fuel)
    {rc : RoRelocCfg} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat} {allowStk : Bool}
    {rs as bs : List Ty} {retKinds : List RKind} {doneSpec? : Option LabelSpec}
    {hints : BlockHints} {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {hid hid' : Nat} {tbl : CallTable} {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    {m₁ m₂ : Mem 64} {res₁ : CoreResult rs}
    (hg : GoodPair rc.cfg ρ₁ ρ₂) (hro : RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂)
    (hcal : CalleeRelocCheckedRo rc sigs fnSigs M)
    (hstk : allowStk = true →
      StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂)
    (hfr : RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk)
    (henv : RelocEnvRel rc.cfg ρ₁ ρ₂ nv env vs₁ vs₂) (hm : MemRel rc.cfg ρ₁ ρ₂ m₁ m₂)
    (hdisj1 : m₁.inter ro₁.mem = ∅) (hdisj2 : m₂.inter ro₂.mem = ∅)
    (hbounds : CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst)
      ls₁ vs₁ (.callTable tbl bs idx args k) m₁ allowStk)
    (hchk : relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk nv env hid
      (.callTable tbl bs idx args k) false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true =
      some hid')
    (h1 : interpCoreRo M ro₁ cm₁ sp₁ (fuel + 1) (doneSpec?.map Prod.fst) ls₁ vs₁
      (.callTable tbl bs idx args k) m₁ = res₁)
    (hres1 : (∃ r₁ m₁', res₁ = .ok r₁ m₁') ∨ (∃ ts₁ v₁ m₁', res₁ = .done ts₁ v₁ m₁'))
    (hne2 : interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
      (.callTable tbl bs idx args k) m₂ ≠ .ub)
    (hnof2 : interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
      (.callTable tbl bs idx args k) m₂ ≠ .outOfFuel) :
    ∃ res₂,
      interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
        (.callTable tbl bs idx args k) m₂ = res₂ ∧
      CoreResultRel rc.cfg ρ₁ ρ₂ retKinds doneSpec? res₁ res₂ ∧
      CoreResultDisj ro₁ ro₂ res₁ res₂ := by
  dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
  dsimp only [relocCheckFlatAux] at hchk
  dsimp only [CoreStackBounds] at hbounds
  cases hi1 : evalArg vs₁ idx with
  | none => rw [hi1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
  | some vidx₁ =>
    cases ha1 : evalArgs vs₁ args with
    | none => rw [hi1, ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
    | some vargs₁ =>
      rw [hi1, ha1] at h1 hbounds; dsimp only at h1 hbounds
      cases hget : tbl.targets[vidx₁.toNat]? with
      | none => rw [hget] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
      | some f =>
        rw [hget] at h1 hbounds; dsimp only at h1 hbounds
        cases hlook : lookupFn M f _ bs with
        | none => rw [hlook] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some calleeBody =>
          rw [hlook] at h1 hbounds; dsimp only at h1 hbounds
          cases hc1 : interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup vargs₁ [])
              (reifyFunc calleeBody) m₁ with
          | outOfFuel | ub | done _ _ _ | exit _ _ _ =>
            rw [hc1] at h1
            rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
          | ok rets₁ m_mid₁ =>
            rw [hc1] at h1 hbounds
            cases hi2 : evalArg vs₂ idx with
            | none => rw [hi2] at hne2; exact absurd rfl hne2
            | some vidx₂ =>
              cases ha2 : evalArgs vs₂ args with
              | none => rw [hi2, ha2] at hne2; exact absurd rfl hne2
              | some vargs₂ =>
                rw [hi2, ha2] at hne2 hnof2; dsimp only at hne2 hnof2 ⊢
                peel1 hchk => ii hii
                split at hchk
                · next hsc =>
                  have hidx_eq : vidx₁ = vidx₂ :=
                    valRel_eq_of_isScal hsc (argInfo_sound henv hii hi1 hi2).1
                  rw [← hidx_eq, hget] at hne2 hnof2 ⊢; dsimp only at hne2 hnof2 ⊢
                  rw [hlook] at hne2 hnof2 ⊢; dsimp only at hne2 hnof2 ⊢
                  peel1 hchk => retKs hret
                  split at hchk
                  · next hcond =>
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
                    have htgt := hcond.2 f (List.mem_of_getElem? hget)
                    dsimp only [checkCallTableTarget] at htgt
                    cases hsig : sigs f with
                    | none => rw [hsig] at htgt; cases htgt
                    | some sig =>
                      rw [hsig] at htgt
                      simp only [Bool.and_eq_true, beq_iff_eq] at htgt
                      rcases htgt with ⟨⟨⟨_, _⟩, hsub⟩, hrle⟩
                      have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
                      obtain ⟨hints_c, hc_chk⟩ := hcal f _ bs calleeBody sig hlook hsig
                      dsimp only [Func.relocCheckRo, relocCheckFlatRo] at hc_chk
                      split at hc_chk
                      · obtain ⟨hid_c', hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                        have hne_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none []
                            (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ ≠ .ub := by
                          intro hub; rw [hub] at hne2; exact hne2 rfl
                        have hnof_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none []
                            (pushTup vargs₂ []) (reifyFunc calleeBody) m₂ ≠ .outOfFuel := by
                          intro hof; rw [hof] at hnof2; exact hnof2 rfl
                        obtain ⟨res_c2, hc2, hrel_c, hdisj_c⟩ :=
                          ih (doneSpec? := none) hg hro hcal hstk .nil
                            (RelocEnvRel.init hargs_rel) hm hdisj1 hdisj2 hbounds.1 hc_aux hc1
                            (Or.inl ⟨rets₁, m_mid₁, rfl⟩) hne_c2 hnof_c2
                        cases res_c2 with
                        | ok rets₂ m_mid₂ =>
                          simp only [Option.map_none] at hc2
                          rw [hc2] at hne2 hnof2 ⊢
                          have henv' := RelocEnvRel.pushRKinds henv
                            (TupValRel.le_sound hrle hrel_c.1)
                          exact ih hg hro hcal hstk hfr henv' hrel_c.2 hdisj_c.1 hdisj_c.2
                            hbounds.2 hchk h1 hres1 hne2 hnof2
                        | done _ _ _ | outOfFuel | ub | exit _ _ _ => cases hrel_c
                      · cases hc_chk
                  · cases hchk
                · cases hchk

private theorem lockstepRo_callInd_step {sigs : SigLookup} {fnSigs : FnSigLookup} {M : Module}
    {fuel : Nat} (ih : LockstepRoAt sigs fnSigs M fuel)
    {rc : RoRelocCfg} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat} {allowStk : Bool}
    {rs as bs : List Ty} {retKinds : List RKind} {doneSpec? : Option LabelSpec}
    {hints : BlockHints} {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {hid hid' : Nat} {fn : Arg K i64} {args : Tup (Arg K) as} {k : TFlat rs}
    {m₁ m₂ : Mem 64} {res₁ : CoreResult rs}
    (hg : GoodPair rc.cfg ρ₁ ρ₂) (hro : RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂)
    (hcal : CalleeRelocCheckedRo rc sigs fnSigs M)
    (hstk : allowStk = true →
      StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂)
    (hfr : RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk)
    (henv : RelocEnvRel rc.cfg ρ₁ ρ₂ nv env vs₁ vs₂) (hm : MemRel rc.cfg ρ₁ ρ₂ m₁ m₂)
    (hdisj1 : m₁.inter ro₁.mem = ∅) (hdisj2 : m₂.inter ro₂.mem = ∅)
    (hbounds : CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst)
      ls₁ vs₁ (.callInd fn bs args k) m₁ allowStk)
    (hchk : relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk nv env hid
      (.callInd fn bs args k) false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true = some hid')
    (h1 : interpCoreRo M ro₁ cm₁ sp₁ (fuel + 1) (doneSpec?.map Prod.fst) ls₁ vs₁
      (.callInd fn bs args k) m₁ = res₁)
    (hres1 : (∃ r₁ m₁', res₁ = .ok r₁ m₁') ∨ (∃ ts₁ v₁ m₁', res₁ = .done ts₁ v₁ m₁'))
    (hne2 : interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
      (.callInd fn bs args k) m₂ ≠ .ub)
    (hnof2 : interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
      (.callInd fn bs args k) m₂ ≠ .outOfFuel) :
    ∃ res₂,
      interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
        (.callInd fn bs args k) m₂ = res₂ ∧
      CoreResultRel rc.cfg ρ₁ ρ₂ retKinds doneSpec? res₁ res₂ ∧
      CoreResultDisj ro₁ ro₂ res₁ res₂ := by
  dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
  dsimp only [relocCheckFlatAux] at hchk
  dsimp only [CoreStackBounds] at hbounds
  peel1 hchk => fi hfi
  cases fi with | mk fk _ _ _ =>
  cases fk <;> try cases hchk
  rename_i as' bs' argKs retKs
  dsimp only at hchk
  split at hchk
  · next hcond =>
    simp only [Bool.and_eq_true, Ty.listBeq_iff_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, hsub⟩
    cases hfn1 : evalArg vs₁ fn with
    | none => rw [hfn1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
    | some pc₁ =>
      cases ha1 : evalArgs vs₁ args with
      | none => rw [hfn1, ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
      | some vargs₁ =>
        cases hfn2 : evalArg vs₂ fn with
        | none => rw [hfn2] at hne2; exact absurd rfl hne2
        | some pc₂ =>
          cases ha2 : evalArgs vs₂ args with
          | none => rw [hfn2, ha2] at hne2; exact absurd rfl hne2
          | some vargs₂ =>
            rw [hfn1, ha1] at h1 hbounds; dsimp only at h1 hbounds
            rw [hfn2, ha2] at hne2 hnof2; dsimp only at hne2 hnof2 ⊢
            obtain ⟨f, hf1, hf2, hfsig1, _⟩ := (argInfo_sound henv hfi hfn1 hfn2).1
            have hsym1 := hro.symOfAddrAgree₁ f pc₁ hf1
            have hsym2 := hro.symOfAddrAgree₂ f pc₂ hf2
            rw [hsym1] at h1 hbounds; rw [hsym2] at hne2 hnof2 ⊢
            dsimp only at h1 hbounds hne2 hnof2 ⊢
            cases hlook : lookupFn M f _ bs' with
            | none => rw [hlook] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
            | some calleeBody =>
              rw [hlook] at h1 hbounds hne2 hnof2; dsimp only at h1 hbounds hne2 hnof2 ⊢
              cases hc1 : interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup vargs₁ [])
                  (reifyFunc calleeBody) m₁ with
              | outOfFuel | ub | done _ _ _ | exit _ _ _ =>
                rw [hc1] at h1
                rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
              | ok rets₁ m_mid₁ =>
                rw [hc1] at h1 hbounds
                have hsig : sigs f = some ⟨argKs, retKs⟩ :=
                  hro.codeSigAgree f _ bs' ⟨argKs, retKs⟩ hfsig1
                have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
                obtain ⟨hints_c, hc_chk⟩ := hcal f _ bs' calleeBody ⟨argKs, retKs⟩ hlook hsig
                dsimp only [Func.relocCheckRo, relocCheckFlatRo] at hc_chk
                split at hc_chk
                · obtain ⟨hid_c', hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                  have hne_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none [] (pushTup vargs₂ [])
                      (reifyFunc calleeBody) m₂ ≠ .ub := by
                    intro hub; rw [hub] at hne2; exact hne2 rfl
                  have hnof_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none [] (pushTup vargs₂ [])
                      (reifyFunc calleeBody) m₂ ≠ .outOfFuel := by
                    intro hof; rw [hof] at hnof2; exact hnof2 rfl
                  obtain ⟨res_c2, hc2, hrel_c, hdisj_c⟩ :=
                    ih (doneSpec? := none) hg hro hcal hstk .nil
                      (RelocEnvRel.init hargs_rel) hm hdisj1 hdisj2 hbounds.1 hc_aux hc1
                      (Or.inl ⟨rets₁, m_mid₁, rfl⟩) hne_c2 hnof_c2
                  cases res_c2 with
                  | ok rets₂ m_mid₂ =>
                    simp only [Option.map_none] at hc2
                    rw [hc2] at hne2 hnof2 ⊢
                    have henv' := RelocEnvRel.pushRKinds henv hrel_c.1
                    exact ih hg hro hcal hstk hfr henv' hrel_c.2 hdisj_c.1 hdisj_c.2
                      hbounds.2 hchk h1 hres1 hne2 hnof2
                  | done _ _ _ | outOfFuel | ub | exit _ _ _ => cases hrel_c
                · cases hc_chk
  · cases hchk

private theorem lockstepRo_stackalloc_step {sigs : SigLookup} {fnSigs : FnSigLookup} {M : Module}
    {fuel : Nat} (ih : LockstepRoAt sigs fnSigs M fuel)
    {rc : RoRelocCfg} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat} {allowStk : Bool}
    {rs ts : List Ty} {retKinds : List RKind} {doneSpec? : Option LabelSpec}
    {hints : BlockHints} {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
    {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {hid hid' size align : Nat} {body k : TFlat rs}
    {m₁ m₂ : Mem 64} {res₁ : CoreResult rs}
    (hg : GoodPair rc.cfg ρ₁ ρ₂) (hro : RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂)
    (hcal : CalleeRelocCheckedRo rc sigs fnSigs M)
    (hstk : allowStk = true →
      StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂)
    (hfr : RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk)
    (henv : RelocEnvRel rc.cfg ρ₁ ρ₂ nv env vs₁ vs₂) (hm : MemRel rc.cfg ρ₁ ρ₂ m₁ m₂)
    (hdisj1 : m₁.inter ro₁.mem = ∅) (hdisj2 : m₂.inter ro₂.mem = ∅)
    (hbounds : CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst)
      ls₁ vs₁ (.stackalloc size align ts body k) m₁ allowStk)
    (hchk : relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk nv env hid
      (.stackalloc size align ts body k) false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true =
      some hid')
    (h1 : interpCoreRo M ro₁ cm₁ sp₁ (fuel + 1) (doneSpec?.map Prod.fst) ls₁ vs₁
      (.stackalloc size align ts body k) m₁ = res₁)
    (hres1 : (∃ r₁ m₁', res₁ = .ok r₁ m₁') ∨ (∃ ts₁ v₁ m₁', res₁ = .done ts₁ v₁ m₁'))
    (hne2 : interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
      (.stackalloc size align ts body k) m₂ ≠ .ub)
    (hnof2 : interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
      (.stackalloc size align ts body k) m₂ ≠ .outOfFuel) :
    ∃ res₂,
      interpCoreRo M ro₂ cm₂ sp₂ (fuel + 1) (doneSpec?.map Prod.fst) ls₂ vs₂
        (.stackalloc size align ts body k) m₂ = res₂ ∧
      CoreResultRel rc.cfg ρ₁ ρ₂ retKinds doneSpec? res₁ res₂ ∧
      CoreResultDisj ro₁ ro₂ res₁ res₂ := by
  dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
  dsimp only [relocCheckFlatAux] at hchk
  dsimp only [CoreStackBounds] at hbounds
  split at hchk
  · next hok_sa =>
    simp only [Bool.true_and] at hok_sa
    have hsz31 : size < 2 ^ 31 := by
      unfold checkStackAllocOk at hok_sa
      simp only [Bool.and_eq_true, Nat.blt_eq] at hok_sa
      exact hok_sa.2
    simp only [hok_sa, ↓reduceIte] at h1 hne2 hnof2 hbounds ⊢
    cases hsp1 : nextGuestSp sp₁ size with
    | none =>
      rw [hsp1] at h1
      rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
    | some pair1 =>
      rcases pair1 with ⟨sp₁', p₁⟩; rw [hsp1] at h1 hbounds; dsimp only at h1 hbounds
      cases hsp2 : nextGuestSp sp₂ size with
      | none => rw [hsp2] at hnof2; exact absurd rfl hnof2
      | some pair2 =>
        rcases pair2 with ⟨sp₂', p₂⟩; rw [hsp2] at hne2 hnof2 hbounds
        dsimp only at hne2 hnof2 hbounds ⊢
        cases hfr1 : (memRangeFree m₁ p₁ size && memRangeFree ro₁.mem p₁ size) with
        | false =>
          rw [hfr1] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
        | true =>
          simp only [hfr1, ↓reduceIte] at h1 hbounds
          cases hfr2 : (memRangeFree m₂ p₂ size && memRangeFree ro₂.mem p₂ size) with
          | false =>
            rw [hfr2] at hnof2; simp only [Bool.false_eq_true, ↓reduceIte] at hnof2
            exact absurd rfl hnof2
          | true =>
            simp only [hfr2, ↓reduceIte] at hne2 hnof2 ⊢
            simp only [Bool.and_eq_true] at hfr1 hfr2
            rcases hbounds with ⟨hallow, hlo1, hlo2, hb_body, hb_k⟩
            have hstkTrue := hstk hallow
            have hdisj_b1 := union_at_inter_empty hdisj1 hfr1.2
            have hdisj_b2 := union_at_inter_empty hdisj2 hfr2.2
            have hstep : ∀ (doneKs : List RKind),
                (if (doneKs.length == ts.length &&
                    !RKind.listMentionsRegion rc.cfg.numRegions doneKs &&
                    !RKind.listMentionsRegion rc.cfg.numRegions retKinds) = true then
                  match relocCheckFlatAux rc.pushStack.cfg sigs hints retKinds [] (nv + 1)
                      (env.insert nv (.ofKind (.hdr rc.cfg.numRegions 0 0 0))) (hid + 1) body
                      false rc.roSyms rc.readOnlyRegions fnSigs (some (ts, doneKs)) true with
                  | some hid1 =>
                      relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk (nv + ts.length)
                        (insertRKinds env nv doneKs) hid1 k
                        false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true
                  | none => none
                else none) = some hid' →
                ∃ res₂,
                  (match interpCoreRo M ro₂ cm₂ sp₂' fuel (some ts) [] (⟨i64, p₂⟩ :: vs₂) body
                      (m₂.union ((List.replicate size (0 : UInt8)).At p₂)) with
                  | .done ts' vargs m_out =>
                      match listTyDecEq ts' ts with
                      | .isTrue h =>
                          interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂
                            (pushTup (h ▸ vargs) vs₂) k (freeMemRange m_out p₂ size)
                      | .isFalse _ => .ub
                  | .ok rets m_out => .ok rets (freeMemRange m_out p₂ size)
                  | .outOfFuel => .outOfFuel
                  | .ub => .ub
                  | .exit sym eargs m_out => .exit sym eargs (freeMemRange m_out p₂ size)) = res₂ ∧
                  CoreResultRel rc.cfg ρ₁ ρ₂ retKinds doneSpec? res₁ res₂ ∧
                  CoreResultDisj ro₁ ro₂ res₁ res₂ := by
              intro doneKs hchk_d
              split at hchk_d
              · next hdone_cond =>
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdone_cond
                rcases hdone_cond with ⟨⟨_, hnm_done⟩, hnm_ret⟩
                peel1 hchk_d => hid1 hbody
                obtain ⟨hg', hp1, hp2, hro', hcal'⟩ :=
                  hstkTrue.step size sp₁' sp₂' p₁ p₂ hsz31 hsp1 hsp2 hlo1 hlo2
                have hnum : (rc.pushStack).cfg.numRegions = rc.cfg.numRegions + 1 := by
                  simp [RoRelocCfg.pushStack, RelocCfg.numRegions]
                have henv_lift := relocEnvRel_pushStack (sz := size) hg.sameSize hp1 hp2 henv
                have hp_val : ValRel rc.pushStack.cfg
                    (ρ₁.pushStack rc.cfg.numRegions p₁ size)
                    (ρ₂.pushStack rc.cfg.numRegions p₂ size)
                    (.hdr rc.cfg.numRegions 0 0 0) i64 p₁ p₂ := by
                  refine ⟨by rw [hnum]; exact Nat.lt_succ_self _, 0, Nat.le_refl _, Nat.le_refl _,
                    by simp, Nat.zero_le _, ?_, ?_⟩ <;>
                    simp [Placement.pushStack]
                have henv_body := henv_lift.push_ofKind hp_val
                have hm_body := memRel_pushStack hg' hg.sameSize hp1 hp2 hm
                cases hb1 : interpCoreRo M ro₁ cm₁ sp₁' fuel (some ts) []
                    (⟨i64, p₁⟩ :: vs₁) body
                    (m₁.union ((List.replicate size (0 : UInt8)).At p₁)) with
                | outOfFuel | ub | exit _ _ _ =>
                  rw [hb1] at h1
                  rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
                | ok rets₁ m_out₁ =>
                  rw [hb1] at h1
                  have hne_b2 : interpCoreRo M ro₂ cm₂ sp₂' fuel (some ts) []
                      (⟨i64, p₂⟩ :: vs₂) body
                      (m₂.union ((List.replicate size (0 : UInt8)).At p₂)) ≠ .ub := by
                    intro hub; rw [hub] at hne2; exact hne2 rfl
                  have hnof_b2 : interpCoreRo M ro₂ cm₂ sp₂' fuel (some ts) []
                      (⟨i64, p₂⟩ :: vs₂) body
                      (m₂.union ((List.replicate size (0 : UInt8)).At p₂)) ≠ .outOfFuel := by
                    intro hof; rw [hof] at hnof2; exact hnof2 rfl
                  obtain ⟨res_b2, hb2, hrel_b, hdisj_b⟩ :=
                    ih (allowStk := false) (doneSpec? := some (ts, doneKs))
                      hg' hro' hcal' (fun h => nomatch h) .nil henv_body hm_body
                      hdisj_b1 hdisj_b2 hb_body hbody hb1
                      (Or.inl ⟨rets₁, m_out₁, rfl⟩) hne_b2 hnof_b2
                  cases res_b2 with
                  | ok rets₂ m_out₂ =>
                    simp only [Option.map_some] at hb2
                    rw [hb2] at hne2 hnof2 ⊢
                    rw [← h1]
                    exact ⟨.ok rets₂ (freeMemRange m_out₂ p₂ size), rfl,
                      ⟨tupValRel_dropStack hnm_ret hrel_b.1,
                       memRel_freeStack hg' hstkTrue.slotsOk hrel_b.2⟩,
                      ⟨freeMemRange_inter_empty hdisj_b.1, freeMemRange_inter_empty hdisj_b.2⟩⟩
                  | done _ _ _ | outOfFuel | ub | exit _ _ _ => cases hrel_b
                | done ts' vargs₁ m_out₁ =>
                  rw [hb1] at h1 hb_k; dsimp only at h1 hb_k
                  cases hdec : listTyDecEq ts' ts with
                  | isFalse _ => rw [hdec] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
                  | isTrue hts =>
                    subst hts; rw [hdec] at h1 hb_k; dsimp only at h1 hb_k
                    have hne_b2 : interpCoreRo M ro₂ cm₂ sp₂' fuel (some ts') []
                        (⟨i64, p₂⟩ :: vs₂) body
                        (m₂.union ((List.replicate size (0 : UInt8)).At p₂)) ≠ .ub := by
                      intro hub; rw [hub] at hne2; exact hne2 rfl
                    have hnof_b2 : interpCoreRo M ro₂ cm₂ sp₂' fuel (some ts') []
                        (⟨i64, p₂⟩ :: vs₂) body
                        (m₂.union ((List.replicate size (0 : UInt8)).At p₂)) ≠ .outOfFuel := by
                      intro hof; rw [hof] at hnof2; exact hnof2 rfl
                    obtain ⟨res_b2, hb2, hrel_b, hdisj_b⟩ :=
                      ih (allowStk := false) (doneSpec? := some (ts', doneKs))
                        hg' hro' hcal' (fun h => nomatch h) .nil henv_body hm_body
                        hdisj_b1 hdisj_b2 hb_body hbody hb1
                        (Or.inr ⟨ts', vargs₁, m_out₁, rfl⟩) hne_b2 hnof_b2
                    cases res_b2 with
                    | done ts2 vargs₂ m_out₂ =>
                      rcases hrel_b with ⟨rfl, ks_d, hds, hv_d, hm_d⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hds
                      rcases hds with ⟨_, rfl⟩
                      simp only [Option.map_some] at hb2
                      rw [hb2] at hne2 hnof2 ⊢; dsimp only at hne2 hnof2 ⊢
                      rw [hdec] at hne2 hnof2 ⊢; dsimp only at hne2 hnof2 ⊢
                      have hv_drop := tupValRel_dropStack hnm_done hv_d
                      have hm_free := memRel_freeStack hg' hstkTrue.slotsOk hm_d
                      have henv_k := RelocEnvRel.pushRKinds henv hv_drop
                      exact ih hg hro hcal hstk hfr henv_k hm_free
                        (freeMemRange_inter_empty hdisj_b.1) (freeMemRange_inter_empty hdisj_b.2)
                        hb_k hchk_d h1 hres1 hne2 hnof2
                    | ok _ _ | outOfFuel | ub | exit _ _ _ => cases hrel_b
              · cases hchk_d
            cases hfd : hints.find? hid with
            | some ks => rw [hfd] at hchk; exact hstep ks hchk
            | none => rw [hfd] at hchk; exact hstep (ts.map fun _ => .scal .any) hchk
  · cases hchk

/-- Unified same-fuel lock-step simulation over `interpCoreRo`, covering `.roAddr`, `.fnAddr`,
`.callInd`, `.load`/`roLoadMem`, `.store` (with `readOnlyRegions`), and `.stackalloc`. -/
private theorem relocCheckFlatAux_lockstepRo {sigs : SigLookup} {fnSigs : FnSigLookup}
    {M : Module} :
    ∀ (fuel : Nat) {rc : RoRelocCfg} {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
      {spLo₁ sp₁ spLo₂ sp₂ : Nat} {allowStk : Bool}
      {rs : List Ty} {retKinds : List RKind} {doneSpec? : Option LabelSpec}
      {hints : BlockHints} {ls_chk : List (List LabelSpec)} {ls₁ ls₂ : List (GroupFrame rs)}
      {nv : Nat} {env : Trie VarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {hid hid' : Nat} {tf : TFlat rs} {m₁ m₂ : Mem 64} {res₁ : CoreResult rs},
      GoodPair rc.cfg ρ₁ ρ₂ →
      RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ →
      CalleeRelocCheckedRo rc sigs fnSigs M →
      (allowStk = true →
        StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂) →
      RelocFramesRelRo rc sigs fnSigs hints retKinds doneSpec? ρ₁ ρ₂ ls₁ ls₂ ls_chk →
      RelocEnvRel rc.cfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      MemRel rc.cfg ρ₁ ρ₂ m₁ m₂ →
      m₁.inter ro₁.mem = ∅ →
      m₂.inter ro₂.mem = ∅ →
      CoreStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₁ vs₁ tf m₁
        allowStk →
      relocCheckFlatAux rc.cfg sigs hints retKinds ls_chk nv env hid tf
        false rc.roSyms rc.readOnlyRegions fnSigs doneSpec? true = some hid' →
      interpCoreRo M ro₁ cm₁ sp₁ fuel (doneSpec?.map Prod.fst) ls₁ vs₁ tf m₁ = res₁ →
      (∃ r₁ m₁', res₁ = .ok r₁ m₁') ∨ (∃ ts₁ v₁ m₁', res₁ = .done ts₁ v₁ m₁') →
      interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂ vs₂ tf m₂ ≠ .ub →
      interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂ vs₂ tf m₂ ≠ .outOfFuel →
      ∃ res₂,
        interpCoreRo M ro₂ cm₂ sp₂ fuel (doneSpec?.map Prod.fst) ls₂ vs₂ tf m₂ = res₂ ∧
        CoreResultRel rc.cfg ρ₁ ρ₂ retKinds doneSpec? res₁ res₂ ∧
        CoreResultDisj ro₁ ro₂ res₁ res₂
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, h1, hok, _, _ => by
      dsimp only [interpCoreRo] at h1; subst h1
      rcases hok with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  | fuel + 1, rc, ρ₁, ρ₂, ro₁, ro₂, cm₁, cm₂, spLo₁, sp₁, spLo₂, sp₂, allowStk, rs, retKinds,
      doneSpec?, hints, ls_chk, ls₁, ls₂, nv, env, vs₁, vs₂, hid, hid', tf, m₁, m₂, res₁,
      hg, hro, hcal, hstk, hfr, henv, hm, hdisj1, hdisj2, hbounds, hchk, h1, hres1, hne2,
      hnof2 => by
      have ih : LockstepRoAt sigs fnSigs M fuel := relocCheckFlatAux_lockstepRo fuel
      cases tf with
      | let_ op k =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        cases hop1 : evalOp vs₁ op with
        | none => rw [hop1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some opR₁ =>
          rw [hop1] at h1 hbounds
          cases hop2 : evalOp vs₂ op with
          | none => rw [hop2] at hne2; exact absurd rfl hne2
          | some opR₂ =>
            rw [hop2] at hne2 hnof2
            peel1 hchk => vis hcop
            split at hchk
            · obtain ⟨_, henv'⟩ := checkOp_sound hg henv op hcop hop1 hop2
              exact ih hg hro hcal hstk hfr henv' hm hdisj1 hdisj2 hbounds hchk h1 hres1 hne2 hnof2
            · cases hchk
      | roAddr sym k =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        peel1 hchk => ent hent
        rcases ent with ⟨s, r, off⟩
        split at hchk
        · next hr =>
          have hlk : rc.lookupRoSym sym = some (r, off) := by
            unfold RoRelocCfg.lookupRoSym; rw [hent]; rfl
          obtain ⟨_, ha1, ha2, hoff⟩ := hro.roSymAddr sym r off hlk
          rw [ha1] at h1 hbounds; rw [ha2] at hne2 hnof2 ⊢
          have hval : ValRel rc.cfg ρ₁ ρ₂ (.hdr r off off 0) i64
              (ρ₁.base r + BitVec.ofNat 64 off) (ρ₂.base r + BitVec.ofNat 64 off) :=
            ⟨hr, off, Nat.le_refl _, Nat.le_refl _, by simp, hoff, rfl, rfl⟩
          exact ih hg hro hcal hstk hfr (henv.push_ofKind hval) hm hdisj1 hdisj2 hbounds hchk
            h1 hres1 hne2 hnof2
        · cases hchk
      | fnAddr sym k =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        peel1 hchk => ent hent
        rcases ent with ⟨as, bs, sig⟩
        split at hchk
        · cases ha1 : cm₁.addrOfSym sym with
          | none => rw [ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
          | some p₁ =>
            rw [ha1] at h1 hbounds
            cases ha2 : cm₂.addrOfSym sym with
            | none => rw [ha2] at hne2; exact absurd rfl hne2
            | some p₂ =>
              rw [ha2] at hne2 hnof2
              obtain ⟨hf1, hf2, hs1, hs2⟩ := hro.fnAddrAgree sym as bs sig hent p₁ p₂ ha1 ha2
              have hval : ValRel rc.cfg ρ₁ ρ₂ (.codePtr as bs sig.argKinds sig.retKinds) i64
                  p₁ p₂ :=
                ⟨sym, hf1, hf2, hs1, hs2⟩
              exact ih hg hro hcal hstk hfr (henv.push_ofKind hval) hm hdisj1 hdisj2 hbounds
                hchk h1 hres1 hne2 hnof2
        · cases hchk
      | load t a k =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        cases ha1 : evalArg vs₁ a with
        | none => rw [ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some a₁ =>
          rw [ha1] at h1 hbounds; dsimp only at h1 hbounds
          cases hl1 : loadVal (roLoadMem ro₁.mem m₁) t a₁ with
          | none => rw [hl1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
          | some v₁ =>
            rw [hl1] at h1 hbounds
            cases ha2 : evalArg vs₂ a with
            | none => rw [ha2] at hne2; exact absurd rfl hne2
            | some a₂ =>
              rw [ha2] at hne2 hnof2; dsimp only at hne2 hnof2 ⊢
              cases hl2 : loadVal (roLoadMem ro₂.mem m₂) t a₂ with
              | none => rw [hl2] at hne2; exact absurd rfl hne2
              | some v₂ =>
                rw [hl2] at hne2 hnof2
                peel1 hchk => ai hai
                peel1 hchk => p hld
                rcases p with ⟨resK, refK?⟩
                have ha_rel := (argInfo_sound henv hai ha1 ha2).1
                obtain ⟨hv_rel, href⟩ := load_reloc_sound hg
                  (hro.roMemRel m₁ m₂ hdisj1 hdisj2 hm) hld ha_rel hl1 hl2
                have henv1 := henv.refineAddrRef ha1 ha2 href
                have henv2 := henv1.push_ofKind hv_rel
                exact ih hg hro hcal hstk hfr henv2 hm hdisj1 hdisj2 hbounds hchk h1 hres1
                  hne2 hnof2
      | store v a k =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        cases hv1 : evalArg vs₁ v with
        | none => rw [hv1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some v₁ =>
          cases ha1 : evalArg vs₁ a with
          | none => rw [hv1, ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
          | some a₁ =>
            rw [hv1, ha1] at h1 hbounds; dsimp only at h1 hbounds
            cases hs1 : m₁.loadInt a₁ _ with
            | none => rw [hs1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
            | some i₁ =>
              rw [hs1] at h1 hbounds
              cases hv2 : evalArg vs₂ v with
              | none => rw [hv2] at hne2; exact absurd rfl hne2
              | some v₂ =>
                cases ha2 : evalArg vs₂ a with
                | none => rw [hv2, ha2] at hne2; exact absurd rfl hne2
                | some a₂ =>
                  rw [hv2, ha2] at hne2 hnof2; dsimp only at hne2 hnof2 ⊢
                  cases hs2 : m₂.loadInt a₂ _ with
                  | none => rw [hs2] at hne2; exact absurd rfl hne2
                  | some i₂ =>
                    rw [hs2] at hne2 hnof2
                    peel1 hchk => vi hvi
                    peel1 hchk => ai hai
                    peel1 hchk => refK? hst
                    have hv_rel := (argInfo_sound henv hvi hv1 hv2).1
                    have ha_rel := (argInfo_sound henv hai ha1 ha2).1
                    obtain ⟨hm', href⟩ := store_reloc_sound hg hm hst hv_rel ha_rel hs1 hs2
                    have henv' := henv.refineAddrRef ha1 ha2 href
                    exact ih hg hro hcal hstk hfr henv' hm'
                      (storeMem_inter_empty hdisj1 hs1) (storeMem_inter_empty hdisj2 hs2)
                      hbounds hchk h1 hres1 hne2 hnof2
      | call f bs args k _ =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        cases ha1 : evalArgs vs₁ args with
        | none => rw [ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some vargs₁ =>
          rw [ha1] at h1 hbounds; dsimp only at h1 hbounds
          cases hlook : lookupFn M f _ bs with
          | none => rw [hlook] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
          | some calleeBody =>
            rw [hlook] at h1 hbounds; dsimp only at h1 hbounds
            cases hc1 : interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup vargs₁ [])
                (reifyFunc calleeBody) m₁ with
            | outOfFuel | ub | done _ _ _ | exit _ _ _ =>
              rw [hc1] at h1
              rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
            | ok rets₁ m_mid₁ =>
              rw [hc1] at h1 hbounds
              cases ha2 : evalArgs vs₂ args with
              | none => rw [ha2] at hne2; exact absurd rfl hne2
              | some vargs₂ =>
                rw [ha2, hlook] at hne2 hnof2; dsimp only at hne2 hnof2 ⊢
                peel1 hchk => sig hsig
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  have hargs_rel := checkArgSubtypes_sound henv hcond.2 ha1 ha2
                  obtain ⟨hints_c, hc_chk⟩ := hcal f _ bs calleeBody sig hlook hsig
                  dsimp only [Func.relocCheckRo, relocCheckFlatRo] at hc_chk
                  split at hc_chk
                  · obtain ⟨hid_c', hc_aux⟩ := Option.isSome_iff_exists.mp hc_chk
                    have hne_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none [] (pushTup vargs₂ [])
                        (reifyFunc calleeBody) m₂ ≠ .ub := by
                      intro hub; rw [hub] at hne2; exact hne2 rfl
                    have hnof_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none [] (pushTup vargs₂ [])
                        (reifyFunc calleeBody) m₂ ≠ .outOfFuel := by
                      intro hof; rw [hof] at hnof2; exact hnof2 rfl
                    obtain ⟨res_c2, hc2, hrel_c, hdisj_c⟩ :=
                      ih (doneSpec? := none) hg hro hcal hstk .nil
                        (RelocEnvRel.init hargs_rel) hm hdisj1 hdisj2 hbounds.1 hc_aux hc1
                        (Or.inl ⟨rets₁, m_mid₁, rfl⟩) hne_c2 hnof_c2
                    cases res_c2 with
                    | ok rets₂ m_mid₂ =>
                      simp only [Option.map_none] at hc2
                      rw [hc2] at hne2 hnof2 ⊢
                      have henv' := RelocEnvRel.pushRKinds henv hrel_c.1
                      exact ih hg hro hcal hstk hfr henv' hrel_c.2 hdisj_c.1 hdisj_c.2
                        hbounds.2 hchk h1 hres1 hne2 hnof2
                    | done _ _ _ | outOfFuel | ub | exit _ _ _ => cases hrel_c
                  · cases hc_chk
                · cases hchk
      | callTable tbl bs idx args k =>
        exact lockstepRo_callTable_step ih hg hro hcal hstk hfr henv hm hdisj1 hdisj2 hbounds
          hchk h1 hres1 hne2 hnof2
      | callInd fn bs args k =>
        exact lockstepRo_callInd_step ih hg hro hcal hstk hfr henv hm hdisj1 hdisj2 hbounds
          hchk h1 hres1 hne2 hnof2
      | stackalloc size align ts body k =>
        exact lockstepRo_stackalloc_step ih hg hro hcal hstk hfr henv hm hdisj1 hdisj2 hbounds
          hchk h1 hres1 hne2 hnof2
      | jnz c t e =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        cases hc1 : evalArg vs₁ c with
        | none => rw [hc1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some b₁ =>
          cases hc2 : evalArg vs₂ c with
          | none => rw [hc2] at hne2; exact absurd rfl hne2
          | some b₂ =>
            rw [hc1] at h1 hbounds; rw [hc2] at hne2 hnof2
            peel1 hchk => ci hci
            split at hchk
            · next hsc =>
              obtain ⟨hcv, _, hcb⟩ := argInfo_sound henv hci hc1 hc2
              have hb_eq : b₁ = b₂ := by
                cases hk : ci.kind <;> rw [hk] at hsc hcv <;> simp [RKind.isScal] at hsc
                exact hcv.1
              subst hb_eq
              obtain ⟨ht_refs, hf_refs, hkb⟩ := hcb rfl
              simp only [cast_eq] at ht_refs hf_refs hkb
              cases hkn : ci.knownBool with
              | some b =>
                rw [hkn] at hchk
                have hb_val : b₁ = b := hkb b hkn
                subst hb_val
                cases b₁ with
                | true =>
                  dsimp only at hchk h1 hbounds hne2 hnof2 ⊢
                  simp only [↓reduceIte] at hchk
                  split at hchk
                  · exact ih hg hro hcal hstk hfr
                      (henv.refineBranchRefs (ht_refs rfl)) hm hdisj1 hdisj2 hbounds hchk
                      h1 hres1 hne2 hnof2
                  · cases hchk
                | false =>
                  dsimp only at hchk h1 hbounds hne2 hnof2 ⊢
                  simp only [↓reduceIte] at hchk
                  split at hchk
                  · exact ih hg hro hcal hstk hfr
                      (henv.refineBranchRefs (hf_refs rfl)) hm hdisj1 hdisj2 hbounds hchk
                      h1 hres1 hne2 hnof2
                  · cases hchk
              | none =>
                rw [hkn] at hchk; dsimp only at hchk
                peel1 hchk => hid1 ht
                cases b₁ with
                | true =>
                  dsimp only at h1 hbounds hne2 hnof2 ⊢
                  exact ih hg hro hcal hstk hfr
                    (henv.refineBranchRefs (ht_refs rfl)) hm hdisj1 hdisj2 hbounds ht
                    h1 hres1 hne2 hnof2
                | false =>
                  dsimp only at h1 hbounds hne2 hnof2 ⊢
                  exact ih hg hro hcal hstk hfr
                    (henv.refineBranchRefs (hf_refs rfl)) hm hdisj1 hdisj2 hbounds hchk
                    h1 hres1 hne2 hnof2
            · cases hchk
      | jump j args =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        cases ha1 : evalArgs vs₁ args with
        | none => rw [ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some vargs₁ =>
          cases ha2 : evalArgs vs₂ args with
          | none => rw [ha2] at hne2; exact absurd rfl hne2
          | some vargs₂ =>
            rw [ha1] at h1 hbounds; rw [ha2] at hne2 hnof2; dsimp only at h1 hbounds hne2 hnof2 ⊢
            cases hlk : lookupLabelSpec ls_chk j with
            | some spec =>
              rw [hlk] at hchk; rcases spec with ⟨ts', ks⟩; dsimp only at hchk
              split at hchk
              · next hcond =>
                simp only [Bool.and_eq_true, Ty.listBeq_iff_eq, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨rfl, _⟩, hsub⟩
                obtain ⟨b, vs_tgt₁, vs_tgt₂, ls_tgt₁, ls_tgt₂, ls_tgt_chk, nv_f, env_f,
                  hid_b, hid_b', hll1, hll2, _, henv_f, hfr_tgt, hbchk⟩ := hfr.lookup hlk
                rw [hll1] at h1 hbounds; rw [hll2] at hne2 hnof2 ⊢
                dsimp only at h1 hbounds hne2 hnof2 ⊢
                cases hdec : listTyDecEq ts' ts' with
                | isFalse hne => exact False.elim (hne rfl)
                | isTrue _ =>
                  rw [hdec] at h1 hbounds hne2 hnof2; dsimp only at h1 hbounds hne2 hnof2 ⊢
                  have hargs_rel := checkArgSubtypes_sound henv hsub ha1 ha2
                  have henv_tgt := RelocEnvRel.pushRKinds henv_f hargs_rel
                  exact ih hg hro hcal hstk hfr_tgt henv_tgt hm hdisj1 hdisj2 hbounds hbchk
                    h1 hres1 hne2 hnof2
              · cases hchk
            | none =>
              rw [hlk] at hchk
              obtain ⟨hcnt1, hcnt2, hnone⟩ := hfr.lookup_none_and_count
              obtain ⟨hll1, hll2⟩ := hnone j hlk
              rw [hll1] at h1; rw [hll2] at hne2 hnof2 ⊢; dsimp only at h1 hne2 hnof2 ⊢
              cases hds : doneSpec? with
              | none => rw [hds] at hchk; cases hchk
              | some sp_d =>
                rcases sp_d with ⟨ts_d, doneKs⟩
                rw [hds] at hchk; dsimp only at hchk
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true, Ty.listBeq_iff_eq, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨hj_eq, rfl⟩, _⟩, hsub⟩
                  rw [hds] at h1 hne2 hnof2
                  simp only [Option.map_some, hcnt1, hcnt2, hj_eq, beq_self_eq_true, ↓reduceIte]
                    at h1 hne2 hnof2 ⊢
                  cases hdec : listTyDecEq ts_d ts_d with
                  | isFalse hne => exact False.elim (hne rfl)
                  | isTrue _ =>
                    rw [hdec] at h1 hne2 hnof2; dsimp only at h1 hne2 hnof2 ⊢
                    rw [← h1]
                    exact ⟨.done ts_d vargs₂ m₂, rfl,
                      ⟨rfl, doneKs, rfl, checkArgSubtypes_sound henv hsub ha1 ha2, hm⟩,
                      ⟨hdisj1, hdisj2⟩⟩
                · cases hchk
      | ret vs' =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        cases ha1 : evalArgs vs₁ vs' with
        | none => rw [ha1] at h1; exact absurd h1.symm (coreResult_ne_ub hres1)
        | some rets₁ =>
          cases ha2 : evalArgs vs₂ vs' with
          | none => rw [ha2] at hne2; exact absurd rfl hne2
          | some rets₂ =>
            rw [ha1] at h1; rw [ha2] at hne2 hnof2
            split at hchk
            · next hcond =>
              simp only [Bool.and_eq_true] at hcond
              rw [← h1]
              exact ⟨.ok rets₂ m₂, rfl,
                ⟨checkArgSubtypes_sound henv hcond.2 ha1 ha2, hm⟩,
                ⟨hdisj1, hdisj2⟩⟩
            · cases hchk
      | exit _ args =>
        dsimp only [interpCoreRo] at h1
        cases he : evalArgs vs₁ args <;> rw [he] at h1 <;>
          (rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1)
      | hlt =>
        dsimp only [interpCoreRo] at h1
        rcases hres1 with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h1 <;> cases h1
      | group bodies k =>
        dsimp only [interpCoreRo] at h1 hne2 hnof2 ⊢
        dsimp only [relocCheckFlatAux] at hchk
        dsimp only [CoreStackBounds] at hbounds
        peel1 hchk => frame hps
        peel1 hchk => hid2 hb
        have hent := relocCheckBlocksAux_entriesRelRo hps hb
        have hfr' := RelocFramesRelRo.cons (pushTBlocks bodies []) vs₁ vs₂ frame ls₁ ls₂
          ls_chk nv env henv hent hfr
        exact ih hg hro hcal hstk hfr' henv hm hdisj1 hdisj2 hbounds hchk h1 hres1 hne2 hnof2

/-! ## 5. Function- & Module-Level Unified Lock-Step Soundness (`FnRelocLockstepRo`) -/

/-- Unified same-fuel lock-step relocation property over `interpFuncRoFull` supporting `.roAddr`,
`.fnAddr`, `.callInd`, and `.stackalloc`. -/
@[expose] def FnRelocLockstepRo (rc : RoRelocCfg) (sigs : SigLookup) (fnSigs : FnSigLookup)
    (M : Module) (fn : Fn) (sig : RelocSig) : Prop :=
  ∀ (ρ₁ ρ₂ : Placement) (ro₁ ro₂ : RoState) (cm₁ cm₂ : RoCodeMap)
    (spLo₁ sp₁ spLo₂ sp₂ : Nat) (allowStk : Bool),
    GoodPair rc.cfg ρ₁ ρ₂ →
    RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ →
    (allowStk = true →
      StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂) →
    ∀ (fuel : Nat) (args₁ args₂ : Tup Val fn.as) (m₁ m₂ : Mem 64)
      (r₁ : Tup Val fn.rs) (m₁' : Mem 64),
      TupValRel rc.cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂ →
      MemRel rc.cfg ρ₁ ρ₂ m₁ m₂ →
      m₁.inter ro₁.mem = ∅ →
      m₂.inter ro₂.mem = ∅ →
      FnStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel fn args₁ m₁ allowStk →
      interpFuncRoFull M ro₁ cm₁ fuel fn.body args₁ m₁ sp₁ = .ok r₁ m₁' →
      interpFuncRoFull M ro₂ cm₂ fuel fn.body args₂ m₂ sp₂ ≠ .ub →
      interpFuncRoFull M ro₂ cm₂ fuel fn.body args₂ m₂ sp₂ ≠ .outOfFuel →
      ∃ r₂ m₂',
        interpFuncRoFull M ro₂ cm₂ fuel fn.body args₂ m₂ sp₂ = .ok r₂ m₂' ∧
        TupValRel rc.cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
        MemRel rc.cfg ρ₁ ρ₂ m₁' m₂' ∧
        m₁'.inter ro₁.mem = ∅ ∧ m₂'.inter ro₂.mem = ∅

theorem Fn.relocCheckRo_lockstep {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {M : Module} (hcal : CalleeRelocCheckedRo rc sigs fnSigs M)
    {fn : Fn} {hints : BlockHints} {sig : RelocSig}
    (hchk : fn.relocCheckRo rc sigs fnSigs hints sig = true) :
    FnRelocLockstepRo rc sigs fnSigs M fn sig := by
  intro ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂ allowStk hg hro hstk fuel args₁ args₂ m₁ m₂
    r₁ m₁' hargs hm hdisj1 hdisj2 hbounds h1 hne2 hnof2
  dsimp only [Fn.relocCheckRo, Func.relocCheckRo, relocCheckFlatRo] at hchk
  split at hchk
  · obtain ⟨hid', haux⟩ := Option.isSome_iff_exists.mp hchk
    have hcore1 : interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup args₁ [])
        (reifyFunc fn.body) m₁ = .ok r₁ m₁' := by
      dsimp only [interpFuncRoFull, interpFlatRoFull] at h1
      cases hc : interpCoreRo M ro₁ cm₁ sp₁ fuel none [] (pushTup args₁ [])
          (reifyFunc fn.body) m₁ with
      | ok r m => rw [hc] at h1; cases h1; rfl
      | done _ _ _ | outOfFuel | ub | exit _ _ _ => rw [hc] at h1; cases h1
    have hne_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none [] (pushTup args₂ [])
        (reifyFunc fn.body) m₂ ≠ .ub := by
      intro hub; apply hne2; dsimp only [interpFuncRoFull, interpFlatRoFull]; rw [hub]; rfl
    have hnof_c2 : interpCoreRo M ro₂ cm₂ sp₂ fuel none [] (pushTup args₂ [])
        (reifyFunc fn.body) m₂ ≠ .outOfFuel := by
      intro hof; apply hnof2; dsimp only [interpFuncRoFull, interpFlatRoFull]; rw [hof]; rfl
    obtain ⟨res₂, hcore2, hrel, hdisj⟩ :=
      relocCheckFlatAux_lockstepRo (doneSpec? := none) fuel hg hro hcal hstk .nil
        (RelocEnvRel.init hargs) hm hdisj1 hdisj2 hbounds haux hcore1 (Or.inl ⟨r₁, m₁', rfl⟩)
        hne_c2 hnof_c2
    cases res₂ with
    | ok r₂ m₂' =>
      refine ⟨r₂, m₂', ?_, hrel.1, hrel.2, hdisj.1, hdisj.2⟩
      dsimp only [interpFuncRoFull, interpFlatRoFull]
      simp only [Option.map_none] at hcore2
      rw [hcore2]; rfl
    | done _ _ _ | outOfFuel | ub | exit _ _ _ => cases hrel
  · cases hchk

theorem Module.relocCheckRo_calleeChecked {rc : RoRelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {M : Module}
    (h : M.relocCheckRo rc tbl hintsOf = true) :
    CalleeRelocCheckedRo rc tbl.lookup (M.fnSigLookupOf tbl.lookup) M := by
  intro f as bs body sig hlook hsig
  obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
  have hall := List.all_eq_true.mp h fn hmem
  dsimp only [Fn.relocCheckTblRo] at hall; rw [hsig] at hall
  exact ⟨hintsOf fn.name, hall⟩

theorem Module.relocCheckRo_lockstep {rc : RoRelocCfg} {tbl : SigTable}
    {hintsOf : Sym → BlockHints} {M : Module}
    (hM : M.relocCheckRo rc tbl hintsOf = true)
    {fn : Fn} (hfn : fn ∈ M.fns) {sig : RelocSig} (hsig : tbl.lookup fn.name = some sig) :
    FnRelocLockstepRo rc tbl.lookup (M.fnSigLookupOf tbl.lookup) M fn sig := by
  have hfn_chk := List.all_eq_true.mp hM fn hfn
  dsimp only [Fn.relocCheckTblRo] at hfn_chk
  rw [hsig] at hfn_chk
  exact Fn.relocCheckRo_lockstep (Module.relocCheckRo_calleeChecked hM) hfn_chk

/-- Unified `GoodPair` `detOutcomeRo` relocation invariance over `interpFuncRoFull`. -/
theorem Fn.detOutcomeRo_reloc_goodPair {rc : RoRelocCfg} {sigs : SigLookup} {fnSigs : FnSigLookup}
    {M : Module} {fn : Fn} {sig : RelocSig}
    (hlock : FnRelocLockstepRo rc sigs fnSigs M fn sig)
    {ρ₁ ρ₂ : Placement} {ro₁ ro₂ : RoState} {cm₁ cm₂ : RoCodeMap}
    {spLo₁ sp₁ spLo₂ sp₂ : Nat} {allowStk : Bool}
    (hg : GoodPair rc.cfg ρ₁ ρ₂)
    (hro : RoCodeRel rc sigs fnSigs ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂)
    (hstk : allowStk = true →
      StackAllocStepOk rc sigs fnSigs M ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂)
    {fuel : Nat} {args₁ args₂ : Tup Val fn.as} {m₁ m₂ : Mem 64}
    {r₁ : Tup Val fn.rs} {m₁' : Mem 64}
    (hargs : TupValRel rc.cfg ρ₁ ρ₂ sig.argKinds fn.as args₁ args₂)
    (hm : MemRel rc.cfg ρ₁ ρ₂ m₁ m₂)
    (hdisj1 : m₁.inter ro₁.mem = ∅)
    (hdisj2 : m₂.inter ro₂.mem = ∅)
    (hbounds : FnStackBounds M ro₁ cm₁ spLo₁ sp₁ spLo₂ sp₂ fuel fn args₁ m₁ allowStk)
    (h1 : interpFuncRoFull M ro₁ cm₁ fuel fn.body args₁ m₁ sp₁ = .ok r₁ m₁')
    (hne2 : interpFuncRoFull M ro₂ cm₂ fuel fn.body args₂ m₂ sp₂ ≠ .ub)
    (hnof2 : interpFuncRoFull M ro₂ cm₂ fuel fn.body args₂ m₂ sp₂ ≠ .outOfFuel) :
    ∃ r₂ m₂',
      interpFuncRoFull M ro₂ cm₂ fuel fn.body args₂ m₂ sp₂ = .ok r₂ m₂' ∧
      detOutcomeRo M ro₁ cm₁ fn args₁ m₁ sp₁ = (r₁, m₁') ∧
      detOutcomeRo M ro₂ cm₂ fn args₂ m₂ sp₂ = (r₂, m₂') ∧
      TupValRel rc.cfg ρ₁ ρ₂ sig.retKinds fn.rs r₁ r₂ ∧
      MemRel rc.cfg ρ₁ ρ₂ m₁' m₂' ∧
      m₁'.inter ro₁.mem = ∅ ∧ m₂'.inter ro₂.mem = ∅ := by
  obtain ⟨r₂, m₂', h2, hr, hm', hd1, hd2⟩ :=
    hlock ρ₁ ρ₂ ro₁ ro₂ cm₁ cm₂ spLo₁ sp₁ spLo₂ sp₂ allowStk hg hro hstk fuel args₁ args₂ m₁ m₂
      r₁ m₁' hargs hm hdisj1 hdisj2 hbounds h1 hne2 hnof2
  exact ⟨r₂, m₂', h2,
    detOutcomeRo_eq_of_interpFuncRoFull h1,
    detOutcomeRo_eq_of_interpFuncRoFull h2, hr, hm', hd1, hd2⟩

end

end LeanQbe.T
