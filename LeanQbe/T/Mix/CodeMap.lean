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

* `CodeSeg`, `CodeSeg.Disjoint`, `RoCodeMap`, `RoCodeMap.Sub`, `RoCodeMap.entryAddr?`,
  `RoCodeMap.roState`: pairwise-disjoint 4 KiB-aligned immutable executable+`.rodata` segments
  with monotone `RoCodeMap.cons` symbol and `.rodata` extension (`entryAddr?_cons_mono`,
  `roState_cons_extends`, `roState_extends_ext`, `roState_mem_of_seg`).
* `stepMultiBRoCore`: arch-free multi-segment NX-gated step (`stepMultiBRoCore_singleton`,
  `stepMultiBRoCore_nx_fault`, `stepMultiBRoCore_done_of_ra_outside`,
  `multiBRo_eventually_sound_at_ra`).
* `eventually_multiBRo_mono`: Harvard monotonicity theorem (`<= std3`): any safe terminating trace
  in `C₁` targeting `ra` outside `C₂` executes identically in every extension `C₂ ⊇ C₁`.
* `WxStep` & `WxSteps`: separation-logic `W^X` publish transition (`WxStep.cpu` + `WxStep.sealRX`)
  at a reserved `sealPc` outside every sealed segment (`RaOutsideImage base img.text.size sealPc`,
  `WxStep.sealPc_outside`), atomically consuming writable `bytes base img.text` against a concrete
  residual heap `Eq m_rest`, removing executable `[0, rodataOff)` from writable `dmem'`
  (`WxStep.wx_code_removed`) while preserving `m_rest` verbatim (`WxStep.sealRX_frame_eq`),
  enforcing `.rodata` immutability across `WxStep.cpu` (`WxStep.roPreserved`,
  `WxSteps.roPreserved`), and sealing `newSeg` into `C' ⊇ C` (`WxStep.codeMap_sub`,
  `WxStep.nx_fault`, `WxSteps.roState_extends`, `WxSteps.entryAddr?_mono`).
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
64-bit virtual entry address, preserving prior segments' bindings when newer segments are
prepended via `RoCodeMap.cons`. -/
@[expose] public def RoCodeMap.entryAddr? (C : RoCodeMap) (sym : Sym) : Option (BitVec 64) :=
  C.segs.foldr (fun seg acc => acc.or (seg.entryAddr? sym)) none

public theorem RoCodeMap.entryAddr?_empty (sym : Sym) :
    RoCodeMap.empty.entryAddr? sym = none := rfl

public theorem RoCodeMap.entryAddr?_singleton (seg : CodeSeg) (sym : Sym) :
    (RoCodeMap.singleton seg).entryAddr? sym = seg.entryAddr? sym := by
  simp [RoCodeMap.entryAddr?, RoCodeMap.singleton]

/-- Monotonicity of `RoCodeMap.entryAddr?` under `RoCodeMap.cons`: prepending a fresh segment
never shadows or hijacks an existing symbol resolution. -/
public theorem RoCodeMap.entryAddr?_cons_mono (seg : CodeSeg) (C : RoCodeMap)
    (hdisj : ∀ s ∈ C.segs, seg.Disjoint s) {sym : Sym} {p : BitVec 64}
    (h : C.entryAddr? sym = some p) :
    (C.cons seg hdisj).entryAddr? sym = some p := by
  unfold RoCodeMap.entryAddr? at h ⊢
  simp [RoCodeMap.cons, h]

public theorem RoCodeMap.entryAddr?_cons_of_none (seg : CodeSeg) (C : RoCodeMap)
    (hdisj : ∀ s ∈ C.segs, seg.Disjoint s) {sym : Sym}
    (h : C.entryAddr? sym = none) :
    (C.cons seg hdisj).entryAddr? sym = seg.entryAddr? sym := by
  unfold RoCodeMap.entryAddr? at h ⊢
  simp [RoCodeMap.cons, h]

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

/-- Combined immutable SLRO state of all sealed segments in `C` plus external `RoBuf`s `roExt`.
Folds right-to-left (oldest segment first) with prior-preserving union (`r.mem.union acc.mem`),
so `RoCodeMap.cons` monotonically extends `roState` and never overwrites `roExt.mem`. -/
@[expose] public def RoCodeMap.roState (C : RoCodeMap) (roExt : RoState) : RoState :=
  C.segs.foldr (fun seg acc =>
    let r := seg.img.roStateAt seg.base
    { addr := fun sym => (acc.addr sym).or (r.addr sym)
      mem := r.mem.union acc.mem }) roExt

private theorem CodeSeg.roMemAt_mem_bounds {seg : CodeSeg} {k : BitVec 64}
    (hmem : k ∈ seg.img.roMemAt seg.base) :
    seg.base.toUInt64.toNat + seg.img.rodataOff ≤ k.toNat ∧
    k.toNat < seg.base.toUInt64.toNat + seg.img.text.size := by
  unfold RoCodeImage.roMemAt RoCodeImage.rodataList RoCodeImage.rodataBytes at hmem
  rw [mem_At_iff] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  have hlen : (seg.img.text.extract seg.img.rodataOff seg.img.text.size).data.toList.length =
      seg.img.text.size - seg.img.rodataOff := by
    change (seg.img.text.extract seg.img.rodataOff seg.img.text.size).size =
      seg.img.text.size - seg.img.rodataOff
    rw [ByteArray.size_extract]
    omega
  rw [hlen] at hi
  have hro := seg.valid.ro_le_size
  have hnw := seg.noWrap
  have hb : seg.base.toBitVec.toNat = seg.base.toUInt64.toNat := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Disjoint code segments have disjoint `.rodata` memory footprints. -/
public theorem CodeSeg.roMemAt_disjoint {s₁ s₂ : CodeSeg} (h : s₁.Disjoint s₂) :
    (s₁.img.roMemAt s₁.base).inter (s₂.img.roMemAt s₂.base) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  have h1 := CodeSeg.roMemAt_mem_bounds hk.1
  have h2 := CodeSeg.roMemAt_mem_bounds hk.2
  rcases h with hd | hd <;> omega

/-- Monotonicity of `RoCodeMap.roState` under `RoCodeMap.cons`: every existing `.rodata` symbol
binding and byte in `C.roState roExt` is preserved verbatim in `(C.cons seg hdisj).roState roExt`
(directly feeding `Func.wpRo_mono_ro`). -/
public theorem RoCodeMap.roState_cons_extends (seg : CodeSeg) (C : RoCodeMap)
    (hdisj : ∀ s ∈ C.segs, seg.Disjoint s) (roExt : RoState) :
    (C.roState roExt).Extends ((C.cons seg hdisj).roState roExt) := by
  refine ⟨fun sym p h => ?_, fun k b h => ?_⟩
  · change ((C.roState roExt).addr sym).or ((seg.img.roStateAt seg.base).addr sym) = some p
    rw [h]; rfl
  · change ((seg.img.roStateAt seg.base).mem.union (C.roState roExt).mem)[k]? = some b
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, h]; rfl

private theorem roState_foldr_extends_ext (roExt : RoState) :
    ∀ segs : List CodeSeg, roExt.Extends (segs.foldr (fun seg acc =>
      let r := seg.img.roStateAt seg.base
      { addr := fun sym => (acc.addr sym).or (r.addr sym)
        mem := r.mem.union acc.mem }) roExt)
  | [] => ⟨fun _ _ h => h, fun _ _ h => h⟩
  | seg :: rest => by
    have ih := roState_foldr_extends_ext roExt rest
    refine ⟨fun sym p h => ?_, fun k b h => ?_⟩
    · rw [List.foldr_cons]; dsimp only
      rw [ih.addr_mono sym p h]; rfl
    · rw [List.foldr_cons]; dsimp only
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ih.mem_mono k b h]; rfl

/-- `RoCodeMap.roState` never overwrites external `roExt` bindings or memory bytes. -/
public theorem RoCodeMap.roState_extends_ext (C : RoCodeMap) (roExt : RoState) :
    roExt.Extends (C.roState roExt) :=
  roState_foldr_extends_ext roExt C.segs

private theorem roState_foldr_mem_none {roExt : RoState} {k : BitVec 64}
    (hExt : roExt.mem[k]? = none) :
    ∀ {segs : List CodeSeg}, (∀ s ∈ segs, k ∉ s.img.roMemAt s.base) →
      (segs.foldr (fun seg acc =>
        let r := seg.img.roStateAt seg.base
        { addr := fun sym => (acc.addr sym).or (r.addr sym)
          mem := r.mem.union acc.mem }) roExt).mem[k]? = none
  | [], _ => hExt
  | s :: rest, hnot => by
    have hs : (s.img.roMemAt s.base)[k]? = none :=
      ExtHashMap.getElem?_eq_none (hnot s List.mem_cons_self)
    have hr := roState_foldr_mem_none hExt (fun t ht => hnot t (List.mem_cons_of_mem s ht))
    rw [List.foldr_cons]
    change ((s.img.roMemAt s.base).union _)[k]? = none
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hr, hs]
    rfl

private theorem roState_foldr_mem_of_seg {roExt : RoState} :
    ∀ {segs : List CodeSeg}, segs.Pairwise CodeSeg.Disjoint →
      ∀ {seg : CodeSeg}, seg ∈ segs → (seg.img.roMemAt seg.base).inter roExt.mem = ∅ →
      ∀ (k : BitVec 64) (b : UInt8), (seg.img.roMemAt seg.base)[k]? = some b →
        (segs.foldr (fun s acc =>
          let r := s.img.roStateAt s.base
          { addr := fun sym => (acc.addr sym).or (r.addr sym)
            mem := r.mem.union acc.mem }) roExt).mem[k]? = some b
  | [], _, _, hmem, _, _, _, _ => nomatch hmem
  | s :: rest, hpw, seg, hmem, hdisjExt, k, b, hk => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rw [List.foldr_cons]
    change ((s.img.roMemAt s.base).union _)[k]? = some b
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hkMem : k ∈ seg.img.roMemAt seg.base :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hk])
      have hNotExt : k ∉ roExt.mem := fun hE =>
        (ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisjExt k)
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkMem, hE⟩)
      have hNone := roState_foldr_mem_none (ExtHashMap.getElem?_eq_none hNotExt)
        (segs := rest) fun t ht hkt =>
          (ExtHashMap.eq_empty_iff_forall_not_mem.mp (CodeSeg.roMemAt_disjoint (hhead t ht)) k)
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hkMem, hkt⟩)
      rw [hNone, hk]; rfl
    · rw [roState_foldr_mem_of_seg htail hrest hdisjExt k b hk]; rfl

/-- Any sealed segment `seg ∈ C.segs` whose `.rodata` is disjoint from `roExt.mem` retains every
`.rodata` byte intact in `(C.roState roExt).mem`. -/
public theorem RoCodeMap.roState_mem_of_seg {C : RoCodeMap} {roExt : RoState} {seg : CodeSeg}
    (hmem : seg ∈ C.segs) (hdisjExt : (seg.img.roMemAt seg.base).inter roExt.mem = ∅)
    {k : BitVec 64} {b : UInt8} (hk : (seg.img.roMemAt seg.base)[k]? = some b) :
    (C.roState roExt).mem[k]? = some b :=
  roState_foldr_mem_of_seg C.disjoint hmem hdisjExt k b hk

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
Extends `stepMultiBRoCore` at a single reserved stub address `sealPc` (strictly outside every
sealed segment via `RaOutsideImage base img.text.size sealPc`):
* `WxStep.cpu`: executes one `stepMultiBRoCore` transition while enforcing read-only `.rodata`
  preservation on every sealed segment `s ∈ C.segs` (`(dmemOf st'.data)[k]? = (dmemOf st.data)[k]?`
  for all `k ∈ s.img.roMemAt s.base`).
* `WxStep.sealRX`: atomically consumes writable `bytes base img.text` separated from a concrete
  residual heap `Eq m_rest`, validates `img` (`RoImageOk` + 4 KiB alignment + non-wrap + `sealPc`
  exclusion + disjointness from `C`), removes the executable prefix `[0, rodataOff)` from writable
  `dmem'` (`WxStep.wx_code_removed`), preserves `m_rest` verbatim (`WxStep.sealRX_frame_eq`),
  retains `.rodata` (`Eq (img.roMemAt base)`), and seals `newSeg` into `C' ⊇ C`. -/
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
      (∀ s ∈ C.segs, ∀ (k : BitVec 64) (b : UInt8), (s.img.roMemAt s.base)[k]? = some b →
        (dmemOf st'.data)[k]? = (dmemOf st.data)[k]?) →
      WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C, st')
  | sealRX {C st base img ra dataRet m_rest dmem'} :
      st.pc = sealPc →
      parseSealArgs st.data = some (base, img, ra, dataRet) →
      (hAlign : base.toUInt64.toNat % 4096 = 0) →
      (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64) →
      (hSealOut : RaOutsideImage base img.text.size sealPc) →
      (hValid : RoImageOk img (img.entries.map Prod.fst)) →
      (hDisj : ∀ s ∈ C.segs, CodeSeg.Disjoint ⟨base, img, hAlign, hNoWrap, hValid⟩ s) →
      (dmemOf st.data =⋆ bytes base.toBitVec img.text.data.toList ⋆ Eq m_rest) →
      (dmem' =⋆ Eq (img.roMemAt base) ⋆ Eq m_rest) →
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
  | cpu _ _ _ => exact RoCodeMap.Sub.refl C
  | sealRX _ _ _ _ _ _ hDisj _ _ => exact RoCodeMap.sub_cons _ C hDisj

/-- Every single `WxStep` preserves resolved code entry addresses (`RoCodeMap.entryAddr?`). -/
public theorem WxStep.entryAddr?_mono {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    (h : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st'))
    {sym : Sym} {p : BitVec 64} (he : C.entryAddr? sym = some p) :
    C'.entryAddr? sym = some p := by
  cases h with
  | cpu _ _ _ => exact he
  | sealRX _ _ _ _ _ _ hDisj _ _ => exact RoCodeMap.entryAddr?_cons_mono _ C hDisj he

/-- Every single `WxStep` monotonically extends the combined SLRO `RoCodeMap.roState`. -/
public theorem WxStep.roState_extends {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    (h : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st'))
    (roExt : RoState) :
    (C.roState roExt).Extends (C'.roState roExt) := by
  cases h with
  | cpu _ _ _ => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | sealRX _ _ _ _ _ _ hDisj _ _ => exact RoCodeMap.roState_cons_extends _ C hDisj roExt

/-- `WxStep` preserves the invariant that `sealPc` lies outside every sealed segment. -/
public theorem WxStep.sealPc_outside {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    (h : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st'))
    (hOut : ∀ s ∈ C.segs, RaOutsideImage s.base s.img.text.size sealPc) :
    ∀ s ∈ C'.segs, RaOutsideImage s.base s.img.text.size sealPc := by
  cases h with
  | cpu _ _ _ => exact hOut
  | sealRX _ _ _ _ hSealOut _ _ _ _ =>
    intro s hs
    simp only [RoCodeMap.cons, List.mem_cons] at hs
    rcases hs with rfl | hsC
    · exact hSealOut
    · exact hOut s hsC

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

public theorem WxSteps.entryAddr?_mono {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {p₁ p₂ : RoCodeMap × Kraken.MachineState Data}
    (h : WxSteps execCode nxMsg dmemOf setDmem sealPc parseSealArgs p₁ p₂)
    {sym : Sym} {addr : BitVec 64} (he : p₁.1.entryAddr? sym = some addr) :
    p₂.1.entryAddr? sym = some addr := by
  induction h with
  | refl _ => exact he
  | step hs _ ih => exact ih (WxStep.entryAddr?_mono hs he)

public theorem WxSteps.roState_extends {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {p₁ p₂ : RoCodeMap × Kraken.MachineState Data}
    (h : WxSteps execCode nxMsg dmemOf setDmem sealPc parseSealArgs p₁ p₂) (roExt : RoState) :
    (p₁.1.roState roExt).Extends (p₂.1.roState roExt) := by
  induction h with
  | refl _ => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | step hs _ ih =>
    have h1 := WxStep.roState_extends hs roExt
    exact ⟨fun sym p he => ih.addr_mono sym p (h1.addr_mono sym p he),
      fun k b hb => ih.mem_mono k b (h1.mem_mono k b hb)⟩

public theorem WxSteps.sealPc_outside {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {p₁ p₂ : RoCodeMap × Kraken.MachineState Data}
    (h : WxSteps execCode nxMsg dmemOf setDmem sealPc parseSealArgs p₁ p₂)
    (hOut : ∀ s ∈ p₁.1.segs, RaOutsideImage s.base s.img.text.size sealPc) :
    ∀ s ∈ p₂.1.segs, RaOutsideImage s.base s.img.text.size sealPc := by
  induction h with
  | refl _ => exact hOut
  | step hs _ ih => exact ih (WxStep.sealPc_outside hs hOut)

/-- Every byte address in the executable prefix `[base, base + img.rodataOff)` is strictly absent
from `img.roMemAt base`. -/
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

private theorem textAt_mem_bounds {base : Int64} {img : RoCodeImage}
    (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64) {k : BitVec 64}
    (hmem : k ∈ img.text.data.toList.At base.toBitVec) :
    base.toUInt64.toNat ≤ k.toNat ∧ k.toNat < base.toUInt64.toNat + img.text.size := by
  rw [mem_At_iff] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  have hlen : img.text.data.toList.length = img.text.size := Array.length_toList
  rw [hlen] at hi
  have hb : base.toBitVec.toNat = base.toUInt64.toNat := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Concrete `sealRX` W^X code-removal lemma: when `dmem =⋆ bytes base img.text ⋆ Eq m_rest` and
`dmem' =⋆ Eq (img.roMemAt base) ⋆ Eq m_rest`, every byte address `base + off` with
`off < img.rodataOff` is strictly absent from the entire post-seal writable heap `dmem'`. -/
public theorem sealRX_wx_code_removed {img : RoCodeImage} {base : Int64}
    {dmem m_rest dmem' : Mem 64}
    (hNoWrap : base.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hRoLe : img.rodataOff ≤ img.text.size)
    (hPre : dmem =⋆ bytes base.toBitVec img.text.data.toList ⋆ Eq m_rest)
    (hPost : dmem' =⋆ Eq (img.roMemAt base) ⋆ Eq m_rest)
    {off : Nat} (hoff : off < img.rodataOff) :
    (base.toBitVec + BitVec.ofNat 64 off) ∉ dmem' := by
  obtain ⟨_, _, _, hdisjPre, rfl, rfl⟩ := sep_iff.mp hPre
  obtain ⟨_, _, rfl, _, rfl, rfl⟩ := sep_iff.mp hPost
  intro hmem
  rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hmem
  rcases hmem with hro | hrest
  · exact roMemAt_not_mem_codePrefix hNoWrap hRoLe hoff hro
  · have hlen : img.text.data.toList.length = img.text.size := Array.length_toList
    have hInText : base.toBitVec + BitVec.ofNat 64 off ∈ img.text.data.toList.At base.toBitVec := by
      rw [mem_At_iff]
      exact ⟨off, by omega, rfl⟩
    exact (ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisjPre _)
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hInText, hrest⟩)

/-- **Mathematical W^X Enforcement (`WxStep.wx_code_removed`):** After any `WxStep.sealRX`
transition (with `dmemOf (setDmem d m) = m`), every byte address `base + off` in the executable
prefix `[0, img.rodataOff)` is strictly absent from the post-transition writable heap
`dmemOf st'.data`. -/
public theorem WxStep.wx_code_removed {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    (hdmem : ∀ d m, dmemOf (setDmem d m) = m)
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    {base : Int64} {img : RoCodeImage} {ra : Int64} {dataRet : Data}
    (hstep : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st'))
    (hpc : st.pc = sealPc)
    (hargs : parseSealArgs st.data = some (base, img, ra, dataRet))
    {off : Nat} (hoff : off < img.rodataOff) :
    (base.toBitVec + BitVec.ofNat 64 off) ∉ dmemOf st'.data := by
  cases hstep with
  | cpu hne _ _ => exact absurd hpc hne
  | sealRX _ hargs' _ hNoWrap _ hValid _ hPre hPost =>
    rw [hargs'] at hargs
    cases hargs
    rw [hdmem]
    exact sealRX_wx_code_removed hNoWrap hValid.ro_le_size hPre hPost hoff

/-- **Heap-Frame Integrity (`WxStep.sealRX_frame_eq`):** `WxStep.sealRX` uniquely determines
`dmemOf st'.data` and preserves every byte outside `[base, base + img.text.size)` verbatim
(ruling out arbitrary heap forgery). -/
public theorem WxStep.sealRX_frame_eq {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    (hdmem : ∀ d m, dmemOf (setDmem d m) = m)
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    {base : Int64} {img : RoCodeImage} {ra : Int64} {dataRet : Data}
    (hstep : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st'))
    (hpc : st.pc = sealPc)
    (hargs : parseSealArgs st.data = some (base, img, ra, dataRet))
    {k : BitVec 64} (hkOut : k ∉ img.text.data.toList.At base.toBitVec) :
    (dmemOf st'.data)[k]? = (dmemOf st.data)[k]? := by
  cases hstep with
  | cpu hne _ _ => exact absurd hpc hne
  | sealRX _ hargs' _ hNoWrap _ hValid _ hPre hPost =>
    rw [hargs'] at hargs
    cases hargs
    rw [hdmem]
    obtain ⟨_, m_rest, hpreEq, _, rfl, rfl⟩ := sep_iff.mp hPre
    obtain ⟨_, _, rfl, _, rfl, rfl⟩ := sep_iff.mp hPost
    have hkNotRo : k ∉ img.roMemAt base := by
      intro hro
      have hb := CodeSeg.roMemAt_mem_bounds (seg := ⟨base, img, ‹_›, hNoWrap, hValid⟩) hro
      dsimp only at hb
      have hlen : img.text.data.toList.length = img.text.size := Array.length_toList
      have hbase : base.toBitVec.toNat = base.toUInt64.toNat := rfl
      refine hkOut ?_
      rw [mem_At_iff]
      refine ⟨k.toNat - base.toUInt64.toNat, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [← hpreEq]
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union,
      ExtHashMap.getElem?_eq_none hkNotRo, ExtHashMap.getElem?_eq_none hkOut]

/-- Read-only `.rodata` data-memory invariant: every sealed segment `s ∈ C.segs` has its
immutable `.rodata` bytes intact in `dmemOf d`. -/
@[expose] public def WxRoPreserved {Data : Type} (dmemOf : Data → Mem 64)
    (C : RoCodeMap) (d : Data) : Prop :=
  ∀ s ∈ C.segs, ∀ (k : BitVec 64) (b : UInt8),
    (s.img.roMemAt s.base)[k]? = some b → (dmemOf d)[k]? = some b

/-- Single-step `.rodata` immutability preservation across both `WxStep.cpu` and `WxStep.sealRX`. -/
public theorem WxStep.roPreserved {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    (hdmem : ∀ d m, dmemOf (setDmem d m) = m)
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data}
    (hstep : WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st'))
    (hinv : WxRoPreserved dmemOf C st.data) :
    WxRoPreserved dmemOf C' st'.data := by
  cases hstep with
  | cpu _ _ hro =>
    intro s hs k b hk
    rw [hro s hs k b hk]
    exact hinv s hs k b hk
  | sealRX _ _ hAlign hNoWrap _ hValid hDisj hPre hPost =>
    intro s hs k b hk
    rw [hdmem]
    obtain ⟨_, m_rest, hpreEq, _, rfl, rfl⟩ := sep_iff.mp hPre
    obtain ⟨_, _, rfl, hdPost, rfl, rfl⟩ := sep_iff.mp hPost
    simp only [RoCodeMap.cons, List.mem_cons] at hs
    rcases hs with rfl | hsC
    · rw [union_comm_of_disjoint _ _ hdPost, ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]
      rfl
    · have hsegDisj := hDisj s hsC
      dsimp only [CodeSeg.Disjoint] at hsegDisj
      have hkMem : k ∈ s.img.roMemAt s.base :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hk])
      have hkNotText : k ∉ _ := fun htxt => by
        have h1 := textAt_mem_bounds hNoWrap htxt
        have h2 := CodeSeg.roMemAt_mem_bounds hkMem
        rcases hsegDisj with hd | hd <;> omega
      have hPrev : (dmemOf st.data)[k]? = some b := hinv s hsC k b hk
      rw [← hpreEq, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hkNotText] at hPrev
      simp only [Option.or_none] at hPrev
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hPrev]
      rfl

/-- Multi-step `.rodata` immutability invariant across arbitrary interleaved `WxSteps`. -/
public theorem WxSteps.roPreserved {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    (hdmem : ∀ d m, dmemOf (setDmem d m) = m)
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {p₁ p₂ : RoCodeMap × Kraken.MachineState Data}
    (hsteps : WxSteps execCode nxMsg dmemOf setDmem sealPc parseSealArgs p₁ p₂)
    (hinv : WxRoPreserved dmemOf p₁.1 p₁.2.data) :
    WxRoPreserved dmemOf p₂.1 p₂.2.data := by
  induction hsteps with
  | refl _ => exact hinv
  | step hs _ ih => exact ih (WxStep.roPreserved hdmem hs hinv)

/-- **`WxStep` NX Enforcement (`WxStep.nx_fault`):** No `WxStep` transition is possible from a
non-executable `.rodata` PC `[seg.base + seg.img.codeSize, seg.base + seg.img.text.size)` of any
segment `seg ∈ C.segs` (outside `sealPc`). -/
public theorem WxStep.nx_fault {Data : Type} {addrW : Nat}
    {execCode : RoCodeImage → Int64 → Kraken.MachineState Data →
      (Kraken.MachineState Data → Kraken.Effects Data addrW) → Kraken.Effects Data addrW}
    {nxMsg : Nat → String} {dmemOf : Data → Mem 64} {setDmem : Data → Mem 64 → Data}
    {sealPc : Int64} {parseSealArgs : Data → Option (Int64 × RoCodeImage × Int64 × Data)}
    {C C' : RoCodeMap} {st st' : Kraken.MachineState Data} {seg : CodeSeg}
    (hmem : seg ∈ C.segs) (hSealOut : RaOutsideImage seg.base seg.img.text.size sealPc)
    (hge : seg.base.toUInt64.toNat + seg.img.codeSize ≤ st.pc.toUInt64.toNat)
    (hlt : st.pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.text.size) :
    ¬ WxStep execCode nxMsg dmemOf setDmem sealPc parseSealArgs (C, st) (C', st') := by
  intro hstep
  cases hstep with
  | cpu _ hreach _ =>
    have hin : seg.inRange st.pc = true :=
      CodeSeg.inRange_eq_true_iff.mpr ⟨by omega, hlt⟩
    unfold stepMultiBRoCore at hreach
    rw [C.find?_eq_some_of_mem hmem hin] at hreach
    unfold stepBRoCore at hreach
    have hnot : ¬ (seg.base.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
        st.pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.codeSize) := by omega
    have hnx : seg.base.toUInt64.toNat + seg.img.codeSize ≤ st.pc.toUInt64.toNat ∧
        st.pc.toUInt64.toNat < seg.base.toUInt64.toNat + seg.img.text.size := ⟨hge, hlt⟩
    simp [hnot, hnx, effectsReach] at hreach
  | sealRX hpc _ _ _ _ _ _ _ _ =>
    rw [hpc] at hge hlt
    rcases hSealOut with hlo | hhi <;> omega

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
