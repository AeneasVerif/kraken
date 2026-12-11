/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAlloc
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.ProgClosed
import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# WF, Closure, Context, and Descriptor Bridges for Slot Allocation

Helper lemmas for `LeanQbe.T.FastInterp.SlotAllocLemmas` (`<= std3`, zero `sorry`):
* `SlotAllocCtx`, `slotAlloc_wf`, and `slotAlloc_closed`.
* Descriptor-level slot/target remapping bridges (`saDescrRemap`, `saDescrRemapTgt`,
  `saDescrCheckSuccMap`, `sa_isCopyInstr_spec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Validator Extraction, `SlotAllocCtx`, `wf`, and `closed` -/

/-- Deterministic color map chosen for `fn` inside `buildAllSlotFns`. -/
@[expose] public def chosenCmap (P : Prog) (fn : FnInfo) : Array (Array Slot) :=
  let slice := extractSlice P.code fn
  match chooseSlotFn P.fns fn slice (computeLiveHints P.fns fn slice) with
  | some (out, _) => out.cmap
  | none => #[]

/-- Per-function validated invariants carried by each `FnSlotBuild`. -/
public structure SlotBuildOk (P : Prog) (b : FnSlotBuild) : Prop where
  live_ok : checkFnLive P.fns b.fn (extractSlice P.code b.fn)
    (computeLiveHints P.fns b.fn (extractSlice P.code b.fn)) = true
  alloc_ok : checkFnSlotAlloc P.fns b.fn b.newNumSlots (extractSlice P.code b.fn)
    (computeLiveHints P.fns b.fn (extractSlice P.code b.fn))
    (chosenCmap P b.fn) b.pre b.pcMap = true

private theorem chooseSlotFn_ok {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {out : AllocOut} {chg : Bool}
    (h : chooseSlotFn fns fn slice liveIn = some (out, chg)) :
    checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap = true := by
  unfold chooseSlotFn at h; dsimp only at h
  cases ha : allocFn fns fn slice liveIn <;> rw [ha] at h <;> dsimp only at h <;> split at h
  · next hchk => cases h; exact hchk
  · cases h
  · next hchk => cases h; exact hchk
  · split at h
    · next hchkId => cases h; exact hchkId
    · cases h

private theorem buildAllSlotFns_aux (P : Prog) (i : Nat) (acc : Array FnSlotBuild)
    (tot : Nat) (anyChg : Bool) (builds : Array FnSlotBuild) (totOut : Nat)
    (hi_le : i ≤ P.fns.size) (hacc_sz : acc.size = i)
    (hacc_ok : ∀ (k : Nat) (hk : k < i),
      let b := acc[k]'(hacc_sz ▸ hk)
      b.fn = P.fns[k]'(Nat.lt_of_lt_of_le hk hi_le) ∧ SlotBuildOk P b)
    (htot : tot = acc.foldl (fun s b => s + b.pre.size) 0)
    (hres : buildAllSlotFns P i acc tot anyChg = some (builds, totOut)) :
    ∃ (hbsz : builds.size = P.fns.size), totOut < 2 ^ 32 ∧
      totOut = builds.foldl (fun s b => s + b.pre.size) 0 ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let b := builds[k]'(hbsz ▸ hk)
        b.fn = P.fns[k] ∧ SlotBuildOk P b) := by
  unfold buildAllSlotFns at hres
  split at hres
  · next hi =>
    dsimp only at hres; split at hres
    · cases hres
    · next hlive =>
      have hlive' : checkFnLive P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) = true := by
        simpa using hlive
      cases hch : chooseSlotFn P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
      | none => rw [hch] at hres; cases hres
      | some pair =>
        rcases pair with ⟨out, chg⟩; rw [hch] at hres; dsimp only at hres
        have hcm : chosenCmap P P.fns[i] = out.cmap := by simp [chosenCmap, hch]
        let nb : FnSlotBuild := ⟨P.fns[i], out.newNumSlots, out.pre, out.pcMap⟩
        refine buildAllSlotFns_aux P (i + 1) (acc.push nb) (tot + nb.pre.size) (anyChg || chg)
          builds totOut (by omega) (by simp [hacc_sz]) ?_ (by rw [Array.foldl_push, htot]) hres
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · simpa [Array.getElem_push_lt (by omega : k < acc.size)] using hacc_ok k hlt
        · subst k
          have hget : (acc.push nb)[i]'(by simp [hacc_sz]) = nb := by
            simpa [hacc_sz] using (Array.getElem_push_eq (xs := acc) (x := nb))
          rw [hget]; exact ⟨rfl, ⟨hlive', by simpa [nb, hcm] using chooseSlotFn_ok hch⟩⟩
  · next hge =>
    have hi_eq : i = P.fns.size := by omega
    split at hres
    · next hcond =>
      rcases hres with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by omega, hcond.2, htot, fun k hk => by simpa [hi_eq] using hacc_ok k (by omega)⟩
    · cases hres
  termination_by P.fns.size - i

private theorem buildAllSlotFns_inv {P : Prog} {builds : Array FnSlotBuild} {tot : Nat}
    (h : buildAllSlotFns P 0 #[] 0 false = some (builds, tot)) :
    ∃ (hbsz : builds.size = P.fns.size), tot < 2 ^ 32 ∧
      tot = builds.foldl (fun s b => s + b.pre.size) 0 ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let b := builds[k]'(hbsz ▸ hk)
        b.fn = P.fns[k] ∧ SlotBuildOk P b) :=
  buildAllSlotFns_aux P 0 #[] 0 false builds tot (Nat.zero_le _) rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) rfl h

@[expose] public def prefixSlotSize (builds : Array FnSlotBuild) (idx : Nat) : Nat :=
  (builds.extract 0 idx).foldl (fun s b => s + b.pre.size) 0

private theorem prefixSlotSize_succ {builds : Array FnSlotBuild} {i : Nat} (hi : i < builds.size) :
    prefixSlotSize builds (i + 1) = prefixSlotSize builds i + builds[i].pre.size := by
  unfold prefixSlotSize
  have hex : builds.extract 0 (i + 1) = (builds.extract 0 i).push builds[i] := by
    apply Array.ext
    · simp [Nat.min_eq_left (by omega : i + 1 ≤ builds.size)]
    · intro j hj1 _
      simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_push]
      split
      · rfl
      · next hge =>
        simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (Nat.le_of_lt hi)] at hge
        simp only [Array.size_extract, Nat.sub_zero,
          Nat.min_eq_left (by omega : i + 1 ≤ builds.size)] at hj1
        have : j = i := by omega
        subst this; rfl
  rw [hex, Array.foldl_push]

private theorem prefixSlotSize_mono (builds : Array FnSlotBuild) : ∀ a b,
    a ≤ b → b ≤ builds.size → prefixSlotSize builds a ≤ prefixSlotSize builds b := by
  intro a b hab hb
  induction hd : b - a generalizing b with
  | zero =>
    have hba : b = a := by omega
    subst hba; exact Nat.le_refl _
  | succ _ ih =>
    have h1 := ih (b - 1) (by omega) (by omega) (by omega)
    have h2 := prefixSlotSize_succ (builds := builds) (i := b - 1) (by omega)
    rw [show b - 1 + 1 = b by omega] at h2; omega

private theorem prefixSlotSize_add_le {builds : Array FnSlotBuild} {k : Nat}
    (hk : k < builds.size) :
    prefixSlotSize builds k + builds[k].pre.size ≤ prefixSlotSize builds builds.size := by
  rw [← prefixSlotSize_succ hk]; exact prefixSlotSize_mono builds (k + 1) builds.size hk (by omega)

private theorem emitAllSlotFns_fns_size (fnNames : Array String) (builds : Array FnSlotBuild)
    (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32))
    (hi_le : i ≤ builds.size) (hfns_sz : fnsAcc.size = i) :
    (emitAllSlotFns fnNames builds i newEntry codeAcc fnsAcc callTables).fns.size =
      builds.size := by
  unfold emitAllSlotFns; split
  · next hi =>
    exact emitAllSlotFns_fns_size fnNames builds (i + 1) _ _ _ callTables hi (by simp [hfns_sz])
  · next hge => dsimp only; omega
  termination_by builds.size - i

private theorem emitAllSlotFns_aux (fnNames : Array String) (builds : Array FnSlotBuild)
    (htot : prefixSlotSize builds builds.size < 2 ^ 32)
    (i : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32))
    (hi_le : i ≤ builds.size) (hcode_sz : codeAcc.size = prefixSlotSize builds i)
    (hfns_sz : fnsAcc.size = i)
    (hprev : ∀ (k : Nat) (hk : k < i),
      let b := builds[k]'(Nat.lt_of_lt_of_le hk hi_le)
      let fn' := fnsAcc[k]'(hfns_sz ▸ hk)
      fn'.entry.toNat = prefixSlotSize builds k ∧ fn'.codeLen.toNat = b.pre.size ∧
      fn'.arity = b.fn.arity ∧ fn'.retCount = b.fn.retCount ∧ fn'.numSlots = b.newNumSlots ∧
      ∀ (j : Nat) (hj : j < b.pre.size),
        codeAcc[prefixSlotSize builds k + j]? =
          some (remapInstr b.pcMap b.fn.entry.toNat (prefixSlotSize builds k) (b.pre[j]'hj))) :
    let P' := emitAllSlotFns fnNames builds i (prefixSlotSize builds i) codeAcc fnsAcc callTables
    P'.fnNames = fnNames ∧ P'.fns.size = builds.size ∧
    P'.code.size = prefixSlotSize builds builds.size ∧
    ∀ (k : Nat) (hk : k < builds.size),
      let b := builds[k]'hk
      let fn' := P'.fns[k]'(by
        rw [emitAllSlotFns_fns_size fnNames builds i _ codeAcc fnsAcc callTables hi_le hfns_sz]
        exact hk)
      fn'.entry.toNat = prefixSlotSize builds k ∧ fn'.codeLen.toNat = b.pre.size ∧
      fn'.arity = b.fn.arity ∧ fn'.retCount = b.fn.retCount ∧ fn'.numSlots = b.newNumSlots ∧
      ∀ (j : Nat) (hj : j < b.pre.size),
        P'.code[prefixSlotSize builds k + j]? =
          some (remapInstr b.pcMap b.fn.entry.toNat (prefixSlotSize builds k) (b.pre[j]'hj)) := by
  dsimp only
  by_cases hi : i < builds.size
  · have hstep :
        emitAllSlotFns fnNames builds i (prefixSlotSize builds i) codeAcc fnsAcc callTables =
        emitAllSlotFns fnNames builds (i + 1) (prefixSlotSize builds (i + 1))
          (codeAcc ++ builds[i].pre.map (remapInstr builds[i].pcMap builds[i].fn.entry.toNat
            (prefixSlotSize builds i)))
          (fnsAcc.push ⟨UInt32.ofNat (prefixSlotSize builds i), UInt32.ofNat builds[i].pre.size,
            builds[i].fn.arity, builds[i].fn.retCount, builds[i].newNumSlots⟩)
          callTables := by
      conv => lhs; unfold emitAllSlotFns
      simp only [hi, ↓reduceDIte, prefixSlotSize_succ hi]
    simp only [hstep]
    let b := builds[i]'hi
    let remapped := b.pre.map (remapInstr b.pcMap b.fn.entry.toNat (prefixSlotSize builds i))
    let fn' : FnInfo := ⟨UInt32.ofNat (prefixSlotSize builds i), UInt32.ofNat b.pre.size,
      b.fn.arity, b.fn.retCount, b.newNumSlots⟩
    have hle_tot : prefixSlotSize builds i + b.pre.size ≤ prefixSlotSize builds builds.size :=
      prefixSlotSize_add_le hi
    have hcode_sz' : (codeAcc ++ remapped).size = prefixSlotSize builds (i + 1) := by
      rw [Array.size_append, hcode_sz, Array.size_map, prefixSlotSize_succ hi]
    refine emitAllSlotFns_aux fnNames builds htot (i + 1) (codeAcc ++ remapped) (fnsAcc.push fn')
      callTables hi hcode_sz' (by simp [hfns_sz]) ?_
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · have hgf : (fnsAcc.push fn')[k]'(by simp [hfns_sz]; omega) = fnsAcc[k]'(by omega) :=
        Array.getElem_push_lt (by omega)
      obtain ⟨he, hcl, ha, hrc, hns, hcode⟩ := hprev k hlt
      refine ⟨by simpa [hgf] using he, by simpa [hgf] using hcl, by simpa [hgf] using ha,
        by simpa [hgf] using hrc, by simpa [hgf] using hns, fun j hj => ?_⟩
      have hle_i : prefixSlotSize builds k + builds[k].pre.size ≤ prefixSlotSize builds i := by
        rw [← prefixSlotSize_succ (Nat.lt_of_lt_of_le hlt hi_le)]
        exact prefixSlotSize_mono builds (k + 1) i hlt hi_le
      rw [Array.getElem?_append_left (by omega)]; exact hcode j hj
    · subst k
      have hgf : (fnsAcc.push fn')[i]'(by simp [hfns_sz]) = fn' := by
        simpa [hfns_sz] using (Array.getElem_push_eq (xs := fnsAcc) (x := fn'))
      have he_lt : prefixSlotSize builds i < 2 ^ 32 := by omega
      have hcl_lt : b.pre.size < 2 ^ 32 := by omega
      dsimp only; rw [hgf]
      refine ⟨by simp [fn', UInt32.toNat_ofNat', Nat.mod_eq_of_lt he_lt],
        by simp [fn', b, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hcl_lt],
        rfl, rfl, rfl, fun j hj => ?_⟩
      have hlt_all : prefixSlotSize builds i + j < (codeAcc ++ remapped).size := by
        rw [Array.size_append]; simp [remapped, hcode_sz]; omega
      rw [Array.getElem?_eq_getElem hlt_all, Array.getElem_append_right (by omega)]
      simp only [show prefixSlotSize builds i + j - codeAcc.size = j by omega, remapped,
        Array.getElem_map]; rfl
  · have hstep :
        emitAllSlotFns fnNames builds i (prefixSlotSize builds i) codeAcc fnsAcc callTables =
        ⟨codeAcc, fnsAcc, fnNames, callTables, #[], 0⟩ := by
      conv => lhs; unfold emitAllSlotFns
      simp only [hi, ↓reduceDIte]
    have hi_eq : i = builds.size := by omega
    subst hi_eq
    refine ⟨by rw [hstep], by rw [hstep]; exact hfns_sz, by rw [hstep]; exact hcode_sz,
      fun k hk => by simp only [hstep]; exact hprev k hk⟩
  termination_by builds.size - i

private theorem emitAllSlotFns_inv {fnNames : Array String} {builds : Array FnSlotBuild}
    {callTables : Array (Array UInt32)}
    {tot : Nat} (htot_eq : tot = builds.foldl (fun s b => s + b.pre.size) 0)
    (htot_lt : tot < 2 ^ 32) :
    let P' := emitAllSlotFns fnNames builds 0 0 #[] #[] callTables
    P'.fnNames = fnNames ∧ P'.fns.size = builds.size ∧ P'.code.size = tot ∧
    ∀ (k : Nat) (hk : k < builds.size),
      let b := builds[k]'hk
      let fn' := P'.fns[k]'(by
        rw [emitAllSlotFns_fns_size fnNames builds 0 0 #[] #[] callTables (Nat.zero_le _) rfl]
        exact hk)
      fn'.entry.toNat = prefixSlotSize builds k ∧ fn'.codeLen.toNat = b.pre.size ∧
      fn'.arity = b.fn.arity ∧ fn'.retCount = b.fn.retCount ∧ fn'.numSlots = b.newNumSlots ∧
      ∀ (j : Nat) (hj : j < b.pre.size),
        P'.code[prefixSlotSize builds k + j]? =
          some (remapInstr b.pcMap b.fn.entry.toNat (prefixSlotSize builds k) (b.pre[j]'hj)) := by
  have hfull : prefixSlotSize builds builds.size = tot := by simp [prefixSlotSize, htot_eq]
  have h0 : prefixSlotSize builds 0 = 0 := by simp [prefixSlotSize]
  have haux := emitAllSlotFns_aux fnNames builds (hfull ▸ htot_lt) 0 #[] #[] callTables
    (Nat.zero_le _) (by simp [h0]) rfl (fun _ hk => absurd hk (Nat.not_lt_zero _))
  rw [h0, hfull] at haux; exact haux

public theorem emitAllSlotFns_callTables (fnNames : Array String) (builds : Array FnSlotBuild)
    (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32)) :
    (emitAllSlotFns fnNames builds i newEntry codeAcc fnsAcc callTables).callTables =
      callTables := by
  unfold emitAllSlotFns; split
  · exact emitAllSlotFns_callTables fnNames builds (i + 1) _ _ _ callTables
  · rfl
  termination_by builds.size - i

public theorem checkFnSlotAlloc_spec {fns : Array FnInfo} {fn : FnInfo} {newNS : UInt16}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {cmap : Array (Array Slot)}
    {pre : Array Instr} {pcMap : Array Nat}
    (h : checkFnSlotAlloc fns fn newNS slice liveIn cmap pre pcMap = true) :
    0 < slice.size ∧ 0 < pre.size ∧ fn.arity.toNat ≤ newNS.toNat ∧
    pcMap.size = slice.size ∧ cmap.size = slice.size ∧ pcMap.getD 0 0 = 0 ∧
    isTerm (pre.getD (pre.size - 1) .trap) = true ∧
    (∀ k, k < slice.size →
      pcMap.getD k 0 < pre.size ∧ (cmap.getD k #[]).size = fn.numSlots.toNat ∧
      ∀ v, v < fn.numSlots.toNat → (liveIn.getD k #[]).getD v false = true →
        ((cmap.getD k #[]).getD v 0).toNat < newNS.toNat) ∧
    (∀ v, v < fn.numSlots.toNat → (liveIn.getD 0 #[]).getD v false = true →
      v < fn.arity.toNat ∧ ((cmap.getD 0 #[]).getD v 0).toNat = v) ∧
    (∀ j, j < pre.size →
      (pre.getD j .trap).wf fns { fn with numSlots := newNS } = true ∧
      ∀ tgt, instrTgt? (pre.getD j .trap) = some tgt →
        fn.entry.toNat ≤ tgt.toNat ∧ tgt.toNat - fn.entry.toNat < slice.size) ∧
    (∀ k, k < slice.size →
      checkSlotInst fns fn { fn with numSlots := newNS } slice pre liveIn cmap pcMap k = true) := by
  unfold checkFnSlotAlloc at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn_pos, hpre_pos⟩, har⟩, hpm_sz⟩, hcm_sz⟩, hpm0⟩, hterm⟩, hk_all⟩,
    h0_all⟩, hj_all⟩, hchk_all⟩
  refine ⟨hn_pos, hpre_pos, har, hpm_sz, hcm_sz, hpm0, hterm, ?_, ?_, ?_,
    (allBelow_iff _ _).mp hchk_all⟩
  · intro k hk
    have h1 := (allBelow_iff _ _).mp hk_all k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    refine ⟨h1.1.1, h1.1.2, fun v hv hl => ?_⟩
    have h2 := (allBelow_iff _ _).mp h1.2 v hv
    simp only [hl, ↓reduceIte, decide_eq_true_eq] at h2; exact h2
  · intro v hv hl
    have h1 := (allBelow_iff _ _).mp h0_all v hv
    simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1; exact h1
  · intro j hj
    have h1 := (allBelow_iff _ _).mp hj_all j hj; simp only [Bool.and_eq_true] at h1
    refine ⟨h1.1, fun tgt htgt => ?_⟩
    have h2 := h1.2; rw [htgt] at h2; simpa [Bool.and_eq_true, decide_eq_true_eq] using h2

public theorem slotAlloc_guard_false {P : Prog}
    (hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false) :
    P.wf = true ∧ P.closed = true ∧ 0 < P.fns.size := by
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne] at hgf
  exact ⟨hgf.1.1, by rw [← progClosed_eq_closed]; exact hgf.1.2, Nat.pos_of_ne_zero hgf.2⟩

/-- Validated context when `slotAlloc P` executes its transformation branch. -/
public structure SlotAllocCtx (P : Prog) where
  builds : Array FnSlotBuild
  tot : Nat
  hwf : P.wf = true
  hclosed : P.closed = true
  hfns_pos : 0 < P.fns.size
  hbuild : buildAllSlotFns P 0 #[] 0 false = some (builds, tot)

namespace SlotAllocCtx

public abbrev P' {P : Prog} (ctx : SlotAllocCtx P) : Prog :=
  Prog.copyStackMeta P (emitAllSlotFns P.fnNames ctx.builds 0 0 #[] #[] P.callTables)
public theorem P'_callTables {P : Prog} (ctx : SlotAllocCtx P) :
    ctx.P'.callTables = P.callTables :=
  emitAllSlotFns_callTables P.fnNames ctx.builds 0 0 #[] #[] P.callTables
public theorem builds_sz {P : Prog} (ctx : SlotAllocCtx P) : ctx.builds.size = P.fns.size :=
  (buildAllSlotFns_inv ctx.hbuild).1
public abbrev b {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size) :
    FnSlotBuild := ctx.builds[idx]'(ctx.builds_sz ▸ hidx)
@[expose] public def slice {P : Prog} (_ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) : Array Instr := extractSlice P.code P.fns[idx]
@[expose] public def liveIn {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) : Array (Array Bool) :=
  computeLiveHints P.fns P.fns[idx] (ctx.slice hidx)
@[expose] public def cmap {P : Prog} (_ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) : Array (Array Slot) := chosenCmap P P.fns[idx]

public theorem P'_fns_sz {P : Prog} (ctx : SlotAllocCtx P) : ctx.P'.fns.size = P.fns.size := by
  have ⟨hbsz, hlt, heq, _⟩ := buildAllSlotFns_inv ctx.hbuild
  have h1 := (emitAllSlotFns_inv (fnNames := P.fnNames) (callTables := P.callTables) heq hlt).2.1
  dsimp only [SlotAllocCtx.P', Prog.copyStackMeta] at h1 ⊢; rw [h1, hbsz]

public abbrev fn' {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size) :
    FnInfo := ctx.P'.fns[idx]'(ctx.P'_fns_sz ▸ hidx)

public theorem P'_fnNames {P : Prog} (ctx : SlotAllocCtx P) : ctx.P'.fnNames = P.fnNames :=
  let ⟨_, hlt, heq, _⟩ := buildAllSlotFns_inv ctx.hbuild
  (emitAllSlotFns_inv (callTables := P.callTables) heq hlt).1

private theorem P'_code_sz {P : Prog} (ctx : SlotAllocCtx P) :
    ctx.P'.code.size = prefixSlotSize ctx.builds ctx.builds.size ∧ ctx.P'.code.size < 2 ^ 32 := by
  have ⟨_, hlt, heq, _⟩ := buildAllSlotFns_inv ctx.hbuild
  have hcs := (emitAllSlotFns_inv (fnNames := P.fnNames) (callTables := P.callTables) heq hlt).2.2.1
  dsimp only [SlotAllocCtx.P', Prog.copyStackMeta] at hcs ⊢; rw [hcs]
  exact ⟨by simp [prefixSlotSize, heq], hlt⟩

public theorem fn'_info {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.fn' hidx).entry.toNat = prefixSlotSize ctx.builds idx ∧
    (ctx.fn' hidx).codeLen.toNat = (ctx.b hidx).pre.size ∧
    (ctx.fn' hidx).arity = P.fns[idx].arity ∧ (ctx.fn' hidx).retCount = P.fns[idx].retCount ∧
    (ctx.fn' hidx).numSlots = (ctx.b hidx).newNumSlots ∧
    (∀ (j : Nat) (hj : j < (ctx.b hidx).pre.size),
      ctx.P'.code[(ctx.fn' hidx).entry.toNat + j]? =
        some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat ((ctx.b hidx).pre[j]'hj))) := by
  have ⟨hbsz, hlt, heq, hbk⟩ := buildAllSlotFns_inv ctx.hbuild
  have hbfn : (ctx.b hidx).fn = P.fns[idx] := (hbk idx hidx).1
  obtain ⟨he, hcl, ha, hrc, hns, hcode⟩ :=
    (emitAllSlotFns_inv (fnNames := P.fnNames) (callTables := P.callTables) heq hlt).2.2.2
      idx (hbsz ▸ hidx)
  refine ⟨he, hcl, ha.trans (congrArg FnInfo.arity hbfn),
    hrc.trans (congrArg FnInfo.retCount hbfn), hns, fun j hj => ?_⟩
  have hc := hcode j hj; rw [hbfn] at hc
  have he' : (ctx.fn' hidx).entry.toNat = prefixSlotSize ctx.builds idx := he
  rw [he']; exact hc

public theorem code_get {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {k : Nat} (hk : k < (ctx.slice hidx).size) :
    P.code[P.fns[idx].entry.toNat + k]? = some ((ctx.slice hidx)[k]'hk) ∧
    ((ctx.slice hidx)[k]'hk).wf P.fns P.fns[idx] = true := by
  have hlt : k < P.fns[idx].codeLen.toNat := by simpa [slice, extractSlice_size] using hk
  have hwf := ctx.hwf; simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true'] at hwf
  have hf := hwf.2 P.fns[idx] (Array.getElem_mem hidx); simp only [decide_eq_true_eq] at hf
  obtain ⟨ins, hget, hwf_ins⟩ :=
    wfRange_get P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k hf.2 hlt
  have hslice_eq : (ctx.slice hidx)[k]'hk = ins := by
    have hlt_c : P.fns[idx].entry.toNat + k < P.code.size := by omega
    have hidx_eq : P.code.getD (P.fns[idx].entry.toNat + k) .trap = ins := by
      simp only [Array.getD, hlt_c, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem hlt_c] at hget; exact Option.some.inj hget
    exact (extractSlice_get hlt).trans hidx_eq
  rw [hslice_eq]; exact ⟨hget, hwf_ins⟩

public theorem alloc_ok {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size) :
    checkFnSlotAlloc P.fns P.fns[idx] (ctx.b hidx).newNumSlots (ctx.slice hidx)
      (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pre (ctx.b hidx).pcMap = true := by
  have ⟨hbfn, hbok⟩ := (buildAllSlotFns_inv ctx.hbuild).2.2.2 idx hidx
  have h := hbok.alloc_ok; rwa [hbfn] at h

private theorem checkInst_at {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < (ctx.slice hidx).size) :
    checkInstLive P.fns P.fns[idx] (ctx.slice hidx) (ctx.liveIn hidx) k = true := by
  have ⟨hbfn, hbok⟩ := (buildAllSlotFns_inv ctx.hbuild).2.2.2 idx hidx
  have hl := hbok.live_ok; rw [hbfn] at hl
  simp only [checkFnLive, Bool.and_eq_true] at hl; exact (allBelow_iff _ _).mp hl.2 k hk

public theorem liveRow_sz {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {k : Nat} (hk : k < (ctx.slice hidx).size) :
    ((ctx.liveIn hidx).getD k #[]).size = P.fns[idx].numSlots.toNat := by
  have hc := ctx.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1

public theorem liveUse_at {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {k : Nat} (hk : k < (ctx.slice hidx).size) :
    forEachUse P.fns P.fns[idx] ((ctx.slice hidx)[k]'hk)
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true := by
  have hc := ctx.checkInst_at hidx hk; simp only [checkInstLive, Bool.and_eq_true] at hc
  have hgd : (ctx.slice hidx).getD k .trap = (ctx.slice hidx)[k]'hk := by simp [Array.getD, hk]
  simpa [hgd] using hc.1.2

public theorem liveSucc_at {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {k s : Nat} (hk : k < (ctx.slice hidx).size)
    (hs : s ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ((ctx.slice hidx)[k]'hk)) :
    s < (ctx.slice hidx).size ∧
    ((ctx.liveIn hidx).getD s #[]).size = P.fns[idx].numSlots.toNat ∧
    (∀ v, v < P.fns[idx].numSlots.toNat → ((ctx.liveIn hidx).getD s #[]).getD v false = true →
      isDefSlot P.fns ((ctx.slice hidx)[k]'hk) v = false →
      ((ctx.liveIn hidx).getD k #[]).getD v false = true) := by
  have hc := ctx.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true, List.all_eq_true] at hc
  have hgd : (ctx.slice hidx).getD k .trap = (ctx.slice hidx)[k]'hk := by simp [Array.getD, hk]
  have hall := hc.2 s (by rwa [hgd]); simp only [decide_eq_true_eq] at hall
  refine ⟨hall.1, ctx.liveRow_sz hidx hall.1, fun v hv hr_s hnd => ?_⟩
  have hall_v := (allBelow_iff _ _).mp hall.2 v hv
  have hnd' : isDefSlot P.fns ((ctx.slice hidx).getD k .trap) v = false := by rw [hgd]; exact hnd
  simp only [hr_s, hnd', Bool.not_false] at hall_v; exact hall_v

public theorem cmap_ok_at {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {k : Nat} (hk : k < (ctx.slice hidx).size) :
    (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size ∧
    ((ctx.cmap hidx).getD k #[]).size = P.fns[idx].numSlots.toNat ∧
    (∀ v, v < P.fns[idx].numSlots.toNat → ((ctx.liveIn hidx).getD k #[]).getD v false = true →
      (((ctx.cmap hidx).getD k #[]).getD v 0).toNat < (ctx.fn' hidx).numSlots.toNat) := by
  have ⟨_, _, _, _, _, _, _, hk_all, _, _, _⟩ := checkFnSlotAlloc_spec (ctx.alloc_ok hidx)
  simpa [(ctx.fn'_info hidx).2.2.2.2.1] using hk_all k hk

public theorem tot_entry_lt32 {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) {j : Nat} (hj : j < (ctx.b hidx).pre.size) :
    (ctx.fn' hidx).entry.toNat + j < 2 ^ 32 := by
  have ⟨hcs, hlt⟩ := ctx.P'_code_sz
  rw [(ctx.fn'_info hidx).1]
  have hle : prefixSlotSize ctx.builds idx + (ctx.b hidx).pre.size ≤
      prefixSlotSize ctx.builds ctx.builds.size := prefixSlotSize_add_le (ctx.builds_sz ▸ hidx)
  omega

end SlotAllocCtx

private theorem wfRange_of_ctx {P : Prog} (ctx : SlotAllocCtx P) {k : Nat} (hk : k < P.fns.size) :
    ∀ start cnt, start + cnt = (ctx.b hk).pre.size →
      wfRange ctx.P'.code ctx.P'.fns (ctx.fn' hk) ((ctx.fn' hk).entry.toNat + start) cnt
        = true := by
  obtain ⟨_, _, _, _, _, _, _, hk_all, _, hj_all, _⟩ := checkFnSlotAlloc_spec (ctx.alloc_ok hk)
  obtain ⟨_, hcl, ha, hrc, hns, hcode⟩ := ctx.fn'_info hk
  have hfns_sig : ∀ (i : Nat) (h1 : i < P.fns.size) (h2 : i < ctx.P'.fns.size),
      ctx.P'.fns[i].arity = P.fns[i].arity ∧ ctx.P'.fns[i].retCount = P.fns[i].retCount :=
    fun i hi1 _ => ⟨(ctx.fn'_info hi1).2.2.1, (ctx.fn'_info hi1).2.2.2.1⟩
  intro start cnt
  induction cnt generalizing start with
  | zero => intro _; rfl
  | succ _ ih =>
    intro hsum; have hj_lt : start < (ctx.b hk).pre.size := by omega
    rw [wfRange, hcode start hj_lt]; simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · have ⟨hwf_j, htgt_j⟩ := hj_all start hj_lt
      have hgd : (ctx.b hk).pre.getD start .trap = (ctx.b hk).pre[start]'hj_lt := by
        simp [Array.getD, hj_lt]
      rw [hgd] at hwf_j htgt_j
      refine remapInstr_wf (fn := { P.fns[k] with numSlots := (ctx.b hk).newNumSlots })
        ctx.P'_fns_sz hfns_sig ⟨ha, hrc, hns⟩ hwf_j fun tgt htgt => ?_
      have hpm_lt := (hk_all (tgt.toNat - P.fns[k].entry.toNat) (htgt_j tgt htgt).2).1
      have hlt32 := ctx.tot_entry_lt32 hk hpm_lt
      simp only [tgtInRange, Bool.and_eq_true, decide_eq_true_eq, hcl,
        UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt32]
      exact ⟨by omega, by omega⟩
    · rw [show (ctx.fn' hk).entry.toNat + start + 1 =
          (ctx.fn' hk).entry.toNat + (start + 1) by omega]
      exact ih (start + 1) (by omega)

/-- `slotAlloc P` preserves `fnStackBytes = #[]`. -/
public theorem slotAlloc_fnStackBytes (P : Prog) (hns : P.fnStackBytes = #[]) :
    (slotAlloc P).fnStackBytes = #[] := by
  unfold slotAlloc
  split
  · exact hns
  · cases buildAllSlotFns P 0 #[] 0 false with
    | none => exact hns
    | some pair => rcases pair with ⟨_, _⟩; simp [Prog.copyStackMeta, hns]

/-- `slotAlloc P` preserves `Prog.wf`. -/
public theorem slotAlloc_wf (P : Prog) (hwf : P.wf = true) : (slotAlloc P).wf = true := by
  unfold slotAlloc
  by_cases hg : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hg, ↓reduceIte]; exact hwf
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have ⟨_, hcl, hpos⟩ := slotAlloc_guard_false hgf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact hwf
    | some pair =>
      rcases pair with ⟨builds, tot⟩; dsimp only
      let ctx : SlotAllocCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      change ctx.P'.wf = true
      have hpwf := hwf
      simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Array.all_eq_true'] at hpwf ⊢
      rcases hpwf with ⟨⟨⟨⟨hsz_eq, _⟩, hfns_lt⟩, hnodup⟩, _⟩
      have ⟨hcs, hlt32⟩ := ctx.P'_code_sz
      refine ⟨⟨⟨⟨by rw [ctx.P'_fnNames, ctx.P'_fns_sz, hsz_eq], hlt32⟩,
        by rw [ctx.P'_fns_sz]; exact hfns_lt⟩, by simpa [ctx.P'_fnNames] using hnodup⟩, ?_⟩
      intro fn' hmem; obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hmem
      have hk : k < P.fns.size := ctx.P'_fns_sz ▸ hk_lt
      obtain ⟨he, hcl', ha, _, hns, _⟩ := ctx.fn'_info hk
      obtain ⟨_, hpre_pos, har_le, _, _, _, _, _, _, _, _⟩ :=
        checkFnSlotAlloc_spec (ctx.alloc_ok hk)
      have hle_tot : prefixSlotSize ctx.builds k + (ctx.b hk).pre.size ≤
          prefixSlotSize ctx.builds ctx.builds.size := prefixSlotSize_add_le (ctx.builds_sz ▸ hk)
      refine ⟨⟨⟨by rw [hcl']; exact hpre_pos, by rw [he, hcl', hcs]; exact hle_tot⟩,
        by rw [ha, hns]; exact har_le⟩, ?_⟩
      rw [hcl']; exact wfRange_of_ctx ctx hk 0 (ctx.b hk).pre.size (Nat.zero_add _)

/-- `slotAlloc P` preserves `Prog.closed`. -/
public theorem slotAlloc_closed (P : Prog) (hc : P.closed = true) :
    (slotAlloc P).closed = true := by
  unfold slotAlloc
  by_cases hg : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hg, ↓reduceIte]; exact hc
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hg
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have ⟨hwf, _, hpos⟩ := slotAlloc_guard_false hgf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact hc
    | some pair =>
      rcases pair with ⟨builds, tot⟩; dsimp only
      let ctx : SlotAllocCtx P := ⟨builds, tot, hwf, hc, hpos, hb⟩
      change ctx.P'.closed = true
      simp only [Prog.closed, Array.all_eq_true', FnInfo.closed]
      intro fn' hmem; obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hmem
      have hk : k < P.fns.size := ctx.P'_fns_sz ▸ hk_lt
      obtain ⟨_, hcl', _, _, _, hcode⟩ := ctx.fn'_info hk
      obtain ⟨_, hpre_pos, _, _, _, _, hlast_term, _, _, _, _⟩ :=
        checkFnSlotAlloc_spec (ctx.alloc_ok hk)
      have hsub_lt : (ctx.b hk).pre.size - 1 < (ctx.b hk).pre.size :=
        Nat.sub_lt hpre_pos Nat.one_pos
      rw [show (ctx.fn' hk).entry.toNat + (ctx.fn' hk).codeLen.toNat - 1 =
            (ctx.fn' hk).entry.toNat + ((ctx.b hk).pre.size - 1) by rw [hcl']; omega,
          hcode ((ctx.b hk).pre.size - 1) hsub_lt]
      simp only [← isTerm_eq_isTerminator, remapInstr_isTerm]
      have hgd : (ctx.b hk).pre.getD ((ctx.b hk).pre.size - 1) .trap =
          (ctx.b hk).pre[(ctx.b hk).pre.size - 1]'hsub_lt := by simp [Array.getD, hsub_lt]
      rwa [hgd] at hlast_term

public theorem slotAllocCtx_sameStackMeta {P : Prog} (ctx : SlotAllocCtx P) :
    SameStackMeta P ctx.P' := by
  refine sameStackMeta_of_gated ctx.P'_fns_sz ?_ rfl rfl
  refine checkFnContig_of_prefix ctx.P'.fns (prefixSlotSize ctx.builds)
    (by simp [prefixSlotSize]) ?_
  intro i hi
  have hip : i < P.fns.size := ctx.P'_fns_sz ▸ hi
  have hib : i < ctx.builds.size := ctx.builds_sz ▸ hip
  obtain ⟨he, hcl, _, _, _, _⟩ := ctx.fn'_info hip
  have hpre_pos := (checkFnSlotAlloc_spec (ctx.alloc_ok hip)).2.1
  refine ⟨?_, he, ?_⟩
  · rw [hcl]; exact hpre_pos
  · rw [hcl]; exact prefixSlotSize_succ hib

@[expose] public def saDescrRemap (src : Slot → Slot) (d0 d1 argB retB resB : Slot) : Descr → Descr
  | .const _ v => .const d0 v
  | .un f _ a => .un f d0 (src a)
  | .bin f _ a b => .bin f d0 (src a) (src b)
  | .binI f _ a imm => .binI f d0 (src a) imm
  | .binTrap f _ a b => .binTrap f d0 (src a) (src b)
  | .tern f _ a b c => .tern f d0 (src a) (src b) (src c)
  | .bin2 f _ _ a b => .bin2 f d0 d1 (src a) (src b)
  | .tern2 f _ _ a b c => .tern2 f d0 d1 (src a) (src b) (src c)
  | .ld bytes isBool _ a m => .ld bytes isBool d0 (src a) m
  | .st bytes v a => .st bytes (src v) (src a)
  | .br none tgt => .br none tgt
  | .br (some c) tgt => .br (some (src c)) tgt
  | .call fn _ _ => .call fn argB retB
  | .callTable tblIdx idxSlot _ _ arity retCount =>
    .callTable tblIdx (src idxSlot) argB retB arity retCount
  | .ret _ => .ret resB
  | .trap => .trap
  | .ldx bytes scale _ b i disp m => .ldx bytes scale d0 (src b) (src i) disp m
  | .stx bytes scale v b i disp => .stx bytes scale (src v) (src b) (src i) disp
  | .ldd bytes _ b disp m => .ldd bytes d0 (src b) disp m
  | .std bytes v b disp => .std bytes (src v) (src b) disp
  | .brc p a b tgt => .brc p (src a) (src b) tgt
  | .brcI p a imm tgt => .brcI p (src a) imm tgt
  | .brv p b i tgt => .brv p (src b) (src i) tgt
  | .incbr i lim tgt => .incbr (src i) (src lim) tgt
  | .stackAddr _ off => .stackAddr d0 off

@[expose] public def saDescrRemapTgt (pm : Array Nat) (e ne : Nat) : Descr → Descr
  | .br c tgt => .br c (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .brc p a b tgt => .brc p a b (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .brcI p a imm tgt => .brcI p a imm (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .brv p b i tgt => .brv p b i (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .incbr i lim tgt => .incbr i lim (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | other => other

@[expose] public def saDescrForEachUse (fns : Array FnInfo) (c : FnInfo) (p : Nat → Bool) :
    Descr → Bool
  | .const _ _ | .stackAddr _ _ | .br none _ | .trap => true
  | .un _ _ a | .binI _ _ a _ | .ld _ _ _ a _ | .ldd _ _ a _ _
  | .br (some a) _ | .brcI _ a _ _ => p a.toNat
  | .bin _ _ a b | .binTrap _ _ a b | .bin2 _ _ _ a b | .st _ a b | .ldx _ _ _ a b _ _
  | .std _ a b _ | .brc _ a b _ | .brv _ a b _ | .incbr a b _ => p a.toNat && p b.toNat
  | .tern _ _ a b c | .tern2 _ _ _ a b c | .stx _ _ a b c _ =>
    p a.toNat && p b.toNat && p c.toNat
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false | some callee => rangeAll argBase.toNat callee.arity.toNat p
  | .callTable _ idxSlot argBase _ arity _ =>
    p idxSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .ret resBase => rangeAll resBase.toNat c.retCount.toNat p

@[expose] public def saDescrDef0? : Descr → Option Slot
  | .const d _ | .un _ d _ | .bin _ d _ _ | .binI _ d _ _ | .binTrap _ d _ _ | .tern _ d _ _ _
  | .bin2 _ d _ _ _ | .tern2 _ d _ _ _ _ | .ld _ _ d _ _ | .ldx _ _ d _ _ _ _ | .ldd _ d _ _ _
  | .incbr d _ _ | .stackAddr d _ => some d
  | _ => none

@[expose] public def saDescrDef1? : Descr → Option Slot
  | .bin2 _ _ d1 _ _ | .tern2 _ _ d1 _ _ _ => some d1
  | _ => none

@[expose] public def saDescrIsDefSlot (fns : Array FnInfo) (v : Nat) : Descr → Bool
  | .const d _ | .un _ d _ | .bin _ d _ _ | .binI _ d _ _ | .binTrap _ d _ _ | .tern _ d _ _ _
  | .ld _ _ d _ _ | .ldx _ _ d _ _ _ _ | .ldd _ d _ _ _ | .incbr d _ _ | .stackAddr d _ =>
    v == d.toNat
  | .bin2 _ d0 d1 _ _ | .tern2 _ d0 d1 _ _ _ => v == d0.toNat || v == d1.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => false | some callee => inRange retBase.toNat callee.retCount.toNat v
  | .callTable _ _ _ retBase _ retCount => inRange retBase.toNat retCount.toNat v
  | _ => false

@[expose] public def saDescrSuccs (entry codeLen k : Nat) : Descr → List Nat
  | .br none tgt => [tgt.toNat - entry]
  | .br (some _) tgt | .brc _ _ _ tgt | .brcI _ _ _ tgt | .brv _ _ _ tgt | .incbr _ _ tgt =>
    if k + 1 < codeLen then [k + 1, tgt.toNat - entry] else [tgt.toNat - entry]
  | .ret _ | .trap => []
  | _ => if k + 1 < codeLen then [k + 1] else []

@[expose] public def saDescrIsTerm : Descr → Bool
  | .br none _ | .ret _ | .trap => true | _ => false

@[expose] public def saDescrTgt? : Descr → Option UInt32
  | .br _ tgt | .brc _ _ _ tgt | .brcI _ _ _ tgt | .brv _ _ _ tgt | .incbr _ _ tgt => some tgt
  | _ => none

@[expose] public def saDescrExtra (fns : Array FnInfo) (fn : FnInfo) (row : Array Slot)
    (d0 d1 argB resB : Slot) : Descr → Bool
  | .incbr i lim _ => i == lim || row.getD i.toNat 0 != row.getD lim.toNat 0
  | .bin2 _ sd0 sd1 _ _ | .tern2 _ sd0 sd1 _ _ _ => if sd0 == sd1 then d0 == d1 else d0 != d1
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false | some callee => checkSliceMap row argBase.toNat callee.arity.toNat argB
  | .callTable _ _ argBase _ arity _ => checkSliceMap row argBase.toNat arity.toNat argB
  | .ret resBase => checkSliceMap row resBase.toNat fn.retCount.toNat resB
  | _ => true

@[expose] public def saDescrSlotWf (fns : Array FnInfo) (c : FnInfo) : Descr → Bool
  | .const d _ | .stackAddr d _ | .br (some d) _ | .brcI _ d _ _ => d.toNat < c.numSlots.toNat
  | .un _ d a | .binI _ d a _ | .ld _ _ d a _ | .st _ d a | .ldd _ d a _ _ | .std _ d a _
  | .brc _ d a _ | .brv _ d a _ | .incbr d a _ =>
    d.toNat < c.numSlots.toNat && a.toNat < c.numSlots.toNat
  | .bin _ d a b | .binTrap _ d a b | .ldx _ _ d a b _ _ | .stx _ _ d a b _ =>
    d.toNat < c.numSlots.toNat && a.toNat < c.numSlots.toNat && b.toNat < c.numSlots.toNat
  | .tern _ d a b c' | .bin2 _ d a b c' =>
    d.toNat < c.numSlots.toNat && a.toNat < c.numSlots.toNat &&
      b.toNat < c.numSlots.toNat && c'.toNat < c.numSlots.toNat
  | .tern2 _ d0 d1 a b c' =>
    d0.toNat < c.numSlots.toNat && d1.toNat < c.numSlots.toNat &&
      a.toNat < c.numSlots.toNat && b.toNat < c.numSlots.toNat && c'.toNat < c.numSlots.toNat
  | .br none _ | .trap => true
  | .call fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee =>
      argBase.toNat + callee.arity.toNat ≤ c.numSlots.toNat &&
        retBase.toNat + callee.retCount.toNat ≤ c.numSlots.toNat
  | .callTable _ idxSlot argBase retBase arity retCount =>
    idxSlot.toNat < c.numSlots.toNat &&
      argBase.toNat + arity.toNat ≤ c.numSlots.toNat &&
      retBase.toNat + retCount.toNat ≤ c.numSlots.toNat
  | .ret resBase => resBase.toNat + c.retCount.toNat ≤ c.numSlots.toNat

@[expose] public def saDescrCheckSuccMap (fns : Array FnInfo) (ns : Nat) (row : Array Slot)
    (d0 d1 retB : Slot) (nextLive : Array Bool) (nextRow : Array Slot) (d : Descr) : Bool :=
  allBelow ns fun v =>
    if !(nextLive.getD v false) then true
    else
      let cv' := nextRow.getD v 0
      match saDescrDef1? d, saDescrDef0? d with
      | some sd1, some sd0 =>
        if v == sd1.toNat then cv' == d1 else if v == sd0.toNat then cv' == d0
        else let cv := row.getD v 0; cv' == cv && cv != d0 && cv != d1
      | none, some sd0 =>
        if v == sd0.toNat then cv' == d0 else let cv := row.getD v 0; cv' == cv && cv != d0
      | _, _ =>
        match d with
        | .call fnIdx _ retBase =>
          match fns[fnIdx.toNat]? with
          | none => false
          | some callee =>
            if inRange retBase.toNat callee.retCount.toNat v then
              cv'.toNat == retB.toNat + (v - retBase.toNat)
            else
              let cv := row.getD v 0
              cv' == cv && !(inRange retB.toNat callee.retCount.toNat cv.toNat)
        | .callTable _ _ _ retBase _ retCount =>
          if inRange retBase.toNat retCount.toNat v then
            cv'.toNat == retB.toNat + (v - retBase.toNat)
          else
            let cv := row.getD v 0
            cv' == cv && !(inRange retB.toNat retCount.toNat cv.toNat)
        | _ => cv' == row.getD v 0

public theorem sa_sem_remapSlots (src : Slot → Slot) (d0 d1 argB retB resB : Slot) (ins : Instr) :
    (remapSlots src d0 d1 argB retB resB ins).sem =
      saDescrRemap src d0 d1 argB retB resB ins.sem := by cases ins <;> rfl
public theorem sa_sem_remapInstr (pm : Array Nat) (e ne : Nat) (ins : Instr) :
    (remapInstr pm e ne ins).sem = saDescrRemapTgt pm e ne ins.sem := by cases ins <;> rfl
public theorem sa_forEachUse_eq_descr (fns : Array FnInfo) (c : FnInfo) (ins : Instr)
    (p : Nat → Bool) :
    forEachUse fns c ins p = saDescrForEachUse fns c p ins.sem := by cases ins <;> rfl
public theorem sa_isDefSlot_eq_descr (fns : Array FnInfo) (ins : Instr) (v : Nat) :
    isDefSlot fns ins v = saDescrIsDefSlot fns v ins.sem := by cases ins <;> rfl
public theorem sa_instrSuccs_eq_descr (e n k : Nat) (ins : Instr) :
    instrSuccs e n k ins = saDescrSuccs e n k ins.sem := by cases ins <;> rfl
public theorem sa_isTerm_eq_descr (ins : Instr) : isTerm ins = saDescrIsTerm ins.sem := by
  cases ins <;> rfl
public theorem sa_instrTgt?_eq_descr (ins : Instr) : instrTgt? ins = saDescrTgt? ins.sem := by
  cases ins <;> rfl
public theorem sa_checkExtra_eq_descr (fns : Array FnInfo) (fn : FnInfo) (ins : Instr)
    (row : Array Slot) (d0 d1 argB resB : Slot) :
    checkExtraOperands fns fn ins row d0 d1 argB resB =
      saDescrExtra fns fn row d0 d1 argB resB ins.sem := by cases ins <;> rfl
public theorem sa_checkSuccMap_eq_descr (fns : Array FnInfo) (ns : Nat) (ins : Instr)
    (row : Array Slot) (d0 d1 retB : Slot) (nextLive : Array Bool) (nextRow : Array Slot) :
    checkSuccMap fns ns ins row d0 d1 retB nextLive nextRow =
      saDescrCheckSuccMap fns ns row d0 d1 retB nextLive nextRow ins.sem := by cases ins <;> rfl

public theorem saDescrSlotWf_of_wf {fns : Array FnInfo} {fn : FnInfo} {ins : Instr}
    (h : ins.wf fns fn = true) : saDescrSlotWf fns fn ins.sem = true := by
  cases ins <;> dsimp only [Instr.wf, Instr.sem, saDescrSlotWf] at h ⊢
  case call fnIdx _ _ => cases hg : fns[fnIdx.toNat]? <;> simp_all
  all_goals try simp_all

public theorem saDescrIsDefSlot_def1 {fns : Array FnInfo} {v : Nat} {d : Descr} {sd0 : Slot}
    (h0 : saDescrDef0? d = some sd0) (h1 : saDescrDef1? d = none) (hne : v ≠ sd0.toNat) :
    saDescrIsDefSlot fns v d = false := by
  cases d <;> dsimp only [saDescrDef0?, saDescrDef1?, saDescrIsDefSlot] at h0 h1 ⊢ <;>
    simp_all [beq_false_of_ne hne]

public theorem saDescrIsDefSlot_def2 {fns : Array FnInfo} {v : Nat} {d : Descr} {sd0 sd1 : Slot}
    (h0 : saDescrDef0? d = some sd0) (h1 : saDescrDef1? d = some sd1)
    (h0' : v ≠ sd0.toNat) (h1' : v ≠ sd1.toNat) : saDescrIsDefSlot fns v d = false := by
  cases d <;> dsimp only [saDescrDef0?, saDescrDef1?, saDescrIsDefSlot] at h0 h1 ⊢ <;>
    simp_all [beq_false_of_ne h0', beq_false_of_ne h1']

public theorem saDescrNoDef_props {fns : Array FnInfo} {d : Descr}
    (h0 : saDescrDef0? d = none) (hnc : ∀ f a r, d ≠ .call f a r)
    (hnct : ∀ t i a r ar rc, d ≠ .callTable t i a r ar rc) :
    saDescrDef1? d = none ∧ ∀ v, saDescrIsDefSlot fns v d = false := by
  cases d with
  | call f a r => exact absurd rfl (hnc f a r)
  | callTable t i a r ar rc => exact absurd rfl (hnct t i a r ar rc)
  | _ =>
    dsimp only [saDescrDef0?, saDescrDef1?, saDescrIsDefSlot] at h0 ⊢
    simp_all

public theorem saDescrSuccs_fall {e n k : Nat} {d : Descr}
    (hnt : saDescrIsTerm d = false) (hk1 : k + 1 < n) : k + 1 ∈ saDescrSuccs e n k d := by
  cases d with
  | br c _ => cases c <;> (dsimp only [saDescrIsTerm, saDescrSuccs] at hnt ⊢; simp_all)
  | _ => dsimp only [saDescrIsTerm, saDescrSuccs] at hnt ⊢; simp_all

public theorem saDescrSuccs_tgt {e n k : Nat} {d : Descr} {tgt : UInt32}
    (ht : saDescrTgt? d = some tgt) : tgt.toNat - e ∈ saDescrSuccs e n k d := by
  cases d with
  | br c _ =>
    cases c <;> (dsimp only [saDescrTgt?, saDescrSuccs] at ht ⊢; simp_all) <;> split <;> simp
  | _ => (dsimp only [saDescrTgt?, saDescrSuccs] at ht ⊢; simp_all) <;> split <;> simp

public theorem sa_isCopyInstr_spec {fns : Array FnInfo} {fn : FnInfo} {ins : Instr} {d a : Slot}
    (h : isCopyInstr ins = some (d, a)) :
    ins.sem = .un id d a ∧ (∀ v, isDefSlot fns ins v = (v == d.toNat)) ∧
    (∀ p, forEachUse fns fn ins p = p a.toNat) ∧
    (∀ e n k, instrSuccs e n k ins = if k + 1 < n then [k + 1] else []) ∧
    (ins.wf fns fn = (d.toNat < fn.numSlots.toNat && a.toNat < fn.numSlots.toNat)) := by
  cases ins <;> dsimp only [isCopyInstr] at h <;> try cases h
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, rfl⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, rfl⟩


end LeanQbe.T.FastInterp
