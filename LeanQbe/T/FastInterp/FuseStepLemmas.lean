/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FuseLiveLemmas

/-!
# Single-Instruction Simulation & Context (`LeanQbe.T.FastInterp.FuseStepLemmas`)

Provides `FuseCtx`, `StackRel_L`, `StateRel_L`, `stateRel_of_init_ok`, `verifyScan_at`,
and single-instruction (`len = 1`) simulation `step_len1_sim` used by `FuseLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Bundled Validated Context & Extraction Helpers -/

/-- Validated context when `fuse P` executes its transformation branch. -/
public structure FuseCtx (P : Prog) where
  builds : Array FnBuild
  tot : Nat
  hwf : P.wf = true
  hclosed : P.closed = true
  hfns_pos : 0 < P.fns.size
  hbuild : buildAllFns P 0 #[] 0 false = some (builds, tot)

public theorem array_getD_lt {α : Type} (xs : Array α) (d : α) {i : Nat} (hi : i < xs.size) :
    xs.getD i d = xs[i]'hi := by
  simp [Array.getD, hi]

namespace FuseCtx

variable {P : Prog} (ctx : FuseCtx P)
include ctx

/-- Target fused program. -/
public abbrev P' : Prog :=
  Prog.copyStackMeta P (emitAllFns P.fnNames ctx.builds 0 0 #[] #[] P.callTables)

public theorem P'_callTables : ctx.P'.callTables = P.callTables :=
  emitAllFns_callTables P.fnNames ctx.builds 0 0 #[] #[] P.callTables

public theorem builds_sz : ctx.builds.size = P.fns.size :=
  (buildAllFns_inv ctx.hbuild).1

public theorem tot_lt : ctx.tot < 2 ^ 32 :=
  (buildAllFns_inv ctx.hbuild).2.1

public theorem tot_eq : ctx.tot = ctx.builds.foldl (fun s b => s + b.pre.size) 0 :=
  (buildAllFns_inv ctx.hbuild).2.2.1

public theorem build_fn_eq {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.builds[idx]'(ctx.builds_sz ▸ hidx)).fn = P.fns[idx] :=
  ((buildAllFns_inv ctx.hbuild).2.2.2 idx hidx).1

public theorem build_ok {idx : Nat} (hidx : idx < P.fns.size) :
    BuildOk P (ctx.builds[idx]'(ctx.builds_sz ▸ hidx)) :=
  ((buildAllFns_inv ctx.hbuild).2.2.2 idx hidx).2

public abbrev b {idx : Nat} (hidx : idx < P.fns.size) : FnBuild :=
  ctx.builds[idx]'(ctx.builds_sz ▸ hidx)

public theorem P'_fnNames : ctx.P'.fnNames = P.fnNames :=
  (emitAllFns_inv (callTables := P.callTables) ctx.tot_eq ctx.tot_lt).1

public theorem P'_fns_sz : ctx.P'.fns.size = P.fns.size := by
  have h1 := (emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables)
    ctx.tot_eq ctx.tot_lt).2.1
  dsimp only [FuseCtx.P', Prog.copyStackMeta] at h1 ⊢
  rw [h1, ctx.builds_sz]

public abbrev fn' {idx : Nat} (hidx : idx < P.fns.size) : FnInfo :=
  ctx.P'.fns[idx]'(ctx.P'_fns_sz ▸ hidx)

public theorem fn'_entry {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.fn' hidx).entry.toNat = prefixPreSize ctx.builds idx :=
  ((emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables) ctx.tot_eq ctx.tot_lt).2.2.2
    idx (ctx.builds_sz ▸ hidx)).1

public theorem fn'_codeLen {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.fn' hidx).codeLen.toNat = (ctx.b hidx).pre.size :=
  ((emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables) ctx.tot_eq ctx.tot_lt).2.2.2
    idx (ctx.builds_sz ▸ hidx)).2.1

public theorem fn'_arity {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.fn' hidx).arity = P.fns[idx].arity := by
  have h := ((emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables)
    ctx.tot_eq ctx.tot_lt).2.2.2 idx (ctx.builds_sz ▸ hidx)).2.2.1
  have hb := ctx.build_fn_eq hidx
  exact h.trans (congrArg FnInfo.arity hb)

public theorem fn'_retCount {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.fn' hidx).retCount = P.fns[idx].retCount := by
  have h := ((emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables)
    ctx.tot_eq ctx.tot_lt).2.2.2 idx (ctx.builds_sz ▸ hidx)).2.2.2.1
  have hb := ctx.build_fn_eq hidx
  exact h.trans (congrArg FnInfo.retCount hb)

public theorem fn'_numSlots {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.fn' hidx).numSlots = P.fns[idx].numSlots := by
  have h := ((emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables)
    ctx.tot_eq ctx.tot_lt).2.2.2 idx (ctx.builds_sz ▸ hidx)).2.2.2.2.1
  have hb := ctx.build_fn_eq hidx
  exact h.trans (congrArg FnInfo.numSlots hb)

public theorem code'_get {idx : Nat} (hidx : idx < P.fns.size) {j : Nat}
    (hj : j < (ctx.b hidx).pre.size) :
    ctx.P'.code[(ctx.fn' hidx).entry.toNat + j]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).pre[j]'hj)) := by
  have hinv := ((emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables)
    ctx.tot_eq ctx.tot_lt).2.2.2 idx (ctx.builds_sz ▸ hidx)).2.2.2.2.2 j hj
  rw [ctx.build_fn_eq hidx] at hinv
  rw [ctx.fn'_entry hidx]
  exact hinv

public theorem fn_wf {idx : Nat} (hidx : idx < P.fns.size) :
    0 < P.fns[idx].codeLen.toNat ∧
    P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
    P.fns[idx].arity.toNat ≤ P.fns[idx].numSlots.toNat ∧
    wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true := by
  have hwf := ctx.hwf
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true'] at hwf
  have hf := hwf.2 P.fns[idx] (Array.getElem_mem hidx)
  simp only [decide_eq_true_eq] at hf
  exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩

public theorem slice_sz {idx : Nat} (hidx : idx < P.fns.size) :
    (ctx.b hidx).slice.size = P.fns[idx].codeLen.toNat := by
  rw [(ctx.build_ok hidx).slice_eq, extractSlice_size, ctx.build_fn_eq hidx]

public theorem code_get {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size) :
    P.code[P.fns[idx].entry.toNat + k]? = some ((ctx.b hidx).slice[k]'hk) ∧
    ((ctx.b hidx).slice[k]'hk).wf P.fns P.fns[idx] = true := by
  have hlt : k < P.fns[idx].codeLen.toNat := by rw [← ctx.slice_sz hidx]; exact hk
  obtain ⟨_, hle, _, hwf_r⟩ := ctx.fn_wf hidx
  obtain ⟨ins, hget, hwf_ins⟩ := wfRange_get P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k
    hwf_r hlt
  have hslice_eq : (ctx.b hidx).slice[k]'hk = ins := by
    have hs1 : (ctx.b hidx).slice = extractSlice P.code P.fns[idx] := by
      rw [(ctx.build_ok hidx).slice_eq, ctx.build_fn_eq hidx]
    have hidx_eq : P.code.getD (P.fns[idx].entry.toNat + k) .trap = ins := by
      have hlt_c : P.fns[idx].entry.toNat + k < P.code.size := by omega
      simp only [Array.getD, hlt_c, ↓reduceDIte]
      have hge := Array.getElem?_eq_getElem hlt_c
      rw [hge] at hget; exact Option.some.inj hget
    have hget_ext : (extractSlice P.code P.fns[idx])[k]'(by simpa [extractSlice_size] using hlt) =
        P.code.getD (P.fns[idx].entry.toNat + k) .trap := extractSlice_get hlt
    simpa [hs1] using hget_ext.trans hidx_eq
  rw [hslice_eq]
  exact ⟨hget, hwf_ins⟩

public theorem checkInst_at {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size) :
    checkInstLive P.fns P.fns[idx] (ctx.b hidx).slice (ctx.b hidx).liveIn k = true := by
  have hl := (ctx.build_ok hidx).live_ok
  rw [ctx.build_fn_eq hidx] at hl
  simp only [checkFnLive, Bool.and_eq_true] at hl
  exact (allBelow_iff _ _).mp hl.2 k hk

public theorem liveRow_sz {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size) :
    ((ctx.b hidx).liveIn.getD k #[]).size = P.fns[idx].numSlots.toNat := by
  have hc := ctx.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true, beq_iff_eq] at hc
  exact hc.1.1

public theorem liveUse_at {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size) :
    forEachUse P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk)
      (fun u => ((ctx.b hidx).liveIn.getD k #[]).getD u false) = true := by
  have hc := ctx.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true] at hc
  have hus := hc.1.2
  have hgd : (ctx.b hidx).slice.getD k Instr.trap = (ctx.b hidx).slice[k]'hk :=
    array_getD_lt _ Instr.trap hk
  rwa [hgd] at hus

public theorem liveSucc_at {idx : Nat} (hidx : idx < P.fns.size) {k s : Nat}
    (hk : k < (ctx.b hidx).slice.size)
    (hs : s ∈ instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k
      ((ctx.b hidx).slice[k]'hk)) :
    s < (ctx.b hidx).slice.size ∧
    ((ctx.b hidx).liveIn.getD s #[]).size = P.fns[idx].numSlots.toNat ∧
    (∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.b hidx).liveIn.getD s #[]).getD v false = true →
      isDefSlot P.fns ((ctx.b hidx).slice[k]'hk) v = false →
      ((ctx.b hidx).liveIn.getD k #[]).getD v false = true) := by
  have hc := ctx.checkInst_at hidx hk
  simp only [checkInstLive, Bool.and_eq_true, List.all_eq_true] at hc
  have hgd : (ctx.b hidx).slice.getD k Instr.trap = (ctx.b hidx).slice[k]'hk :=
    array_getD_lt _ Instr.trap hk
  have hs' : s ∈ instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k
      ((ctx.b hidx).slice.getD k .trap) := by
    rw [hgd]; exact hs
  have hall := hc.2 s hs'
  simp only [decide_eq_true_eq] at hall
  have hs_lt := hall.1
  refine ⟨hs_lt, ctx.liveRow_sz hidx hs_lt, ?_⟩
  intro v hv hr_s hnd
  have hall_v := (allBelow_iff _ _).mp hall.2 v hv
  have hnd' : isDefSlot P.fns ((ctx.b hidx).slice.getD k .trap) v = false := by
    rw [hgd]; exact hnd
  simp only [hr_s, hnd', Bool.not_false] at hall_v
  exact hall_v

end FuseCtx

/-! ## 2. Simulation Invariant (`StackRel_L` & `StateRel_L`) & Initialization -/

public inductive StackRel_L {P : Prog} (ctx : FuseCtx P) :
    Nat → List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil {curRet : Nat} : StackRel_L ctx curRet [] []
  | cons {curRet idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
      {sf sf' : AVM.SavedFrame} {rest rest' : List AVM.SavedFrame}
      (hk : k < (ctx.b hidx).slice.size)
      (hb : (ctx.b hidx).bounds.getD k false = true)
      (hpc : sf.pc = P.fns[idx].entry.toNat + k)
      (hpc' : sf'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
      (hrc : sf.retCount = P.fns[idx].retCount.toNat)
      (hrc' : sf'.retCount = P.fns[idx].retCount.toNat)
      (hrb : sf.retBase = sf'.retBase)
      (hrb_le : sf.retBase.toNat + curRet ≤ P.fns[idx].numSlots.toNat)
      (hl1 : sf.frame.length = P.fns[idx].numSlots.toNat)
      (hl2 : sf'.frame.length = P.fns[idx].numSlots.toNat)
      (hfa : ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.b hidx).liveIn.getD k #[]).getD v false = true →
        ¬(sf.retBase.toNat ≤ v ∧ v < sf.retBase.toNat + curRet) →
        sf.frame.getD v 0 = sf'.frame.getD v 0)
      (hrest : StackRel_L ctx P.fns[idx].retCount.toNat rest rest') :
      StackRel_L ctx curRet (sf :: rest) (sf' :: rest')

@[expose] public def StateRel_L {P : Prog} (ctx : FuseCtx P) (s s' : AVM.State) : Prop :=
  ∃ (idx : Nat) (hidx : idx < P.fns.size) (k : Nat),
    k < (ctx.b hidx).slice.size ∧
    (ctx.b hidx).bounds.getD k false = true ∧
    s.pc = P.fns[idx].entry.toNat + k ∧
    s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0 ∧
    s.retCount = P.fns[idx].retCount.toNat ∧
    s'.retCount = P.fns[idx].retCount.toNat ∧
    s.mem = s'.mem ∧
    FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame ∧
    StackRel_L ctx s.retCount s.stk s'.stk

private theorem findIdx?_loop_lt {α : Type} (p : α → Bool) (xs : Array α) :
    ∀ i k, Array.findIdx?.loop p xs i = some k → k < xs.size := by
  intro i k h
  unfold Array.findIdx?.loop at h
  split at h
  · next hi =>
    split at h
    · cases h; exact hi
    · exact findIdx?_loop_lt p xs (i + 1) k h
  · cases h

public theorem stateRel_of_init_ok {P : Prog} (ctx : FuseCtx P) (fnName : String)
    (args : List UInt64) (m : Mem 64) {idx : Nat}
    (hfind : P.findFn fnName = some idx) :
    idx < P.fns.size ∧
      StateRel_L ctx (AVM.init P fnName args m) (AVM.init ctx.P' fnName args m) := by
  have hlt : idx < P.fns.size := by
    have hpwf := ctx.hwf
    simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq] at hpwf
    have hsz : P.fns.size = P.fnNames.size := hpwf.1.1.1.1
    unfold Prog.findFn Array.findIdx? at hfind
    have hlt_n := findIdx?_loop_lt (· == fnName) P.fnNames 0 idx hfind
    omega
  refine ⟨hlt, idx, hlt, 0, ?_⟩
  have hok := ctx.build_ok hlt
  have hscan := hok.scan_ok
  rw [ctx.build_fn_eq hlt] at hscan
  obtain ⟨hsl_pos, _, _, _, hb0, hpm0, _, _, _⟩ := verifyScan_spec hscan
  have hget : P.fns[idx]? = some P.fns[idx] := Array.getElem?_eq_getElem hlt
  have hfind' : ctx.P'.findFn fnName = some idx := by
    unfold Prog.findFn; rw [ctx.P'_fnNames]; exact hfind
  have hget' : ctx.P'.fns[idx]? = some (ctx.fn' hlt) :=
    Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hlt)
  have hinit1 : AVM.init P fnName args m =
      { pc := P.fns[idx].entry.toNat
        frame := AVM.initFrame P.fns[idx].numSlots.toNat args
        retCount := P.fns[idx].retCount.toNat
        mem := m
        stk := [] } := by
    unfold AVM.init; rw [hfind]; dsimp only; rw [hget]
  have hinit2 : AVM.init ctx.P' fnName args m =
      { pc := (ctx.fn' hlt).entry.toNat
        frame := AVM.initFrame (ctx.fn' hlt).numSlots.toNat args
        retCount := (ctx.fn' hlt).retCount.toNat
        mem := m
        stk := [] } := by
    unfold AVM.init; rw [hfind']; dsimp only; rw [hget']
  rw [hinit1, hinit2]
  have hrc' : (ctx.fn' hlt).retCount.toNat = P.fns[idx].retCount.toNat :=
    congrArg UInt16.toNat (ctx.fn'_retCount hlt)
  refine ⟨hsl_pos, hb0, rfl, ?_, rfl, hrc', rfl, ?_, .nil⟩
  · dsimp only [AVM.State.pc]; rw [hpm0]; omega
  · refine ⟨initFrame_length _ _, by rw [initFrame_length, ctx.fn'_numSlots hlt],
      ctx.liveRow_sz hlt hsl_pos, ?_⟩
    intro v _ _
    rw [ctx.fn'_numSlots hlt]

public theorem run_of_init_none_false {P : Prog} (fnName : String) (args : List UInt64)
    (m m' : Mem 64) (n : Nat) (rs : List UInt64) (hnone : P.findFn fnName = none)
    (hrun : AVM.run P n (AVM.init P fnName args m) = .done rs m') : False := by
  cases n with
  | zero => cases hrun
  | succ k =>
    dsimp only [AVM.run, AVM.init] at hrun
    rw [hnone] at hrun
    dsimp only [AVM.step] at hrun
    rw [Array.getElem?_eq_none (Nat.le_refl _)] at hrun
    cases hrun

/-! ## 3. `tryMatch` Bounds, `verifyScan_at`, and `Descr`-Factored `step_len1_sim` -/

private theorem tryMatch4_bounds {slice : Array Instr} {liveIn : Array (Array Bool)}
    {entry k len : Nat} {ins : Instr}
    (h : tryMatch4 slice liveIn entry k = some (len, ins)) :
    1 < len ∧ k + len < slice.size := by
  unfold tryMatch4 at h
  split at h
  · next hlt =>
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, hpair⟩
    cases hpair; exact ⟨by decide, hlt⟩
  · cases h

private theorem tryMatch3_bounds {slice : Array Instr} {liveIn : Array (Array Bool)}
    {entry k len : Nat} {ins : Instr}
    (h : tryMatch3 slice liveIn entry k = some (len, ins)) :
    1 < len ∧ k + len < slice.size := by
  unfold tryMatch3 at h
  split at h
  · next hlt =>
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, hpair⟩
    cases hpair; exact ⟨by decide, hlt⟩
  · cases h

private theorem tryMatch2_bounds {slice : Array Instr} {liveIn : Array (Array Bool)}
    {entry k len : Nat} {ins : Instr}
    (h : tryMatch2 slice liveIn entry k = some (len, ins)) :
    1 < len ∧ k + len < slice.size := by
  unfold tryMatch2 at h
  split at h
  · next hlt =>
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, hpair⟩
    cases hpair; exact ⟨by decide, hlt⟩
  · cases h

private theorem tryMatch_bounds {slice : Array Instr} {liveIn : Array (Array Bool)}
    {entry k len : Nat} {ins : Instr}
    (h : tryMatch slice liveIn entry k = some (len, ins)) :
    1 < len ∧ k + len < slice.size := by
  unfold tryMatch at h
  cases hm4 : tryMatch4 slice liveIn entry k with
  | some r => rw [hm4] at h; cases h; exact tryMatch4_bounds hm4
  | none =>
    rw [hm4] at h; dsimp only at h
    cases hm3 : tryMatch3 slice liveIn entry k with
    | some r => rw [hm3] at h; cases h; exact tryMatch3_bounds hm3
    | none => rw [hm3] at h; exact tryMatch2_bounds h

public theorem verifyScan_at {P : Prog} (ctx : FuseCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {k : Nat} (hk : k < (ctx.b hidx).slice.size) (hb : (ctx.b hidx).bounds.getD k false = true) :
    ∃ (hj : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size),
      let j := (ctx.b hidx).pcMap.getD k 0
      let ins := (ctx.b hidx).pre[j]'hj
      ( (ins = (ctx.b hidx).slice[k]'hk ∧
          (k + 1 < (ctx.b hidx).slice.size →
            (ctx.b hidx).bounds.getD (k + 1) false = true ∧
            (ctx.b hidx).pcMap.getD (k + 1) 0 = j + 1) ∧
          (¬(k + 1 < (ctx.b hidx).slice.size) → isTerm ins = true))
        ∨ (∃ len, 1 < len ∧ k + len < (ctx.b hidx).slice.size ∧
            tryMatch (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k =
              some (len, ins) ∧
            (ctx.b hidx).bounds.getD (k + len) false = true ∧
            (ctx.b hidx).pcMap.getD (k + len) 0 = j + 1) ) ∧
      (∀ tgt, instrTgt? ins = some tgt →
        P.fns[idx].entry.toNat ≤ tgt.toNat ∧
        tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
        (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true) := by
  have hsc := (ctx.build_ok hidx).scan_ok
  rw [ctx.build_fn_eq hidx] at hsc
  obtain ⟨_, _, _, _, _, _, _, _, hallN⟩ := verifyScan_spec hsc
  have h1 := (allBelow_iff (ctx.b hidx).slice.size _).mp hallN k hk
  simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
  cases hget : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]? with
  | none => rw [hget] at h1; cases h1
  | some ins =>
    have hj : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size := by
      rcases Nat.lt_or_ge ((ctx.b hidx).pcMap.getD k 0) (ctx.b hidx).pre.size with hlt | hge
      · exact hlt
      · rw [Array.getElem?_eq_none hge] at hget; cases hget
    have hins_eq : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hj = ins := by
      have := Array.getElem?_eq_getElem hj
      rw [this] at hget; exact Option.some.inj hget
    rw [hget] at h1
    dsimp only at h1
    refine ⟨hj, ?_, ?_⟩
    · simp only [hins_eq]
      by_cases heq_sl : (ins == (ctx.b hidx).slice.getD k .trap) = true
      · simp only [heq_sl, ↓reduceIte, Bool.and_eq_true] at h1
        have hbr := h1.1.2
        have hlen1_eq : ins = (ctx.b hidx).slice[k]'hk := by
          rw [beq_iff_eq, array_getD_lt _ Instr.trap hk] at heq_sl; exact heq_sl
        left
        refine ⟨hlen1_eq, ?_, ?_⟩
        · intro hlt1
          simp only [hlt1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbr
          exact hbr
        · intro hge1
          simp only [hge1, ↓reduceIte] at hbr
          exact hbr
      · have hne : (ins == (ctx.b hidx).slice.getD k .trap) = false :=
          Bool.eq_false_iff.mpr heq_sl
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
        cases hm : tryMatch (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k with
        | none => rw [hm] at h1; simp at h1
        | some pair =>
          rcases pair with ⟨len, fused⟩
          rw [hm] at h1
          dsimp only at h1
          by_cases hfeq : (ins == fused) = true
          · simp only [hfeq, ↓reduceIte, Bool.and_eq_true] at h1
            have hins_fused : ins = fused := beq_iff_eq.mp hfeq
            subst hins_fused
            have ⟨hlt_1, hlt_sl⟩ := tryMatch_bounds hm
            right
            have hbr := h1.1.2
            simp only [hlt_sl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hbr
            exact ⟨len, hlt_1, hlt_sl, rfl, hbr.1, hbr.2⟩
          · have hfeqf : (ins == fused) = false := Bool.eq_false_iff.mpr hfeq
            simp [hfeqf] at h1
    · intro tgt htgt
      simp only [hins_eq] at htgt
      by_cases heq_sl : (ins == (ctx.b hidx).slice.getD k .trap) = true
      · simp only [heq_sl, ↓reduceIte, Bool.and_eq_true, htgt, decide_eq_true_eq] at h1
        exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩
      · have hne : (ins == (ctx.b hidx).slice.getD k .trap) = false :=
          Bool.eq_false_iff.mpr heq_sl
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
        cases hm : tryMatch (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k with
        | none => rw [hm] at h1; simp at h1
        | some pair =>
          rcases pair with ⟨len, fused⟩
          rw [hm] at h1; dsimp only at h1
          by_cases hfeq : (ins == fused) = true
          · simp only [hfeq, ↓reduceIte, Bool.and_eq_true, htgt, decide_eq_true_eq] at h1
            exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2⟩
          · have hfeqf : (ins == fused) = false := Bool.eq_false_iff.mpr hfeq
            simp [hfeqf] at h1

private theorem step_succ_of_not_term {P : Prog} (ctx : FuseCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) {k : Nat} (hk : k < (ctx.b hidx).slice.size)
    (hnt : isTerm ((ctx.b hidx).slice[k]'hk) = false) :
    k + 1 < (ctx.b hidx).slice.size := by
  by_cases h : k + 1 < (ctx.b hidx).slice.size
  · exact h
  · exfalso
    have hcl := ctx.hclosed
    simp only [Prog.closed, Array.all_eq_true'] at hcl
    have hc_fn := hcl P.fns[idx] (Array.getElem_mem hidx)
    dsimp only [FnInfo.closed] at hc_fn
    have hsl := ctx.slice_sz hidx
    have hpos : 0 < P.fns[idx].codeLen.toNat := (ctx.fn_wf hidx).1
    have hcget := (ctx.code_get hidx hk).1
    have hidx_eq : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1 =
        P.fns[idx].entry.toNat + k := by omega
    rw [hidx_eq, hcget] at hc_fn
    dsimp only at hc_fn
    rw [← isTerm_eq_isTerminator, hnt] at hc_fn
    cases hc_fn

@[expose] public def descrWf (fns : Array FnInfo) (caller : FnInfo) : Descr → Bool
  | .const d _ | .stackAddr d _ => d.toNat < caller.numSlots.toNat
  | .un _ d a | .binI _ d a _ | .ld _ _ d a _ | .ldd _ d a _ _ =>
    d.toNat < caller.numSlots.toNat && a.toNat < caller.numSlots.toNat
  | .st _ v a | .std _ v a _ | .brc _ v a _ | .brv _ v a _ | .incbr v a _ =>
    v.toNat < caller.numSlots.toNat && a.toNat < caller.numSlots.toNat
  | .bin _ d a b | .binTrap _ d a b | .ldx _ _ d a b _ _ =>
    d.toNat < caller.numSlots.toNat && a.toNat < caller.numSlots.toNat &&
    b.toNat < caller.numSlots.toNat
  | .stx _ _ v b i _ =>
    v.toNat < caller.numSlots.toNat && b.toNat < caller.numSlots.toNat &&
    i.toNat < caller.numSlots.toNat
  | .tern _ d c a b =>
    d.toNat < caller.numSlots.toNat && c.toNat < caller.numSlots.toNat &&
    a.toNat < caller.numSlots.toNat && b.toNat < caller.numSlots.toNat
  | .bin2 _ d0 d1 a b =>
    d0.toNat < caller.numSlots.toNat && d1.toNat < caller.numSlots.toNat &&
    a.toNat < caller.numSlots.toNat && b.toNat < caller.numSlots.toNat
  | .tern2 _ d0 d1 a b c =>
    d0.toNat < caller.numSlots.toNat && d1.toNat < caller.numSlots.toNat &&
    a.toNat < caller.numSlots.toNat && b.toNat < caller.numSlots.toNat &&
    c.toNat < caller.numSlots.toNat
  | .br none _ | .trap => true
  | .br (some c) _ | .brcI _ c _ _ => c.toNat < caller.numSlots.toNat
  | .call fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee =>
      argBase.toNat + callee.arity.toNat ≤ caller.numSlots.toNat &&
      retBase.toNat + callee.retCount.toNat ≤ caller.numSlots.toNat
  | .callTable _ idxSlot argBase retBase arity retCount =>
    idxSlot.toNat < caller.numSlots.toNat &&
    argBase.toNat + arity.toNat ≤ caller.numSlots.toNat &&
    retBase.toNat + retCount.toNat ≤ caller.numSlots.toNat
  | .ret resBase => resBase.toNat + caller.retCount.toNat ≤ caller.numSlots.toNat

@[expose] public def descrUse (fns : Array FnInfo) (caller : FnInfo)
    (d : Descr) (p : Nat → Bool) : Bool :=
  match d with
  | .const _ _ | .stackAddr _ _ | .br none _ | .trap => true
  | .un _ _ a | .binI _ _ a _ | .ld _ _ _ a _ | .ldd _ _ a _ _
  | .br (some a) _ | .brcI _ a _ _ => p a.toNat
  | .bin _ _ a b | .binTrap _ _ a b | .st _ a b | .std _ a b _
  | .bin2 _ _ _ a b | .ldx _ _ _ a b _ _ | .brc _ a b _ | .brv _ a b _
  | .incbr a b _ => p a.toNat && p b.toNat
  | .tern _ _ c a b => p c.toNat && p a.toNat && p b.toNat
  | .tern2 _ _ _ a b c | .stx _ _ a b c _ => p a.toNat && p b.toNat && p c.toNat
  | .call fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => rangeAll argBase.toNat callee.arity.toNat p
  | .callTable _ idxSlot argBase _ arity _ =>
    p idxSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .ret resBase => rangeAll resBase.toNat caller.retCount.toNat p

@[expose] public def descrDef (fns : Array FnInfo) (d : Descr) (v : Nat) : Bool :=
  match d with
  | .const dst _ | .un _ dst _ | .bin _ dst _ _ | .binI _ dst _ _
  | .binTrap _ dst _ _ | .tern _ dst _ _ _ | .ld _ _ dst _ _
  | .ldx _ _ dst _ _ _ _ | .ldd _ dst _ _ _ | .incbr dst _ _ | .stackAddr dst _ => v == dst.toNat
  | .bin2 _ d0 d1 _ _ | .tern2 _ d0 d1 _ _ _ => v == d0.toNat || v == d1.toNat
  | .call fnIdx _ retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => inRange retBase.toNat callee.retCount.toNat v
  | .callTable _ _ _ retBase _ retCount => inRange retBase.toNat retCount.toNat v
  | .st .. | .stx .. | .std .. | .br .. | .brc .. | .brcI .. | .brv .. | .ret _ | .trap => false

@[expose] public def descrRemap (pm : Array Nat) (e ne : Nat) : Descr → Descr
  | .br c tgt => .br c (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .brc p a b tgt => .brc p a b (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .brcI p a imm tgt => .brcI p a imm (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .brv p b i tgt => .brv p b i (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | .incbr i lim tgt => .incbr i lim (UInt32.ofNat (ne + pm.getD (tgt.toNat - e) 0))
  | d => d

@[expose] public def descrTgt? : Descr → Option UInt32
  | .br _ tgt | .brc _ _ _ tgt | .brcI _ _ _ tgt | .brv _ _ _ tgt | .incbr _ _ tgt => some tgt
  | _ => none

@[expose] public def descrIsTerm : Descr → Bool
  | .br none _ | .ret _ | .trap => true
  | _ => false

public theorem ins_wf_descr {fns : Array FnInfo} {caller : FnInfo} {ins : Instr}
    (h : ins.wf fns caller = true) : descrWf fns caller ins.sem = true := by
  cases ins with
  | call fnIdx argBase retBase =>
    dsimp only [Instr.wf, Instr.sem, descrWf] at h ⊢ <;> exact h
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    dsimp only [Instr.wf, Instr.sem, descrWf] at h ⊢ <;> exact h
  | _ =>
    dsimp only [Instr.wf, Instr.sem, descrWf] at h ⊢ <;> simp_all [Bool.and_eq_true]

public theorem ins_use_descr {fns : Array FnInfo} {caller : FnInfo} {ins : Instr} {p : Nat → Bool}
    (h : forEachUse fns caller ins p = true) : descrUse fns caller ins.sem p = true := by
  cases ins with
  | call fnIdx argBase retBase =>
    dsimp only [forEachUse, Instr.sem, descrUse] at h ⊢ <;> exact h
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    dsimp only [forEachUse, Instr.sem, descrUse] at h ⊢ <;> exact h
  | _ =>
    dsimp only [forEachUse, Instr.sem, descrUse] at h ⊢ <;> exact h

public theorem ins_def_descr (fns : Array FnInfo) (ins : Instr) (v : Nat) :
    isDefSlot fns ins v = descrDef fns ins.sem v := by
  cases ins <;> rfl

public theorem ins_remap_descr (pm : Array Nat) (e ne : Nat) (ins : Instr) :
    (remapInstr pm e ne ins).sem = descrRemap pm e ne ins.sem := by
  cases ins <;> rfl

public theorem ins_tgt_descr (ins : Instr) : instrTgt? ins = descrTgt? ins.sem := by
  cases ins <;> rfl

public theorem ins_isTerm_descr (ins : Instr) : isTerm ins = descrIsTerm ins.sem := by
  cases ins <;> rfl

public theorem descr_succ_fall {entry codeLen k : Nat} {ins : Instr}
    (hnt : descrIsTerm ins.sem = false) (hk1 : k + 1 < codeLen) :
    k + 1 ∈ instrSuccs entry codeLen k ins := by
  rw [← ins_isTerm_descr] at hnt
  cases ins <;> first
    | exact Bool.noConfusion hnt
    | (change k + 1 ∈ if k + 1 < codeLen then [k + 1] else []
       simp only [hk1, ↓reduceIte]; exact List.mem_cons_self)
    | (change k + 1 ∈ if k + 1 < codeLen then [k + 1, _] else [_]
       simp only [hk1, ↓reduceIte]; exact List.mem_cons_self)

public theorem descr_succ_tgt {entry codeLen k : Nat} {ins : Instr} {tgt : UInt32}
    (ht : descrTgt? ins.sem = some tgt) :
    tgt.toNat - entry ∈ instrSuccs entry codeLen k ins := by
  rw [← ins_tgt_descr] at ht
  cases ins <;> dsimp only [instrTgt?] at ht <;> cases ht <;>
    (dsimp only [instrSuccs]
     first
     | exact List.mem_cons_self
     | (by_cases hk1 : k + 1 < codeLen
        · simp only [hk1, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · simp only [hk1, ↓reduceIte]; exact List.mem_cons_self))

public theorem tgt_new_u32 {P : Prog} (ctx : FuseCtx P) {idx : Nat} (hidx : idx < P.fns.size)
    {off : Nat} (hoff : off < (ctx.b hidx).slice.size)
    (hboff : (ctx.b hidx).bounds.getD off false = true) :
    (UInt32.ofNat ((ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD off 0)).toNat =
      (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD off 0 := by
  have hsc := (ctx.build_ok hidx).scan_ok
  rw [ctx.build_fn_eq hidx] at hsc
  obtain ⟨_, _, _, _, _, _, _, _, hallN⟩ := verifyScan_spec hsc
  have h1 := (allBelow_iff (ctx.b hidx).slice.size _).mp hallN off hoff
  simp only [show (!(ctx.b hidx).bounds.getD off false) = false by simp [hboff],
    Bool.false_eq_true, ↓reduceIte] at h1
  cases hpre : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD off 0]? with
  | none => rw [hpre] at h1; cases h1
  | some _ =>
    have hpm_lt : (ctx.b hidx).pcMap.getD off 0 < (ctx.b hidx).pre.size := by
      rcases Nat.lt_or_ge ((ctx.b hidx).pcMap.getD off 0) (ctx.b hidx).pre.size with hlt | hge
      · exact hlt
      · rw [Array.getElem?_eq_none hge] at hpre; cases hpre
    have hle_tot : prefixPreSize ctx.builds idx + (ctx.b hidx).pre.size ≤
        prefixPreSize ctx.builds ctx.builds.size := by
      rw [← prefixPreSize_succ (ctx.builds_sz ▸ hidx)]
      exact prefixPreSize_le_full ctx.builds (idx + 1) (ctx.builds_sz ▸ hidx)
    have htot_pref : prefixPreSize ctx.builds ctx.builds.size < 2 ^ 32 := by
      rw [prefixPreSize_full, ← ctx.tot_eq]; exact ctx.tot_lt
    have h32 : (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD off 0 < 2 ^ 32 := by
      rw [ctx.fn'_entry hidx]; omega
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32]

private theorem frameAgree_set2_both {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    {d0 d1 : Slot} (hd0 : d0.toNat < ns) (hd1 : d1.toNat < ns) (r0 r1 : UInt64)
    (hstep : ∀ v, v < ns → row'.getD v false = true → v ≠ d0.toNat → v ≠ d1.toNat →
      row.getD v false = true) :
    FrameAgree ns row'
      (AVM.frameSet (AVM.frameSet f d0 r0) d1 r1)
      (AVM.frameSet (AVM.frameSet f' d0 r0) d1 r1) := by
  refine ⟨by simpa [AVM.frameSet] using ha.f_len, by simpa [AVM.frameSet] using ha.f'_len,
    hrow', ?_⟩
  intro v hv hr'
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  have hfl0 : d0.toNat < f.length := by rw [ha.f_len]; exact hd0
  have hf'l0 : d0.toNat < f'.length := by rw [ha.f'_len]; exact hd0
  have hfl1 : d1.toNat < f.length := by rw [ha.f_len]; exact hd1
  have hf'l1 : d1.toNat < f'.length := by rw [ha.f'_len]; exact hd1
  by_cases h1 : d1.toNat = v
  · rw [← h1]; simp [hfl1, hf'l1]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
      ite_eq_right_iff.mpr (fun h => absurd h h1)]
    by_cases h0 : d0.toNat = v
    · rw [← h0]; simp [hfl0, hf'l0]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
        ite_eq_right_iff.mpr (fun h => absurd h h0)]
      simpa [List.getD_eq_getElem?_getD] using
        ha.agree v hv (hstep v hv hr' (Ne.symm h0) (Ne.symm h1))

private def isPureDescr : Descr → Bool
  | .const .. | .stackAddr .. | .un .. | .bin .. | .binI .. | .binTrap ..
  | .tern .. | .bin2 .. | .tern2 .. => true
  | _ => false

private def isMemDescr : Descr → Bool
  | .ld .. | .st .. | .ldx .. | .stx .. | .ldd .. | .std .. => true
  | _ => false

private def isCtrlDescr : Descr → Bool
  | .br .. | .brc .. | .brcI .. | .brv .. | .incbr ..
  | .call .. | .callTable .. | .ret .. | .trap => true
  | _ => false

private theorem fuseCtx_sameStackMeta {P : Prog} (ctx : FuseCtx P) :
    SameStackMeta P ctx.P' := by
  refine sameStackMeta_of_gated ctx.P'_fns_sz ?_ rfl rfl
  refine checkFnContig_of_prefix ctx.P'.fns (prefixPreSize ctx.builds) (by simp [prefixPreSize]) ?_
  intro i hi
  have hip : i < P.fns.size := ctx.P'_fns_sz ▸ hi
  have hib : i < ctx.builds.size := ctx.builds_sz ▸ hip
  have hpre_pos := (verifyScan_spec (ctx.build_ok hip).scan_ok).2.1
  refine ⟨?_, ctx.fn'_entry hip, ?_⟩
  · rw [ctx.fn'_codeLen hip]; exact hpre_pos
  · rw [ctx.fn'_codeLen hip]; exact prefixPreSize_succ hib

private theorem stackRel_L_pcListRel {P : Prog} (ctx : FuseCtx P)
    {r : Nat} {stk stk' : List AVM.SavedFrame} (h : StackRel_L ctx r stk stk') :
    PcListRel P ctx.P' (stk.map (·.pc)) (stk'.map (·.pc)) := by
  induction h with
  | nil => exact .nil
  | @cons _ idx hidx k sf sf' _ _ hk hb hpc hpc' _ _ _ _ _ _ _ _ ih =>
    obtain ⟨hj, _, _⟩ := verifyScan_at ctx hidx hk hb
    have hk_cl : k < P.fns[idx].codeLen.toNat := ctx.slice_sz hidx ▸ hk
    have hj_cl : (ctx.b hidx).pcMap.getD k 0 < (ctx.fn' hidx).codeLen.toNat :=
      (ctx.fn'_codeLen hidx).symm ▸ hj
    have h1 : P.fns[idx].entry.toNat ≤ sf.pc := by rw [hpc]; exact Nat.le_add_right _ _
    have h2 : sf.pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
      rw [hpc]; exact Nat.add_lt_add_left hk_cl _
    have h3 : (ctx.fn' hidx).entry.toNat ≤ sf'.pc := by rw [hpc']; exact Nat.le_add_right _ _
    have h4 : sf'.pc < (ctx.fn' hidx).entry.toNat + (ctx.fn' hidx).codeLen.toNat := by
      rw [hpc']; exact Nat.add_lt_add_left hj_cl _
    exact .cons ⟨idx, hidx, _, h1, h2, h3, h4⟩ ih

private theorem step_len1_pure {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size)
    (hpm_lt : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hfall : k + 1 < (ctx.b hidx).slice.size →
      (ctx.b hidx).bounds.getD (k + 1) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (hdwf : descrWf P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk).sem = true)
    (hduse : descrUse P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk).sem
      (fun u => ((ctx.b hidx).liveIn.getD k #[]).getD u false) = true)
    (hfall_ok : ∀ (hnt : descrIsTerm ((ctx.b hidx).slice[k]'hk).sem = false),
      ∃ hk1 : k + 1 < (ctx.b hidx).slice.size,
        k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k
          ((ctx.b hidx).slice[k]'hk))
    (hpure : isPureDescr ((ctx.b hidx).slice[k]'hk).sem = true) :
    (AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .trap ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .trap) ∨
    (∃ s₁ s₁', AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .next s₁ ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .next s₁' ∧
      StateRel_L ctx s₁ s₁') := by
  have hdef_eq : ∀ v, isDefSlot P.fns ((ctx.b hidx).slice[k]'hk) v =
      descrDef P.fns ((ctx.b hidx).slice[k]'hk).sem v :=
    fun v => ins_def_descr P.fns _ v
  cases hsem : ((ctx.b hidx).slice[k]'hk).sem with
  | const dst v =>
    rw [hsem] at hdwf; dsimp only [descrWf] at hdwf; simp only [decide_eq_true_eq] at hdwf
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set_both hfa hrow1 hdwf v fun u hu hr' hne =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | stackAddr dst off =>
    rw [hsem] at hdwf; dsimp only [descrWf] at hdwf; simp only [decide_eq_true_eq] at hdwf
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    have hk_cl : k < P.fns[idx].codeLen.toNat := ctx.slice_sz hidx ▸ hk
    have hj_cl : (ctx.b hidx).pcMap.getD k 0 < (ctx.fn' hidx).codeLen.toNat :=
      (ctx.fn'_codeLen hidx).symm ▸ hpm_lt
    have h1 : P.fns[idx].entry.toNat ≤ s.pc := by rw [hs_pc]; exact Nat.le_add_right _ _
    have h2 : s.pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat := by
      rw [hs_pc]; exact Nat.add_lt_add_left hk_cl _
    have h3 : (ctx.fn' hidx).entry.toNat ≤ s'.pc := by rw [hs'_pc]; exact Nat.le_add_right _ _
    have h4 : s'.pc < (ctx.fn' hidx).entry.toNat + (ctx.fn' hidx).codeLen.toNat := by
      rw [hs'_pc]; exact Nat.add_lt_add_left hj_cl _
    have hsp := (fuseCtx_sameStackMeta ctx).evalSp_eq
      ⟨idx, hidx, _, h1, h2, h3, h4⟩
      (stackRel_L_pcListRel ctx hstk)
    dsimp only [descrRemap, AVM.dstep]
    rw [hsp]
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set_both hfa hrow1 hdwf _ fun u hu hr' hne =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | un f dst a =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.2 hduse]
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set_both hfa hrow1 hdwf.1 _ fun u hu hr' hne =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | bin f dst a b =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.1.2 hduse.1, frameAgree_get hfa hdwf.2 hduse.2]
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set_both hfa hrow1 hdwf.1.1 _ fun u hu hr' hne =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | binI f dst a imm =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.2 hduse]
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set_both hfa hrow1 hdwf.1 _ fun u hu hr' hne =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | binTrap f dst a b =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.1.2 hduse.1, frameAgree_get hfa hdwf.2 hduse.2]
    cases hres : f (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b) with
    | none => left; exact ⟨rfl, rfl⟩
    | some v =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
      exact frameAgree_set_both hfa hrow1 hdwf.1.1 v fun u hu hr' hne =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | tern f dst c a b =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.1.1.2 hduse.1.1, frameAgree_get hfa hdwf.1.2 hduse.1.2,
      frameAgree_get hfa hdwf.2 hduse.2]
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set_both hfa hrow1 hdwf.1.1.1 _ fun u hu hr' hne =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | bin2 f d0 d1 a b =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.1.2 hduse.1, frameAgree_get hfa hdwf.2 hduse.2]
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set2_both hfa hrow1 hdwf.1.1.1 hdwf.1.1.2 _ _ fun u hu hr' hne0 hne1 =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; simp [hne0, hne1])
  | tern2 f d0 d1 a b c =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]
    rw [frameAgree_get hfa hdwf.1.1.2 hduse.1.1, frameAgree_get hfa hdwf.1.2 hduse.1.2,
      frameAgree_get hfa hdwf.2 hduse.2]
    obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
    obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
    obtain ⟨hb1, hpm1⟩ := hfall hk1
    right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
      by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    exact frameAgree_set2_both hfa hrow1 hdwf.1.1.1.1 hdwf.1.1.1.2 _ _ fun u hu hr' hne0 hne1 =>
      hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; simp [hne0, hne1])
  | _ => rw [hsem] at hpure; dsimp only [isPureDescr] at hpure; cases hpure

private theorem step_len1_mem {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hfall : k + 1 < (ctx.b hidx).slice.size →
      (ctx.b hidx).bounds.getD (k + 1) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (hdwf : descrWf P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk).sem = true)
    (hduse : descrUse P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk).sem
      (fun u => ((ctx.b hidx).liveIn.getD k #[]).getD u false) = true)
    (hfall_ok : ∀ (hnt : descrIsTerm ((ctx.b hidx).slice[k]'hk).sem = false),
      ∃ hk1 : k + 1 < (ctx.b hidx).slice.size,
        k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k
          ((ctx.b hidx).slice[k]'hk))
    (hmk : isMemDescr ((ctx.b hidx).slice[k]'hk).sem = true) :
    (AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .trap ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .trap) ∨
    (∃ s₁ s₁', AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .next s₁ ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .next s₁' ∧
      StateRel_L ctx s₁ s₁') := by
  have hdef_eq : ∀ v, isDefSlot P.fns ((ctx.b hidx).slice[k]'hk) v =
      descrDef P.fns ((ctx.b hidx).slice[k]'hk).sem v :=
    fun v => ins_def_descr P.fns _ v
  cases hsem : ((ctx.b hidx).slice[k]'hk).sem with
  | ld bytes isBool dst a mask =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [frameAgree_get hfa hdwf.2 hduse]
    cases hl : AVM.memLoad s'.mem bytes isBool (AVM.frameGet s'.frame a) mask with
    | none => left; exact ⟨rfl, rfl⟩
    | some v =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
      exact frameAgree_set_both hfa hrow1 hdwf.1 v fun u hu hr' hne =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | st bytes v a =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [frameAgree_get hfa hdwf.1 hduse.1, frameAgree_get hfa hdwf.2 hduse.2]
    cases hs : AVM.memStore s'.mem bytes (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame v) with
    | none => left; exact ⟨rfl, rfl⟩
    | some m' =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
      exact frameAgree_mono hfa hrow1 fun u hu hr' =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl)
  | ldx bytes scale dst b i disp mask =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [frameAgree_get hfa hdwf.1.2 hduse.1, frameAgree_get hfa hdwf.2 hduse.2]
    cases hl : AVM.memLoad s'.mem bytes false
        (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< scale) + disp) mask with
    | none => left; exact ⟨rfl, rfl⟩
    | some v =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
      exact frameAgree_set_both hfa hrow1 hdwf.1.1 v fun u hu hr' hne =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | stx bytes scale v b i disp =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [frameAgree_get hfa hdwf.1.1 hduse.1.1, frameAgree_get hfa hdwf.1.2 hduse.1.2,
      frameAgree_get hfa hdwf.2 hduse.2]
    cases hs : AVM.memStore s'.mem bytes
        (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< scale) + disp)
        (AVM.frameGet s'.frame v) with
    | none => left; exact ⟨rfl, rfl⟩
    | some m' =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
      exact frameAgree_mono hfa hrow1 fun u hu hr' =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl)
  | ldd bytes dst b disp mask =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [frameAgree_get hfa hdwf.2 hduse]
    cases hl : AVM.memLoad s'.mem bytes false (AVM.frameGet s'.frame b + disp) mask with
    | none => left; exact ⟨rfl, rfl⟩
    | some v =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
      exact frameAgree_set_both hfa hrow1 hdwf.1 v fun u hu hr' hne =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne)
  | std bytes v b disp =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [frameAgree_get hfa hdwf.1 hduse.1, frameAgree_get hfa hdwf.2 hduse.2]
    cases hs : AVM.memStore s'.mem bytes (AVM.frameGet s'.frame b + disp)
        (AVM.frameGet s'.frame v) with
    | none => left; exact ⟨rfl, rfl⟩
    | some m' =>
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      right; refine ⟨_, _, rfl, rfl, idx, hidx, k + 1, hk1, hb1, by dsimp only; omega,
        by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
      exact frameAgree_mono hfa hrow1 fun u hu hr' =>
        hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl)
  | _ => rw [hsem] at hmk; dsimp only [isMemDescr] at hmk; cases hmk

private theorem step_len1_ctrl {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size)
    (_hb : (ctx.b hidx).bounds.getD k false = true)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hfall : k + 1 < (ctx.b hidx).slice.size →
      (ctx.b hidx).bounds.getD (k + 1) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (hdwf : descrWf P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk).sem = true)
    (hduse : descrUse P.fns P.fns[idx] ((ctx.b hidx).slice[k]'hk).sem
      (fun u => ((ctx.b hidx).liveIn.getD k #[]).getD u false) = true)
    (hfall_ok : ∀ (hnt : descrIsTerm ((ctx.b hidx).slice[k]'hk).sem = false),
      ∃ hk1 : k + 1 < (ctx.b hidx).slice.size,
        k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k
          ((ctx.b hidx).slice[k]'hk))
    (htgt_ok : ∀ tgt, descrTgt? ((ctx.b hidx).slice[k]'hk).sem = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hct : isCtrlDescr ((ctx.b hidx).slice[k]'hk).sem = true) :
    (∃ res m, AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .done res m ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .done res m) ∨
    (AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .trap ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .trap) ∨
    (∃ s₁ s₁', AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s = .next s₁ ∧
      AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.fn' hidx).entry.toNat ((ctx.b hidx).slice[k]'hk).sem) s' = .next s₁' ∧
      StateRel_L ctx s₁ s₁') := by
  have hdef_eq : ∀ v, isDefSlot P.fns ((ctx.b hidx).slice[k]'hk) v =
      descrDef P.fns ((ctx.b hidx).slice[k]'hk).sem v :=
    fun v => ins_def_descr P.fns _ v
  cases hsem : ((ctx.b hidx).slice[k]'hk).sem with
  | br cond tgt =>
    obtain ⟨htge, htoff, hboff⟩ := htgt_ok tgt (by rw [hsem]; rfl)
    have hmem_t : tgt.toNat - P.fns[idx].entry.toNat ∈
        instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k ((ctx.b hidx).slice[k]'hk) :=
      descr_succ_tgt (by rw [hsem]; rfl)
    obtain ⟨_, hrow_t, hlive_t⟩ := ctx.liveSucc_at hidx hk hmem_t
    have htgt32 := tgt_new_u32 ctx hidx htoff hboff
    cases cond with
    | none =>
      right; right; refine ⟨_, _, rfl, rfl, idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
        htoff, hboff, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
      exact frameAgree_mono hfa hrow_t fun u hu hr' =>
        hlive_t u hu hr' (by rw [hdef_eq, hsem]; rfl)
    | some c =>
      rw [hsem] at hdwf hduse
      dsimp only [descrWf, descrUse] at hdwf hduse; simp only [decide_eq_true_eq] at hdwf
      have hce := frameAgree_get hfa hdwf hduse
      by_cases hc : AVM.frameGet s'.frame c != 0
      · have hs1 : AVM.dstep P (Descr.br (some c) tgt) s = .next { s with pc := tgt.toNat } := by
          dsimp only [AVM.dstep]; rw [hce]; simp only [hc, ↓reduceIte]
        have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
            (ctx.fn' hidx).entry.toNat (Descr.br (some c) tgt)) s' =
            .next { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
              (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
          dsimp only [descrRemap, AVM.dstep]; simp only [hc, ↓reduceIte]
        exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
          idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, htoff, hboff, by dsimp only; omega, htgt32,
          hs_rc, hs'_rc, hmem, frameAgree_mono hfa hrow_t fun u hu hr' =>
            hlive_t u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩)
      · have hcf : (AVM.frameGet s'.frame c != 0) = false := Bool.eq_false_iff.mpr hc
        obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
        obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
        obtain ⟨hb1, hpm1⟩ := hfall hk1
        have hs1 : AVM.dstep P (Descr.br (some c) tgt) s = .next { s with pc := s.pc + 1 } := by
          dsimp only [AVM.dstep]; rw [hce]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
            (ctx.fn' hidx).entry.toNat (Descr.br (some c) tgt)) s' =
            .next { s' with pc := s'.pc + 1 } := by
          dsimp only [descrRemap, AVM.dstep]; simp only [hcf, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (Or.inr ⟨_, _, hs1, hs1', idx, hidx, k + 1, hk1, hb1,
          by dsimp only; omega, by dsimp only; rw [hpm1]; omega, hs_rc, hs'_rc, hmem,
          frameAgree_mono hfa hrow1 fun u hu hr' =>
            hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩)
  | brc p a b tgt =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    have hae := frameAgree_get hfa hdwf.1 hduse.1
    have hbe := frameAgree_get hfa hdwf.2 hduse.2
    obtain ⟨htge, htoff, hboff⟩ := htgt_ok tgt (by rw [hsem]; rfl)
    have hmem_t := descr_succ_tgt (entry := P.fns[idx].entry.toNat)
      (codeLen := (ctx.b hidx).slice.size) (k := k) (by rw [hsem]; rfl)
    obtain ⟨_, hrow_t, hlive_t⟩ := ctx.liveSucc_at hidx hk hmem_t
    have htgt32 := tgt_new_u32 ctx hidx htoff hboff
    by_cases hp : p (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b) = true
    · have hs1 : AVM.dstep P (Descr.brc p a b tgt) s = .next { s with pc := tgt.toNat } := by
        dsimp only [AVM.dstep]; rw [hae, hbe]; simp only [hp, ↓reduceIte]
      have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (Descr.brc p a b tgt)) s' =
          .next { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
            (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
        dsimp only [descrRemap, AVM.dstep]; simp only [hp, ↓reduceIte]
      exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
        idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, htoff, hboff, by dsimp only; omega, htgt32,
        hs_rc, hs'_rc, hmem, frameAgree_mono hfa hrow_t fun u hu hr' =>
          hlive_t u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩)
    · have hpf : p (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b) = false :=
        Bool.eq_false_iff.mpr hp
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      have hs1 : AVM.dstep P (Descr.brc p a b tgt) s = .next { s with pc := s.pc + 1 } := by
        dsimp only [AVM.dstep]; rw [hae, hbe]; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (Descr.brc p a b tgt)) s' =
          .next { s' with pc := s'.pc + 1 } := by
        dsimp only [descrRemap, AVM.dstep]; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
        idx, hidx, k + 1, hk1, hb1, by dsimp only; omega, by dsimp only; rw [hpm1]; omega,
        hs_rc, hs'_rc, hmem, frameAgree_mono hfa hrow1 fun u hu hr' =>
          hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩)
  | brcI p a imm tgt =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; rw [decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse
    have hae := frameAgree_get hfa hdwf hduse
    obtain ⟨htge, htoff, hboff⟩ := htgt_ok tgt (by rw [hsem]; rfl)
    have hmem_t := descr_succ_tgt (entry := P.fns[idx].entry.toNat)
      (codeLen := (ctx.b hidx).slice.size) (k := k) (by rw [hsem]; rfl)
    obtain ⟨_, hrow_t, hlive_t⟩ := ctx.liveSucc_at hidx hk hmem_t
    have htgt32 := tgt_new_u32 ctx hidx htoff hboff
    by_cases hp : p (AVM.frameGet s'.frame a) imm = true
    · have hs1 : AVM.dstep P (Descr.brcI p a imm tgt) s = .next { s with pc := tgt.toNat } := by
        dsimp only [AVM.dstep]; rw [hae]; simp only [hp, ↓reduceIte]
      have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (Descr.brcI p a imm tgt)) s' =
          .next { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
            (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
        dsimp only [descrRemap, AVM.dstep]; simp only [hp, ↓reduceIte]
      exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
        idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, htoff, hboff, by dsimp only; omega, htgt32,
        hs_rc, hs'_rc, hmem, frameAgree_mono hfa hrow_t fun u hu hr' =>
          hlive_t u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩)
    · have hpf : p (AVM.frameGet s'.frame a) imm = false := Bool.eq_false_iff.mpr hp
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      have hs1 : AVM.dstep P (Descr.brcI p a imm tgt) s = .next { s with pc := s.pc + 1 } := by
        dsimp only [AVM.dstep]; rw [hae]; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (Descr.brcI p a imm tgt)) s' =
          .next { s' with pc := s'.pc + 1 } := by
        dsimp only [descrRemap, AVM.dstep]; simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
        idx, hidx, k + 1, hk1, hb1, by dsimp only; omega, by dsimp only; rw [hpm1]; omega,
        hs_rc, hs'_rc, hmem, frameAgree_mono hfa hrow1 fun u hu hr' =>
          hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩)
  | brv p b i tgt =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    have hbe := frameAgree_get hfa hdwf.1 hduse.1
    have hie := frameAgree_get hfa hdwf.2 hduse.2
    dsimp only [descrRemap, AVM.dstep]; rw [hmem]
    rw [hbe, hie]
    cases hl : AVM.memLoad s'.mem 1 false
        (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i) 0xff with
    | none => right; left; exact ⟨rfl, rfl⟩
    | some v =>
      obtain ⟨htge, htoff, hboff⟩ := htgt_ok tgt (by rw [hsem]; rfl)
      have hmem_t := descr_succ_tgt (entry := P.fns[idx].entry.toNat)
        (codeLen := (ctx.b hidx).slice.size) (k := k) (by rw [hsem]; rfl)
      obtain ⟨_, hrow_t, hlive_t⟩ := ctx.liveSucc_at hidx hk hmem_t
      have htgt32 := tgt_new_u32 ctx hidx htoff hboff
      by_cases hp : p v = true
      · simp only [hp, ↓reduceIte]
        right; right; refine ⟨_, _, rfl, rfl,
          idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, htoff, hboff, by dsimp only; omega, htgt32,
          hs_rc, hs'_rc, rfl, frameAgree_mono hfa hrow_t fun u hu hr' =>
            hlive_t u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩
      · have hpf : p v = false := Bool.eq_false_iff.mpr hp
        obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
        obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
        obtain ⟨hb1, hpm1⟩ := hfall hk1
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        right; right; refine ⟨_, _, rfl, rfl,
          idx, hidx, k + 1, hk1, hb1, by dsimp only; omega, by dsimp only; rw [hpm1]; omega,
          hs_rc, hs'_rc, rfl, frameAgree_mono hfa hrow1 fun u hu hr' =>
            hlive1 u hu hr' (by rw [hdef_eq, hsem]; rfl), hstk⟩
  | incbr i lim tgt =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    have hi_eq := frameAgree_get hfa hdwf.1 hduse.1
    have hlim_eq : AVM.frameGet (AVM.frameSet s.frame i (AVM.frameGet s'.frame i + 1)) lim =
        AVM.frameGet (AVM.frameSet s'.frame i (AVM.frameGet s'.frame i + 1)) lim := by
      by_cases hli : i = lim
      · subst hli; simp [frameGet_frameSet_self, hfa.f_len, hfa.f'_len, hdwf.1]
      · simp [frameGet_set_ne _ (Ne.symm hli), frameAgree_get hfa hdwf.2 hduse.2]
    obtain ⟨htge, htoff, hboff⟩ := htgt_ok tgt (by rw [hsem]; rfl)
    have hmem_t := descr_succ_tgt (entry := P.fns[idx].entry.toNat)
      (codeLen := (ctx.b hidx).slice.size) (k := k) (by rw [hsem]; rfl)
    obtain ⟨_, hrow_t, hlive_t⟩ := ctx.liveSucc_at hidx hk hmem_t
    have htgt32 := tgt_new_u32 ctx hidx htoff hboff
    let vi := AVM.frameGet s'.frame i + 1
    let vlim := AVM.frameGet (AVM.frameSet s'.frame i vi) lim
    by_cases hlt : vi < vlim
    · have hs1 : AVM.dstep P (Descr.incbr i lim tgt) s =
          .next { s with pc := tgt.toNat, frame := AVM.frameSet s.frame i vi } := by
        dsimp only [AVM.dstep]; rw [hi_eq, hlim_eq]; simp only [vi, vlim, hlt, ↓reduceIte]
      let tgtNew := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat
      have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (Descr.incbr i lim tgt)) s' =
          .next { s' with pc := tgtNew, frame := AVM.frameSet s'.frame i vi } := by
        dsimp only [descrRemap, AVM.dstep]; simp only [vi, vlim, hlt, tgtNew, ↓reduceIte]
      exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
        idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, htoff, hboff, by dsimp only; omega, htgt32,
        hs_rc, hs'_rc, hmem, frameAgree_set_both hfa hrow_t hdwf.1 vi fun u hu hr' hne =>
          hlive_t u hu hr' (by
            rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne), hstk⟩)
    · obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      have hs1 : AVM.dstep P (Descr.incbr i lim tgt) s =
          .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame i vi } := by
        dsimp only [AVM.dstep]; rw [hi_eq, hlim_eq]; simp only [vi, vlim, hlt, ↓reduceIte]
      have hs1' : AVM.dstep ctx.P' (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (Descr.incbr i lim tgt)) s' =
          .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame i vi } := by
        dsimp only [descrRemap, AVM.dstep]; simp only [vi, vlim, hlt, ↓reduceIte]
      exact Or.inr (Or.inr ⟨_, _, hs1, hs1',
        idx, hidx, k + 1, hk1, hb1, by dsimp only; omega, by dsimp only; rw [hpm1]; omega,
        hs_rc, hs'_rc, hmem, frameAgree_set_both hfa hrow1 hdwf.1 vi fun u hu hr' hne =>
          hlive1 u hu hr' (by
            rw [hdef_eq, hsem]; dsimp only [descrDef]; exact beq_false_of_ne hne), hstk⟩)
  | call fnIdx argBase retBase =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf, descrUse] at hdwf hduse
    cases hfn : P.fns[fnIdx.toNat]? with
    | none => rw [hfn] at hdwf; cases hdwf
    | some callee =>
      rw [hfn] at hdwf hduse
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
      have hcidx : fnIdx.toNat < P.fns.size := by
        rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with hlt | hge
        · exact hlt
        · rw [Array.getElem?_eq_none hge] at hfn; cases hfn
      have hce : callee = P.fns[fnIdx.toNat] := by
        rw [Array.getElem?_eq_getElem hcidx] at hfn; exact (Option.some.inj hfn).symm
      subst hce
      have hfn' : ctx.P'.fns[fnIdx.toNat]? = some (ctx.fn' hcidx) :=
        Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hcidx)
      have hargs : AVM.readSlice s.frame argBase.toNat P.fns[fnIdx.toNat].arity.toNat =
          AVM.readSlice s'.frame argBase.toNat (ctx.fn' hcidx).arity.toNat := by
        rw [ctx.fn'_arity hcidx]
        exact frameAgree_readSlice hfa argBase.toNat P.fns[fnIdx.toNat].arity.toNat hdwf.1 hduse
      have hsc_c := (ctx.build_ok hcidx).scan_ok
      rw [ctx.build_fn_eq hcidx] at hsc_c
      obtain ⟨hsl0, _, _, _, hb0, hpm0, _, _, _⟩ := verifyScan_spec hsc_c
      obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
      obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
      obtain ⟨hb1, hpm1⟩ := hfall hk1
      have hrc_c : (ctx.fn' hcidx).retCount.toNat = P.fns[fnIdx.toNat].retCount.toNat :=
        congrArg UInt16.toNat (ctx.fn'_retCount hcidx)
      dsimp only [descrRemap, AVM.dstep]; simp only [hfn, hfn']
      right; right
      refine ⟨_, _, rfl, rfl,
        fnIdx.toNat, hcidx, 0, hsl0, hb0, rfl, by dsimp only; rw [hpm0]; omega, rfl,
        hrc_c, hmem, ?_, ?_⟩
      · refine ⟨initFrame_length _ _, by rw [initFrame_length, ctx.fn'_numSlots hcidx],
          ctx.liveRow_sz hcidx hsl0, ?_⟩
        intro v _ _
        rw [hargs, ctx.fn'_numSlots hcidx]
      · refine StackRel_L.cons hidx hk1 hb1 (by dsimp only; omega)
          (by dsimp only; rw [hpm1]; omega) hs_rc hs'_rc rfl
          (by dsimp only; exact hdwf.2) hfa.f_len hfa.f'_len ?_ (hs_rc ▸ hstk)
        intro v hv hlive_k1 hnot
        dsimp only at hnot
        have hnd : isDefSlot P.fns ((ctx.b hidx).slice[k]'hk) v = false := by
          rw [hdef_eq, hsem]
          dsimp only [descrDef]; rw [hfn]; dsimp only [inRange]
          rw [Bool.eq_false_iff]; intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hnot h
        have hlive_k := hlive1 v hv hlive_k1 hnd
        exact hfa.agree v hv hlive_k
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse; simp only [Bool.and_eq_true] at hduse
    have hidx_eq := frameAgree_get hfa hdwf.1.1 hduse.1
    dsimp only [descrRemap, AVM.dstep]; rw [ctx.P'_callTables, hidx_eq]
    by_cases hv32 : (AVM.frameGet s'.frame idxSlot).toNat < 2 ^ 32
    · simp only [hv32, ↓reduceIte]
      cases htbl : P.callTables[tblIdx.toNat]? with
      | none => right; left; exact ⟨rfl, rfl⟩
      | some tbl =>
        dsimp only
        cases hfi : tbl[(AVM.frameGet s'.frame idxSlot).toNat]? with
        | none => right; left; exact ⟨rfl, rfl⟩
        | some fnIdx =>
          dsimp only
          cases hfn : P.fns[fnIdx.toNat]? with
          | none =>
            have hfn' : ctx.P'.fns[fnIdx.toNat]? = none :=
              Array.getElem?_eq_none (by
                rw [ctx.P'_fns_sz]
                exact Nat.le_of_not_lt fun h => by
                  rw [Array.getElem?_eq_getElem h] at hfn; cases hfn)
            rw [hfn']; right; left; exact ⟨rfl, rfl⟩
          | some callee =>
            dsimp only
            have hcidx : fnIdx.toNat < P.fns.size := by
              rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with hlt | hge
              · exact hlt
              · rw [Array.getElem?_eq_none hge] at hfn; cases hfn
            have hce : callee = P.fns[fnIdx.toNat] := by
              rw [Array.getElem?_eq_getElem hcidx] at hfn; exact (Option.some.inj hfn).symm
            subst hce
            have hfn' : ctx.P'.fns[fnIdx.toNat]? = some (ctx.fn' hcidx) :=
              Array.getElem?_eq_getElem (ctx.P'_fns_sz ▸ hcidx)
            rw [hfn']; dsimp only
            rw [ctx.fn'_arity hcidx, ctx.fn'_retCount hcidx]
            by_cases hsig : (P.fns[fnIdx.toNat].arity == arity &&
                P.fns[fnIdx.toNat].retCount == retCount) = true
            · simp only [hsig, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hsig
              have hargs : AVM.readSlice s.frame argBase.toNat P.fns[fnIdx.toNat].arity.toNat =
                  AVM.readSlice s'.frame argBase.toNat P.fns[fnIdx.toNat].arity.toNat := by
                rw [hsig.1]
                exact frameAgree_readSlice hfa argBase.toNat arity.toNat hdwf.1.2 hduse.2
              have hsc_c := (ctx.build_ok hcidx).scan_ok
              rw [ctx.build_fn_eq hcidx] at hsc_c
              obtain ⟨hsl0, _, _, _, hb0, hpm0, _, _, _⟩ := verifyScan_spec hsc_c
              obtain ⟨hk1, hmem_s⟩ := hfall_ok (by rw [hsem]; rfl)
              obtain ⟨_, hrow1, hlive1⟩ := ctx.liveSucc_at hidx hk hmem_s
              obtain ⟨hb1, hpm1⟩ := hfall hk1
              right; right
              refine ⟨_, _, rfl, rfl,
                fnIdx.toNat, hcidx, 0, hsl0, hb0, rfl, by dsimp only; rw [hpm0]; omega, rfl,
                rfl, hmem, ?_, ?_⟩
              · refine ⟨initFrame_length _ _, by rw [initFrame_length, ctx.fn'_numSlots hcidx],
                  ctx.liveRow_sz hcidx hsl0, ?_⟩
                intro v _ _
                rw [hargs, ctx.fn'_numSlots hcidx]
              · refine StackRel_L.cons hidx hk1 hb1 (by dsimp only; omega)
                  (by dsimp only; rw [hpm1]; omega) hs_rc hs'_rc rfl
                  (by dsimp only; rw [hsig.2]; exact hdwf.2) hfa.f_len hfa.f'_len ?_ (hs_rc ▸ hstk)
                intro v hv hlive_k1 hnot
                dsimp only at hnot
                have hnd : isDefSlot P.fns ((ctx.b hidx).slice[k]'hk) v = false := by
                  rw [hdef_eq, hsem]
                  dsimp only [descrDef, inRange]
                  rw [Bool.eq_false_iff]; intro h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                  exact hnot ⟨h.1, by rw [hsig.2]; exact h.2⟩
                exact hfa.agree v hv (hlive1 v hv hlive_k1 hnd)
            · simp only [hsig]; right; left; exact ⟨rfl, rfl⟩
    · right; left; simp [hv32]
  | ret resBase =>
    rw [hsem] at hdwf hduse
    dsimp only [descrWf] at hdwf; rw [decide_eq_true_eq] at hdwf
    dsimp only [descrUse] at hduse
    have hres : AVM.readSlice s.frame resBase.toNat s.retCount =
        AVM.readSlice s'.frame resBase.toNat s'.retCount := by
      rw [hs_rc, hs'_rc]
      exact frameAgree_readSlice hfa resBase.toNat P.fns[idx].retCount.toNat hdwf hduse
    dsimp only [descrRemap, AVM.dstep]; simp only [hmem, hres]
    cases hsk : s.stk with
    | nil =>
      cases hsk' : s'.stk with
      | nil =>
        rw [hsk, hsk'] at hstk; cases hstk
        left; exact ⟨_, _, rfl, rfl⟩
      | cons sf' rest' =>
        rw [hsk, hsk'] at hstk; cases hstk
    | cons sf rest =>
      cases hsk' : s'.stk with
      | nil =>
        rw [hsk, hsk'] at hstk; cases hstk
      | cons sf' rest' =>
        rw [hsk, hsk'] at hstk
        cases hstk with
        | @cons _ cidx hcidx ck _ _ _ _ hk_c hb_c hpc_c hpc'_c hrc_c hrc'_c hrb_c hrb_le_c
            hl1_c hl2_c hfa_c hrest_c =>
          right; right
          refine ⟨_, _, rfl, rfl,
            cidx, hcidx, ck, hk_c, hb_c, hpc_c, hpc'_c, hrc_c, hrc'_c, rfl, ?_, ?_⟩
          · refine ⟨by rw [writeSlice_length]; exact hl1_c,
              by rw [writeSlice_length]; exact hl2_c, ctx.liveRow_sz hcidx hk_c, ?_⟩
            intro v hv hlive_ck
            have hlen_res :
                (AVM.readSlice s'.frame resBase.toNat s'.retCount).length = s.retCount := by
              rw [readSlice_length, hs_rc, ← hs'_rc]
            by_cases hin : sf'.retBase.toNat ≤ v ∧ v < sf'.retBase.toNat + s.retCount
            · rw [hrb_c]
              exact writeSlice_getD_in_eq _ sf.frame sf'.frame sf'.retBase.toNat
                P.fns[cidx].numSlots.toNat v hl1_c hl2_c (by rw [← hrb_c, hlen_res]; exact hrb_le_c)
                hin.1 (by rw [hlen_res]; exact hin.2)
            · have hout : v < sf'.retBase.toNat ∨
                  sf'.retBase.toNat + (AVM.readSlice s'.frame resBase.toNat s'.retCount).length ≤
                    v := by
                rw [hlen_res]; omega
              rw [hrb_c, writeSlice_getD_out _ sf.frame sf'.retBase.toNat v hout,
                writeSlice_getD_out _ sf'.frame sf'.retBase.toNat v hout]
              exact hfa_c v hv hlive_ck (by rw [hrb_c]; exact hin)
          · rw [hrc_c]; exact hrest_c
  | trap => right; left; exact ⟨rfl, rfl⟩
  | _ => rw [hsem] at hct; dsimp only [isCtrlDescr] at hct; cases hct

public theorem step_len1_sim {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < (ctx.b hidx).slice.size)
    (hb : (ctx.b hidx).bounds.getD k false = true)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hpm_lt : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size)
    (heq : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hpm_lt = (ctx.b hidx).slice[k]'hk)
    (hfall : k + 1 < (ctx.b hidx).slice.size →
      (ctx.b hidx).bounds.getD (k + 1) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (hlast : ¬(k + 1 < (ctx.b hidx).slice.size) →
      isTerm ((ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hpm_lt) = true)
    (htgt_ok : ∀ tgt, instrTgt? ((ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hpm_lt) = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true) :
    (∃ res m, AVM.step P s = .done res m ∧ AVM.step ctx.P' s' = .done res m) ∨
    (AVM.step P s = .trap ∧ AVM.step ctx.P' s' = .trap) ∨
    (∃ s₁ s₁', AVM.step P s = .next s₁ ∧ AVM.step ctx.P' s' = .next s₁' ∧
      StateRel_L ctx s₁ s₁') := by
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx hk
  have hc2 := ctx.code'_get hidx hpm_lt
  have hpc1 : s.pc = P.fns[idx].entry.toNat + k := hs_pc
  have hpc2 : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0 := hs'_pc
  have hstep1 : AVM.step P s = AVM.dstep P ((ctx.b hidx).slice[k]'hk).sem s := by
    unfold AVM.step; rw [hpc1, hc1]
  have hstep2 : AVM.step ctx.P' s' = AVM.dstep ctx.P'
      (descrRemap (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat
        ((ctx.b hidx).slice[k]'hk).sem) s' := by
    unfold AVM.step; rw [hpc2, hc2, heq]; dsimp only; rw [ins_remap_descr]
  rw [hstep1, hstep2]
  have hdwf := ins_wf_descr hwf1
  have hduse := ins_use_descr (ctx.liveUse_at hidx hk)
  have hfall_ok : ∀ (hnt : descrIsTerm ((ctx.b hidx).slice[k]'hk).sem = false),
      ∃ hk1 : k + 1 < (ctx.b hidx).slice.size,
        k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.b hidx).slice.size k
          ((ctx.b hidx).slice[k]'hk) := by
    intro hnt
    have hlt1 : k + 1 < (ctx.b hidx).slice.size := by
      rcases Nat.lt_or_ge (k + 1) (ctx.b hidx).slice.size with hlt | hge
      · exact hlt
      · exfalso
        have htm := hlast (by omega)
        rw [heq, ins_isTerm_descr, hnt] at htm
        cases htm
    exact ⟨hlt1, descr_succ_fall hnt hlt1⟩
  have htgt_d : ∀ tgt, descrTgt? ((ctx.b hidx).slice[k]'hk).sem = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true := by
    intro tgt ht
    rw [← ins_tgt_descr, ← heq] at ht
    exact htgt_ok tgt ht
  cases hd : ((ctx.b hidx).slice[k]'hk).sem <;>
    (rw [← hd]; first
    | (have hp : isPureDescr ((ctx.b hidx).slice[k]'hk).sem = true := by rw [hd]; rfl
       rcases step_len1_pure ctx hidx hk hpm_lt hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hfall
           hdwf hduse hfall_ok hp with h | h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr h))
    | (have hm : isMemDescr ((ctx.b hidx).slice[k]'hk).sem = true := by rw [hd]; rfl
       rcases step_len1_mem ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hfall
           hdwf hduse hfall_ok hm with h | h
       · exact Or.inr (Or.inl h)
       · exact Or.inr (Or.inr h))
    | (have hc : isCtrlDescr ((ctx.b hidx).slice[k]'hk).sem = true := by rw [hd]; rfl
       exact step_len1_ctrl ctx hidx hk hb hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hfall
         hdwf hduse hfall_ok htgt_d hc))

end LeanQbe.T.FastInterp
