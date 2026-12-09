/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.LowerLemmasLoop

/-!
# Verified `RB64.Lower` Soundness, Shape & Parallel Equivalence (`RB64.LowerLemmas`)

Proves all three frozen `RB64-PR1` contracts from `RB64.Statements` strictly in `<= std3`:
* `lower_shape : LowerShape` — `FastInterp.Prog.wf`, `Prog.closed`, `fnNames`, `fns.size`,
  `findFn`, and per-function `arity`/`retCount` preservation.
* `lower_sound : LowerSound` — exact-frame forward simulation from `RB64.run` to
  `FastInterp.AVM.run`.
* `lowerPar_eq : LowerParEq` — exact equality `RB64.lowerPar R workers threshold = RB64.lower R`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Structural Preservation (`LowerShape`) -/

private theorem wfRange_of_forall {code : Array FastInterp.Instr}
    {fns : Array FastInterp.FnInfo} {caller : FastInterp.FnInfo} :
    ∀ (start count : Nat),
      (∀ m, m < count → ∃ ins, code[start + m]? = some ins ∧ ins.wf fns caller = true) →
      FastInterp.wfRange code fns caller start count = true
  | _, 0, _ => rfl
  | start, k + 1, hall => by
    obtain ⟨ins, hget, hwf⟩ := hall 0 (Nat.zero_lt_succ k)
    rw [Nat.add_zero] at hget
    unfold FastInterp.wfRange
    rw [hget]; dsimp only; rw [hwf, Bool.true_and]
    exact wfRange_of_forall (start + 1) k fun m hm => by
      have h1 := hall (m + 1) (Nat.succ_lt_succ hm)
      rwa [show start + (m + 1) = (start + 1) + m by omega] at h1

private theorem fnRemap_isTerminator {R : RB64.Prog} {P : FastInterp.Prog}
    (ctx : LowerCtx R P) {idx : Nat} (hidx : idx < R.fns.size) (ins : FastInterp.Instr) :
    (ctx.fnRemap hidx ins).isTerminator = ins.isTerminator := by
  dsimp only [LowerCtx.fnRemap]
  have h1 : (FastInterp.remapInstr (ctx.fnData hidx).pcMap (ctx.fnData hidx).rFn.entry.toNat 0
      ins).isTerminator = ins.isTerminator := remapInstr_isTerminator _ _ _ ins
  have hjmp : ∀ x t, (FastInterp.jmpSetTgt x t).isTerminator = x.isTerminator := fun x _ => by
    cases x <;> rfl
  split
  · exact h1
  · split
    · rw [hjmp, h1]
    · exact h1

private theorem lowerCtx_slice_wf {R : RB64.Prog} {P : FastInterp.Prog} (ctx : LowerCtx R P)
    {idx : Nat} (hidx : idx < R.fns.size) {k : Nat} (hk : k < (ctx.fnData hidx).slice.size) :
    ((ctx.fnData hidx).slice[k]'hk).wf R.fns (R.fns[idx]'hidx) = true := by
  have hmem : R.fns[idx]'hidx ∈ R.fns.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
  have hprops := prog_wf_fn_props ctx.hwf hmem
  have hk_cl : k < (R.fns[idx]'hidx).codeLen.toNat := by
    simpa [FnLowerData.slice, FnLowerData.rFn, extractSlice_size] using hk
  obtain ⟨ins, hget, hwf_ins⟩ := wfRange_getElem (R.fns[idx]'hidx).entry.toNat
    (R.fns[idx]'hidx).codeLen.toNat ((R.fns[idx]'hidx).entry.toNat + k)
    hprops.2.2.2.2 (by omega) (by omega)
  have hget2 := extractSlice_code_getElem? hprops.2.2.1 hk_cl
  rw [hget] at hget2; cases hget2
  exact hwf_ins

private theorem lowerCtx_wf {R : RB64.Prog} {P : FastInterp.Prog} (ctx : LowerCtx R P) :
    FastInterp.Prog.wf P = true := by
  have hRwf := ctx.hwf
  unfold RB64.Prog.wf at hRwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRwf
  obtain ⟨⟨⟨⟨hsz_eq, _⟩, _⟩, hnodup⟩, _⟩ := hRwf
  unfold FastInterp.Prog.wf
  have hcsz : P.code.size < 2 ^ 32 := ctx.hcode_sz ▸ ctx.htot
  have hfsz : P.fns.size < 2 ^ 32 := ctx.hfns_sz ▸ ctx.hfns_lt
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [ctx.hfns_sz, ctx.hfnNames, hsz_eq], hcsz⟩, hfsz⟩,
    by rw [ctx.hfnNames]; exact hnodup⟩, ?_⟩
  rw [Array.all_eq_true']
  intro pFn hpFn_mem
  obtain ⟨idx, hidx_p, hEq⟩ := Array.mem_iff_getElem.mp hpFn_mem
  subst hEq
  have hidx : idx < R.fns.size := ctx.hfns_sz ▸ hidx_p
  let d := ctx.fnData hidx
  have hpf := ctx.pFn_fields hidx
  have hmem_r : R.fns[idx]'hidx ∈ R.fns.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
  have hrp := prog_wf_fn_props ctx.hwf hmem_r
  have hsl_pos : 0 < d.slice.size := by
    dsimp only [d, FnLowerData.slice, FnLowerData.rFn]; rw [extractSlice_size]; exact hrp.2.1
  have hraw_pos : 0 < d.rawOut.size := d.loop_inv.sz_gt hsl_pos
  have hsl0_sz : d.sl0.size = d.rawOut.size := by rw [d.sl0_eq]; simp
  have hle_code := ctx.fnEntry_add_le hidx
  have hpFn_eq : P.fns[idx]'hidx_p = ctx.pFn hidx := rfl
  rw [hpFn_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hpf.1, hpf.2.1]
  dsimp only [d] at hsl0_sz hraw_pos
  refine ⟨⟨⟨by omega, hle_code⟩, ?_⟩, ?_⟩
  · rw [hpf.2.2.1, hpf.2.2.2.2]; exact hrp.2.2.2.1
  · apply wfRange_of_forall
    intro m hm
    have hm_raw : m < d.rawOut.size := by dsimp only [d]; omega
    refine ⟨ctx.fnRemap hidx (d.rawOut[m]'hm_raw), ctx.code_get_remapped hidx hm_raw, ?_⟩
    obtain ⟨c, hc, _, hfi_eq⟩ := d.loop_inv.out_origin m (Nat.zero_le _) hm_raw
    rw [hfi_eq]
    unfold chunkFi
    have hns_le : (R.fns[idx]'hidx).numSlots.toNat ≤ (ctx.pFn hidx).numSlots.toNat := by
      rw [hpf.2.2.2.2]; exact Nat.le_refl _
    cases hw : tryWindow d.slice d.targets c with
    | none =>
      exact lowerOne_wf (lowerCtx_slice_wf ctx hidx hc) ctx.fnsCompat hns_le hpf.2.2.2.1
        (ctx.fnRemap_compat hidx) (fun t htr => (ctx.fnRemapTgt_toNat hidx htr).2.2)
    | some r =>
      rcases r with ⟨len, kind, fi⟩
      have hp := tryWindow_props hw
      have hlpos : 0 < len := by have := hp.len_lo; omega
      simp only [hlpos, ↓reduceIte]
      exact tryWindow_wf hw (fun j hj ins hget => by
          have hj_lt : c + j < d.slice.size := by have := hp.in_bounds; omega
          rw [Array.getElem?_eq_getElem hj_lt, Option.some.injEq] at hget; subst hget
          exact lowerCtx_slice_wf ctx hidx hj_lt)
        hns_le (ctx.fnRemap_compat hidx)

private theorem lowerCtx_closed {R : RB64.Prog} {P : FastInterp.Prog} (ctx : LowerCtx R P)
    (hclosed : R.closed = true) : FastInterp.Prog.closed P = true := by
  unfold FastInterp.Prog.closed
  rw [Array.all_eq_true']
  intro pFn hpFn_mem
  obtain ⟨idx, hidx_p, hEq⟩ := Array.mem_iff_getElem.mp hpFn_mem
  subst hEq
  have hidx : idx < R.fns.size := ctx.hfns_sz ▸ hidx_p
  let d := ctx.fnData hidx
  have hpf := ctx.pFn_fields hidx
  have hmem_r : R.fns[idx]'hidx ∈ R.fns.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
  have hrp := prog_wf_fn_props ctx.hwf hmem_r
  have hcl_r := prog_closed_fn hclosed hmem_r
  have hsl_sz : d.slice.size = (R.fns[idx]'hidx).codeLen.toNat := extractSlice_size _ _
  have hsl_pos : 0 < d.slice.size := by omega
  have hlast_term : (d.slice[d.slice.size - 1]'(by omega)).isTerminator = true := by
    have hget := extractSlice_code_getElem? hrp.2.2.1 (k := d.slice.size - 1) (by omega)
    unfold RB64.FnInfo.closed at hcl_r
    have heq_idx : (R.fns[idx]'hidx).entry.toNat + (R.fns[idx]'hidx).codeLen.toNat - 1 =
        (R.fns[idx]'hidx).entry.toNat + (d.slice.size - 1) := by omega
    rw [heq_idx, hget] at hcl_r
    exact hcl_r
  obtain ⟨hchk_last, hwin_none⟩ := isChunkAt_last_of_term d.slice d.targets hsl_pos hlast_term
  have hfi_term : (lowerOne (d.slice[d.slice.size - 1]'(by omega))).isTerminator = true :=
    lowerOne_isTerminator hlast_term
  have hca := d.loop_inv.chunk_at (d.slice.size - 1) (by omega) hchk_last
  have hclen1 : chunkLen d.slice d.targets (d.slice.size - 1) = 1 := by
    unfold chunkLen; simp [hwin_none]
  have hcfi : chunkFi d.slice d.targets (d.slice.size - 1) (by omega) =
      lowerOne (d.slice[d.slice.size - 1]'(by omega)) := by
    unfold chunkFi; simp [hwin_none]
  have hend : d.pcMap.getD (d.slice.size - 1) 0 + 1 = d.rawOut.size :=
    hca.2.2.2 (by rw [hclen1]; omega)
  have hraw_last : d.rawOut[d.rawOut.size - 1]'(by omega) =
      lowerOne (d.slice[d.slice.size - 1]'(by omega)) := by
    have h0 := hca.2.1
    rw [hcfi, show d.pcMap.getD (d.slice.size - 1) 0 = d.rawOut.size - 1 by omega,
      Array.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  have hsl0_sz : d.sl0.size = d.rawOut.size := by rw [d.sl0_eq]; simp
  unfold FastInterp.FnInfo.closed
  have hpFn_eq : P.fns[idx]'hidx_p = ctx.pFn hidx := rfl
  rw [hpFn_eq, hpf.1, hpf.2.1]
  have hidx_p_eq : ctx.fnEntry hidx + d.sl0.size - 1 = ctx.fnEntry hidx + (d.rawOut.size - 1) := by
    omega
  have hraw_lt : d.rawOut.size - 1 < (ctx.fnData hidx).rawOut.size := by
    dsimp only [d] at hend ⊢; omega
  rw [hidx_p_eq, ctx.code_get_remapped hidx hraw_lt]; dsimp only
  rw [hraw_last, fnRemap_isTerminator ctx hidx]
  exact hfi_term

/-- PR1 headline 1: `RB64.lower` preserves well-formedness, closure, symbol table, and arities. -/
theorem lower_shape : LowerShape := by
  intro R P hwf hl
  let ctx := lowerCtx_of_lower hwf hl
  refine ⟨lowerCtx_wf ctx, fun hcl => lowerCtx_closed ctx hcl, ctx.hfnNames, ctx.hfns_sz,
    fun nm => by simp [FastInterp.Prog.findFn, RB64.Prog.findFn, ctx.hfnNames],
    ctx.fnsCompat⟩

/-! ## 2. Exact-Frame Simulation Invariant (`StackRel`, `StateRel`) & `lower_sound` -/

/-- Pointwise relation between RB64 and FastInterp call stacks (exact frame equality). -/
inductive StackRel {R : RB64.Prog} {P : FastInterp.Prog} (ctx : LowerCtx R P) :
    Nat → List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil {curRet : Nat} : StackRel ctx curRet [] []
  | cons {curRet idx : Nat} (hidx : idx < R.fns.size) {k : Nat}
      {sf sf' : AVM.SavedFrame} {rest rest' : List AVM.SavedFrame}
      (hk : k < (ctx.fnData hidx).slice.size)
      (hchk : IsChunkAt (ctx.fnData hidx).slice (ctx.fnData hidx).targets k)
      (hpc : sf.pc = (R.fns[idx]'hidx).entry.toNat + k)
      (hpc' : sf'.pc = ctx.fnEntry hidx + (ctx.fnData hidx).pcMap.getD k 0)
      (hrc : sf.retCount = (R.fns[idx]'hidx).retCount.toNat)
      (hrc' : sf'.retCount = (R.fns[idx]'hidx).retCount.toNat)
      (hrb : sf.retBase = sf'.retBase)
      (hlr : sf.frame.length = (R.fns[idx]'hidx).numSlots.toNat)
      (hframe : sf.frame = sf'.frame)
      (hrest : StackRel ctx (R.fns[idx]'hidx).retCount.toNat rest rest') :
      StackRel ctx curRet (sf :: rest) (sf' :: rest')

/-- Lockstep simulation relation between RB64 and FastInterp AVM states at chunk boundaries
(exact frame equality). -/
@[expose] def StateRel {R : RB64.Prog} {P : FastInterp.Prog} (ctx : LowerCtx R P)
    (s s' : AVM.State) : Prop :=
  ∃ (idx : Nat) (hidx : idx < R.fns.size) (k : Nat),
    k < (ctx.fnData hidx).slice.size ∧
    IsChunkAt (ctx.fnData hidx).slice (ctx.fnData hidx).targets k ∧
    s.pc = (R.fns[idx]'hidx).entry.toNat + k ∧
    s'.pc = ctx.fnEntry hidx + (ctx.fnData hidx).pcMap.getD k 0 ∧
    s.retCount = (R.fns[idx]'hidx).retCount.toNat ∧
    s'.retCount = (R.fns[idx]'hidx).retCount.toNat ∧
    s.mem = s'.mem ∧
    s.frame.length = (R.fns[idx]'hidx).numSlots.toNat ∧
    s.frame = s'.frame ∧
    StackRel ctx s.retCount s.stk s'.stk

private theorem stepPost_to_stateRel {R : RB64.Prog} {P : FastInterp.Prog}
    (ctx : LowerCtx R P) {idx : Nat} (hidx : idx < R.fns.size) {k len : Nat}
    {s s₁ s' : AVM.State}
    (hk : k < (ctx.fnData hidx).slice.size)
    (hchk : IsChunkAt (ctx.fnData hidx).slice (ctx.fnData hidx).targets k)
    (hlen : len = chunkLen (ctx.fnData hidx).slice (ctx.fnData hidx).targets k)
    (hpc : s.pc = (R.fns[idx]'hidx).entry.toNat + k)
    (hpc' : s'.pc = ctx.fnEntry hidx + (ctx.fnData hidx).pcMap.getD k 0)
    (hrc : s.retCount = (R.fns[idx]'hidx).retCount.toNat)
    (hrc' : s'.retCount = (R.fns[idx]'hidx).retCount.toNat)
    (hstk : StackRel ctx s.retCount s.stk s'.stk)
    (hfall : s₁.pc = s.pc + len → k + len < (ctx.fnData hidx).slice.size)
    {tgtMatch : UInt32 → Prop}
    (htgt_ok : ∀ tgt, tgtMatch tgt →
      ∃ j, j < len ∧ ((ctx.fnData hidx).slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
    (hpost : StepPost P (R.fns[idx]'hidx).numSlots.toNat
      (s.pc + len) (ctx.fnRemapTgt hidx) tgtMatch s s₁ s') :
    ∃ s₁' : AVM.State, FiReachIn P 1 s' s₁' ∧ StateRel ctx s₁ s₁' := by
  let d := ctx.fnData hidx
  obtain ⟨s₁', hreach, hpc_cases, hlr1, hframe1, hmem1, hrc1, hrc1', hstk1, hstk1'⟩ := hpost
  refine ⟨s₁', hreach, ?_⟩
  rcases hpc_cases with ⟨hs1_pc, hs1'_pc⟩ | ⟨tgt, htm, hs1_pc, hs1'_pc⟩
  · have hnext_lt : k + len < d.slice.size := hfall hs1_pc
    have hca := d.loop_inv.chunk_at k hk hchk
    have hpm_next := hca.2.2.1 (by rw [← hlen]; exact hnext_lt)
    rw [← hlen] at hpm_next
    refine ⟨idx, hidx, k + len, hnext_lt, hlen ▸ .step hk hchk, by rw [hs1_pc, hpc]; omega, ?_,
      by omega, by omega, hmem1, hlr1, hframe1, by rw [hrc1, hstk1, hstk1']; exact hstk⟩
    dsimp only [d] at hpm_next
    rw [hs1'_pc, hpc', hpm_next, Nat.add_assoc]
  · obtain ⟨j, hj, hbind⟩ := htgt_ok tgt htm
    have hkj : k + j < d.slice.size := by
      have hbd := (chunkLen_bounds d.slice d.targets hk).2
      dsimp only [d] at hbd ⊢
      omega
    rw [Array.getElem?_eq_getElem hkj, Option.bind_some] at hbind
    have hwf_ins := lowerCtx_slice_wf ctx hidx hkj
    have htr : RB64.tgtInRange (R.fns[idx]'hidx) tgt = true := by
      cases hi : d.slice[k + j]'hkj <;> simp only [hi, RB64.Instr.tgt?] at hbind
      all_goals try cases hbind
      all_goals
        rw [hi] at hwf_ins
        dsimp only [RB64.Instr.wf] at hwf_ins
        try simp only [Bool.and_eq_true] at hwf_ins
        first | exact hwf_ins | exact hwf_ins.2
    have htr_nat : (R.fns[idx]'hidx).entry.toNat ≤ tgt.toNat ∧
        tgt.toNat - (R.fns[idx]'hidx).entry.toNat < d.slice.size := by
      simp only [RB64.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at htr
      have hsz : d.slice.size = (R.fns[idx]'hidx).codeLen.toNat := extractSlice_size _ _
      omega
    have hhit : d.targets.getD (tgt.toNat - (R.fns[idx]'hidx).entry.toNat) false = true :=
      computeTargets_hit _ d.slice hkj hbind htr_nat.1 htr_nat.2
    have hchk_t : IsChunkAt d.slice d.targets (tgt.toNat - (R.fns[idx]'hidx).entry.toNat) :=
      isChunkAt_of_target d.slice d.targets (computeTargets_size _ _) htr_nat.2 hhit
    have htn := (ctx.fnRemapTgt_toNat hidx htr).1
    refine ⟨idx, hidx, tgt.toNat - (R.fns[idx]'hidx).entry.toNat, htr_nat.2, hchk_t,
      by omega, by rw [hs1'_pc, htn]; rfl, by omega, by omega, hmem1, hlr1, hframe1,
      by rw [hrc1, hstk1, hstk1']; exact hstk⟩

private theorem lower_sim_bcall {R : RB64.Prog} {P : FastInterp.Prog}
    (ctx : LowerCtx R P) (hclosed : R.closed = true)
    {idx : Nat} (hidx : idx < R.fns.size) {k : Nat}
    (hk : k < (ctx.fnData hidx).slice.size)
    (hchk : IsChunkAt (ctx.fnData hidx).slice (ctx.fnData hidx).targets k)
    (hnoWin : tryWindow (ctx.fnData hidx).slice (ctx.fnData hidx).targets k = none)
    {s s' : AVM.State} {fnIdx : UInt32} {ab rb : Slot}
    (hins : (ctx.fnData hidx).slice[k]'hk = .bcall fnIdx ab rb)
    (hpc : s.pc = (R.fns[idx]'hidx).entry.toNat + k)
    (hpc' : s'.pc = ctx.fnEntry hidx + (ctx.fnData hidx).pcMap.getD k 0)
    (hrc : s.retCount = (R.fns[idx]'hidx).retCount.toNat)
    (hrc' : s'.retCount = (R.fns[idx]'hidx).retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hlr : s.frame.length = (R.fns[idx]'hidx).numSlots.toNat)
    (hframe : s.frame = s'.frame)
    (hstk : StackRel ctx s.retCount s.stk s'.stk) :
    ∃ s₁ s₁' : AVM.State,
      RB64.step R s = .next s₁ ∧ AVM.step P s' = .next s₁' ∧ StateRel ctx s₁ s₁' := by
  let d := ctx.fnData hidx
  have hwf_ins := lowerCtx_slice_wf ctx hidx hk
  rw [hins] at hwf_ins
  dsimp only [RB64.Instr.wf] at hwf_ins
  have hci : fnIdx.toNat < R.fns.size := by
    cases Nat.lt_or_ge fnIdx.toNat R.fns.size with
    | inl h => exact h
    | inr h => rw [Array.getElem?_eq_none h] at hwf_ins; cases hwf_ins
  have hget_c : R.fns[fnIdx.toNat]? = some (R.fns[fnIdx.toNat]'hci) := Array.getElem?_eq_getElem hci
  have hget_pc : P.fns[fnIdx.toNat]? = some (ctx.pFn hci) :=
    Array.getElem?_eq_getElem (ctx.hfns_sz ▸ hci)
  have hpf_c := ctx.pFn_fields hci
  have hmem_r : R.fns[idx]'hidx ∈ R.fns.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
  have hrp := prog_wf_fn_props ctx.hwf hmem_r
  have hcode_r : R.code[s.pc]? = some (.bcall fnIdx ab rb) := by
    rw [hpc]
    have h1 := extractSlice_code_getElem? hrp.2.2.1
      (k := k) (by simpa [d, FnLowerData.slice, FnLowerData.rFn, extractSlice_size] using hk)
    rw [h1]; exact congrArg some hins
  have hclen1 : chunkLen d.slice d.targets k = 1 := by
    dsimp only [d]; unfold chunkLen; simp [hnoWin]
  have hcfi : chunkFi d.slice d.targets k hk = .call fnIdx ab rb := by
    dsimp only [d]; unfold chunkFi; simp [hnoWin, hins, lowerOne]
  have hcode_p : P.code[s'.pc]? = some (.call fnIdx ab rb) := by
    have hc := ctx.code_at_chunk hidx hk hchk
    dsimp only at hc
    rw [← hpc', hcfi, (ctx.fnRemap_compat hidx _).1 rfl] at hc
    exact hc
  have hnext_lt : k + 1 < d.slice.size := by
    have hcl_r := prog_closed_fn hclosed hmem_r
    have hsz : d.slice.size = (R.fns[idx]'hidx).codeLen.toNat := extractSlice_size _ _
    have hk_cl : k < (R.fns[idx]'hidx).codeLen.toNat := by dsimp only [d] at hsz; omega
    have hlt := closed_next_in_range hcl_r hrp.2.1 (by omega) (by omega) hcode_r rfl
    dsimp only [d] at hsz ⊢; omega
  have hca := d.loop_inv.chunk_at k hk hchk
  have hpm_next : d.pcMap.getD (k + 1) 0 = d.pcMap.getD k 0 + 1 := by
    have h1 := hca.2.2.1 (by rw [hclen1]; exact hnext_lt)
    dsimp only [d] at hclen1 h1 ⊢
    simpa [hclen1] using h1
  have hmem_c : R.fns[fnIdx.toNat]'hci ∈ R.fns.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hci)
  have hrp_c := prog_wf_fn_props ctx.hwf hmem_c
  have hsl_c_pos : 0 < (ctx.fnData hci).slice.size := by
    dsimp only [FnLowerData.slice, FnLowerData.rFn]; rw [extractSlice_size]; exact hrp_c.2.1
  have hpm_c0 : (ctx.fnData hci).pcMap.getD 0 0 = 0 := (ctx.fnData hci).loop_inv.pm_entry hsl_c_pos
  refine ⟨_, _, step_of_codeAt_bcall hcode_r hget_c, by
    simp only [AVM.step, hcode_p, AVM.dstep, Instr.sem, hget_pc]; rfl, ?_⟩
  refine ⟨fnIdx.toNat, hci, 0, hsl_c_pos, .self, by dsimp only; rw [Nat.add_zero],
    by dsimp only; rw [hpf_c.1, hpm_c0, Nat.add_zero], rfl,
    by dsimp only; rw [hpf_c.2.2.2.1], hmem,
    by rw [initFrame_length], ?_, ?_⟩
  · dsimp only; rw [hpf_c.2.2.2.2, hpf_c.2.2.1, hframe]
  · exact .cons hidx hnext_lt (hclen1 ▸ .step hk hchk)
      (by dsimp only; rw [hpc, Nat.add_assoc])
      (by dsimp only; rw [hpc']; dsimp only [d] at hpm_next; rw [hpm_next, Nat.add_assoc])
      hrc hrc' rfl hlr hframe (hrc ▸ hstk)

private theorem rb64_step_ne_done {R : RB64.Prog} {s : AVM.State} {ins : RB64.Instr}
    (hc : R.code[s.pc]? = some ins) (hnoRet : ∀ rb, ins ≠ .bret rb)
    {r' : List UInt64} {m'' : Mem 64} (h : RB64.step R s = .done r' m'') : False := by
  unfold RB64.step at h
  rw [hc] at h
  cases ins <;> dsimp only at h
  case bret rb => exact hnoRet rb rfl
  all_goals first
    | cases h
    | (split at h <;> cases h)

private theorem lower_sim_fuel {R : RB64.Prog} {P : FastInterp.Prog}
    (ctx : LowerCtx R P) (hclosed : R.closed = true)
    {res : List UInt64} {m' : Mem 64} :
    ∀ (bound fuel : Nat), fuel ≤ bound →
      ∀ {s s' : AVM.State}, StateRel ctx s s' →
        RB64.run R fuel s = .done res m' →
        ∃ steps, AVM.run P steps s' = .done res m'
  | 0, fuel, hle, _, _, _, hdone => by
    have hf0 : fuel = 0 := by omega
    subst hf0; cases hdone
  | bound + 1, fuel, hle, s, s', hrel, hdone => by
    obtain ⟨idx, hidx, k, hk, hchk, hpc, hpc', hrc, hrc', hmem, hlr, hframe, hstk⟩ := hrel
    let d := ctx.fnData hidx
    have hmem_r : R.fns[idx]'hidx ∈ R.fns.toList :=
      Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
    have hrp := prog_wf_fn_props ctx.hwf hmem_r
    cases hw : tryWindow d.slice d.targets k with
    | some r =>
      rcases r with ⟨len, kind, fi⟩
      have hp := tryWindow_props hw
      have hlpos : 0 < len := by have := hp.len_lo; omega
      have hclen : chunkLen d.slice d.targets k = len := by simp [chunkLen, hw, hlpos]
      have hcfi : chunkFi d.slice d.targets k hk = fi := by simp [chunkFi, hw, hlpos]
      have hpcode : P.code[s'.pc]? = some (ctx.fnRemap hidx fi) := by
        have hc := ctx.code_at_chunk hidx hk hchk
        dsimp only at hc
        rw [← hpc', hcfi] at hc
        exact hc
      obtain ⟨s₁, hrb, hpost⟩ := tryWindow_sim hw
        (fun j hj => by
          have hkj : k + j < d.slice.size := by have := hp.in_bounds; omega
          rw [hpc, Nat.add_assoc, Array.getElem?_eq_getElem hkj]
          exact extractSlice_code_getElem? hrp.2.2.1
            (by simpa [d, FnLowerData.slice, FnLowerData.rFn, extractSlice_size] using hkj))
        (fun j hj ins hget => by
          have hkj : k + j < d.slice.size := by have := hp.in_bounds; omega
          rw [Array.getElem?_eq_getElem hkj, Option.some.injEq] at hget; subst hget
          exact lowerCtx_slice_wf ctx hidx hkj)
        (ctx.fnRemap_compat hidx) hpcode hlr hframe hmem
      obtain ⟨hlen_le, hdone1⟩ := rb64_reachIn_run_done_split hrb hdone
      have hfall_w : s₁.pc = s.pc + len → k + len < d.slice.size := by
        intro _
        by_cases hlt : k + len < d.slice.size
        · exact hlt
        · exfalso
          have heq : k + len - 1 = d.slice.size - 1 := by have := hp.in_bounds; omega
          have hnt := hp.last_not_term
          have hcl_r := prog_closed_fn hclosed hmem_r
          have hget := extractSlice_code_getElem? hrp.2.2.1 (k := d.slice.size - 1)
            (by have : d.slice.size = (R.fns[idx]'hidx).codeLen.toNat := extractSlice_size _ _
                omega)
          unfold RB64.FnInfo.closed at hcl_r
          have heq_idx : (R.fns[idx]'hidx).entry.toNat + (R.fns[idx]'hidx).codeLen.toNat - 1 =
              (R.fns[idx]'hidx).entry.toNat + (d.slice.size - 1) := by
            have : d.slice.size = (R.fns[idx]'hidx).codeLen.toNat := extractSlice_size _ _; omega
          rw [heq_idx, hget] at hcl_r
          have hidx_eq : d.slice[k + len - 1]'(by have := hp.in_bounds; omega) =
              d.slice[d.slice.size - 1]'(by have := hp.in_bounds; omega) := by congr 1
          rw [hidx_eq] at hnt
          change (d.slice[d.slice.size - 1]'(by have := hp.in_bounds; omega)).isTerminator = true
            at hcl_r
          rw [hcl_r] at hnt; cases hnt
      obtain ⟨s₁', hreach1, hrel1⟩ := stepPost_to_stateRel ctx hidx hk hchk hclen.symm
        hpc hpc' hrc hrc' hstk hfall_w (fun _ h => h) hpost
      obtain ⟨steps1, hrun1⟩ :=
        lower_sim_fuel ctx hclosed bound (fuel - len) (by omega) hrel1 hdone1
      exact ⟨1 + steps1, fiReachIn_run hreach1 hrun1⟩
    | none =>
      cases fuel with
      | zero => cases hdone
      | succ fuel' =>
        have hcode_r : R.code[s.pc]? = some (d.slice[k]'hk) := by
          rw [hpc]
          exact extractSlice_code_getElem? hrp.2.2.1
            (by simpa [d, FnLowerData.slice, FnLowerData.rFn, extractSlice_size] using hk)
        have hwf_ins := lowerCtx_slice_wf ctx hidx hk
        have hclen1 : chunkLen d.slice d.targets k = 1 := by simp [chunkLen, hw]
        have hcfi : chunkFi d.slice d.targets k hk = lowerOne (d.slice[k]'hk) := by
          simp [chunkFi, hw]
        by_cases htrap : d.slice[k]'hk = .trap
        · rw [htrap] at hcode_r
          simp [RB64.run, step_of_codeAt_trap hcode_r] at hdone
        · by_cases hbcall : ∃ fnIdx ab rb, d.slice[k]'hk = .bcall fnIdx ab rb
          · rcases hbcall with ⟨fnIdx, ab, rb, hins⟩
            obtain ⟨s₁, s₁', hs_r, hs_p, hrel1⟩ := lower_sim_bcall ctx hclosed hidx hk hchk hw
              hins hpc hpc' hrc hrc' hmem hlr hframe hstk
            simp only [RB64.run, hs_r] at hdone
            obtain ⟨steps1, hrun1⟩ := lower_sim_fuel ctx hclosed bound fuel' (by omega) hrel1 hdone
            exact ⟨1 + steps1, fiReachIn_run (fiReachIn_step hs_p) hrun1⟩
          · by_cases hbret : ∃ rb, d.slice[k]'hk = .bret rb
            · rcases hbret with ⟨rb, hins⟩
              rw [hins] at hcode_r hcfi
              have hcode_p : P.code[s'.pc]? = some (.ret rb) := by
                have hc := ctx.code_at_chunk hidx hk hchk
                dsimp only at hc
                rw [← hpc', hcfi] at hc
                dsimp only [lowerOne] at hc
                rw [(ctx.fnRemap_compat hidx _).1 rfl] at hc
                exact hc
              rcases s with ⟨spc, sframe, sret, smem, sstk⟩
              rcases s' with ⟨spc', sframe', sret', smem', sstk'⟩
              dsimp only at hpc hpc' hrc hrc' hmem hlr hframe hstk hdone hcode_r hcode_p
              cases hstk with
              | nil =>
                have hs_r := step_of_codeAt_bret_nil (P := R)
                  (s := ⟨spc, sframe, sret, smem, []⟩) hcode_r rfl
                simp only [RB64.run, hs_r, AVM.RunResult.done.injEq] at hdone
                obtain ⟨rfl, rfl⟩ := hdone
                refine ⟨1, ?_⟩
                simp [AVM.run, AVM.step, hcode_p, AVM.dstep, Instr.sem, hframe, hrc, hrc', hmem]
              | @cons _ cidx hcidx ck sf sf' rest rest' hck hchk_c hpc_c hpc'_c hrc_c hrc'_c hrb_c
                  hlr_c hframe_c hrest_c =>
                have hs_r := step_of_codeAt_bret_cons (P := R)
                  (s := ⟨spc, sframe, sret, smem, sf :: rest⟩) hcode_r rfl
                simp only [RB64.run, hs_r] at hdone
                have hs_p : AVM.step P ⟨spc', sframe', sret', smem', sf' :: rest'⟩ = .next {
                    pc := sf'.pc
                    frame := AVM.writeSlice sf'.frame sf'.retBase.toNat
                      (AVM.readSlice sframe' rb.toNat sret')
                    retCount := sf'.retCount
                    mem := smem'
                    stk := rest' } := by
                  simp [AVM.step, hcode_p, AVM.dstep, Instr.sem]
                have hrel1 : StateRel ctx
                    { pc := sf.pc
                      frame := AVM.writeSlice sf.frame sf.retBase.toNat
                        (AVM.readSlice sframe rb.toNat sret)
                      retCount := sf.retCount
                      mem := smem
                      stk := rest }
                    { pc := sf'.pc
                      frame := AVM.writeSlice sf'.frame sf'.retBase.toNat
                        (AVM.readSlice sframe' rb.toNat sret')
                      retCount := sf'.retCount
                      mem := smem'
                      stk := rest' } :=
                  ⟨cidx, hcidx, ck, hck, hchk_c, hpc_c, hpc'_c, hrc_c, hrc'_c, hmem,
                    by rw [writeSlice_length, hlr_c],
                    by rw [hframe_c, hrb_c, hframe, hrc, hrc'],
                    by rw [hrc_c]; exact hrest_c⟩
                obtain ⟨steps1, hrun1⟩ :=
                  lower_sim_fuel ctx hclosed bound fuel' (by omega) hrel1 hdone
                exact ⟨1 + steps1, fiReachIn_run (fiReachIn_step hs_p) hrun1⟩
            · have hnoCall : ∀ fn ab rb, (d.slice[k]'hk) ≠ .bcall fn ab rb := fun fn ab rb h =>
                hbcall ⟨fn, ab, rb, h⟩
              have hnoRet : ∀ rb, (d.slice[k]'hk) ≠ .bret rb := fun rb h => hbret ⟨rb, h⟩
              cases hst : RB64.step R s with
              | trap => simp [RB64.run, hst] at hdone
              | done r' m'' => exact absurd hst (rb64_step_ne_done hcode_r hnoRet)
              | next s₁ =>
                simp only [RB64.run, hst] at hdone
                have hpcode :
                    P.code[s'.pc]? = some (ctx.fnRemap hidx (lowerOne (d.slice[k]'hk))) := by
                  have hc := ctx.code_at_chunk hidx hk hchk
                  dsimp only at hc
                  rw [← hpc', hcfi] at hc
                  exact hc
                have hpost := lowerOne_sim_nonCallRet hnoCall hnoRet htrap hcode_r hwf_ins
                  (ctx.fnRemap_compat hidx) hpcode hlr hframe hmem hst
                have hfall1 : s₁.pc = s.pc + 1 → k + 1 < d.slice.size := by
                  intro hs1_pc
                  have hsz : d.slice.size = (R.fns[idx]'hidx).codeLen.toNat := extractSlice_size _ _
                  have hk_cl : k < (R.fns[idx]'hidx).codeLen.toNat := by
                    dsimp only [d] at hsz; omega
                  by_cases hterm : (d.slice[k]'hk).isTerminator = true
                  · cases h_eq : d.slice[k]'hk <;> rw [h_eq] at hterm <;> try cases hterm
                    · rw [h_eq] at hcode_r hwf_ins
                      have hstep_j := step_of_codeAt_jmp hcode_r
                      rw [hstep_j, AVM.StepResult.next.injEq] at hst
                      have hs1_eq := congrArg AVM.State.pc hst.symm
                      dsimp only at hs1_eq
                      dsimp only [RB64.Instr.wf, RB64.tgtInRange] at hwf_ins
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_ins
                      dsimp only [d] at hsz ⊢; omega
                    · exact absurd h_eq (hnoRet _)
                    · exact absurd h_eq htrap
                  · have hnt : (d.slice[k]'hk).isTerminator = false := Bool.eq_false_iff.mpr hterm
                    have hcl_r := prog_closed_fn hclosed hmem_r
                    have hlt := closed_next_in_range hcl_r hrp.2.1 (by omega) (by omega) hcode_r hnt
                    dsimp only [d] at hsz ⊢; omega
                obtain ⟨s₁', hreach1, hrel1⟩ := stepPost_to_stateRel ctx hidx hk hchk hclen1.symm
                  hpc hpc' hrc hrc' hstk hfall1
                  (fun tgt htgt => ⟨0, Nat.zero_lt_one, by
                    rw [Nat.add_zero, Array.getElem?_eq_getElem hk]; exact htgt⟩)
                  hpost
                obtain ⟨steps1, hrun1⟩ :=
                  lower_sim_fuel ctx hclosed bound fuel' (by omega) hrel1 hdone
                exact ⟨1 + steps1, fiReachIn_run hreach1 hrun1⟩

private theorem findIdx?_loop_lt {α : Type} (p : α → Bool) (xs : Array α) :
    ∀ (i k : Nat), Array.findIdx?.loop p xs i = some k → k < xs.size := by
  intro i k h
  unfold Array.findIdx?.loop at h
  split at h
  · split at h
    · cases h; assumption
    · exact findIdx?_loop_lt p xs (i + 1) k h
  · cases h
termination_by i => xs.size - i

/-- PR1 headline 2: forward simulation of `RB64.lower` from `RB64.run` to `FastInterp.AVM.run`. -/
theorem lower_sound : LowerSound := by
  intro R P hwf hclosed hl entry args m m' res fuel hdone
  let ctx := lowerCtx_of_lower hwf hl
  cases hfind : R.findFn entry with
  | none =>
    exfalso
    rw [init_of_findFn_none hfind] at hdone
    cases fuel with
    | zero => cases hdone
    | succ fuel' =>
      have hnone : R.code[R.code.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
      have hst := step_of_codeAt_none (P := R)
        (s := { pc := R.code.size, frame := [], retCount := 0, mem := m, stk := [] }) hnone
      simp [RB64.run, hst] at hdone
  | some idx =>
    have hRwf := hwf
    unfold RB64.Prog.wf at hRwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hRwf
    have hidx_nm : idx < R.fnNames.size := findIdx?_loop_lt _ R.fnNames 0 idx hfind
    have hidx : idx < R.fns.size := hRwf.1.1.1.1.symm ▸ hidx_nm
    have hget_r : R.fns[idx]? = some (R.fns[idx]'hidx) := Array.getElem?_eq_getElem hidx
    have hget_p : P.fns[idx]? = some (ctx.pFn hidx) :=
      Array.getElem?_eq_getElem (ctx.hfns_sz ▸ hidx)
    have hfind_p : P.findFn entry = some idx := by
      simp only [FastInterp.Prog.findFn, ctx.hfnNames]; exact hfind
    have hinit_r : RB64.init R entry args m =
        { pc := (R.fns[idx]'hidx).entry.toNat
          frame := AVM.initFrame (R.fns[idx]'hidx).numSlots.toNat args
          retCount := (R.fns[idx]'hidx).retCount.toNat
          mem := m
          stk := [] } := init_of_findFn hfind hget_r args m
    have hinit_p : FastInterp.AVM.init P entry args m =
        { pc := (ctx.pFn hidx).entry.toNat
          frame := AVM.initFrame (ctx.pFn hidx).numSlots.toNat args
          retCount := (ctx.pFn hidx).retCount.toNat
          mem := m
          stk := [] } := by
      simp [FastInterp.AVM.init, hfind_p, hget_p]
    have hmem_r : R.fns[idx]'hidx ∈ R.fns.toList :=
      Array.mem_toList_iff.mpr (Array.getElem_mem hidx)
    have hrp := prog_wf_fn_props hwf hmem_r
    have hpf := ctx.pFn_fields hidx
    have hsl_pos : 0 < (ctx.fnData hidx).slice.size := by
      dsimp only [FnLowerData.slice, FnLowerData.rFn]; rw [extractSlice_size]; exact hrp.2.1
    have hpm0 : (ctx.fnData hidx).pcMap.getD 0 0 = 0 :=
      (ctx.fnData hidx).loop_inv.pm_entry hsl_pos
    have hrel0 : StateRel ctx (RB64.init R entry args m) (FastInterp.AVM.init P entry args m) := by
      rw [hinit_r, hinit_p]
      refine ⟨idx, hidx, 0, hsl_pos, .self, by rw [Nat.add_zero], by simp [hpf.1, hpm0], rfl,
        by simp [hpf.2.2.2.1], rfl, by rw [initFrame_length], by simp [hpf.2.2.2.2], .nil⟩
    exact lower_sim_fuel ctx hclosed fuel fuel (Nat.le_refl _) hrel0 hdone

/-! ## 3. Parallel Lowering Equivalence (`LowerParEq`) -/

private theorem lowerPar_collect_eq (R : RB64.Prog) (results : Array (Option (LowerParDone R))) :
    ∀ (rem i : Nat) (acc : Array (Array FastInterp.Instr × WindowStats)),
      R.fns.size - i ≤ rem →
      lowerParWithStats.collect R results i acc = lowerWithStats.loop R i acc
  | 0, i, acc, hrem => by
    have hge : ¬ i < R.fns.size := by omega
    unfold lowerParWithStats.collect lowerWithStats.loop
    simp only [hge, ↓reduceDIte]
  | rem + 1, i, acc, hrem => by
    unfold lowerParWithStats.collect lowerWithStats.loop
    by_cases hi : i < R.fns.size
    · simp only [hi, ↓reduceDIte]
      have hres_eq :
          (match results.getD i none with
           | some d =>
             if d.idx.1 == i then d.res
             else lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi))
           | none => lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi))) =
          lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi)) := by
        cases results.getD i none with
        | none => rfl
        | some d =>
          dsimp only
          split
          · next heq =>
            have hi_eq : d.idx.1 = i := beq_iff_eq.mp heq
            have h := d.hRes
            simpa [hi_eq] using h
          · rfl
      have hpush : acc.push
          (match results.getD i none with
           | some d =>
             if d.idx.1 == i then d.res
             else lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi))
           | none => lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi))) =
          acc.push (lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi))) :=
        congrArg acc.push hres_eq
      exact (congrArg (lowerParWithStats.collect R results (i + 1)) hpush).trans
        (lowerPar_collect_eq R results rem (i + 1)
          (acc.push (lowerFnSlice0 (R.fns[i]'hi) (extractSlice R.code (R.fns[i]'hi)))) (by omega))
    · simp only [hi, ↓reduceDIte]

/-- Parallel `RB64.lowerParWithStats` equals sequential `RB64.lowerWithStats`. -/
theorem lowerParWithStats_eq (R : RB64.Prog) (workers threshold : Nat) :
    RB64.lowerParWithStats R workers threshold = RB64.lowerWithStats R := by
  unfold RB64.lowerParWithStats RB64.lowerWithStats
  by_cases hwf : R.wf = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · rw [lowerPar_collect_eq R _ R.fns.size 0 (Array.mkEmpty R.fns.size) (Nat.le_refl _)]
  · have hwf_f : R.wf = false := Bool.eq_false_iff.mpr hwf
    simp only [hwf_f, Bool.not_false, ↓reduceIte]

/-- PR1 headline 3: parallel `RB64.lowerPar` equals sequential `RB64.lower`. -/
theorem lowerPar_eq : LowerParEq := by
  intro R workers threshold
  unfold RB64.lowerPar RB64.lower
  rw [lowerParWithStats_eq]

end LeanQbe.T.FastInterp.RB64
