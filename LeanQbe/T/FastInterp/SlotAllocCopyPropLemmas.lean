/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAllocWfLemmas
public import LeanQbe.T.FastInterp.SlotAllocFastCertLemmas
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

/-!
# Copy-Prop Certificate & Transition Helpers (`LeanQbe.T.FastInterp.SlotAllocCopyPropLemmas`)

Helper lemmas (`<= std3`, zero `sorry`) for `LeanQbe.T.FastInterp.SlotAllocLemmas`:
* `CertFrameRel`, `avmRunSteps`, and array/`peKill`/`clearOptRange`/`forEachUse` helpers.
* `evalConstInstr_spec`, `constBranchDir_spec`, `stepMovIPrefix_sound`.
* `nextOutVC_*` and `nextOutPhys_*` post-state transition lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-- Reconstruct the validated dense `CopyPropCert` for function `idx` in `ctx`. -/
@[expose] public def certAt {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) : CopyPropCert :=
  padCert P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
    (computeCopyPropCert P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap)

/-- Copy/constant-aware live-slot and physical-slot invariant at local offset `k` for `cert`. -/
@[expose] public def CertFrameRel (ns ns' : Nat) (lrow : Array Bool) (row : Array Slot)
    (vc : Array (Option UInt64)) (df : Array Bool)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot))
    (f f' : List UInt64) : Prop :=
  f.length = ns ∧ f'.length = ns' ∧
  lrow.size = ns ∧ row.size = ns ∧
  vc.size = ns ∧ df.size = ns ∧ pc.size = ns' ∧ pe.size = ns' ∧
  (∀ v, v < ns → df.getD v false = true →
    lrow.getD v false = true ∧ (vc.getD v none).isSome = true) ∧
  (∀ p, p < ns' → ∀ q, pe.getD p none = some q → q.toNat < ns') ∧
  (∀ v, v < ns → ∀ c, vc.getD v none = some c → f.getD v 0 = c) ∧
  (∀ v, v < ns → lrow.getD v false = true → df.getD v false = false →
    (row.getD v 0).toNat < ns' ∧ f.getD v 0 = f'.getD (row.getD v 0).toNat 0) ∧
  (∀ p, p < ns' → ∀ c, pc.getD p none = some c → f'.getD p 0 = c) ∧
  (∀ p, p < ns' → ∀ q, pe.getD p none = some q → f'.getD p 0 = f'.getD q.toNat 0)

fc_fields CertFrameRel =>
  f_len, f'_len, lrow_sz, row_sz, vc_sz, df_sz, pc_sz, pe_sz,
  df_wf, pe_lt, vc_ok, agree, pc_ok, pe_ok

/-- Execute `k` single `AVM.step` transitions in `P`, returning `some s'` on `.next` chain. -/
@[expose] public def avmRunSteps (P : Prog) : Nat → AVM.State → Option AVM.State
  | 0, s => some s
  | k + 1, s =>
    match AVM.step P s with
    | .next s₁ => avmRunSteps P k s₁
    | _ => none

public theorem checkSliceMap_spec {row : Array Slot} {base count : Nat} {base' : Slot}
    (h : checkSliceMap row base count base' = true) :
    ∀ i, i < count → (row.getD (base + i) 0).toNat = base'.toNat + i := by
  unfold checkSliceMap at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h0 | hall
  · intro i hi; omega
  · intro i hi
    exact beq_iff_eq.mp ((rangeAll_iff 0 count _).mp hall i (Nat.zero_le _) (by omega))

public theorem avmRunSteps_done {P : Prog} :
    ∀ (k : Nat) (s s' : AVM.State) (n : Nat) (vs : List UInt64) (m : Mem 64),
      avmRunSteps P k s = some s' → AVM.run P n s' = .done vs m →
      AVM.run P (k + n) s = .done vs m
  | 0, s, s', n, vs, m, hs, hr => by
    simp [avmRunSteps] at hs; subst hs; simpa [Nat.zero_add] using hr
  | k + 1, s, s', n, vs, m, hs, hr => by
    simp only [avmRunSteps] at hs
    cases hst : AVM.step P s with
    | next s1 =>
      rw [hst] at hs; dsimp only at hs
      rw [show k + 1 + n = (k + n) + 1 by omega, AVM.run, hst]
      exact avmRunSteps_done k s1 s' n vs m hs hr
    | done _ _ => rw [hst] at hs; cases hs
    | trap => rw [hst] at hs; cases hs

public theorem peKill_get (dst : Slot) (pe : Array (Option Slot)) {p : Nat} {q : Slot}
    (hp : p < pe.size) (h : (peKill dst pe).getD p none = some q) :
    p ≠ dst.toNat ∧ q ≠ dst ∧ pe.getD p none = some q := by
  unfold peKill at h
  cases hany : pe.any Option.isSome with
  | false =>
    simp only [hany, Bool.not_false, ↓reduceIte] at h
    have hnone := any_isSome_false_getD pe hany hp
    rw [hnone] at h; cases h
  | true =>
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    let f : Option Slot → Option Slot := fun v =>
      match v with | some q => if (q == dst) = true then none else some q | none => none
    change ((pe.map f).setIfInBounds dst.toNat none).getD p none = some q at h
    by_cases hpd : p = dst.toNat
    · subst hpd
      have hsz : dst.toNat < (pe.map f).size := by simpa using hp
      rw [array_getD_setIfInBounds_eq _ _ _ _ hsz] at h; cases h
    · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd, array_map_getD f pe none none p hp] at h
      cases hg : pe.getD p none with
      | none => simp [f, hg] at h
      | some r =>
        simp only [f, hg] at h
        by_cases hrd : r = dst
        · subst hrd; simp at h
        · have hbe : (r == dst) = false := beq_false_of_ne hrd
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact ⟨hpd, hrd, rfl⟩

public theorem peKillRange_get (base count : Nat) (pe : Array (Option Slot))
    {p : Nat} {q : Slot} (hp : p < pe.size) (h : (peKillRange base count pe).getD p none = some q) :
    !(base ≤ p ∧ p < base + count) ∧ !(base ≤ q.toNat ∧ q.toNat < base + count) ∧
    pe.getD p none = some q := by
  unfold peKillRange at h
  cases hany : pe.any Option.isSome with
  | false =>
    simp only [hany, Bool.not_false, ↓reduceIte] at h
    rw [any_isSome_false_getD pe hany hp] at h; cases h
  | true =>
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [array_map_getD _ _ 0 none p (by simpa using hp), array_range_getD _ _ hp] at h
    by_cases hinp : inRange base count p = true
    · simp [hinp] at h
    · have hpF : inRange base count p = false := Bool.eq_false_iff.mpr hinp
      rw [hpF] at h
      cases hg : pe.getD p none with
      | none => simp [hg] at h
      | some r =>
        simp only [hg] at h
        by_cases hinq : inRange base count r.toNat = true
        · simp [hinq] at h
        · have hqF : inRange base count r.toNat = false := Bool.eq_false_iff.mpr hinq
          rw [hqF] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨by simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    exact fun hb => hinp ((inRange_iff _ _ _).mpr hb),
            by simp only [Bool.not_eq_true', decide_eq_false_iff_not]
               exact fun hb => hinq ((inRange_iff _ _ _).mpr hb), rfl⟩

public theorem clearOptRange_size {α : Type} (base count : Nat) (xs : Array (Option α)) :
    (clearOptRange base count xs).size = xs.size := by
  unfold clearOptRange; split <;> simp

public theorem clearOptRange_get {α : Type} (base count : Nat) (xs : Array (Option α))
    {i : Nat} {v : α} (hi : i < xs.size) (h : (clearOptRange base count xs).getD i none = some v) :
    !(base ≤ i ∧ i < base + count) ∧ xs.getD i none = some v := by
  unfold clearOptRange at h
  cases hany : xs.any Option.isSome with
  | false =>
    simp only [hany, Bool.not_false, ↓reduceIte] at h
    rw [any_isSome_false_getD xs hany hi] at h; cases h
  | true =>
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [array_map_getD _ _ 0 none i (by simpa using hi), array_range_getD _ _ hi] at h
    by_cases hin : inRange base count i = true
    · simp [hin] at h
    · have hinF : inRange base count i = false := Bool.eq_false_iff.mpr hin
      rw [hinF] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨(by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact fun hb => hin ((inRange_iff _ _ _).mpr hb)), h⟩

public theorem rangeAll_and (base count : Nat) (p q : Nat → Bool)
    (hp : rangeAll base count p = true) (hq : rangeAll base count q = true) :
    rangeAll base count (fun u => p u && q u) = true := by
  rw [rangeAll_iff] at hp hq ⊢
  intro i h1 h2; simp [hp i h1 h2, hq i h1 h2]

public theorem forEachUse_and (fns : Array FnInfo) (fn : FnInfo) (ins : Instr) (p q : Nat → Bool)
    (hp : forEachUse fns fn ins p = true) (hq : forEachUse fns fn ins q = true) :
    forEachUse fns fn ins (fun u => p u && q u) = true := by
  rw [sa_forEachUse_eq_descr] at hp hq ⊢
  cases hsem : ins.sem <;> rw [hsem] at hp hq <;> dsimp only [saDescrForEachUse] at hp hq ⊢ <;>
    try simp_all
  · case br cond _ => cases cond <;> simp_all
  · case call fnIdx argBase _ =>
    cases hf : fns[fnIdx.toNat]? <;> simp_all
    exact rangeAll_and _ _ p q hp hq
  · case callTable => exact rangeAll_and _ _ p q hp.2 hq.2
  · case ret => exact rangeAll_and _ _ p q hp hq

public theorem evalCmpU_eq_evalCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) {r : Bool}
    (h : evalCmpU o a b = some r) : evalCmpBool o sh a b = r := by
  unfold evalCmpU at h
  split at h <;> simp_all [evalCmpBool]

public theorem swapCmpCode_evalCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) :
    evalCmpBool (swapCmpCode o) sh b a = evalCmpBool o sh a b := by
  by_cases h0 : o = 0
  · subst h0; dsimp only [swapCmpCode, evalCmpBool]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  by_cases h1 : o = 1
  · subst h1; dsimp only [swapCmpCode, evalCmpBool]
    exact Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne]; exact ne_comm)
  by_cases h2 : o = 2
  · subst h2; rfl
  by_cases h3 : o = 3
  · subst h3; rfl
  by_cases h4 : o = 4
  · subst h4; rfl
  by_cases h5 : o = 5
  · subst h5; rfl
  by_cases h6 : o = 6
  · subst h6; rfl
  by_cases h7 : o = 7
  · subst h7; rfl
  by_cases h8 : o = 8
  · subst h8; rfl
  by_cases h9 : o = 9
  · subst h9; rfl
  · have hs : swapCmpCode o = o := by unfold swapCmpCode; split <;> simp_all
    rw [hs]; unfold evalCmpBool; split <;> simp_all

public theorem uint64_ofNat_toNat_lt_256 (y : UInt64) (n amt : UInt8)
    (h : (y % n.toUInt64).toNat = amt.toNat) : amt.toUInt64 = y % n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have h1 : amt.toUInt64.toNat = amt.toNat := by simp
  omega

public theorem certFrameRel_get {ns ns' : Nat} {lr : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool} {pc : Array (Option UInt64)}
    {pe : Array (Option Slot)} {f f' : List UInt64}
    (h : CertFrameRel ns ns' lr row vc df pc pe f f') {s : Slot}
    (hs : s.toNat < ns) (hl : lr.getD s.toNat false = true) (hd : df.getD s.toNat false = false) :
    AVM.frameGet f s = AVM.frameGet f' (row.getD s.toNat 0) :=
  (h.agree s.toNat hs hl hd).2

public theorem certFrameRel_readSlice {ns ns' : Nat} {lr : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool} {pc : Array (Option UInt64)}
    {pe : Array (Option Slot)} {f f' : List UInt64}
    (h : CertFrameRel ns ns' lr row vc df pc pe f f') (base base' count : Nat)
    (hle : base + count ≤ ns)
    (hlive : rangeAll base count (fun u => lr.getD u false) = true)
    (hmat : rangeAll base count (fun u => !(df.getD u false)) = true)
    (hmap : ∀ i, i < count → (row.getD (base + i) 0).toNat = base' + i) :
    AVM.readSlice f base count = AVM.readSlice f' base' count := by
  induction count generalizing base base' with
  | zero => rfl
  | succ m ih =>
    simp only [rangeAll, Bool.and_eq_true, Bool.not_eq_true'] at hlive hmat
    simp only [AVM.readSlice]; congr 1
    · have h0 := hmap 0 (Nat.zero_lt_succ m); rw [Nat.add_zero, Nat.add_zero] at h0
      rw [← h0]; exact (h.agree base (by omega) hlive.1 hmat.1).2
    · refine ih (base + 1) (base' + 1) (by omega) hlive.2 hmat.2 fun i hi => ?_
      rw [show base + 1 + i = base + (i + 1) by omega, hmap (i + 1) (by omega)]; omega

public theorem cert_check_of_ctx {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) :
    checkCopyPropCert P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      (certAt ctx hidx) = true := by
  have ⟨hsl_pos, _, _, _, _, _, _, _, _, _, hchk_all⟩ :=
    checkFnSlotAlloc_spec (ctx.alloc_ok hidx)
  have h0 := hchk_all 0 hsl_pos
  unfold checkSlotInst checkFnCopyProp at h0
  exact checkCopyPropCertFast_sound _ _ _ _ _ _ _ _ _ h0


public theorem stepMovIPrefix_touched_mono (pre : Array Instr) :
    ∀ fuel j0 pc pe touched (p : Nat),
      p < touched.size → touched.getD p false = true →
      (stepMovIPrefix pre j0 fuel pc pe touched).2.2.2.getD p false = true
  | 0, _, _, _, _, _, _, ht => ht
  | f + 1, j0, pc, pe, touched, p, hpsz, ht => by
    simp only [stepMovIPrefix]
    cases hpre : pre[j0]? with
    | none => simpa [hpre] using ht
    | some ins =>
      cases ins with
      | movI dst imm =>
        refine stepMovIPrefix_touched_mono pre f (j0 + 1) _ _ _ p
          (by rwa [array_size_setIfInBounds]) ?_
        by_cases hpd : p = dst.toNat
        · subst hpd; exact array_getD_setIfInBounds_eq _ _ _ _ hpsz
        · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd]; exact ht
      | _ => simp [ht]

private theorem stepMovIPrefix_sound_aux (P' : Prog) (pre : Array Instr) (entry' ns' : Nat)
    (hmovI : ∀ j dst imm, j < pre.size → pre[j]? = some (.movI dst imm) →
      dst.toNat < ns' ∧ P'.code[entry' + j]? = some (.movI dst imm)) :
    ∀ fuel j0 pc pe touched f' s',
      j0 + fuel ≤ pre.size →
      (stepMovIPrefix pre j0 fuel pc pe touched).1 < pre.size →
      s'.pc = entry' + j0 →
      s'.frame = f' →
      f'.length = ns' →
      pc.size = ns' →
      pe.size = ns' →
      touched.size = ns' →
      (∀ p q, p < ns' → pe.getD p none = some q → q.toNat < ns') →
      (∀ p c, p < ns' → pc.getD p none = some c → f'.getD p 0 = c) →
      (∀ p q, p < ns' → pe.getD p none = some q → f'.getD p 0 = f'.getD q.toNat 0) →
      let r := stepMovIPrefix pre j0 fuel pc pe touched
      ∃ m s'A,
        avmRunSteps P' m s' = some s'A ∧
        r.1 < pre.size ∧
        s'A.pc = entry' + r.1 ∧
        s'A.retCount = s'.retCount ∧ s'A.mem = s'.mem ∧ s'A.stk = s'.stk ∧
        s'A.frame.length = ns' ∧
        r.2.1.size = ns' ∧
        r.2.2.1.size = ns' ∧
        r.2.2.2.size = ns' ∧
        (∀ p q, p < ns' → r.2.2.1.getD p none = some q → q.toNat < ns') ∧
        (∀ p c, p < ns' → r.2.1.getD p none = some c → s'A.frame.getD p 0 = c) ∧
        (∀ p q, p < ns' → r.2.2.1.getD p none = some q →
          s'A.frame.getD p 0 = s'A.frame.getD q.toNat 0) ∧
        (∀ p, p < ns' → r.2.2.2.getD p false = false → s'A.frame.getD p 0 = f'.getD p 0)
  | 0, j0, pc, pe, touched, f', s', hj0, hr_lt, hs'_pc, hs'_fr, hf'_len, hpc_sz, hpe_sz, ht_sz,
      hpe_lt, hpc_ok, hpe_ok => by
    dsimp only [stepMovIPrefix] at hr_lt ⊢
    refine ⟨0, s', rfl, hr_lt, hs'_pc, rfl, rfl, rfl, hs'_fr ▸ hf'_len, hpc_sz, hpe_sz, ht_sz,
      hpe_lt, ?_, ?_, fun p _ _ => by rw [hs'_fr]⟩
    · simpa [hs'_fr] using hpc_ok
    · simpa [hs'_fr] using hpe_ok
  | fm + 1, j0, pc, pe, touched, f', s', hj0, hr_lt, hs'_pc, hs'_fr, hf'_len, hpc_sz, hpe_sz,
      ht_sz, hpe_lt, hpc_ok, hpe_ok => by
    have hj_lt : j0 < pre.size := by omega
    cases hpre : pre[j0]? with
    | none => rw [Array.getElem?_eq_getElem hj_lt] at hpre; cases hpre
    | some ins' =>
      cases ins' with
      | movI dst imm =>
        dsimp only [stepMovIPrefix] at hr_lt ⊢; rw [hpre] at hr_lt ⊢; dsimp only at hr_lt ⊢
        have ⟨hdst_lt, hcode⟩ := hmovI j0 dst imm hj_lt hpre
        let s1 : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet f' dst imm }
        have hstep1 : AVM.step P' s' = .next s1 := by
          simp [AVM.step, hs'_pc, hcode, Instr.sem, AVM.dstep, s1, hs'_fr]
        have ih1 := stepMovIPrefix_sound_aux P' pre entry' ns' hmovI fm (j0 + 1)
          (pc.setIfInBounds dst.toNat (some imm))
          (if pc.getD dst.toNat none == some imm then pe else peKill dst pe)
          (touched.setIfInBounds dst.toNat true)
          (AVM.frameSet f' dst imm) s1 (by omega) hr_lt
          (by dsimp [s1]; omega) rfl (by simpa [AVM.frameSet] using hf'_len)
          (by rwa [array_size_setIfInBounds])
          (by split <;> simp [peKill_size, hpe_sz])
          (by rwa [array_size_setIfInBounds])
          (fun p q hp hq => by
            by_cases heq : (pc.getD dst.toNat none == some imm) = true
            · simp only [heq, ↓reduceIte] at hq; exact hpe_lt p q hp hq
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hq
              exact hpe_lt p q hp (peKill_get dst pe (hpe_sz ▸ hp) hq).2.2)
          (fun p c hp hpc => by
            by_cases hpd : p = dst.toNat
            · subst hpd
              rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hdst_lt)] at hpc
              cases hpc; exact frameSet_getD_eq (hf'_len ▸ hdst_lt) imm
            · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
              rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc)
          (fun p q hp hpe => by
            by_cases heq : (pc.getD dst.toNat none == some imm) = true
            · simp only [heq, ↓reduceIte] at hpe
              have hpc_d : pc.getD dst.toNat none = some imm := beq_iff_eq.mp heq
              have hfd : f'.getD dst.toNat 0 = imm := hpc_ok dst.toNat imm hdst_lt hpc_d
              have hnoop : ∀ w, (AVM.frameSet f' dst imm).getD w 0 = f'.getD w 0 := fun w => by
                by_cases hw : w = dst.toNat
                · subst hw; rw [frameSet_getD_eq (hf'_len ▸ hdst_lt), hfd]
                · exact frameSet_getD_ne _ _ _ hw
              rw [hnoop p, hnoop q.toNat]; exact hpe_ok p q hp hpe
            · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hpe
              obtain ⟨hpd, hqd, hpe0⟩ := peKill_get dst pe (hpe_sz ▸ hp) hpe
              rw [frameSet_getD_ne _ _ _ hpd,
                frameSet_getD_ne _ _ _ (fun h => hqd (UInt16.toNat.inj h))]
              exact hpe_ok p q hp hpe0)
        obtain ⟨m, s'A, hrun, hr1, hApc, hArc, hAmem, hAstk, hAlen, hApc_sz, hApe_sz, hAt_sz,
          hApe_lt, hApc_ok, hApe_ok, hAt_ok⟩ := ih1
        refine ⟨m + 1, s'A, ?_, hr1, hApc, hArc, hAmem, hAstk, hAlen, hApc_sz, hApe_sz, hAt_sz,
          hApe_lt, hApc_ok, hApe_ok, fun p hp heq => ?_⟩
        · simp only [avmRunSteps, hstep1]; exact hrun
        · by_cases hpd : p = dst.toNat
          · subst hpd
            have hmono := stepMovIPrefix_touched_mono pre fm (j0 + 1)
              (pc.setIfInBounds dst.toNat (some imm))
              (if pc.getD dst.toNat none == some imm then pe else peKill dst pe)
              (touched.setIfInBounds dst.toNat true) dst.toNat
              (by rw [array_size_setIfInBounds, ht_sz]; exact hdst_lt)
              (array_getD_setIfInBounds_eq _ _ _ _ (ht_sz ▸ hdst_lt))
            rw [hmono] at heq; cases heq
          · rw [hAt_ok p hp heq, frameSet_getD_ne _ _ _ hpd]
      | _ =>
        dsimp only [stepMovIPrefix] at hr_lt ⊢; rw [hpre] at hr_lt ⊢; dsimp only at hr_lt ⊢
        refine ⟨0, s', rfl, hj_lt, hs'_pc, rfl, rfl, rfl, hs'_fr ▸ hf'_len, hpc_sz, hpe_sz, ht_sz,
          hpe_lt, ?_, ?_, fun p _ _ => by simp [hs'_fr]⟩
        · simpa [hs'_fr] using hpc_ok
        · simpa [hs'_fr] using hpe_ok

public theorem stepMovIPrefix_sound {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) (fuel j0 : Nat)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot)) (touched : Array Bool)
    (f' : List UInt64) (s' : AVM.State)
    (hj0 : j0 + fuel ≤ (ctx.b hidx).pre.size)
    (hr_lt : (stepMovIPrefix (ctx.b hidx).pre j0 fuel pc pe touched).1 < (ctx.b hidx).pre.size)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + j0)
    (hs'_fr : s'.frame = f')
    (hf'_len : f'.length = (ctx.fn' hidx).numSlots.toNat)
    (hpc_sz : pc.size = (ctx.fn' hidx).numSlots.toNat)
    (hpe_sz : pe.size = (ctx.fn' hidx).numSlots.toNat)
    (ht_sz : touched.size = (ctx.fn' hidx).numSlots.toNat)
    (hpe_lt : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat → pe.getD p none = some q →
      q.toNat < (ctx.fn' hidx).numSlots.toNat)
    (hpc_ok : ∀ p c, p < (ctx.fn' hidx).numSlots.toNat → pc.getD p none = some c →
      f'.getD p 0 = c)
    (hpe_ok : ∀ p q, p < (ctx.fn' hidx).numSlots.toNat → pe.getD p none = some q →
      f'.getD p 0 = f'.getD q.toNat 0) :
    let r := stepMovIPrefix (ctx.b hidx).pre j0 fuel pc pe touched
    ∃ m s'A,
      avmRunSteps ctx.P' m s' = some s'A ∧
      r.1 < (ctx.b hidx).pre.size ∧
      s'A.pc = (ctx.fn' hidx).entry.toNat + r.1 ∧
      s'A.retCount = s'.retCount ∧ s'A.mem = s'.mem ∧ s'A.stk = s'.stk ∧
      s'A.frame.length = (ctx.fn' hidx).numSlots.toNat ∧
      r.2.1.size = (ctx.fn' hidx).numSlots.toNat ∧
      r.2.2.1.size = (ctx.fn' hidx).numSlots.toNat ∧
      r.2.2.2.size = (ctx.fn' hidx).numSlots.toNat ∧
      (∀ p q, p < (ctx.fn' hidx).numSlots.toNat → r.2.2.1.getD p none = some q →
        q.toNat < (ctx.fn' hidx).numSlots.toNat) ∧
      (∀ p c, p < (ctx.fn' hidx).numSlots.toNat → r.2.1.getD p none = some c →
        s'A.frame.getD p 0 = c) ∧
      (∀ p q, p < (ctx.fn' hidx).numSlots.toNat → r.2.2.1.getD p none = some q →
        s'A.frame.getD p 0 = s'A.frame.getD q.toNat 0) ∧
      (∀ p, p < (ctx.fn' hidx).numSlots.toNat →
        r.2.2.2.getD p false = false → s'A.frame.getD p 0 = f'.getD p 0) :=
  stepMovIPrefix_sound_aux ctx.P' (ctx.b hidx).pre (ctx.fn' hidx).entry.toNat
    (ctx.fn' hidx).numSlots.toNat
    (fun j dst imm hj hpre => by
      have ⟨_, _, _, _, _, _, _, _, _, hj_all, _⟩ := checkFnSlotAlloc_spec (ctx.alloc_ok hidx)
      have hwfj := (hj_all j hj).1
      have hgd_j : (ctx.b hidx).pre.getD j .trap = .movI dst imm := by
        simp only [Array.getD, hj, ↓reduceDIte]
        rw [Array.getElem?_eq_getElem hj] at hpre; exact Option.some.inj hpre
      rw [hgd_j] at hwfj; simp only [Instr.wf, decide_eq_true_eq] at hwfj
      have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
        congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
      have hgd' : (ctx.b hidx).pre[j] = .movI dst imm := by
        simpa [Array.getD, hj] using hgd_j
      have hc := (ctx.fn'_info hidx).2.2.2.2.2 j hj
      rw [hgd'] at hc; exact ⟨hns'_eq ▸ hwfj, by simpa [remapInstr] using hc⟩)
    fuel j0 pc pe touched f' s' hj0 hr_lt hs'_pc hs'_fr hf'_len hpc_sz hpe_sz ht_sz
    hpe_lt hpc_ok hpe_ok


public theorem cert_row_wf {P : Prog} (ctx : SlotAllocCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) {t : Nat} (ht : t < (ctx.slice hidx).size)
    (hreach : (certAt ctx hidx).reach.getD t false = true) :
    ((certAt ctx hidx).vConst.getD t #[]).size = P.fns[idx].numSlots.toNat ∧
    ((certAt ctx hidx).defd.getD t #[]).size = P.fns[idx].numSlots.toNat ∧
    ((certAt ctx hidx).pConst.getD t #[]).size = (ctx.fn' hidx).numSlots.toNat ∧
    ((certAt ctx hidx).pEq.getD t #[]).size = (ctx.fn' hidx).numSlots.toNat ∧
    (∀ v, v < P.fns[idx].numSlots.toNat →
      ((certAt ctx hidx).defd.getD t #[]).getD v false = true →
      ((ctx.liveIn hidx).getD t #[]).getD v false = true ∧
      (((certAt ctx hidx).vConst.getD t #[]).getD v none).isSome = true) ∧
    (∀ p, p < (ctx.fn' hidx).numSlots.toNat →
      ∀ q, ((certAt ctx hidx).pEq.getD t #[]).getD p none = some q →
      q.toNat < (ctx.fn' hidx).numSlots.toNat) ∧
    checkCertStep P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      (certAt ctx hidx) t = true := by
  have hchk := cert_check_of_ctx ctx hidx
  unfold checkCopyPropCert at hchk
  simp only [Bool.and_eq_true] at hchk
  have hall := (allBelow_iff _ _).mp hchk.2 t ht
  simp only [hreach, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    beq_iff_eq] at hall
  have hns'_eq : (ctx.fn' hidx).numSlots.toNat = (ctx.b hidx).newNumSlots.toNat :=
    congrArg UInt16.toNat (ctx.fn'_info hidx).2.2.2.2.1
  rcases hall with ⟨⟨⟨⟨⟨⟨hvs, hds⟩, hps⟩, hpes⟩, hdf⟩, hpe⟩, hstep⟩
  refine ⟨hvs, hds, hns'_eq ▸ hps, hns'_eq ▸ hpes, fun v hv hdv => ?_, fun p hp q hpq => ?_, hstep⟩
  · have h := (allBelow_iff _ _).mp hdf v hv
    simp only [hdv, ↓reduceIte, Bool.and_eq_true] at h; exact h
  · have h := (allBelow_iff _ _).mp hpe p (hns'_eq ▸ hp)
    simp only [hpq, decide_eq_true_eq] at h; omega

public theorem certFrameRel_with_dfPre {ns ns' : Nat} {lr : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df dfPre : Array Bool}
    {pc pcA : Array (Option UInt64)} {pe peA : Array (Option Slot)} {f f' f'A : List UInt64}
    (hfr : CertFrameRel ns ns' lr row vc df pc pe f f')
    (hf'A : f'A.length = ns')
    (hpc_sz : pcA.size = ns') (hpe_sz : peA.size = ns')
    (hpe_lt : ∀ p q, p < ns' → peA.getD p none = some q → q.toNat < ns')
    (hpc_ok : ∀ p c, p < ns' → pcA.getD p none = some c → f'A.getD p 0 = c)
    (hpe_ok : ∀ p q, p < ns' → peA.getD p none = some q → f'A.getD p 0 = f'A.getD q.toNat 0)
    (hdfPre_eq : dfPre =
      if !(df.any id) then df
      else (Array.range ns).map fun v =>
        df.getD v false &&
          match vc.getD v none, pcA.getD (row.getD v 0).toNat none with
          | some c1, some c2 => c1 != c2
          | _, _ => true)
    (hnc : ∀ v, v < ns → lr.getD v false = true → df.getD v false = false →
      (row.getD v 0).toNat < ns' → f'A.getD (row.getD v 0).toNat 0 = f'.getD (row.getD v 0).toNat 0)
    (hlive_lt : ∀ v, v < ns → lr.getD v false = true → (row.getD v 0).toNat < ns') :
    CertFrameRel ns ns' lr row vc dfPre pcA peA f f'A := by
  have hdfPre_sz : dfPre.size = ns := by
    subst hdfPre_eq; split
    · exact hfr.df_sz
    · simp
  refine ⟨hfr.f_len, hf'A, hfr.lrow_sz, hfr.row_sz, hfr.vc_sz, hdfPre_sz, hpc_sz, hpe_sz,
    fun v hv hdv => ?_, fun p hp q hpq => hpe_lt p q hp hpq, hfr.vc_ok,
    fun v hv hlv hndv => ?_, fun p hp c => hpc_ok p c hp, fun p hp q => hpe_ok p q hp⟩
  · subst hdfPre_eq
    split at hdv
    · exact hfr.df_wf v hv hdv
    · rw [array_map_getD _ _ 0 false v (by simpa using hv), array_range_getD _ _ hv] at hdv
      simp only [Bool.and_eq_true] at hdv
      exact hfr.df_wf v hv hdv.1
  · refine ⟨hlive_lt v hv hlv, ?_⟩
    by_cases hdv : df.getD v false = false
    · have h0 := hfr.agree v hv hlv hdv
      rw [h0.2, hnc v hv hlv hdv h0.1]
    · have hdt : df.getD v false = true := by cases h : df.getD v false <;> simp_all
      have hany : df.any id = true := by
        rw [Array.any_iff_exists]
        have hv' : v < df.size := hfr.df_sz ▸ hv
        simp only [Array.getD, hv', ↓reduceDIte] at hdt
        have hx : df[v]'hv' = true := hdt
        exact ⟨v, hv', Nat.zero_le v, hv', by simp [hx]⟩
      subst hdfPre_eq
      simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hndv
      rw [array_map_getD _ _ 0 false v (by simpa using hv), array_range_getD _ _ hv, hdt] at hndv
      cases hvc : vc.getD v none with
      | none => simp [hvc] at hndv
      | some c1 =>
        simp only [hvc] at hndv
        cases hpc : pcA.getD (row.getD v 0).toNat none with
        | none => rw [hpc] at hndv; cases hndv
        | some c2 =>
          simp only [hpc] at hndv
          have hce : c1 = c2 := by simpa using hndv
          rw [hfr.vc_ok v hv c1 hvc,
            hpc_ok (row.getD v 0).toNat c2 (hlive_lt v hv hlv) hpc, hce]

private theorem uint64_allOnes_or (y : UInt64) :
    (0xffffffffffffffff : UInt64) ||| y = 0xffffffffffffffff := by
  apply UInt64.toBitVec_inj.mp
  have h : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := rfl
  rw [UInt64.toBitVec_or, h, BitVec.allOnes_or]

private theorem uint64_or_allOnes (x : UInt64) :
    x ||| (0xffffffffffffffff : UInt64) = 0xffffffffffffffff := by
  rw [UInt64.or_comm, uint64_allOnes_or]

private theorem evalCmpBool_self (o : CmpCode) (sh : UInt8) (x : UInt64) (ho : o.toNat < 10) :
    evalCmpBool o sh x x = (o == 0 || o == 3 || o == 5 || o == 7 || o == 9) := by
  have ho_cases : o.toNat = 0 ∨ o.toNat = 1 ∨ o.toNat = 2 ∨ o.toNat = 3 ∨ o.toNat = 4 ∨
      o.toNat = 5 ∨ o.toNat = 6 ∨ o.toNat = 7 ∨ o.toNat = 8 ∨ o.toNat = 9 := by omega
  rcases ho_cases with h | h | h | h | h | h | h | h | h | h
  · have : o = 0 := UInt8.toNat.inj h; subst this; simp [evalCmpBool]
  · have : o = 1 := UInt8.toNat.inj h; subst this; simp [evalCmpBool]
  · have : o = 2 := UInt8.toNat.inj h; subst this; simp [evalCmpBool, UInt64.lt_irrefl]
  · have : o = 3 := UInt8.toNat.inj h; subst this; simp [evalCmpBool]
  · have : o = 4 := UInt8.toNat.inj h; subst this; simp [evalCmpBool, UInt64.lt_irrefl]
  · have : o = 5 := UInt8.toNat.inj h; subst this; simp [evalCmpBool]
  · have : o = 6 := UInt8.toNat.inj h; subst this; simp [evalCmpBool, Int64.lt_irrefl]
  · have : o = 7 := UInt8.toNat.inj h; subst this; simp [evalCmpBool]
  · have : o = 8 := UInt8.toNat.inj h; subst this; simp [evalCmpBool, Int64.lt_irrefl]
  · have : o = 9 := UInt8.toNat.inj h; subst this; simp [evalCmpBool]

private abbrev EvalConstGoal (fns : Array FnInfo) (fn : FnInfo) (c : UInt64) (P : Prog)
    (s : AVM.State) (ins : Instr) : Prop :=
  ∃ sd0,
    instrDef0? ins = some sd0 ∧
    instrDef1? ins = none ∧
    isTerm ins = false ∧
    sd0.toNat < fn.numSlots.toNat ∧
    (∀ e n k, instrSuccs e n k ins = if k + 1 < n then [k + 1] else []) ∧
    (∀ v, isDefSlot fns ins v = (v == sd0.toNat)) ∧
    AVM.dstep P ins.sem s =
      .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 c }

private def isConstUnKind : Instr → Prop
  | .negM .. | .notM .. | .trunc .. | .sext .. | .clz .. | .ctz .. | .popcnt .. | .bswap ..
  | .addI .. | .subI .. | .mulI .. | .andI .. | .orI .. | .xorI ..
  | .shlI .. | .lshrI .. | .ashrI .. | .rotlI .. | .rotrI .. | .cmpI .. => True
  | _ => False

private def isConstBinKind : Instr → Prop
  | .addM .. | .subM .. | .mulM .. | .and .. | .or .. | .xor ..
  | .shlM .. | .lshr .. | .ashr .. | .rotl .. | .rotr ..
  | .udiv .. | .urem .. | .sdiv .. | .srem .. | .udiv0 .. | .sdiv0 .. | .cmp .. => True
  | _ => False

private theorem evalConstInstr_spec_un (fns : Array FnInfo) (fn : FnInfo)
    {vc : Array (Option UInt64)} {ins : Instr} {c : UInt64} {P : Prog} {s : AVM.State}
    (hwf : ins.wf fns fn = true)
    (hget : ∀ a : Slot, a.toNat < fn.numSlots.toNat → ∀ x, vc.getD a.toNat none = some x →
      AVM.frameGet s.frame a = x)
    (hev : evalConstInstr (fun slot => vc.getD slot.toNat none) ins = some c)
    (hkind : isConstUnKind ins) :
    EvalConstGoal fns fn c P s ins := by
  cases ins <;> dsimp only [isConstUnKind] at hkind <;>
    first | contradiction | dsimp only [evalConstInstr] at hev
  case negM d a m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case notM d a m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case trunc d a m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case sext d a sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case clz d a sh =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case ctz d a n =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case popcnt d a =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case bswap d a sh =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case addI d a imm m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case subI d a imm m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case mulI d a imm m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hi0 : imm = 0
    · subst hi0; simp at hev; subst hev; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at hev
      cases ha : vc.getD a.toNat none with
      | none => simp [ha] at hev
      | some x =>
        simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case andI d a imm =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hi0 : imm = 0
    · subst hi0; simp at hev; subst hev; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at hev
      cases ha : vc.getD a.toNat none with
      | none => simp [ha] at hev
      | some x =>
        simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case orI d a imm =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hi1 : imm = 0xffffffffffffffff
    · subst hi1; simp at hev; subst hev
      simp [Instr.sem, AVM.dstep, uint64_or_allOnes]
    · simp only [beq_false_of_ne hi1, Bool.false_eq_true, ↓reduceIte] at hev
      cases ha : vc.getD a.toNat none with
      | none => simp [ha] at hev
      | some x =>
        simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case xorI d a imm =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.2 x ha]
  case shlI d a amt m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case lshrI d a amt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case ashrI d a amt sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha]
  case rotlI d a amt n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha]
  case rotrI d a amt n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha]
  case cmpI o d a imm sh =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, hwf.1.2, ↓reduceIte, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha]

private theorem evalConstInstr_spec_bin (fns : Array FnInfo) (fn : FnInfo)
    {vc : Array (Option UInt64)} {ins : Instr} {c : UInt64} {P : Prog} {s : AVM.State}
    (hwf : ins.wf fns fn = true)
    (hget : ∀ a : Slot, a.toNat < fn.numSlots.toNat → ∀ x, vc.getD a.toNat none = some x →
      AVM.frameGet s.frame a = x)
    (hev : evalConstInstr (fun slot => vc.getD slot.toNat none) ins = some c)
    (hkind : isConstBinKind ins) :
    EvalConstGoal fns fn c P s ins := by
  cases ins <;> dsimp only [isConstBinKind] at hkind <;>
    first | contradiction | dsimp only [evalConstInstr] at hev
  case addM d a b m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hev
    subst hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
  case subM d a b m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp at hev; subst hev; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hev
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp [ha, hb] at hev
      subst hev; simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
  case mulM d a b m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev
    · simp at hev
    · next y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.2 0 hb]
      · simp [hy0] at hev
    · next x =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 0 ha]
      · simp [hx0] at hev
    · next x y =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 0 ha]
      · by_cases hy0 : y = 0
        · subst hy0; simp [hx0] at hev; subst hev
          simp [Instr.sem, AVM.dstep, hget b hwf.2 0 hb]
        · simp at hev; subst hev
          simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha, hget b hwf.2 y hb]
  case and d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev
    · simp at hev
    · next y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.2 0 hb]
      · simp [hy0] at hev
    · next x =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 0 ha]
      · simp [hx0] at hev
    · next x y =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 0 ha]
      · by_cases hy0 : y = 0
        · subst hy0; simp [hx0] at hev; subst hev
          simp [Instr.sem, AVM.dstep, hget b hwf.2 0 hb]
        · simp at hev; subst hev
          simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha, hget b hwf.2 y hb]
  case or d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev
    · simp at hev
    · next y =>
      by_cases hy1 : y = 0xffffffffffffffff
      · subst hy1; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.2 _ hb, uint64_or_allOnes]
      · simp [hy1] at hev
    · next x =>
      by_cases hx1 : x = 0xffffffffffffffff
      · subst hx1; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, uint64_allOnes_or]
      · simp [hx1] at hev
    · next x y =>
      by_cases hx1 : x = 0xffffffffffffffff
      · subst hx1; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, uint64_allOnes_or]
      · by_cases hy1 : y = 0xffffffffffffffff
        · subst hy1; simp [hx1] at hev; subst hev
          simp [Instr.sem, AVM.dstep, hget b hwf.2 _ hb, uint64_or_allOnes]
        · simp at hev; subst hev
          simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha, hget b hwf.2 y hb]
  case xor d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp at hev; subst hev; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hev
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp [ha, hb] at hev
      subst hev; simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
  case shlM d a b n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    · next x =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 0 ha]
      · simp [hx0] at hev
    · next x y =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 0 ha]
      · simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha, hget b hwf.1.2 y hb]
  case lshr d a b n =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    · next x =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 0 ha]
      · simp [hx0] at hev
    · next x y =>
      by_cases hx0 : x = 0
      · subst hx0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 0 ha]
      · simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha, hget b hwf.1.2 y hb]
  case ashr d a b n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 _ ha, hget b hwf.1.2 _ hb]
  case rotl d a b n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 _ ha, hget b hwf.1.2 _ hb]
  case rotr d a b n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 _ ha, hget b hwf.1.2 _ hb]
  case udiv d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    next x y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev
      · simp [hy0] at hev; subst hev
        refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha, hget b hwf.2 y hb, hy0]
  case urem d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    next x y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev
      · simp [hy0] at hev; subst hev
        refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha, hget b hwf.2 y hb, hy0]
  case sdiv d a b sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    next x y =>
      refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha, hget b hwf.1.2 y hb, hev]
  case srem d a b sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    next x y =>
      refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha, hget b hwf.1.2 y hb, hev]
  case udiv0 d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    · next y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.2 0 hb]
      · simp [hy0] at hev
    · next x y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.2 0 hb]
      · simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.2 x ha, hget b hwf.2 y hb, hy0]
  case sdiv0 d a b sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    · next y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.1.2 0 hb, evalSdiv0]
      · simp [hy0] at hev
    · next x y =>
      by_cases hy0 : y = 0
      · subst hy0; simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget b hwf.1.2 0 hb, evalSdiv0]
      · simp at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 x ha, hget b hwf.1.2 y hb]
  case cmp o d a b sh =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hab : a = b
    · subst hab
      have ho := decide_eq_true hwf.1.2
      simp only [beq_self_eq_true, ho] at hev
      cases hev
      simp [Instr.sem, AVM.dstep, evalCmp, evalCmpBool_self o sh _ hwf.1.2]
    · simp only [beq_false_of_ne hab, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hev
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp only [ha, hb] at hev <;> try cases hev
      next x y =>
        simp only [hwf.1.2, ↓reduceIte, Option.some.injEq] at hev; subst hev
        simp [Instr.sem, AVM.dstep, hget a hwf.1.1.1.2 x ha, hget b hwf.1.1.2 y hb]

public theorem evalConstInstr_spec (fns : Array FnInfo) (fn : FnInfo) {vc : Array (Option UInt64)}
    {ins : Instr} {c : UInt64} {P : Prog} {s : AVM.State}
    (hwf : ins.wf fns fn = true) (_hfl : s.frame.length = fn.numSlots.toNat)
    (hvc : ∀ v c, v < fn.numSlots.toNat → vc.getD v none = some c → s.frame.getD v 0 = c)
    (hev : evalConstInstr (fun slot => vc.getD slot.toNat none) ins = some c) :
    ∃ sd0,
      instrDef0? ins = some sd0 ∧
      instrDef1? ins = none ∧
      isTerm ins = false ∧
      sd0.toNat < fn.numSlots.toNat ∧
      (∀ e n k, instrSuccs e n k ins = if k + 1 < n then [k + 1] else []) ∧
      (∀ v, isDefSlot fns ins v = (v == sd0.toNat)) ∧
      AVM.dstep P ins.sem s =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 c } := by
  have hget : ∀ a : Slot, a.toNat < fn.numSlots.toNat → ∀ x, vc.getD a.toNat none = some x →
      AVM.frameGet s.frame a = x := fun a ha x hx => hvc a.toNat x ha hx
  cases ins
  case negM | notM | trunc | sext | clz | ctz | popcnt | bswap | addI | subI | mulI | andI | orI
  | xorI | shlI | lshrI | ashrI | rotlI | rotrI | cmpI =>
    exact evalConstInstr_spec_un fns fn hwf hget hev trivial
  case addM | subM | mulM | and | or | xor | shlM | lshr | ashr | rotl | rotr | udiv | urem
  | sdiv | srem | udiv0 | sdiv0 | cmp =>
    exact evalConstInstr_spec_bin fns fn hwf hget hev trivial
  case mov d a =>
    dsimp only [evalConstInstr] at hev
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.2 c hev]
  case zext d a =>
    dsimp only [evalConstInstr] at hev
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.2 c hev]
  case movI d imm =>
    dsimp only [evalConstInstr] at hev; simp only [Option.some.injEq] at hev; subst hev
    simp only [Instr.wf, decide_eq_true_eq] at hwf
    exact ⟨d, rfl, rfl, rfl, hwf, fun _ _ _ => rfl, fun _ => rfl, by simp [Instr.sem, AVM.dstep]⟩
  case select d cond a b =>
    dsimp only [evalConstInstr] at hev
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at hev
      by_cases hcz : AVM.frameGet s.frame cond = 0 <;>
        simp [Instr.sem, AVM.dstep, hget a hwf.2 c hev, hcz]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hev
      cases hc : vc.getD cond.toNat none with
      | none => simp [hc] at hev
      | some cv =>
        simp only [hc] at hev
        by_cases hcz : cv = 0
        · subst hcz; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hev
          simp [Instr.sem, AVM.dstep, hget cond hwf.1.1.2 0 hc, hget b hwf.2 c hev]
        · have hcnz : (cv != 0) = true := bne_iff_ne.mpr hcz
          simp only [hcnz, ↓reduceIte] at hev
          simp only [Instr.sem, AVM.dstep, hget cond hwf.1.1.2 cv hc, hget a hwf.1.2 c hev,
            hcnz, ↓reduceIte]
  all_goals dsimp only [evalConstInstr] at hev; cases hev

public theorem constBranchDir_spec (fns : Array FnInfo) (fn : FnInfo) {vc : Array (Option UInt64)}
    {ins : Instr} {dir : Bool} {P : Prog} {s : AVM.State}
    (hwf : ins.wf fns fn = true) (_hfl : s.frame.length = fn.numSlots.toNat)
    (hvc : ∀ v c, v < fn.numSlots.toNat → vc.getD v none = some c → s.frame.getD v 0 = c)
    (hbr : constBranchDir (fun slot => vc.getD slot.toNat none) ins = some dir) :
    instrDef0? ins = none ∧
    instrDef1? ins = none ∧
    isTerm ins = false ∧
    (∀ f a r, ins.sem ≠ .call f a r) ∧
    (∀ v, isDefSlot fns ins v = false) ∧
    ∃ tgt,
      instrTgt? ins = some tgt ∧
      AVM.dstep P ins.sem s = .next { s with pc := if dir then tgt.toNat else s.pc + 1 } := by
  have hget : ∀ a : Slot, a.toNat < fn.numSlots.toNat → ∀ x, vc.getD a.toNat none = some x →
      AVM.frameGet s.frame a = x := fun a ha x hx => hvc a.toNat x ha hx
  cases ins <;> dsimp only [constBranchDir] at hbr
  all_goals try cases hbr
  case jnz c tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases hc : vc.getD c.toNat none with
    | none => simp [hc] at hbr
    | some x =>
      simp only [hc, Option.map_some, Option.some.injEq] at hbr; subst hbr
      exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
        by simp [Instr.sem, AVM.dstep, hget c hwf.1 x hc]⟩
  case jeq a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp at hbr; subst hbr; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hbr
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp [ha, hb] at hbr
      subst hbr; simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]
  case jne a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp at hbr; subst hbr; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hbr
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp [ha, hb] at hbr
      subst hbr; simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]
  case jult a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp at hbr; subst hbr; simp [Instr.sem, AVM.dstep, UInt64.lt_irrefl]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hbr
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp [ha, hb] at hbr
      subst hbr; simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]
  case juge a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl, ?_⟩
    by_cases hab : a = b
    · subst hab; simp at hbr; subst hbr; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte] at hbr
      cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
        simp [ha, hb] at hbr
      subst hbr; simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]
  case jeqI a imm tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hbr
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
      exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
        by simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]⟩
  case jneI a imm tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hbr
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
      exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
        by simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]⟩
  case jtst a imm tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl, ?_⟩
    by_cases hi0 : imm = 0
    · subst hi0; simp at hbr; subst hbr; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at hbr
      cases ha : vc.getD a.toNat none with
      | none => simp [ha] at hbr
      | some x =>
        simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
        simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]
  case jntst a imm tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl, ?_⟩
    by_cases hi0 : imm = 0
    · subst hi0; simp at hbr; subst hbr; simp [Instr.sem, AVM.dstep]
    · simp only [beq_false_of_ne hi0, Bool.false_eq_true, ↓reduceIte] at hbr
      cases ha : vc.getD a.toNat none with
      | none => simp [ha] at hbr
      | some x =>
        simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
        simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]
  case jsgt8 a tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hbr
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
      exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
        by simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]⟩
  case jslt8 a tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hbr
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
      exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
        by simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]⟩

public theorem nextOutVC_eq_of_def1 (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    {sd0 : Slot} (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = none) :
    nextOutVC fns vc ins = vc.setIfInBounds sd0.toNat none ∨
    nextOutVC fns vc ins =
      vc.setIfInBounds sd0.toNat (evalConstInstr (fun s => vc.getD s.toNat none) ins) := by
  cases ins <;> (dsimp only [instrDef0?, instrDef1?, nextOutVC] at h0 h1 ⊢; simp_all)

public theorem nextOutVC_eq_of_def2 (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    {sd0 sd1 : Slot} (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = some sd1) :
    nextOutVC fns vc ins = (vc.setIfInBounds sd0.toNat none).setIfInBounds sd1.toNat none := by
  cases ins <;> (dsimp only [instrDef0?, instrDef1?, nextOutVC] at h0 h1 ⊢; simp_all)

public theorem nextOutVC_eq_of_noDef (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    (h0 : instrDef0? ins = none) (hnc : ∀ fn a r, ins ≠ .call fn a r)
    (hnct : ∀ t i a r ar rc, ins ≠ .callTable t i a r ar rc) :
    nextOutVC fns vc ins = vc := by
  cases ins with
  | call fn a r => exact absurd rfl (hnc fn a r)
  | callTable t i a r ar rc => exact absurd rfl (hnct t i a r ar rc)
  | _ => dsimp only [instrDef0?, instrDef1?, nextOutVC] at h0 ⊢ <;> simp_all


public theorem nextOutVC_set1_ok (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    {sd0 : Slot} {ns : Nat} {f : List UInt64} {val : UInt64}
    (hvc_sz : vc.size = ns) (hfl : f.length = ns) (hsd0 : sd0.toNat < ns)
    (hvc_ok : ∀ v c, v < ns → vc.getD v none = some c → f.getD v 0 = c)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = none)
    (heval : ∀ c, evalConstInstr (fun s => vc.getD s.toNat none) ins = some c → val = c) :
    ∀ v c, v < ns → (nextOutVC fns vc ins).getD v none = some c →
      (AVM.frameSet f sd0 val).getD v 0 = c := by
  intro v c hv hget
  rcases nextOutVC_eq_of_def1 fns vc h0 h1 with heq | heq <;> rw [heq] at hget
  · by_cases hvd : v = sd0.toNat
    · subst hvd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hvc_sz ▸ hsd0)] at hget; cases hget
    · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hvd] at hget
      rw [frameSet_getD_ne _ _ _ hvd]; exact hvc_ok v c hv hget
  · by_cases hvd : v = sd0.toNat
    · subst hvd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hvc_sz ▸ hsd0)] at hget
      rw [frameSet_getD_eq (hfl ▸ hsd0)]; exact heval c hget
    · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hvd] at hget
      rw [frameSet_getD_ne _ _ _ hvd]; exact hvc_ok v c hv hget

public theorem nextOutVC_set2_ok (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    {sd0 sd1 : Slot} {ns : Nat} {f : List UInt64} {r0 r1 : UInt64}
    (hvc_sz : vc.size = ns) (hsd0 : sd0.toNat < ns) (_hsd1 : sd1.toNat < ns)
    (hvc_ok : ∀ v c, v < ns → vc.getD v none = some c → f.getD v 0 = c)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = some sd1) :
    ∀ v c, v < ns → (nextOutVC fns vc ins).getD v none = some c →
      (AVM.frameSet (AVM.frameSet f sd0 r0) sd1 r1).getD v 0 = c := by
  intro v c hv hget
  rw [nextOutVC_eq_of_def2 fns vc h0 h1] at hget
  by_cases hv1 : v = sd1.toNat
  · subst hv1
    have hsz1 : sd1.toNat < (vc.setIfInBounds sd0.toNat none).size := by
      rwa [array_size_setIfInBounds, hvc_sz]
    rw [array_getD_setIfInBounds_eq _ _ _ _ hsz1] at hget; cases hget
  · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hv1] at hget
    by_cases hv0 : v = sd0.toNat
    · subst hv0; rw [array_getD_setIfInBounds_eq _ _ _ _ (hvc_sz ▸ hsd0)] at hget; cases hget
    · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hv0] at hget
      rw [frameSet_getD_ne _ _ _ hv1, frameSet_getD_ne _ _ _ hv0]; exact hvc_ok v c hv hget

public theorem nextOutPhys_eq_of_def1 (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr} {d0 : Slot}
    (h0 : instrDef0? ins' = some d0) (h1 : instrDef1? ins' = none) :
    (∃ imm, ins' = .movI d0 imm ∧
      nextOutPhys fns pc pe ins' =
        (pc.setIfInBounds d0.toNat (some imm),
         if pc.getD d0.toNat none == some imm then pe else peKill d0 pe)) ∨
    (∃ a', (ins' = .mov d0 a' ∨ ins' = .zext d0 a') ∧
      let root := (pe.getD a'.toNat none).getD a'
      let c? := match pc.getD a'.toNat none with
        | some c => some c
        | none => match pc.getD root.toNat none with
          | some c => some c
          | none => if d0 == root then pc.getD d0.toNat none else none
      nextOutPhys fns pc pe ins' =
        (pc.setIfInBounds d0.toNat c?,
         if d0 == root then pe else (peKill d0 pe).setIfInBounds d0.toNat (some root))) ∨
    nextOutPhys fns pc pe ins' = (pc.setIfInBounds d0.toNat none, peKill d0 pe) := by
  cases ins' with
  | movI d imm =>
    dsimp only [instrDef0?] at h0; cases h0
    exact Or.inl ⟨imm, rfl, rfl⟩
  | mov d a =>
    dsimp only [instrDef0?] at h0; cases h0
    exact Or.inr (Or.inl ⟨a, Or.inl rfl, rfl⟩)
  | zext d a =>
    dsimp only [instrDef0?] at h0; cases h0
    exact Or.inr (Or.inl ⟨a, Or.inr rfl, rfl⟩)
  | _ =>
    exact Or.inr (Or.inr (by
      dsimp only [instrDef0?, instrDef1?, nextOutPhys] at h0 h1 ⊢; simp_all))

public theorem nextOutPhys_eq_of_def2 (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr} {d0 d1 : Slot}
    (h0 : instrDef0? ins' = some d0) (h1 : instrDef1? ins' = some d1) :
    nextOutPhys fns pc pe ins' =
      ((pc.setIfInBounds d0.toNat none).setIfInBounds d1.toNat none, peKill d1 (peKill d0 pe)) := by
  cases ins' <;> (dsimp only [instrDef0?, instrDef1?, nextOutPhys] at h0 h1 ⊢; simp_all)

public theorem nextOutPhys_eq_of_noDef (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr}
    (h0 : instrDef0? ins' = none) (hnc : ∀ fn a r, ins' ≠ .call fn a r)
    (hnct : ∀ t i a r ar rc, ins' ≠ .callTable t i a r ar rc) :
    nextOutPhys fns pc pe ins' = (pc, pe) := by
  cases ins' with
  | call fn a r => exact absurd rfl (hnc fn a r)
  | callTable t i a r ar rc => exact absurd rfl (hnct t i a r ar rc)
  | _ => dsimp only [instrDef0?, instrDef1?, nextOutPhys] at h0 ⊢ <;> simp_all

public theorem nextOutPhys_set1_ok (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr} {d0 : Slot} {ns' : Nat}
    {f'A f'1 : List UInt64} {val : UInt64}
    (hpc_sz : pc.size = ns') (hpe_sz : pe.size = ns') (hf'A : f'A.length = ns')
    (hd0 : d0.toNat < ns')
    (hf'1 : f'1 = AVM.frameSet f'A d0 val)
    (hpe_lt : ∀ p q, p < ns' → pe.getD p none = some q → q.toNat < ns')
    (hpc_ok : ∀ p c, p < ns' → pc.getD p none = some c → f'A.getD p 0 = c)
    (hpe_ok : ∀ p q, p < ns' → pe.getD p none = some q → f'A.getD p 0 = f'A.getD q.toNat 0)
    (h0 : instrDef0? ins' = some d0) (h1 : instrDef1? ins' = none)
    (hmovI : ∀ imm, ins' = .movI d0 imm → val = imm)
    (hcopy : ∀ a', (ins' = .mov d0 a' ∨ ins' = .zext d0 a') →
      a'.toNat < ns' ∧ val = f'A.getD a'.toNat 0) :
    let res := nextOutPhys fns pc pe ins'
    (∀ p q, p < ns' → res.2.getD p none = some q → q.toNat < ns') ∧
    (∀ p c, p < ns' → res.1.getD p none = some c → f'1.getD p 0 = c) ∧
    (∀ p q, p < ns' → res.2.getD p none = some q → f'1.getD p 0 = f'1.getD q.toNat 0) := by
  rcases nextOutPhys_eq_of_def1 fns pc pe h0 h1 with
    ⟨imm, him, heq⟩ | ⟨a', hcp, heq⟩ | heq <;> rw [heq] <;> dsimp only
  · have hnoop_of : pc.getD d0.toNat none = some imm →
        ∀ w, f'1.getD w 0 = f'A.getD w 0 := fun hpc_d w => by
      subst hf'1
      by_cases hw : w = d0.toNat
      · subst hw; rw [frameSet_getD_eq (hf'A ▸ hd0), hmovI imm him, hpc_ok d0.toNat imm hd0 hpc_d]
      · exact frameSet_getD_ne _ _ _ hw
    refine ⟨fun p q hp hpe => ?_, fun p c hp hpc => ?_, fun p q hp hpe => ?_⟩
    · by_cases heq_c : (pc.getD d0.toNat none == some imm) = true
      · rw [ite_eq_left heq_c] at hpe; exact hpe_lt p q hp hpe
      · rw [ite_eq_right heq_c] at hpe
        exact hpe_lt p q hp (peKill_get d0 pe (hpe_sz ▸ hp) hpe).2.2
    · subst hf'1
      by_cases hpd : p = d0.toNat
      · subst hpd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hd0)] at hpc
        cases hpc; rw [frameSet_getD_eq (hf'A ▸ hd0), hmovI imm him]
      · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
        rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc
    · by_cases heq_c : (pc.getD d0.toNat none == some imm) = true
      · rw [ite_eq_left heq_c] at hpe
        have hn := hnoop_of (beq_iff_eq.mp heq_c)
        rw [hn p, hn q.toNat]; exact hpe_ok p q hp hpe
      · rw [ite_eq_right heq_c] at hpe
        obtain ⟨hpd, hqd, hpe0⟩ := peKill_get d0 pe (hpe_sz ▸ hp) hpe
        subst hf'1
        rw [frameSet_getD_ne _ _ _ hpd,
          frameSet_getD_ne _ _ _ (fun h => hqd (UInt16.toNat.inj h))]
        exact hpe_ok p q hp hpe0
  · obtain ⟨ha', hval⟩ := hcopy a' hcp
    let root := (pe.getD a'.toNat none).getD a'
    have hroot_lt : root.toNat < ns' := by
      dsimp only [root]
      cases hga : pe.getD a'.toNat none with
      | none => exact ha'
      | some r => exact hpe_lt a'.toNat r ha' hga
    have hval_root : val = f'A.getD root.toNat 0 := by
      dsimp only [root]
      cases hga : pe.getD a'.toNat none with
      | none => exact hval
      | some r => rw [hval]; exact hpe_ok a'.toNat r ha' hga
    have hnoop_root : d0 = root → ∀ w, f'1.getD w 0 = f'A.getD w 0 := fun hdr w => by
      subst hf'1
      by_cases hw : w = d0.toNat
      · subst hw; rw [frameSet_getD_eq (hf'A ▸ hd0), hval_root, hdr]
      · exact frameSet_getD_ne _ _ _ hw
    refine ⟨fun p q hp hpe => ?_, fun p c hp hpc => ?_, fun p q hp hpe => ?_⟩
    · by_cases hdr : d0 == root
      · rw [ite_eq_left_iff.mpr (fun h => absurd hdr h)] at hpe; exact hpe_lt p q hp hpe
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hdr)] at hpe
        by_cases hpd : p = d0.toNat
        · subst hpd
          have hszp : d0.toNat < (peKill d0 pe).size := by rw [peKill_size, hpe_sz]; exact hd0
          rw [array_getD_setIfInBounds_eq _ _ _ _ hszp] at hpe; cases hpe; exact hroot_lt
        · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpe
          exact hpe_lt p q hp (peKill_get d0 pe (hpe_sz ▸ hp) hpe).2.2
    · by_cases hpd : p = d0.toNat
      · subst hpd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hd0)] at hpc
        cases hga : pc.getD a'.toNat none with
        | some ca =>
          rw [hga] at hpc; cases hpc; subst hf'1
          rw [frameSet_getD_eq (hf'A ▸ hd0), hval]; exact hpc_ok a'.toNat c ha' hga
        | none =>
          rw [hga] at hpc
          cases hgr : pc.getD root.toNat none with
          | some cr =>
            rw [hgr] at hpc; cases hpc; subst hf'1
            rw [frameSet_getD_eq (hf'A ▸ hd0), hval_root]; exact hpc_ok root.toNat c hroot_lt hgr
          | none =>
            rw [hgr] at hpc
            by_cases hdr : (d0 == root) = true
            · rw [ite_eq_left hdr] at hpc
              rw [hnoop_root (beq_iff_eq.mp hdr) d0.toNat]; exact hpc_ok d0.toNat c hd0 hpc
            · rw [ite_eq_right hdr] at hpc; cases hpc
      · subst hf'1
        rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
        rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc
    · by_cases hdr : d0 = root
      · have hdrb : (d0 == root) = true := beq_iff_eq.mpr hdr
        dsimp only [root] at hdrb; simp only [hdrb, ↓reduceIte] at hpe
        have hn := hnoop_root hdr
        rw [hn p, hn q.toNat]; exact hpe_ok p q hp hpe
      · have hdb : (d0 == root) = false := beq_false_of_ne hdr
        dsimp only [root] at hdb; simp only [hdb, Bool.false_eq_true, ↓reduceIte] at hpe
        subst hf'1
        by_cases hpd : p = d0.toNat
        · subst hpd
          have hszp : d0.toNat < (peKill d0 pe).size := by rw [peKill_size, hpe_sz]; exact hd0
          rw [array_getD_setIfInBounds_eq _ _ _ _ hszp] at hpe; cases hpe
          have hne : root.toNat ≠ d0.toNat := fun h => hdr (UInt16.toNat.inj h).symm
          rw [frameSet_getD_eq (hf'A ▸ hd0), frameSet_getD_ne _ _ _ hne, hval_root]
        · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpe
          obtain ⟨_, hqd, hpe0⟩ := peKill_get d0 pe (hpe_sz ▸ hp) hpe
          rw [frameSet_getD_ne _ _ _ hpd,
            frameSet_getD_ne _ _ _ (fun h => hqd (UInt16.toNat.inj h))]
          exact hpe_ok p q hp hpe0
  · refine ⟨fun p q hp hpe => hpe_lt p q hp (peKill_get d0 pe (hpe_sz ▸ hp) hpe).2.2,
      fun p c hp hpc => ?_, fun p q hp hpe => ?_⟩
    · subst hf'1
      by_cases hpd : p = d0.toNat
      · subst hpd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hd0)] at hpc; cases hpc
      · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
        rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc
    · obtain ⟨hpd, hqd, hpe0⟩ := peKill_get d0 pe (hpe_sz ▸ hp) hpe
      subst hf'1
      rw [frameSet_getD_ne _ _ _ hpd,
        frameSet_getD_ne _ _ _ (fun h => hqd (UInt16.toNat.inj h))]
      exact hpe_ok p q hp hpe0

public theorem nextOutPhys_set2_ok (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr} {d0 d1 : Slot} {ns' : Nat}
    {f'A : List UInt64} {r0 r1 : UInt64}
    (hpc_sz : pc.size = ns') (hpe_sz : pe.size = ns') (hd0 : d0.toNat < ns') (_hd1 : d1.toNat < ns')
    (hpe_lt : ∀ p q, p < ns' → pe.getD p none = some q → q.toNat < ns')
    (hpc_ok : ∀ p c, p < ns' → pc.getD p none = some c → f'A.getD p 0 = c)
    (hpe_ok : ∀ p q, p < ns' → pe.getD p none = some q → f'A.getD p 0 = f'A.getD q.toNat 0)
    (h0 : instrDef0? ins' = some d0) (h1 : instrDef1? ins' = some d1) :
    let res := nextOutPhys fns pc pe ins'
    let f'1 := AVM.frameSet (AVM.frameSet f'A d0 r0) d1 r1
    (∀ p q, p < ns' → res.2.getD p none = some q → q.toNat < ns') ∧
    (∀ p c, p < ns' → res.1.getD p none = some c → f'1.getD p 0 = c) ∧
    (∀ p q, p < ns' → res.2.getD p none = some q → f'1.getD p 0 = f'1.getD q.toNat 0) := by
  rw [nextOutPhys_eq_of_def2 fns pc pe h0 h1]; dsimp only
  refine ⟨fun p q hp hpe => ?_, fun p c hp hpc => ?_, fun p q hp hpe => ?_⟩
  · have h1' := peKill_get d1 (peKill d0 pe) (by rw [peKill_size, hpe_sz]; exact hp) hpe
    exact hpe_lt p q hp (peKill_get d0 pe (hpe_sz ▸ hp) h1'.2.2).2.2
  · by_cases hp1 : p = d1.toNat
    · subst hp1
      have hsz1 : d1.toNat < (pc.setIfInBounds d0.toNat none).size := by
        rwa [array_size_setIfInBounds, hpc_sz]
      rw [array_getD_setIfInBounds_eq _ _ _ _ hsz1] at hpc; cases hpc
    · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hp1] at hpc
      by_cases hp0 : p = d0.toNat
      · subst hp0; rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hd0)] at hpc; cases hpc
      · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hp0] at hpc
        rw [frameSet_getD_ne _ _ _ hp1, frameSet_getD_ne _ _ _ hp0]; exact hpc_ok p c hp hpc
  · obtain ⟨hp1, hq1, hpe1⟩ :=
      peKill_get d1 (peKill d0 pe) (by rw [peKill_size, hpe_sz]; exact hp) hpe
    obtain ⟨hp0, hq0, hpe0⟩ := peKill_get d0 pe (hpe_sz ▸ hp) hpe1
    rw [frameSet_getD_ne _ _ _ hp1, frameSet_getD_ne _ _ _ hp0,
      frameSet_getD_ne _ _ _ (fun h => hq1 (UInt16.toNat.inj h)),
      frameSet_getD_ne _ _ _ (fun h => hq0 (UInt16.toNat.inj h))]
    exact hpe_ok p q hp hpe0


end LeanQbe.T.FastInterp
