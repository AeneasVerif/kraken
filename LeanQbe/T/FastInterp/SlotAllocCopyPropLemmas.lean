/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.SlotAllocWfLemmas
public import LeanQbe.T.FastInterp.SlotAllocFastCertLemmas
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.FuseLiveLemmas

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

/-- Execute `k` single `AVM.step` transitions in `P`, returning `some s'` on `.next` chain. -/
@[expose] public def avmRunSteps (P : Prog) : Nat → AVM.State → Option AVM.State
  | 0, s => some s
  | k + 1, s =>
    match AVM.step P s with
    | .next s₁ => avmRunSteps P k s₁
    | _ => none


public theorem frameSet_getD_eq {f : List UInt64} {d : Slot} (hd : d.toNat < f.length)
    (v : UInt64) : (AVM.frameSet f d v).getD d.toNat 0 = v := by
  simp [AVM.frameSet, List.getD_eq_getElem?_getD, hd]

public theorem frameSet_getD_ne (f : List UInt64) (d : Slot) (v : UInt64) {w : Nat}
    (hne : w ≠ d.toNat) : (AVM.frameSet f d v).getD w 0 = f.getD w 0 := by
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq.symm hne)]


public theorem readSlice_length (f : List UInt64) (base count : Nat) :
    (AVM.readSlice f base count).length = count := by
  induction count generalizing base with | zero => rfl | succ _ ih => simp [AVM.readSlice, ih]

public theorem initFrame_length' (ns : Nat) (args : List UInt64) :
    (AVM.initFrame ns args).length = ns := by
  simp only [AVM.initFrame, List.length_append, List.length_take, List.length_replicate]; omega

public theorem initFrame_getD_lt (ns : Nat) (args : List UInt64) {v : Nat} (hv : v < ns) :
    (AVM.initFrame ns args).getD v 0 = args.getD v 0 := by
  simp only [AVM.initFrame, List.getD_eq_getElem?_getD]
  by_cases hlt : v < args.length
  · rw [List.getElem?_append_left (by simp [List.length_take]; omega), List.getElem?_take_of_lt hv]
  · rw [List.getElem?_append_right (by simp [List.length_take]; omega),
      List.getElem?_eq_none (by omega : args.length ≤ v),
      List.getElem?_replicate_of_lt (by simp [List.length_take]; omega)]; rfl

public theorem writeSlice_length' (xs : List UInt64) (b : Nat) (ys : List UInt64) :
    (AVM.writeSlice xs b ys).length = xs.length := by
  induction ys generalizing xs b with | nil => rfl | cons _ _ ih => simp [AVM.writeSlice, ih]

public theorem writeSlice_getD_out' :
    ∀ (ys xs : List UInt64) (b u : Nat), (u < b ∨ b + ys.length ≤ u) →
      (AVM.writeSlice xs b ys).getD u 0 = xs.getD u 0
  | [], _, _, _, _ => rfl
  | y :: ys', xs, b, u, hout => by
    simp only [AVM.writeSlice, List.length_cons] at hout ⊢
    rw [writeSlice_getD_out' ys' (xs.set b y) (b + 1) u (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
    rw [ite_eq_right_iff.mpr (fun heq => absurd heq (by omega : b ≠ u))]

public theorem writeSlice_getD_in' :
    ∀ (ys xs : List UInt64) (b i : Nat), b + ys.length ≤ xs.length → (hi : i < ys.length) →
      (AVM.writeSlice xs b ys).getD (b + i) 0 = ys[i]'hi
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | y :: ys', xs, b, i, hle, hi => by
    simp only [AVM.writeSlice, List.length_cons] at hle hi ⊢
    cases i with
    | zero =>
      simp only [Nat.add_zero]
      rw [writeSlice_getD_out' ys' (xs.set b y) (b + 1) b (Or.inl (by omega))]
      simp [List.getD_eq_getElem?_getD, show b < xs.length by omega]
    | succ i' =>
      rw [show b + (i' + 1) = (b + 1) + i' by omega]
      exact writeSlice_getD_in' ys' (xs.set b y) (b + 1) i'
        (by rw [List.length_set]; omega) (by omega)

public theorem checkSliceMap_spec {row : Array Slot} {base count : Nat} {base' : Slot}
    (h : checkSliceMap row base count base' = true) :
    ∀ i, i < count → (row.getD (base + i) 0).toNat = base'.toNat + i := by
  unfold checkSliceMap at h; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h0 | hall
  · intro i hi; omega
  · intro i hi
    exact beq_iff_eq.mp ((rangeAll_iff 0 count _).mp hall i (Nat.zero_le _) (by omega))

public theorem state_with_pc (s : AVM.State) {a : Nat} (b : Nat) {m : Mem 64} (h : a = b)
    (hm : s.mem = m) : { s with pc := a } = { s with pc := b, mem := m } := by
  cases s; dsimp only at hm; simp [h, hm]

public theorem state_with_pc_frame (s : AVM.State) {a : Nat} (b : Nat) {f1 f2 : List UInt64}
    (h : a = b) (hf : f1 = f2) :
    { s with pc := a, frame := f1 } = { s with pc := b, frame := f2 } := by
  cases s; simp [h, hf]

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
  cases hsem : ins.sem <;> rw [hsem] at hp hq <;> simp_all [saDescrForEachUse]
  · case br cond _ => cases cond <;> simp_all
  · case call fnIdx argBase _ =>
    cases hf : fns[fnIdx.toNat]? <;> simp_all
    exact rangeAll_and _ _ p q hp hq
  · case ret => exact rangeAll_and _ _ p q hp hq

public theorem evalCmpU_eq_evalCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) {r : Bool}
    (h : evalCmpU o a b = some r) : evalCmpBool o sh a b = r := by
  unfold evalCmpU at h
  split at h <;> simp_all [evalCmpBool]

public theorem swapCmpCode_evalCmpBool (o : CmpCode) (sh : UInt8) (a b : UInt64) :
    evalCmpBool (swapCmpCode o) sh b a = evalCmpBool o sh a b := by
  by_cases h0 : o = 0
  · subst h0; simp only [swapCmpCode, evalCmpBool]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  by_cases h1 : o = 1
  · subst h1; simp only [swapCmpCode, evalCmpBool]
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
  (h.2.2.2.2.2.2.2.2.2.2.2.1 s.toNat hs hl hd).2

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
      rw [← h0]; exact (h.2.2.2.2.2.2.2.2.2.2.2.1 base (by omega) hlive.1 hmat.1).2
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
          (pc.setIfInBounds dst.toNat (some imm)) (peKill dst pe)
          (touched.setIfInBounds dst.toNat true)
          (AVM.frameSet f' dst imm) s1 (by omega) hr_lt
          (by dsimp [s1]; omega) rfl (by simpa [AVM.frameSet] using hf'_len)
          (by rwa [array_size_setIfInBounds]) (by rwa [peKill_size])
          (by rwa [array_size_setIfInBounds])
          (fun p q hp hq => hpe_lt p q hp (peKill_get dst pe (hpe_sz ▸ hp) hq).2.2)
          (fun p c hp hpc => by
            by_cases hpd : p = dst.toNat
            · subst hpd
              rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hdst_lt)] at hpc
              cases hpc; exact frameSet_getD_eq (hf'_len ▸ hdst_lt) imm
            · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
              rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc)
          (fun p q hp hpe => by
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
              (pc.setIfInBounds dst.toNat (some imm)) (peKill dst pe)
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
    · exact hfr.2.2.2.2.2.1
    · simp
  refine ⟨hfr.1, hf'A, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hdfPre_sz, hpc_sz, hpe_sz,
    fun v hv hdv => ?_, fun p hp q hpq => hpe_lt p q hp hpq, hfr.2.2.2.2.2.2.2.2.2.2.1,
    fun v hv hlv hndv => ?_, fun p hp c => hpc_ok p c hp, fun p hp q => hpe_ok p q hp⟩
  · subst hdfPre_eq
    split at hdv
    · exact hfr.2.2.2.2.2.2.2.2.1 v hv hdv
    · rw [array_map_getD _ _ 0 false v (by simpa using hv), array_range_getD _ _ hv] at hdv
      simp only [Bool.and_eq_true] at hdv
      exact hfr.2.2.2.2.2.2.2.2.1 v hv hdv.1
  · refine ⟨hlive_lt v hv hlv, ?_⟩
    by_cases hdv : df.getD v false = false
    · have h0 := hfr.2.2.2.2.2.2.2.2.2.2.2.1 v hv hlv hdv
      rw [h0.2, hnc v hv hlv hdv h0.1]
    · have hdt : df.getD v false = true := by cases h : df.getD v false <;> simp_all
      have hany : df.any id = true := by
        rw [Array.any_iff_exists]
        have hv' : v < df.size := hfr.2.2.2.2.2.1 ▸ hv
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
          rw [hfr.2.2.2.2.2.2.2.2.2.2.1 v hv c1 hvc,
            hpc_ok (row.getD v 0).toNat c2 (hlive_lt v hv hlv) hpc, hce]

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
  cases ins <;> simp only [evalConstInstr] at hev
  all_goals try cases hev
  case mov d a =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.2 c hev]
  case zext d a =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.2 c hev]
  case movI d =>
    simp only [Instr.wf, decide_eq_true_eq] at hwf
    exact ⟨d, rfl, rfl, rfl, hwf, fun _ _ _ => rfl, fun _ => rfl, by simp [Instr.sem, AVM.dstep]⟩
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
  case addM d a b m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hev
    subst hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
  case subM d a b m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hev
    subst hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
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
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hev
    subst hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
  case xor d a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hev
    subst hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.2 _ ha, hget b hwf.2 _ hb]
  case shlM d a b n m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 _ ha, hget b hwf.1.2 _ hb]
  case lshr d a b n =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
    simp [Instr.sem, AVM.dstep, hget a hwf.1.1.2 _ ha, hget b hwf.1.2 _ hb]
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
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hev; subst hev
      refine ⟨d, rfl, rfl, rfl, hwf.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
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
  case cmp o d a b sh =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp only [ha, hb] at hev <;> try cases hev
    next x y =>
      cases hcu : evalCmpU o x y with
      | none => simp [hcu] at hev
      | some r =>
        simp only [hcu, Option.map_some, Option.some.injEq] at hev; subst hev
        refine ⟨d, rfl, rfl, rfl, hwf.1.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
        rw [← evalCmpU_eq_evalCmpBool o sh x y hcu] at *
        simp [Instr.sem, AVM.dstep, evalCmp, hget a hwf.1.1.1.2 x ha, hget b hwf.1.1.2 y hb]
  case cmpI o d a imm sh =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hev
    | some x =>
      cases hcu : evalCmpU o x imm with
      | none => simp [ha, hcu] at hev
      | some r =>
        simp only [ha, hcu, Option.map_some, Option.some.injEq] at hev; subst hev
        refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
        rw [← evalCmpU_eq_evalCmpBool o sh x imm hcu] at *
        simp [Instr.sem, AVM.dstep, evalCmp, hget a hwf.1.1.2 x ha]
  case select d cond a b =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases hc : vc.getD cond.toNat none with
    | none => simp [hc] at hev
    | some cv =>
      simp only [hc] at hev
      refine ⟨d, rfl, rfl, rfl, hwf.1.1.1, fun _ _ _ => rfl, fun _ => rfl, ?_⟩
      by_cases hcz : cv = 0
      · subst hcz; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hev
        simp [Instr.sem, AVM.dstep, hget cond hwf.1.1.2 0 hc, hget b hwf.2 c hev]
      · have hcnz : (cv != 0) = true := bne_iff_ne.mpr hcz
        simp only [hcnz, ↓reduceIte] at hev
        simp only [Instr.sem, AVM.dstep, hget cond hwf.1.1.2 cv hc, hget a hwf.1.2 c hev,
          hcnz, ↓reduceIte]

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
  cases ins <;> simp only [constBranchDir] at hbr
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
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hbr
    subst hbr
    exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
      by simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]⟩
  case jne a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hbr
    subst hbr
    exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
      by simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]⟩
  case jult a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hbr
    subst hbr
    exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
      by simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]⟩
  case juge a b tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    cases ha : vc.getD a.toNat none <;> cases hb : vc.getD b.toNat none <;>
      simp [ha, hb] at hbr
    subst hbr
    exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
      by simp [Instr.sem, AVM.dstep, hget a hwf.1.1 _ ha, hget b hwf.1.2 _ hb]⟩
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
    cases ha : vc.getD a.toNat none with
    | none => simp [ha] at hbr
    | some x =>
      simp only [ha, Option.map_some, Option.some.injEq] at hbr; subst hbr
      exact ⟨rfl, rfl, rfl, (fun _ _ _ h => by cases h), fun _ => rfl, tgt, rfl,
        by simp [Instr.sem, AVM.dstep, hget a hwf.1 x ha]⟩
  case jntst a imm tgt =>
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
  cases ins <;> simp_all [instrDef0?, instrDef1?, nextOutVC]

public theorem nextOutVC_eq_of_def2 (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    {sd0 sd1 : Slot} (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = some sd1) :
    nextOutVC fns vc ins = (vc.setIfInBounds sd0.toNat none).setIfInBounds sd1.toNat none := by
  cases ins <;> simp_all [instrDef0?, instrDef1?, nextOutVC]

public theorem nextOutVC_eq_of_noDef (fns : Array FnInfo) (vc : Array (Option UInt64)) {ins : Instr}
    (h0 : instrDef0? ins = none) (hnc : ∀ fn a r, ins ≠ .call fn a r) :
    nextOutVC fns vc ins = vc := by
  cases ins with
  | call fn a r => exact absurd rfl (hnc fn a r)
  | _ => simp_all [instrDef0?, instrDef1?, nextOutVC]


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
      nextOutPhys fns pc pe ins' = (pc.setIfInBounds d0.toNat (some imm), peKill d0 pe)) ∨
    (∃ a', (ins' = .mov d0 a' ∨ ins' = .zext d0 a') ∧
      nextOutPhys fns pc pe ins' =
        (pc.setIfInBounds d0.toNat (pc.getD a'.toNat none),
         if d0 == a' then pe else (peKill d0 pe).setIfInBounds d0.toNat (some a'))) ∨
    nextOutPhys fns pc pe ins' = (pc.setIfInBounds d0.toNat none, peKill d0 pe) := by
  cases ins' with
  | movI d imm =>
    simp [instrDef0?] at h0; subst h0
    exact Or.inl ⟨imm, rfl, rfl⟩
  | mov d a =>
    simp [instrDef0?] at h0; subst h0
    exact Or.inr (Or.inl ⟨a, Or.inl rfl, rfl⟩)
  | zext d a =>
    simp [instrDef0?] at h0; subst h0
    exact Or.inr (Or.inl ⟨a, Or.inr rfl, rfl⟩)
  | _ =>
    exact Or.inr (Or.inr (by simp_all [instrDef0?, instrDef1?, nextOutPhys]))

public theorem nextOutPhys_eq_of_def2 (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr} {d0 d1 : Slot}
    (h0 : instrDef0? ins' = some d0) (h1 : instrDef1? ins' = some d1) :
    nextOutPhys fns pc pe ins' =
      ((pc.setIfInBounds d0.toNat none).setIfInBounds d1.toNat none, peKill d1 (peKill d0 pe)) := by
  cases ins' <;> simp_all [instrDef0?, instrDef1?, nextOutPhys]

public theorem nextOutPhys_eq_of_noDef (fns : Array FnInfo) (pc : Array (Option UInt64))
    (pe : Array (Option Slot)) {ins' : Instr}
    (h0 : instrDef0? ins' = none) (hnc : ∀ fn a r, ins' ≠ .call fn a r) :
    nextOutPhys fns pc pe ins' = (pc, pe) := by
  cases ins' with
  | call fn a r => exact absurd rfl (hnc fn a r)
  | _ => simp_all [instrDef0?, instrDef1?, nextOutPhys]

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
  · refine ⟨fun p q hp hpe => hpe_lt p q hp (peKill_get d0 pe (hpe_sz ▸ hp) hpe).2.2,
      fun p c hp hpc => ?_, fun p q hp hpe => ?_⟩
    · subst hf'1
      by_cases hpd : p = d0.toNat
      · subst hpd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hd0)] at hpc
        cases hpc; rw [frameSet_getD_eq (hf'A ▸ hd0), hmovI imm him]
      · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
        rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc
    · obtain ⟨hpd, hqd, hpe0⟩ := peKill_get d0 pe (hpe_sz ▸ hp) hpe
      subst hf'1
      rw [frameSet_getD_ne _ _ _ hpd,
        frameSet_getD_ne _ _ _ (fun h => hqd (UInt16.toNat.inj h))]
      exact hpe_ok p q hp hpe0
  · obtain ⟨ha', hval⟩ := hcopy a' hcp
    refine ⟨fun p q hp hpe => ?_, fun p c hp hpc => ?_, fun p q hp hpe => ?_⟩
    · by_cases hda : d0 == a'
      · rw [ite_eq_left_iff.mpr (fun h => absurd hda h)] at hpe; exact hpe_lt p q hp hpe
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hda)] at hpe
        by_cases hpd : p = d0.toNat
        · subst hpd
          have hszp : d0.toNat < (peKill d0 pe).size := by rw [peKill_size, hpe_sz]; exact hd0
          rw [array_getD_setIfInBounds_eq _ _ _ _ hszp] at hpe; cases hpe; exact ha'
        · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpe
          exact hpe_lt p q hp (peKill_get d0 pe (hpe_sz ▸ hp) hpe).2.2
    · subst hf'1
      by_cases hpd : p = d0.toNat
      · subst hpd; rw [array_getD_setIfInBounds_eq _ _ _ _ (hpc_sz ▸ hd0)] at hpc
        rw [frameSet_getD_eq (hf'A ▸ hd0), hval]; exact hpc_ok a'.toNat c ha' hpc
      · rw [array_getD_setIfInBounds_ne _ _ _ _ _ hpd] at hpc
        rw [frameSet_getD_ne _ _ _ hpd]; exact hpc_ok p c hp hpc
    · subst hf'1
      by_cases hda : d0 = a'
      · have hdab : (d0 == a') = true := beq_iff_eq.mpr hda
        simp only [hdab, ↓reduceIte] at hpe
        have hqlt := hpe_lt p q hp hpe
        have hnoop : ∀ w, (AVM.frameSet f'A d0 val).getD w 0 = f'A.getD w 0 := fun w => by
          by_cases hw : w = d0.toNat
          · subst hw; rw [frameSet_getD_eq (hf'A ▸ hd0), hval, hda]
          · exact frameSet_getD_ne _ _ _ hw
        rw [hnoop p, hnoop q.toNat]; exact hpe_ok p q hp hpe
      · have hdb : (d0 == a') = false := beq_false_of_ne hda
        simp only [hdb, Bool.false_eq_true, ↓reduceIte] at hpe
        by_cases hpd : p = d0.toNat
        · subst hpd
          have hszp : d0.toNat < (peKill d0 pe).size := by rw [peKill_size, hpe_sz]; exact hd0
          rw [array_getD_setIfInBounds_eq _ _ _ _ hszp] at hpe; cases hpe
          have hne : a'.toNat ≠ d0.toNat := fun h => hda (UInt16.toNat.inj h).symm
          rw [frameSet_getD_eq (hf'A ▸ hd0), frameSet_getD_ne _ _ _ hne, hval]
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
