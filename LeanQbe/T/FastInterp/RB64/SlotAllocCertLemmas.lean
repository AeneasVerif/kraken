/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.SlotAllocCopyProp
public import LeanQbe.T.FastInterp.RB64.ProgPassSim

/-!
# Direct-Fast CopyProp Certificate & Step-Simulation Lemmas (`RB64.SlotAllocCertLemmas`)

Helper lemmas (`<= std3`, `0` `FastInterp.Instr`/`CallBank` imports, `< 2.0 MB` pub `.olean`)
for `LeanQbe.T.FastInterp.RB64.SlotAllocLemmas`:
1. Direct empty-row-aware `#[]` certificate frame invariant (`CertFrameRel`) and tail-recursive
   validator loop specs (`optSub_spec`, `checkDefdAux_spec`, `checkPeBoundsAux_spec`,
   `buildLiveListAux_mem`, `checkTouchedAux_spec`, `dfPreClearAux_spec`, `checkFrameAux_spec`,
   `checkSliceMap_spec`, `checkSuccsFast_spec`) — eliminating `padCert` / `FastCert` bridges.
2. Physical/virtual map transfer lemmas (`peKill_get`, `peKillRange_get`, `clearOptRange_get`,
   `stepMovIPrefixFast_sound`, `nextOutVCFast_shape`, `nextOutPhysFast_shape`).
3. Pure constant evaluation & constant-branch soundness (`evalConstInstr_sound`,
   `constBranchDir_sound`).
4. 19-shape semantic factorization (`OpShape`, `Instr.shape`, `execShape_eq`) yielding compact
   remapped-step and specialized-step simulation (`step_remap_sim`, `step_spec_sim`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Direct `#[]`-Aware `CertFrameRel` & Tail-Recursive Validator Specs -/

/-- Direct empty-row-aware (`#[]` = all-`none`/false) copy/constant-prop frame invariant. -/
public structure CertFrameRel (ns ns' : Nat) (lrow : Array Bool) (row : Array Slot)
    (vc : Array (Option UInt64)) (df : Array Bool)
    (pc : Array (Option UInt64)) (pe : Array (Option Slot))
    (f f' : List UInt64) : Prop where
  f_len : f.length = ns
  f'_len : f'.length = ns'
  lrow_sz : lrow.size = ns
  row_sz : row.size = ns
  vc_sz : vc.isEmpty = true ∨ vc.size = ns
  df_sz : df.isEmpty = true ∨ df.size = ns
  pc_sz : pc.isEmpty = true ∨ pc.size = ns'
  pe_sz : pe.isEmpty = true ∨ pe.size = ns'
  df_wf : ∀ v, v < ns → df.getD v false = true →
    lrow.getD v false = true ∧ (vc.getD v none).isSome = true
  pe_lt : ∀ p, p < ns' → ∀ q, pe.getD p none = some q → q.toNat < ns'
  vc_ok : ∀ v, v < ns → ∀ c, vc.getD v none = some c → f.getD v 0 = c
  agree : ∀ v, v < ns → lrow.getD v false = true → df.getD v false = false →
    (row.getD v 0).toNat < ns' ∧ f.getD v 0 = f'.getD (row.getD v 0).toNat 0
  pc_ok : ∀ p, p < ns' → ∀ c, pc.getD p none = some c → f'.getD p 0 = c
  pe_ok : ∀ p, p < ns' → ∀ q, pe.getD p none = some q → f'.getD p 0 = f'.getD q.toNat 0

public theorem array_getD_of_lt {α : Type} (xs : Array α) (i : Nat) (d : α) (hi : i < xs.size) :
    xs.getD i d = xs[i] := by
  simp [Array.getD, hi]

public theorem array_getD_of_ge {α : Type} (xs : Array α) (i : Nat) (d : α) (hge : ¬ i < xs.size) :
    xs.getD i d = d := by
  simp [Array.getD, hge]

public theorem array_getD_of_isEmpty {α : Type} (xs : Array α) (d : α) (i : Nat)
    (he : xs.isEmpty = true) : xs.getD i d = d := by
  have hsz : xs.size = 0 := Array.isEmpty_iff_size_eq_zero.mp he
  simp [Array.getD, hsz]

public theorem array_getD_setIfInBounds_self {α : Type} (xs : Array α) (i : Nat) (v d : α)
    (hi : i < xs.size) : (xs.setIfInBounds i v).getD i d = v := by
  simp [Array.getD, hi]

public theorem array_getD_setIfInBounds_ne {α : Type} (xs : Array α) (i j : Nat) (v d : α)
    (hne : i ≠ j) : (xs.setIfInBounds i v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.size
  · simp [Array.getD, hj, Array.getElem_setIfInBounds_ne (h := hne)]
  · simp [Array.getD, hj]

public theorem ensureOpt_size {α : Type} (sz : Nat) (xs : Array (Option α)) :
    (ensureOpt sz xs).size = sz := by
  unfold ensureOpt
  split
  · next h => exact beq_iff_eq.mp h
  · simp

public theorem ensureOpt_getD {α : Type} (sz : Nat) (xs : Array (Option α)) (i : Nat)
    (hsz : xs.isEmpty = true ∨ xs.size = sz) :
    (ensureOpt sz xs).getD i none = xs.getD i none := by
  unfold ensureOpt
  split
  · rfl
  · next hne =>
    have he : xs.isEmpty = true := by
      rcases hsz with h1 | h2
      · exact h1
      · exact absurd (beq_iff_eq.mpr h2) hne
    rw [array_getD_of_isEmpty xs none i he]
    simp [Array.getD]

private theorem nat_lt_of_sub_succ {n i d : Nat} (h : n - i = d + 1) : i < n :=
  Nat.lt_of_sub_ne_zero (by rw [h]; exact Nat.succ_ne_zero d)

private theorem nat_sub_succ_of_sub_succ {n i d : Nat} (h : n - i = d + 1) :
    n - (i + 1) = d := by
  rw [Nat.sub_add_eq, h]; rfl

private theorem nat_false_of_sub_zero {n i k : Nat} (hn : n - i = 0)
    (hlo : i ≤ k) (hhi : k < n) : False :=
  Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp hn) (Nat.lt_of_le_of_lt hlo hhi)

private theorem nat_sub_eq_one_add_sub_succ {a j : Nat} (h : j + 1 ≤ a) :
    a - j = 1 + (a - (j + 1)) := by
  rw [Nat.add_comm 1, ← Nat.sub_add_comm h, Nat.add_comm a 1, Nat.add_comm j 1,
    Nat.add_sub_add_left]

public theorem optSubAux_spec {α : Type} [BEq α] [LawfulBEq α] (sub sup : Array (Option α)) :
    ∀ (i n : Nat), optSubAux sub sup i n = true →
      ∀ k, i ≤ k → k < n → ∀ c, sub.getD k none = some c → sup.getD k none = some c := by
  intro i n
  induction hn : n - i generalizing i with
  | zero => intro _ k hlo hhi; exact False.elim (nat_false_of_sub_zero hn hlo hhi)
  | succ d ih =>
    intro h k hlo hhi c hc
    unfold optSubAux at h
    have hi : i < n := nat_lt_of_sub_succ hn
    rw [dite_eq_left hi] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · rw [hc] at h; dsimp only at h
      cases hsup : sup.getD i none with
      | none => rw [hsup] at h; cases h
      | some c' =>
        rw [hsup] at h
        cases heq : (c' == c) with
        | false =>
          have hbe : ((some c' : Option α) == some c) = false := by
            change (c' == c) = false; exact heq
          rw [hbe] at h; cases h
        | true => exact congrArg some (beq_iff_eq.mp heq)
    · cases hsub : sub.getD i none with
      | none =>
        rw [hsub] at h; dsimp only at h
        exact ih (i + 1) (nat_sub_succ_of_sub_succ hn) h k hlt hhi c hc
      | some c0 =>
        rw [hsub] at h; dsimp only at h
        cases heq : (sup.getD i none == some c0) with
        | false => rw [heq] at h; cases h
        | true =>
          rw [heq] at h
          exact ih (i + 1) (nat_sub_succ_of_sub_succ hn) h k hlt hhi c hc

public theorem optSub_spec {α : Type} [BEq α] [LawfulBEq α] {sub sup : Array (Option α)} {n : Nat}
    (h : optSub sub sup n = true) :
    ∀ k, k < n → ∀ c, sub.getD k none = some c → sup.getD k none = some c := by
  unfold optSub at h
  rcases (Bool.or_eq_true _ _).mp h with he | haux
  · intro k _ c hc
    rw [array_getD_of_isEmpty sub none k he] at hc; cases hc
  · intro k hk c hc
    exact optSubAux_spec sub sup 0 n haux k (Nat.zero_le _) hk c hc

public theorem checkDefdAux_spec (lrow : Array Bool) (vc : Array (Option UInt64))
    (df : Array Bool) :
    ∀ (i n : Nat), checkDefdAux lrow vc df i n = true →
      ∀ v, i ≤ v → v < n → df.getD v false = true →
        lrow.getD v false = true ∧ (vc.getD v none).isSome = true := by
  intro i n
  induction hn : n - i generalizing i with
  | zero => intro _ v hlo hhi; exact False.elim (nat_false_of_sub_zero hn hlo hhi)
  | succ d ih =>
    intro h v hlo hhi hdf
    unfold checkDefdAux at h
    have hi : i < n := nat_lt_of_sub_succ hn
    rw [dite_eq_left hi] at h
    cases hbad : (df.getD i false && (!(lrow.getD i false) || (vc.getD i none).isNone)) with
    | true => rw [hbad] at h; cases h
    | false =>
      rw [hbad] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · rw [hdf, Bool.true_and] at hbad
        have hl : lrow.getD i false = true := by
          cases hl0 : lrow.getD i false
          · rw [hl0] at hbad; cases hbad
          · rfl
        have hvc : (vc.getD i none).isSome = true := by
          cases hv0 : vc.getD i none
          · rw [hl, hv0] at hbad; cases hbad
          · rfl
        exact ⟨hl, hvc⟩
      · exact ih (i + 1) (nat_sub_succ_of_sub_succ hn) h v hlt hhi hdf

public theorem checkPeBoundsAux_spec (pe : Array (Option Slot)) :
    ∀ (i ns' : Nat), checkPeBoundsAux pe i ns' = true →
      ∀ p, i ≤ p → p < ns' → ∀ q, pe.getD p none = some q → q.toNat < ns' := by
  intro i ns'
  induction hn : ns' - i generalizing i with
  | zero => intro _ p hlo hhi; exact False.elim (nat_false_of_sub_zero hn hlo hhi)
  | succ d ih =>
    intro h p hlo hhi q hq
    unfold checkPeBoundsAux at h
    have hi : i < ns' := nat_lt_of_sub_succ hn
    rw [dite_eq_left hi] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · rw [hq] at h; dsimp only at h
      by_cases hqlt : q.toNat < ns'
      · exact hqlt
      · rw [ite_eq_right hqlt] at h; cases h
    · cases hpe : pe.getD i none with
      | none =>
        rw [hpe] at h; dsimp only at h
        exact ih (i + 1) (nat_sub_succ_of_sub_succ hn) h p hlt hhi q hq
      | some q0 =>
        rw [hpe] at h; dsimp only at h
        by_cases hq0 : q0.toNat < ns'
        · rw [ite_eq_left hq0] at h
          exact ih (i + 1) (nat_sub_succ_of_sub_succ hn) h p hlt hhi q hq
        · rw [ite_eq_right hq0] at h; cases h

private theorem buildLiveListAux_mem_aux (lrow : Array Bool) :
    ∀ (i n : Nat) (acc : Array Nat) (v : Nat),
      ((∃ idx, ∃ h : idx < acc.size, acc[idx] = v) ∨
        (i ≤ v ∧ v < n ∧ lrow.getD v false = true)) →
      ∃ idx, ∃ h : idx < (buildLiveListAux lrow i n acc).size,
        (buildLiveListAux lrow i n acc)[idx] = v := by
  intro i n
  induction hn : n - i generalizing i with
  | zero =>
    intro acc v hor
    unfold buildLiveListAux
    have hge : ¬ i < n := Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp hn)
    simp only [hge, ↓reduceDIte]
    rcases hor with hex | ⟨hlo, hhi, _⟩
    · exact hex
    · exact False.elim (nat_false_of_sub_zero hn hlo hhi)
  | succ d ih =>
    intro acc v hor
    unfold buildLiveListAux
    have hi : i < n := nat_lt_of_sub_succ hn
    simp only [hi, ↓reduceDIte]
    refine ih (i + 1) (nat_sub_succ_of_sub_succ hn)
      (if lrow.getD i false = true then acc.push i else acc) v ?_
    rcases hor with ⟨idx, hidx, hv⟩ | ⟨hlo, hhi, hl⟩
    · left
      cases hli : lrow.getD i false with
      | true =>
        rw [ite_eq_left rfl]
        exact ⟨idx, by rw [Array.size_push]; exact Nat.lt_succ_of_lt hidx,
          by rw [Array.getElem_push_lt hidx]; exact hv⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        exact ⟨idx, hidx, hv⟩
    · rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · left
        rw [hl, ite_eq_left rfl]
        exact ⟨acc.size, by rw [Array.size_push]; exact Nat.lt_succ_self _, Array.getElem_push_eq⟩
      · right; exact ⟨hlt, hhi, hl⟩

public theorem buildLiveListAux_mem (lrow : Array Bool) (n : Nat) {v : Nat}
    (hv : v < n) (hl : lrow.getD v false = true) :
    ∃ idx, ∃ h : idx < (buildLiveListAux lrow 0 n #[]).size,
      (buildLiveListAux lrow 0 n #[])[idx] = v :=
  buildLiveListAux_mem_aux lrow 0 n #[] v (Or.inr ⟨Nat.zero_le _, hv, hl⟩)

public theorem checkTouchedAux_spec (liveList : Array Nat) (df touched : Array Bool)
    (row : Array Slot) :
    ∀ (idx : Nat), checkTouchedAux liveList df touched row idx = true →
      ∀ j (hj : j < liveList.size), idx ≤ j →
        df.getD liveList[j] false = false →
        touched.getD (row.getD liveList[j] 0).toNat false = false := by
  intro idx
  induction hn : liveList.size - idx generalizing idx with
  | zero => intro _ j hj hlo; exact False.elim (nat_false_of_sub_zero hn hlo hj)
  | succ d ih =>
    intro h j hj hlo hdf
    unfold checkTouchedAux at h
    have hi : idx < liveList.size := nat_lt_of_sub_succ hn
    rw [dite_eq_left hi] at h; dsimp only at h
    cases hbad : (!(df.getD liveList[idx] false) &&
        touched.getD (row.getD liveList[idx] 0).toNat false) with
    | true => rw [hbad] at h; cases h
    | false =>
      rw [hbad] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · cases ht : touched.getD (row.getD liveList[idx] 0).toNat false
        · rfl
        · rw [hdf, ht] at hbad; cases hbad
      · exact ih (idx + 1) (nat_sub_succ_of_sub_succ hn) h j hj hlt hdf

private theorem dfPreClearStep_props (ns i : Nat) (hi : i < ns)
    (vc pcA : Array (Option UInt64)) (row : Array Slot) (df : Array Bool) (hsz : df.size = ns) :
    let df' :=
      if df.getD i false then
        match vc.getD i none, pcA.getD (row.getD i 0).toNat none with
        | some c1, some c2 => if c1 == c2 then df.setIfInBounds i false else df
        | _, _ => df
      else df
    df'.size = ns ∧
    (∀ v, v ≠ i → df'.getD v false = df.getD v false) ∧
    df'.getD i false =
      (df.getD i false &&
        match vc.getD i none, pcA.getD (row.getD i 0).toNat none with
        | some c1, some c2 => c1 != c2
        | _, _ => true) := by
  dsimp only
  cases hdi : df.getD i false with
  | false => exact ⟨hsz, fun _ _ => rfl, hdi⟩
  | true =>
    rw [ite_eq_left rfl, Bool.true_and]
    cases hvc : vc.getD i none with
    | none => exact ⟨hsz, fun _ _ => rfl, hdi⟩
    | some c1 =>
      cases hpc : pcA.getD (row.getD i 0).toNat none with
      | none => exact ⟨hsz, fun _ _ => rfl, hdi⟩
      | some c2 =>
        dsimp only
        cases heq : (c1 == c2) with
        | true =>
          have hne : (c1 != c2) = false := by rw [bne, heq]; rfl
          rw [ite_eq_left rfl, hne]
          exact ⟨by rw [Array.size_setIfInBounds, hsz],
            fun v hne' => array_getD_setIfInBounds_ne df i v false false (Ne.symm hne'),
            array_getD_setIfInBounds_self df i false false (hsz ▸ hi)⟩
        | false =>
          have hne : (c1 != c2) = true := by rw [bne, heq]; rfl
          rw [ite_eq_right Bool.false_ne_true, hne]
          exact ⟨hsz, fun _ _ => rfl, hdi⟩

private theorem dfPreClearAux_props (ns : Nat) (vc pcA : Array (Option UInt64))
    (row : Array Slot) :
    ∀ (i : Nat) (df : Array Bool), df.size = ns →
      (dfPreClearAux ns vc pcA row i df).size = ns ∧
      (∀ v, v < i → (dfPreClearAux ns vc pcA row i df).getD v false = df.getD v false) ∧
      (∀ v, i ≤ v → v < ns →
        (dfPreClearAux ns vc pcA row i df).getD v false =
          (df.getD v false &&
            match vc.getD v none, pcA.getD (row.getD v 0).toNat none with
            | some c1, some c2 => c1 != c2
            | _, _ => true)) := by
  intro i
  induction hn : ns - i generalizing i with
  | zero =>
    intro df hsz
    unfold dfPreClearAux
    rw [dite_eq_right (Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp hn))]
    exact ⟨hsz, fun _ _ => rfl, fun v hlo hhi => False.elim (nat_false_of_sub_zero hn hlo hhi)⟩
  | succ d ih =>
    intro df hsz
    unfold dfPreClearAux
    have hi : i < ns := nat_lt_of_sub_succ hn
    rw [dite_eq_left hi]; dsimp only
    obtain ⟨hdf'_sz, hdf'_ne, hdf'_eq⟩ := dfPreClearStep_props ns i hi vc pcA row df hsz
    obtain ⟨hsz1, hlt1, hge1⟩ := ih (i + 1) (nat_sub_succ_of_sub_succ hn) _ hdf'_sz
    refine ⟨hsz1, ?_, ?_⟩
    · intro v hv
      exact (hlt1 v (Nat.lt_succ_of_lt hv)).trans (hdf'_ne v (Nat.ne_of_lt hv))
    · intro v hlo hhi
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · exact (hlt1 i (Nat.lt_succ_self i)).trans hdf'_eq
      · exact (hge1 v hlt hhi).trans (congrArg (· && _) (hdf'_ne v (Nat.ne_of_gt hlt)))

public theorem dfPreClearAux_spec (ns : Nat) (vc pcA : Array (Option UInt64))
    (row : Array Slot) (df : Array Bool) (hsz : df.size = ns) :
    (dfPreClearAux ns vc pcA row 0 df).size = ns ∧
    ∀ v, v < ns →
      (dfPreClearAux ns vc pcA row 0 df).getD v false =
        (df.getD v false &&
          match vc.getD v none, pcA.getD (row.getD v 0).toNat none with
          | some c1, some c2 => c1 != c2
          | _, _ => true) :=
  let ⟨h1, _, h2⟩ := dfPreClearAux_props ns vc pcA row 0 df hsz
  ⟨h1, fun v hv => h2 v (Nat.zero_le _) hv⟩

public theorem checkFrameAux_spec (fns : Array FnInfo) (liveList : Array Nat) (nextDF : Array Bool)
    (nextRow : Array Slot) (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (skipped isFoldBr : Bool) (d0 d1 retB : Slot) :
    ∀ (idx : Nat),
      checkFrameAux fns liveList nextDF nextRow ins row dfPre outVC outPC outPE
        skipped isFoldBr d0 d1 retB idx = true →
      ∀ j (hj : j < liveList.size), idx ≤ j →
        checkEdgeLiveVar fns ins row dfPre outVC outPC outPE skipped isFoldBr
          d0 d1 retB nextDF nextRow liveList[j] = true := by
  intro idx
  induction hn : liveList.size - idx generalizing idx with
  | zero => intro _ j hj hlo; exact False.elim (nat_false_of_sub_zero hn hlo hj)
  | succ d ih =>
    intro h j hj hlo
    unfold checkFrameAux at h
    have hi : idx < liveList.size := nat_lt_of_sub_succ hn
    rw [dite_eq_left hi] at h; dsimp only at h
    cases hcur : checkEdgeLiveVar fns ins row dfPre outVC outPC outPE skipped isFoldBr
        d0 d1 retB nextDF nextRow liveList[idx] with
    | false => rw [hcur] at h; cases h
    | true =>
      rw [hcur] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · exact hcur
      · exact ih (idx + 1) (nat_sub_succ_of_sub_succ hn) h j hj hlt

public theorem checkSuccsFast_spec (fns : Array FnInfo) (n ns ns' : Nat)
    (liveIdx : Array (Array Nat)) (cmap : Array (Array Slot)) (cert : CopyPropCert)
    (ins : Instr) (row : Array Slot) (dfPre : Array Bool)
    (outVC outPC : Array (Option UInt64)) (outPE : Array (Option Slot))
    (isFoldBr : Bool) (d0 d1 retB : Slot) :
    ∀ (succs : List Nat),
      checkSuccsFast fns n ns ns' liveIdx cmap cert ins row dfPre outVC outPC outPE
        isFoldBr d0 d1 retB succs = true →
      ∀ s, s ∈ succs →
        s < n ∧
        checkSuccEdgeFast fns ns ns' (liveIdx.getD s #[]) cmap cert ins row dfPre
          outVC outPC outPE false isFoldBr d0 d1 retB s = true
  | [], _, _, hs => by cases hs
  | s0 :: rest, h, s, hs => by
    unfold checkSuccsFast at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h11 := (Bool.and_eq_true _ _).mp h1.1
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact ⟨of_decide_eq_true h11.1, h11.2⟩
    · exact checkSuccsFast_spec fns n ns ns' liveIdx cmap cert ins row dfPre
        outVC outPC outPE isFoldBr d0 d1 retB rest h1.2 s hmem

public theorem checkAllStepsFast_spec (fns : Array FnInfo) (fn fn' : FnInfo)
    (slice pre : Array Instr)
    (liveIn : Array (Array Bool)) (liveIdx : Array (Array Nat))
    (cmap : Array (Array Slot)) (pcMap : Array Nat) (cert : CopyPropCert) :
    ∀ (k n : Nat),
      checkAllStepsFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k n = true →
      ∀ m, k ≤ m → m < n → cert.reach.getD m false = true →
        checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert m = true := by
  intro k n
  induction hn : n - k generalizing k with
  | zero => intro _ m hlo hhi; exact False.elim (nat_false_of_sub_zero hn hlo hhi)
  | succ d ih =>
    intro h m hlo hhi hr
    unfold checkAllStepsFast at h
    have hk : k < n := nat_lt_of_sub_succ hn
    rw [dite_eq_left hk] at h; dsimp only at h
    cases hok : (if !(cert.reach.getD k false) then true
        else checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k) with
    | false => rw [hok] at h; cases h
    | true =>
      rw [hok] at h; rw [ite_eq_left rfl] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · rw [hr] at hok; exact hok
      · exact ih (k + 1) (nat_sub_succ_of_sub_succ hn) h m hlt hhi hr

public theorem checkSliceMap_spec {row : Array Slot} {base count : Nat} {base' : Slot}
    (h : checkSliceMap row base count base' = true) :
    ∀ i, i < count → (row.getD (base + i) 0).toNat = base'.toNat + i := by
  unfold checkSliceMap at h
  rcases (Bool.or_eq_true _ _).mp h with h0 | hall
  · intro i hi
    rw [beq_iff_eq.mp h0] at hi; exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    have hi' : i < 0 + count := by rw [Nat.zero_add]; exact hi
    exact beq_iff_eq.mp ((rangeAll_iff 0 count _).mp hall i (Nat.zero_le _) hi')

/-! ## 2. Map Transfers (`peKill`, `peKillRange`, `clearOptRange`, `stepMovIPrefixFast`) -/

private theorem any_isSome_false_getD {α : Type} (xs : Array (Option α))
    (h : xs.any Option.isSome = false) (i : Nat) : xs.getD i none = none := by
  by_cases hi : i < xs.size
  · have hnot : ∀ (j : Nat) (hj : j < xs.size), xs[j].isSome = false := by
      intro j hj
      cases hs : xs[j].isSome with
      | false => rfl
      | true =>
        have htrue : xs.any Option.isSome = true := by
          rw [Array.any_eq_true]; exact ⟨j, hj, hs⟩
        rw [h] at htrue; cases htrue
    have h0 := hnot i hi
    rw [array_getD_of_lt xs i none hi]
    cases hx : xs[i] with
    | none => rfl
    | some _ => rw [hx] at h0; cases h0
  · exact array_getD_of_ge xs i none hi

public theorem peKill_size (dst : Slot) (pe : Array (Option Slot)) :
    (peKill dst pe).size = pe.size := by
  unfold peKill; split <;> simp

public theorem peKill_isEmpty_or_size (dst : Slot) (pe : Array (Option Slot)) (sz : Nat)
    (h : pe.isEmpty = true ∨ pe.size = sz) :
    (peKill dst pe).isEmpty = true ∨ (peKill dst pe).size = sz := by
  rw [Array.isEmpty_iff_size_eq_zero, peKill_size]
  simpa [Array.isEmpty_iff_size_eq_zero] using h

public theorem peKill_get (dst : Slot) (pe : Array (Option Slot)) {p : Nat} {q : Slot}
    (h : (peKill dst pe).getD p none = some q) :
    p ≠ dst.toNat ∧ q ≠ dst ∧ pe.getD p none = some q := by
  unfold peKill at h
  cases hany : pe.any Option.isSome with
  | false =>
    simp only [hany, Bool.not_false, ↓reduceIte] at h
    rw [any_isSome_false_getD pe hany p] at h; cases h
  | true =>
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hp : p < pe.size
    · by_cases hpd : p = dst.toNat
      · subst hpd
        rw [array_getD_setIfInBounds_self _ dst.toNat none none (by simp [hp])] at h
        cases h
      · rw [array_getD_setIfInBounds_ne _ dst.toNat p none none (Ne.symm hpd)] at h
        rw [array_getD_of_lt _ p none (by simp [hp]), Array.getElem_map] at h
        cases h0 : pe[p] with
        | none => rw [h0] at h; cases h
        | some q0 =>
          rw [h0] at h; dsimp only at h
          split at h
          · cases h
          · next hne =>
            have hqeq : q0 = q := Option.some.inj h
            subst hqeq
            refine ⟨hpd, fun heq => hne (beq_iff_eq.mpr heq), ?_⟩
            rw [array_getD_of_lt pe p none hp, h0]
    · rw [array_getD_of_ge _ p none (by simp [hp])] at h; cases h

public theorem clearOptRange_size {α : Type} (base count : Nat) (xs : Array (Option α)) :
    (clearOptRange base count xs).size = xs.size := by
  unfold clearOptRange; split <;> simp

public theorem clearOptRange_isEmpty_or_size {α : Type} (base count sz : Nat)
    (xs : Array (Option α))
    (h : xs.isEmpty = true ∨ xs.size = sz) :
    (clearOptRange base count xs).isEmpty = true ∨ (clearOptRange base count xs).size = sz := by
  rw [Array.isEmpty_iff_size_eq_zero, clearOptRange_size]
  simpa [Array.isEmpty_iff_size_eq_zero] using h

public theorem clearOptRange_get {α : Type} (base count : Nat) (xs : Array (Option α))
    {p : Nat} {c : α}
    (h : (clearOptRange base count xs).getD p none = some c) :
    ¬ (base ≤ p ∧ p < base + count) ∧ xs.getD p none = some c := by
  unfold clearOptRange at h
  cases hany : xs.any Option.isSome with
  | false =>
    simp only [hany, Bool.not_false, ↓reduceIte] at h
    rw [any_isSome_false_getD xs hany p] at h; cases h
  | true =>
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hp : p < xs.size
    · rw [array_getD_of_lt _ p none (by simp [hp]), Array.getElem_map, Array.getElem_range] at h
      split at h
      · cases h
      · next hout =>
        exact ⟨fun hin => hout ((inRange_iff base count p).mpr hin),
          by rw [array_getD_of_lt xs p none hp]; exact h⟩
    · rw [array_getD_of_ge _ p none (by simp [hp])] at h; cases h

public theorem peKillRange_size (base count : Nat) (pe : Array (Option Slot)) :
    (peKillRange base count pe).size = pe.size := by
  unfold peKillRange; split <;> simp

public theorem peKillRange_isEmpty_or_size (base count sz : Nat) (pe : Array (Option Slot))
    (h : pe.isEmpty = true ∨ pe.size = sz) :
    (peKillRange base count pe).isEmpty = true ∨ (peKillRange base count pe).size = sz := by
  rw [Array.isEmpty_iff_size_eq_zero, peKillRange_size]
  simpa [Array.isEmpty_iff_size_eq_zero] using h

public theorem peKillRange_get (base count : Nat) (pe : Array (Option Slot)) {p : Nat} {q : Slot}
    (h : (peKillRange base count pe).getD p none = some q) :
    ¬ (base ≤ p ∧ p < base + count) ∧
    ¬ (base ≤ q.toNat ∧ q.toNat < base + count) ∧
    pe.getD p none = some q := by
  unfold peKillRange at h
  cases hany : pe.any Option.isSome with
  | false =>
    simp only [hany, Bool.not_false, ↓reduceIte] at h
    rw [any_isSome_false_getD pe hany p] at h; cases h
  | true =>
    simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hp : p < pe.size
    · rw [array_getD_of_lt _ p none (by simp [hp]), Array.getElem_map, Array.getElem_range] at h
      split at h
      · cases h
      · next houtP =>
        have hpe_eq : pe.getInternal p hp = pe.getD p none := by simp [Array.getD, hp]
        rw [hpe_eq] at h
        cases hq : pe.getD p none with
        | none => rw [hq] at h; cases h
        | some q0 =>
          rw [hq] at h; dsimp only at h
          split at h
          · cases h
          · next houtQ =>
            have hqeq : q0 = q := Option.some.inj h
            subst hqeq
            exact ⟨fun hi => houtP ((inRange_iff base count p).mpr hi),
              fun hi => houtQ ((inRange_iff base count q0.toNat).mpr hi), rfl⟩
    · rw [array_getD_of_ge _ p none (by simp [hp])] at h; cases h

private theorem opt_none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

private theorem isMovI?_eq_some {ins : Instr} {dst : Slot} {imm : UInt64}
    (hm : isMovI? ins = some (dst, imm)) : ins = .core (.movi dst imm) := by
  cases ins with
  | core c =>
    cases c with
    | movi d i => rcases Prod.mk.inj (Option.some.inj hm) with ⟨rfl, rfl⟩; rfl
    | _ => exact False.elim (opt_none_ne_some hm)
  | opt _ | amode _ | fbr _ => cases hm

/-- Soundness of `stepMovIPrefixFast`: executes `j' - j` `.core (.movi ..)` steps in `P'`,
preserving `mem`/`stk`/`retCount`, maintaining `(pc, pe)`, and recording every written physical
slot in `touched`. -/
public theorem stepMovIPrefixFast_sound {P' : Prog} {pre : Array Instr} {entry' ns' : Nat}
    (hcode : ∀ idx (hidx : idx < pre.size),
      ∀ dst imm, pre[idx] = .core (.movi dst imm) →
        P'.code[entry' + idx]? = some (.core (.movi dst imm)) ∧ dst.toNat < ns') :
    ∀ (fuel j : Nat) (pc : Array (Option UInt64)) (pe : Array (Option Slot))
      (touched : Array Bool) (s' : AVM.State),
      s'.pc = entry' + j →
      s'.frame.length = ns' →
      (pc.isEmpty = true ∨ pc.size = ns') →
      (pe.isEmpty = true ∨ pe.size = ns') →
      touched.size = ns' →
      (∀ p, p < ns' → ∀ c, pc.getD p none = some c → s'.frame.getD p 0 = c) →
      (∀ p, p < ns' → ∀ q, pe.getD p none = some q →
        q.toNat < ns' ∧ s'.frame.getD p 0 = s'.frame.getD q.toNat 0) →
      let r := stepMovIPrefixFast pre ns' j fuel pc pe touched
      ∃ s'A,
        j ≤ r.1 ∧
        runSteps P' (r.1 - j) s' = some s'A ∧
        s'A.pc = entry' + r.1 ∧
        s'A.frame.length = ns' ∧
        s'A.retCount = s'.retCount ∧
        s'A.mem = s'.mem ∧
        s'A.stk = s'.stk ∧
        (r.2.1.isEmpty = true ∨ r.2.1.size = ns') ∧
        (r.2.2.1.isEmpty = true ∨ r.2.2.1.size = ns') ∧
        r.2.2.2.size = ns' ∧
        (∀ p, p < ns' → ∀ c, r.2.1.getD p none = some c → s'A.frame.getD p 0 = c) ∧
        (∀ p, p < ns' → ∀ q, r.2.2.1.getD p none = some q →
          q.toNat < ns' ∧ s'A.frame.getD p 0 = s'A.frame.getD q.toNat 0) ∧
        (∀ p, p < ns' → r.2.2.2.getD p false = false →
          touched.getD p false = false ∧ s'A.frame.getD p 0 = s'.frame.getD p 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j pc pe touched s' hpc hlen hpc_sz hpe_sz ht_sz hpc_ok hpe_ok
    exact ⟨s', Nat.le_refl _, by dsimp only [stepMovIPrefixFast]; rw [Nat.sub_self]; rfl,
      hpc, hlen, rfl, rfl, rfl, hpc_sz, hpe_sz, ht_sz, hpc_ok, hpe_ok, fun _ _ ht => ⟨ht, rfl⟩⟩
  | succ f ih =>
    intro j pc pe touched s' hpc hlen hpc_sz hpe_sz ht_sz hpc_ok hpe_ok
    dsimp only [stepMovIPrefixFast]
    cases hget : pre[j]? with
    | none =>
      dsimp only
      exact ⟨s', Nat.le_refl _, by rw [Nat.sub_self]; rfl, hpc, hlen, rfl, rfl, rfl,
        hpc_sz, hpe_sz, ht_sz, hpc_ok, hpe_ok, fun _ _ ht => ⟨ht, rfl⟩⟩
    | some ins =>
      dsimp only
      cases hm : isMovI? ins with
      | none =>
        dsimp only
        exact ⟨s', Nat.le_refl _, by rw [Nat.sub_self]; rfl, hpc, hlen, rfl, rfl, rfl,
          hpc_sz, hpe_sz, ht_sz, hpc_ok, hpe_ok, fun _ _ ht => ⟨ht, rfl⟩⟩
      | some pair =>
        dsimp only
        rcases pair with ⟨dst, imm⟩
        have hins : ins = .core (.movi dst imm) := isMovI?_eq_some hm
        have hj : j < pre.size := by
          rcases Nat.lt_or_ge j pre.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hget; cases hget
        have hprej : pre[j] = .core (.movi dst imm) := by
          rw [Array.getElem?_eq_getElem hj] at hget
          exact (Option.some.inj hget).trans hins
        obtain ⟨hcodej, hdst_lt⟩ := hcode j hj dst imm hprej
        let s1 : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame dst imm }
        have hstep1 : step P' s' = .next s1 := by
          dsimp only [step]; rw [hpc, hcodej]; rfl
        let pe' := if pc.getD dst.toNat none == some imm then pe else peKill dst pe
        let pc' := (ensureOpt ns' pc).setIfInBounds dst.toNat (some imm)
        let touched' := touched.setIfInBounds dst.toNat true
        have hpc'_sz : pc'.isEmpty = true ∨ pc'.size = ns' :=
          Or.inr (by rw [Array.size_setIfInBounds, ensureOpt_size])
        have hpe'_sz : pe'.isEmpty = true ∨ pe'.size = ns' := by
          dsimp only [pe']
          by_cases hs : (pc.getD dst.toNat none == some imm) = true
          · rw [ite_eq_left hs]; exact hpe_sz
          · rw [ite_eq_right hs]; exact peKill_isEmpty_or_size dst pe ns' hpe_sz
        have hpc'_ok : ∀ p, p < ns' → ∀ c, pc'.getD p none = some c → s1.frame.getD p 0 = c := by
          intro p hp c hc
          by_cases hpd : p = dst.toNat
          · subst hpd
            rw [array_getD_setIfInBounds_self _ dst.toNat (some imm) none
              (by rw [ensureOpt_size]; exact hdst_lt)] at hc
            have hceq : imm = c := Option.some.inj hc
            subst hceq
            exact list_getD_set_self s'.frame imm 0 (hlen ▸ hdst_lt)
          · rw [array_getD_setIfInBounds_ne _ dst.toNat p (some imm) none (Ne.symm hpd),
              ensureOpt_getD ns' pc p hpc_sz] at hc
            dsimp only [s1, AVM.frameSet]
            rw [list_getD_set_ne s'.frame imm 0 (Ne.symm hpd)]
            exact hpc_ok p hp c hc
        have hpe'_ok : ∀ p, p < ns' → ∀ q, pe'.getD p none = some q →
            q.toNat < ns' ∧ s1.frame.getD p 0 = s1.frame.getD q.toNat 0 := by
          intro p hp q hq
          dsimp only [pe'] at hq
          by_cases hsame : (pc.getD dst.toNat none == some imm) = true
          · rw [ite_eq_left hsame] at hq
            have hs_eq : s'.frame.getD dst.toNat 0 = imm :=
              hpc_ok dst.toNat hdst_lt imm (beq_iff_eq.mp hsame)
            have hf_eq : ∀ u, s1.frame.getD u 0 = s'.frame.getD u 0 := by
              intro u
              dsimp only [s1, AVM.frameSet]
              by_cases hud : u = dst.toNat
              · subst hud; rw [list_getD_set_self s'.frame imm 0 (hlen ▸ hdst_lt), hs_eq]
              · exact list_getD_set_ne s'.frame imm 0 (Ne.symm hud)
            obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq
            exact ⟨hqlt, by rw [hf_eq p, hf_eq q.toNat, heq]⟩
          · rw [ite_eq_right hsame] at hq
            obtain ⟨hpd, hqd, hq0⟩ := peKill_get dst pe hq
            obtain ⟨hqlt, heq⟩ := hpe_ok p hp q hq0
            have hqdN : q.toNat ≠ dst.toNat :=
              fun heqN => hqd (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heqN))
            refine ⟨hqlt, ?_⟩
            dsimp only [s1, AVM.frameSet]
            rw [list_getD_set_ne s'.frame imm 0 (Ne.symm hpd),
              list_getD_set_ne s'.frame imm 0 (Ne.symm hqdN)]
            exact heq
        obtain ⟨s'A, hle', hrun', hpcA, hlenA, hrcA, hmA, hsA, hpcA_sz, hpeA_sz, htA_sz,
            hpcA_ok, hpeA_ok, htA_ok⟩ :=
          ih (j + 1) pc' pe' touched' s1 (by dsimp only [s1]; rw [hpc, Nat.add_assoc])
            (by dsimp only [s1]; exact frameSet_length s'.frame dst imm ▸ hlen)
            hpc'_sz hpe'_sz (by rw [Array.size_setIfInBounds, ht_sz]) hpc'_ok hpe'_ok
        refine ⟨s'A, Nat.le_trans (Nat.le_succ j) hle', ?_, hpcA, hlenA, hrcA, hmA, hsA,
          hpcA_sz, hpeA_sz, htA_sz, hpcA_ok, hpeA_ok, ?_⟩
        · rw [nat_sub_eq_one_add_sub_succ hle']
          exact runSteps_add (runSteps_one hstep1) hrun'
        · intro p hp htf
          obtain ⟨ht1, hfeq⟩ := htA_ok p hp htf
          by_cases hpd : p = dst.toNat
          · subst hpd
            rw [array_getD_setIfInBounds_self touched dst.toNat true false (ht_sz ▸ hdst_lt)] at ht1
            cases ht1
          · rw [array_getD_setIfInBounds_ne touched dst.toNat p true false (Ne.symm hpd)] at ht1
            exact ⟨ht1, hfeq.trans (list_getD_set_ne s'.frame imm 0 (Ne.symm hpd))⟩

/-! ## 3. Pure Constant Evaluation & Constant-Branch Soundness -/

private theorem u64_sub_self (x : UInt64) : x - x = 0 := by apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_xor_self (x : UInt64) : x ^^^ x = 0 := by apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_zero_mul (x : UInt64) : (0 : UInt64) * x = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_mul_zero (x : UInt64) : x * (0 : UInt64) = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_zero_and (x : UInt64) : (0 : UInt64) &&& x = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_and_zero (x : UInt64) : x &&& (0 : UInt64) = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_allOnes_or (x : UInt64) :
    (0xffffffffffffffff : UInt64) ||| x = 0xffffffffffffffff := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_or, show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.allOnes_or
private theorem u64_or_allOnes (x : UInt64) :
    x ||| (0xffffffffffffffff : UInt64) = 0xffffffffffffffff := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_or, show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.or_allOnes
private theorem u64_zero_shl (y : UInt64) : (0 : UInt64) <<< y = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp
private theorem u64_zero_shr (y : UInt64) : (0 : UInt64) >>> y = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem cmpCode_lt_10_cases {o : CmpCode} (ho : o.toNat < 10) :
    o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7 ∨ o = 8 ∨ o = 9 :=
  match h : o.toNat with
  | 0 => Or.inl (UInt8.toNat.inj h)
  | 1 => Or.inr (Or.inl (UInt8.toNat.inj h))
  | 2 => Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))
  | 3 => Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))
  | 4 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))))
  | 5 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))))
  | 6 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))))))
  | 7 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))))))
  | 8 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (UInt8.toNat.inj h)))))))))
  | 9 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (UInt8.toNat.inj h)))))))))
  | n + 10 => absurd (Eq.mp (congrArg (· < 10) h) ho) (Nat.not_lt.mpr (Nat.le_add_left 10 n))

private theorem u64_lt_irrefl (x : UInt64) : ¬ (x < x) := Nat.lt_irrefl x.toNat
private theorem u64_le_refl (x : UInt64) : x ≤ x := Nat.le_refl x.toNat
private theorem i64_lt_irrefl (x : Int64) : ¬ (x < x) := by
  rw [Int64.lt_iff_toInt_lt]; exact Int.lt_irrefl _
private theorem i64_le_refl (x : Int64) : x ≤ x := by
  rw [Int64.le_iff_toInt_le]; exact Int.le_refl _

private theorem evalCmp_self (o : CmpCode) (sh : UInt8) (x : UInt64) (ho : o.toNat < 10) :
    evalCmp o sh x x = if (o == 0 || o == 3 || o == 5 || o == 7 || o == 9) then 1 else 0 := by
  rcases cmpCode_lt_10_cases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (if (x == x) then (1 : UInt64) else 0) = 1; rw [beq_self_eq_true]; rfl
  · change (if (x != x) then (1 : UInt64) else 0) = 0; rw [bne, beq_self_eq_true]; rfl
  · change (if decide (x < x) then (1 : UInt64) else 0) = 0
    rw [decide_eq_false (u64_lt_irrefl x)]; rfl
  · change (if decide (x ≤ x) then (1 : UInt64) else 0) = 1
    rw [decide_eq_true (u64_le_refl x)]; rfl
  · change (if decide (x < x) then (1 : UInt64) else 0) = 0
    rw [decide_eq_false (u64_lt_irrefl x)]; rfl
  · change (if decide (x ≤ x) then (1 : UInt64) else 0) = 1
    rw [decide_eq_true (u64_le_refl x)]; rfl
  · change (if decide (sext64 sh x < sext64 sh x) then (1 : UInt64) else 0) = 0
    rw [decide_eq_false (i64_lt_irrefl _)]; rfl
  · change (if decide (sext64 sh x ≤ sext64 sh x) then (1 : UInt64) else 0) = 1
    rw [decide_eq_true (i64_le_refl _)]; rfl
  · change (if decide (sext64 sh x < sext64 sh x) then (1 : UInt64) else 0) = 0
    rw [decide_eq_false (i64_lt_irrefl _)]; rfl
  · change (if decide (sext64 sh x ≤ sext64 sh x) then (1 : UInt64) else 0) = 1
    rw [decide_eq_true (i64_le_refl _)]; rfl

private theorem swapCmpCode_of_ge10 {o : CmpCode} (ho : ¬ o.toNat < 10) : swapCmpCode o = o := by
  have hne : ∀ k : UInt8, k.toNat < 10 → o ≠ k := fun k hk heq => ho (heq ▸ hk)
  unfold swapCmpCode swapCmpCode.match_1
  rw [dite_eq_right (hne 0 (by decide)), dite_eq_right (hne 1 (by decide)),
    dite_eq_right (hne 2 (by decide)), dite_eq_right (hne 4 (by decide)),
    dite_eq_right (hne 3 (by decide)), dite_eq_right (hne 5 (by decide)),
    dite_eq_right (hne 6 (by decide)), dite_eq_right (hne 8 (by decide)),
    dite_eq_right (hne 7 (by decide)), dite_eq_right (hne 9 (by decide))]

private theorem evalCmpBool_of_ge10 {o : CmpCode} (sh : UInt8) (a b : UInt64)
    (ho : ¬ o.toNat < 10) : evalCmpBool o sh a b = false := by
  have hne : ∀ k : UInt8, k.toNat < 10 → o ≠ k := fun k hk heq => ho (heq ▸ hk)
  unfold evalCmpBool evalCmpBool.match_1
  rw [dite_eq_right (hne 0 (by decide)), dite_eq_right (hne 1 (by decide)),
    dite_eq_right (hne 2 (by decide)), dite_eq_right (hne 3 (by decide)),
    dite_eq_right (hne 4 (by decide)), dite_eq_right (hne 5 (by decide)),
    dite_eq_right (hne 6 (by decide)), dite_eq_right (hne 7 (by decide)),
    dite_eq_right (hne 8 (by decide)), dite_eq_right (hne 9 (by decide))]

private theorem u64_beq_comm (a b : UInt64) : (b == a) = (a == b) := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [beq_false_of_ne hab, beq_false_of_ne (Ne.symm hab)]

public theorem evalCmp_swap (o : CmpCode) (sh : UInt8) (a b : UInt64) :
    evalCmp (swapCmpCode o) sh b a = evalCmp o sh a b := by
  by_cases ho : o.toNat < 10
  · rcases cmpCode_lt_10_cases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (if (b == a) then (1 : UInt64) else 0) = if (a == b) then 1 else 0
      rw [u64_beq_comm]
    · change (if (b != a) then (1 : UInt64) else 0) = if (a != b) then 1 else 0
      rw [bne, bne, u64_beq_comm]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · rw [swapCmpCode_of_ge10 ho]; unfold evalCmp
    rw [evalCmpBool_of_ge10 sh b a ho, evalCmpBool_of_ge10 sh a b ho]

public theorem u64_and_63_of_nat_eq {y : UInt64} {amt : UInt8}
    (h : (y &&& 63).toNat = amt.toNat) :
    (amt &&& 63).toUInt64 = y &&& 63 := by
  have hlt : amt.toNat < 2 ^ 6 := by
    rw [← h, UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, h]

public theorem u64_and_31_of_nat_eq {y : UInt64} {amt : UInt8}
    (h : (y &&& 31).toNat = amt.toNat) :
    (amt &&& 31).toUInt64 = y &&& 31 := by
  have hlt : amt.toNat < 2 ^ 5 := by
    rw [← h, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, show (31 : UInt8).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt, h]

public theorem u64_and_63_of_31_eq {y : UInt64} {amt : UInt8}
    (h : (y &&& 31).toNat = amt.toNat) :
    (amt &&& 63).toUInt64 = y &&& 31 := by
  have hlt : amt.toNat < 2 ^ 5 := by
    rw [← h, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), h]

private theorem eval_un1_aux {β : Type} {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a : Slot} {f : UInt64 → β} {v : β}
    (ha : a.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : Option.map f (vc.getD a.toNat none) = some v) :
    f (AVM.frameGet s.frame a) = v := by
  cases h1 : vc.getD a.toNat none with
  | none => rw [h1] at heval; cases heval
  | some x => rw [h1] at heval; cases heval; exact congrArg f (hvc a.toNat ha x h1)

private theorem eval_bin1_aux {β : Type} {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → β} {v : β}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : (match vc.getD a.toNat none, vc.getD b.toNat none with
      | some x, some y => some (f x y) | _, _ => none) = some v) :
    f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v := by
  cases h1 : vc.getD a.toNat none with
  | none => rw [h1] at heval; cases heval
  | some x =>
    cases h2 : vc.getD b.toNat none with
    | none => rw [h1, h2] at heval; cases heval
    | some y =>
      rw [h1, h2] at heval; cases heval; dsimp only [AVM.frameGet]
      rw [hvc a.toNat ha x h1, hvc b.toNat hb y h2]

private theorem eval_un1_imm_absorb_aux {β : Type} {fn : FnInfo} {vc : Array (Option UInt64)}
    {s : AVM.State} {a : Slot} {imm z : UInt64} {f : UInt64 → UInt64 → β} {rz v : β}
    (ha : a.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (hz : ∀ x, f x z = rz)
    (heval : (if imm == z then some rz else Option.map (fun x => f x imm) (vc.getD a.toNat none)) =
      some v) :
    f (AVM.frameGet s.frame a) imm = v := by
  by_cases h0 : imm = z
  · subst h0; rw [beq_self_eq_true, ite_eq_left rfl] at heval
    cases Option.some.inj heval; exact hz _
  · rw [beq_false_of_ne h0, ite_eq_right Bool.false_ne_true] at heval
    exact eval_un1_aux ha hvc heval

private theorem eval_sub_aux {β : Type} {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → β} {rself v : β}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (hself : ∀ x, f x x = rself)
    (heval : (if a == b then some rself
      else match vc.getD a.toNat none, vc.getD b.toNat none with
        | some x, some y => some (f x y) | _, _ => none) = some v) :
    f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v := by
  by_cases hab : a = b
  · subst hab; rw [beq_self_eq_true, ite_eq_left rfl] at heval
    cases Option.some.inj heval; exact hself _
  · rw [beq_false_of_ne hab, ite_eq_right Bool.false_ne_true] at heval
    exact eval_bin1_aux ha hb hvc heval

private theorem eval_absorb_both_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {z : UInt64} {f : UInt64 → UInt64 → UInt64} {v : UInt64}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (hzL : ∀ y, f z y = z) (hzR : ∀ x, f x z = z)
    (heval : (match vc.getD a.toNat none with
      | some x => dite (x = z) (fun _ => some z) (fun _ =>
          match vc.getD b.toNat none with
          | some y => dite (y = z) (fun _ => some z) (fun _ => some (f x y))
          | none => none)
      | none =>
          match vc.getD b.toNat none with
          | some y => dite (y = z) (fun _ => some z) (fun _ => none)
          | none => none) = some v) :
    f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v := by
  cases h1 : vc.getD a.toNat none with
  | none =>
    rw [h1] at heval; dsimp only at heval
    cases h2 : vc.getD b.toNat none with
    | none => rw [h2] at heval; cases heval
    | some y =>
      rw [h2] at heval; dsimp only at heval
      by_cases hy : y = z
      · rw [dite_eq_left hy] at heval; cases Option.some.inj heval
        rw [show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2, hy, hzR]
      · rw [dite_eq_right hy] at heval; cases heval
  | some x =>
    rw [h1] at heval; dsimp only at heval
    by_cases hx : x = z
    · rw [dite_eq_left hx] at heval; cases Option.some.inj heval
      rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1, hx, hzL]
    · rw [dite_eq_right hx] at heval
      cases h2 : vc.getD b.toNat none with
      | none => rw [h2] at heval; cases heval
      | some y =>
        rw [h2] at heval; dsimp only at heval
        by_cases hy : y = z
        · rw [dite_eq_left hy] at heval; cases Option.some.inj heval
          rw [show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2, hy, hzR]
        · rw [dite_eq_right hy] at heval; cases Option.some.inj heval
          rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1,
            show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2]

private theorem eval_absorb_left_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → UInt64} {v : UInt64}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (hzL : ∀ y, f 0 y = 0)
    (heval : (match vc.getD a.toNat none with
      | some x => dite (x = 0) (fun _ => some 0) (fun _ =>
          match vc.getD b.toNat none with | some y => some (f x y) | none => none)
      | none => none) = some v) :
    f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v := by
  cases h1 : vc.getD a.toNat none with
  | none => rw [h1] at heval; cases heval
  | some x =>
    rw [h1] at heval; dsimp only at heval
    by_cases hx : x = 0
    · subst hx; rw [dite_eq_left rfl] at heval; cases Option.some.inj heval
      rw [show AVM.frameGet s.frame a = 0 from hvc a.toNat ha 0 h1, hzL]
    · rw [dite_eq_right hx] at heval
      cases h2 : vc.getD b.toNat none with
      | none => rw [h2] at heval; cases heval
      | some y =>
        rw [h2] at heval; cases Option.some.inj heval
        rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1,
          show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2]

private theorem eval_divz_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → UInt64} {v : UInt64}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (hzR : ∀ x, f x 0 = 0)
    (heval : (match vc.getD b.toNat none with
      | some y => dite (y = 0) (fun _ => some 0) (fun _ =>
          match vc.getD a.toNat none with | some x => some (f x y) | none => none)
      | none => none) = some v) :
    f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v := by
  cases h2 : vc.getD b.toNat none with
  | none => rw [h2] at heval; cases heval
  | some y =>
    rw [h2] at heval; dsimp only at heval
    by_cases hy : y = 0
    · subst hy; rw [dite_eq_left rfl] at heval; cases Option.some.inj heval
      rw [show AVM.frameGet s.frame b = 0 from hvc b.toNat hb 0 h2, hzR]
    · rw [dite_eq_right hy] at heval
      cases h1 : vc.getD a.toNat none with
      | none => rw [h1] at heval; cases heval
      | some x =>
        rw [h1] at heval; cases Option.some.inj heval
        rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1,
          show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2]

private theorem eval_udivt_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → UInt64} {v : UInt64}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : (match vc.getD a.toNat none, vc.getD b.toNat none with
      | some x, some y => if y != 0 then some (f x y) else none | _, _ => none) = some v) :
    AVM.frameGet s.frame b ≠ 0 ∧ f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = v := by
  cases h1 : vc.getD a.toNat none with
  | none => rw [h1] at heval; cases heval
  | some x =>
    cases h2 : vc.getD b.toNat none with
    | none => rw [h1, h2] at heval; cases heval
    | some y =>
      rw [h1, h2] at heval; dsimp only at heval
      cases hne : (y != 0) with
      | false => rw [hne, ite_eq_right Bool.false_ne_true] at heval; cases heval
      | true =>
        rw [hne, ite_eq_left rfl] at heval; cases Option.some.inj heval
        rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1,
          show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2]
        exact ⟨bne_iff_ne.mp hne, rfl⟩

private theorem eval_sdivt_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → Option UInt64} {v : UInt64}
    (ha : a.toNat < fn.numSlots.toNat) (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : (match vc.getD a.toNat none, vc.getD b.toNat none with
      | some x, some y => f x y | _, _ => none) = some v) :
    f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) = some v := by
  cases h1 : vc.getD a.toNat none with
  | none => rw [h1] at heval; cases heval
  | some x =>
    cases h2 : vc.getD b.toNat none with
    | none => rw [h1, h2] at heval; cases heval
    | some y =>
      rw [h1, h2] at heval; dsimp only at heval
      rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1,
        show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2]
      exact heval

private theorem eval_select_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {cond a b : Slot} {v : UInt64}
    (hc : cond.toNat < fn.numSlots.toNat) (ha : a.toNat < fn.numSlots.toNat)
    (hb : b.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : (if a == b then vc.getD a.toNat none
      else match vc.getD cond.toNat none with
        | some cv => if cv != 0 then vc.getD a.toNat none else vc.getD b.toNat none
        | none => none) = some v) :
    (if AVM.frameGet s.frame cond != 0 then AVM.frameGet s.frame a
      else AVM.frameGet s.frame b) = v := by
  by_cases hab : a = b
  · subst hab; rw [beq_self_eq_true, ite_eq_left rfl] at heval
    rw [show AVM.frameGet s.frame a = v from hvc a.toNat ha v heval]
    cases (AVM.frameGet s.frame cond != 0) <;> rfl
  · rw [beq_false_of_ne hab, ite_eq_right Bool.false_ne_true] at heval
    cases hcv : vc.getD cond.toNat none with
    | none => rw [hcv] at heval; cases heval
    | some cv =>
      rw [hcv] at heval; dsimp only at heval
      rw [show AVM.frameGet s.frame cond = cv from hvc cond.toNat hc cv hcv]
      cases hne : (cv != 0) with
      | true => rw [hne] at heval; rw [ite_eq_left rfl] at heval ⊢; exact hvc a.toNat ha v heval
      | false =>
        rw [hne] at heval; rw [ite_eq_right Bool.false_ne_true] at heval ⊢
        exact hvc b.toNat hb v heval

private theorem wf_and_r {a b : Bool} (h : (a && b) = true) : b = true :=
  ((Bool.and_eq_true _ _).mp h).2
private theorem wf_and_l {a b : Bool} (h : (a && b) = true) : a = true :=
  ((Bool.and_eq_true _ _).mp h).1

private theorem eval_m4_eq (oa ob : Option UInt64) (f : UInt64 → UInt64 → UInt64) :
    CoreOp.evalConst.match_4 (fun _ _ => Option UInt64) oa ob
      (fun _ => some 0) (fun _ => some 0) (fun x y => some (f x y)) (fun _ _ => none) =
    match oa with
    | some x => dite (x = 0) (fun _ => some 0) (fun _ =>
        match ob with | some y => dite (y = 0) (fun _ => some 0) (fun _ => some (f x y))
                      | none => none)
    | none =>
        match ob with | some y => dite (y = 0) (fun _ => some 0) (fun _ => none)
                      | none => none := by
  unfold CoreOp.evalConst.match_4 CoreOp.evalConst._sparseCasesOn_1
  cases oa with
  | none => cases ob with
    | none => rfl
    | some y => dsimp only; by_cases hy : y = 0
                · subst hy; rfl
                · rw [dite_eq_right hy, dite_eq_right hy]
  | some x => dsimp only; by_cases hx : x = 0
              · subst hx; rfl
              · rw [dite_eq_right hx, dite_eq_right hx]
                cases ob with
                | none => rfl
                | some y => dsimp only; by_cases hy : y = 0
                            · subst hy; rfl
                            · rw [dite_eq_right hy, dite_eq_right hy]

private theorem eval_m6_eq (oa ob : Option UInt64) (f : UInt64 → UInt64 → UInt64) :
    CoreOp.evalConst.match_6 (fun _ _ => Option UInt64) oa ob
      (fun _ => some 0xffffffffffffffff) (fun _ => some 0xffffffffffffffff)
      (fun x y => some (f x y)) (fun _ _ => none) =
    match oa with
    | some x => dite (x = 0xffffffffffffffff) (fun _ => some 0xffffffffffffffff) (fun _ =>
        match ob with
        | some y =>
          dite (y = 0xffffffffffffffff) (fun _ => some 0xffffffffffffffff) (fun _ => some (f x y))
        | none => none)
    | none =>
        match ob with
        | some y => dite (y = 0xffffffffffffffff) (fun _ => some 0xffffffffffffffff) (fun _ => none)
        | none => none := by
  unfold CoreOp.evalConst.match_6 CoreOp.evalConst._sparseCasesOn_1
  cases oa with
  | none => cases ob with
    | none => rfl
    | some y => dsimp only; by_cases hy : y = 0xffffffffffffffff
                · subst hy; rfl
                · rw [dite_eq_right hy, dite_eq_right hy]
  | some x => dsimp only; by_cases hx : x = 0xffffffffffffffff
              · subst hx; rfl
              · rw [dite_eq_right hx, dite_eq_right hx]
                cases ob with
                | none => rfl
                | some y => dsimp only; by_cases hy : y = 0xffffffffffffffff
                            · subst hy; rfl
                            · rw [dite_eq_right hy, dite_eq_right hy]

private theorem eval_m8_eq (oa ob : Option UInt64) (f : UInt64 → UInt64 → UInt64) :
    CoreOp.evalConst.match_8 (fun _ _ => Option UInt64) oa ob
      (fun _ => some 0) (fun x y => some (f x y)) (fun _ _ => none) =
    match oa with
    | some x => dite (x = 0) (fun _ => some 0) (fun _ =>
        match ob with | some y => some (f x y) | none => none)
    | none => none := by
  unfold CoreOp.evalConst.match_8 CoreOp.evalConst._sparseCasesOn_1
  cases oa with
  | none => rfl
  | some x =>
    dsimp only; by_cases hx : x = 0
    · subst hx; rfl
    · rw [dite_eq_right hx, dite_eq_right hx]; cases ob <;> rfl

private theorem eval_m10_eq (oa ob : Option UInt64) (f : UInt64 → UInt64 → UInt64) :
    CoreOp.evalConst.match_10 (fun _ _ => Option UInt64) oa ob
      (fun _ => some 0) (fun x y => some (f x y)) (fun _ _ => none) =
    match ob with
    | some y => dite (y = 0) (fun _ => some 0) (fun _ =>
        match oa with | some x => some (f x y) | none => none)
    | none => none := by
  unfold CoreOp.evalConst.match_10 CoreOp.evalConst._sparseCasesOn_1
  cases ob with
  | none => rfl
  | some y =>
    dsimp only; by_cases hy : y = 0
    · subst hy; rfl
    · rw [dite_eq_right hy, dite_eq_right hy]; cases oa <;> rfl

private theorem coreOp_evalConst_sound {fns : Array FnInfo} {fn : FnInfo}
    {vc : Array (Option UInt64)} {s : AVM.State} {c : CoreOp} {v : UInt64}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    (hwf : c.wf fns fn = true)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : c.evalConst (fun sl => vc.getD sl.toNat none) = some v) :
    ∃ sd0, c.def0? = some sd0 ∧ c.def1? = none ∧ c.callInfo? = none ∧
      execCore fns c s callTables sp roBase =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 v } := by
  cases c with
  | mov d a =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore, AVM.frameGet]
      rw [hvc a.toNat (of_decide_eq_true (wf_and_r hwf)) v heval]⟩
  | neg d a | not d a | sextb d a | sexth d a | sextw d a | zextw d a
  | clz d a | ctz d a | cpop d a | rev8 d a | addi d a _ | xori d a _ | addizw d a _ =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_un1_aux (of_decide_eq_true (wf_and_r hwf)) hvc heval]⟩
  | sllizw d a _ | sraiw d a _ | slli d a _ | srli d a _ | srai d a _ | rori d a _ =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]
      rw [eval_un1_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf))) hvc heval]⟩
  | movi d imm => cases Option.some.inj heval; exact ⟨d, rfl, rfl, rfl, rfl⟩
  | andi d a imm =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]
      rw [eval_un1_imm_absorb_aux (of_decide_eq_true (wf_and_r hwf)) hvc u64_and_zero heval]⟩
  | ori d a imm =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]
      rw [eval_un1_imm_absorb_aux (of_decide_eq_true (wf_and_r hwf)) hvc u64_or_allOnes heval]⟩
  | add d a b | addzw d a b | sra d a b | rol d a b | ror d a b | srazw d a b =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_bin1_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc heval]⟩
  | sub d a b =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_sub_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc u64_sub_self heval]⟩
  | subzw d a b =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_sub_aux (f := fun x y => (x - y) &&& mask32)
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun x => by rw [u64_sub_self, u64_zero_and]) heval]⟩
  | xor d a b =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_sub_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc u64_xor_self heval]⟩
  | mul d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m4_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_both_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc u64_zero_mul u64_mul_zero heval]⟩
  | mulzw d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m4_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_both_aux (f := fun x y => (x * y) &&& mask32)
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun y => by rw [u64_zero_mul, u64_zero_and])
        (fun x => by rw [u64_mul_zero, u64_zero_and]) heval]⟩
  | and d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m4_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_both_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc u64_zero_and u64_and_zero heval]⟩
  | or d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m6_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_both_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc u64_allOnes_or u64_or_allOnes heval]⟩
  | sll d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m8_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_left_aux (f := fun x y => x <<< (y &&& 63))
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun y => u64_zero_shl _) heval]⟩
  | sllzw d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m8_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]
      rw [eval_absorb_left_aux (f := fun x y => (x <<< (y &&& 31)) &&& mask32)
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun y => by rw [u64_zero_shl, u64_zero_and]) heval]⟩
  | srl d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m8_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_left_aux (f := fun x y => x >>> (y &&& 63))
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun y => u64_zero_shr _) heval]⟩
  | srlzw d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m8_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_absorb_left_aux (f := fun x y => x >>> (y &&& 31))
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun y => u64_zero_shr _) heval]⟩
  | udivt d a b | uremt d a b =>
    obtain ⟨hb0, hfv⟩ := eval_udivt_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
      (of_decide_eq_true (wf_and_r hwf)) hvc heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [beq_false_of_ne hb0, ite_eq_right Bool.false_ne_true, hfv]⟩
  | sdivt d a b w | sremt d a b w =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_sdivt_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc heval]⟩
  | udivz d a b =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m10_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]
      have h := eval_divz_aux (f := fun x y => if y == 0 then 0 else x / y)
        (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc (fun _ => rfl)
        (by
          cases h2 : vc.getD b.toNat none with
          | none => rw [h2] at heval; cases heval
          | some y =>
            rw [h2] at heval; dsimp only at heval ⊢
            by_cases hy : y = 0
            · subst hy; exact heval
            · rw [dite_eq_right hy] at heval ⊢
              cases h1 : vc.getD a.toNat none with
              | none => rw [h1] at heval; cases heval
              | some x =>
                rw [h1] at heval; dsimp only at heval ⊢
                rw [beq_false_of_ne hy, ite_eq_right Bool.false_ne_true]; exact heval)
      rw [h]⟩
  | sdivz d a b w =>
    dsimp only [CoreOp.evalConst] at heval; rw [eval_m10_eq] at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [eval_divz_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf)))
        (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun x => by dsimp only [evalSdiv0]; rw [beq_self_eq_true, ite_eq_left rfl]) heval]⟩
  | select d cond a b =>
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]
      rw [eval_select_aux (of_decide_eq_true (wf_and_r (wf_and_l (wf_and_l hwf))))
        (of_decide_eq_true (wf_and_r (wf_and_l hwf))) (of_decide_eq_true (wf_and_r hwf)) hvc heval]⟩
  | _ => cases heval

private theorem optOp_evalConst_sound {fn : FnInfo}
    {vc : Array (Option UInt64)} {s : AVM.State} {o : OptOp} {v : UInt64}
    (hwf : o.wf fn = true)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : o.evalConst (fun sl => vc.getD sl.toNat none) = some v) :
    ∃ sd0, o.def0? = some sd0 ∧
      execOpt o s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 v } := by
  cases o with
  | cmp code d a b w =>
    have hc10 : code.toNat < 10 := of_decide_eq_true (wf_and_r hwf)
    have hb : b.toNat < fn.numSlots.toNat := of_decide_eq_true (wf_and_r (wf_and_l hwf))
    have ha : a.toNat < fn.numSlots.toNat := of_decide_eq_true (wf_and_r (wf_and_l (wf_and_l hwf)))
    dsimp only [OptOp.evalConst] at heval
    by_cases hab : a = b
    · subst hab
      rw [beq_self_eq_true, decide_eq_true hc10, Bool.true_and, ite_eq_left rfl] at heval
      cases Option.some.inj heval
      exact ⟨d, rfl, by dsimp only [execOpt]; rw [evalCmp_self code w.shift _ hc10]⟩
    · rw [beq_false_of_ne hab, Bool.false_and, ite_eq_right Bool.false_ne_true] at heval
      cases h1 : vc.getD a.toNat none with
      | none => rw [h1] at heval; cases heval
      | some x =>
        cases h2 : vc.getD b.toNat none with
        | none => rw [h1, h2] at heval; cases heval
        | some y =>
          rw [h1, h2] at heval; dsimp only at heval
          rw [ite_eq_left hc10] at heval; cases Option.some.inj heval
          exact ⟨d, rfl, by
            dsimp only [execOpt]
            rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1,
              show AVM.frameGet s.frame b = y from hvc b.toNat hb y h2]⟩
  | cmpi code d a imm w =>
    have hc10 : code.toNat < 10 := of_decide_eq_true (wf_and_r hwf)
    have ha : a.toNat < fn.numSlots.toNat := of_decide_eq_true (wf_and_r (wf_and_l hwf))
    dsimp only [OptOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none with
    | none => rw [h1] at heval; cases heval
    | some x =>
      rw [h1] at heval; dsimp only at heval
      rw [ite_eq_left hc10] at heval; cases Option.some.inj heval
      exact ⟨d, rfl, by
        dsimp only [execOpt]; rw [show AVM.frameGet s.frame a = x from hvc a.toNat ha x h1]⟩
  | muli d a imm =>
    exact ⟨d, rfl, by
      dsimp only [execOpt]
      rw [eval_un1_imm_absorb_aux (of_decide_eq_true (wf_and_r hwf)) hvc u64_mul_zero heval]⟩
  | mulizw d a imm =>
    exact ⟨d, rfl, by
      dsimp only [execOpt]
      rw [eval_un1_imm_absorb_aux (f := fun x y => (x * y) &&& mask32)
        (of_decide_eq_true (wf_and_r hwf)) hvc
        (fun x => by rw [u64_mul_zero, u64_zero_and]) heval]⟩
  | subi d a _ | subizw d a _ | negzw d a =>
    exact ⟨d, rfl, by
      dsimp only [execOpt]
      rw [eval_un1_aux (of_decide_eq_true (wf_and_r hwf)) hvc heval]⟩
  | clzw d a _ | bswapw d a _ =>
    exact ⟨d, rfl, by
      dsimp only [execOpt]
      rw [eval_un1_aux (of_decide_eq_true (wf_and_r (wf_and_l hwf))) hvc heval]⟩
  | ctzw d a _ =>
    exact ⟨d, rfl, by
      dsimp only [execOpt]
      rw [eval_un1_aux (of_decide_eq_true (wf_and_r (wf_and_l (wf_and_l hwf)))) hvc heval]⟩

private theorem coreOp_def0_bool (c : CoreOp) :
    (!c.def0?.isSome ||
      (!c.isTerminator && !c.callTableInfo?.isSome && !c.callIndInfo?.isSome)) = true := by
  cases c <;> rfl

private theorem coreOp_def0_props {c : CoreOp} {sd0 : Slot} (hd0 : c.def0? = some sd0) :
    c.isTerminator = false ∧ c.callTableInfo? = none ∧ c.callIndInfo? = none := by
  have hb := coreOp_def0_bool c
  rw [hd0] at hb; dsimp only [Option.isSome, Bool.not_true, Bool.false_or] at hb
  have h1 := wf_and_l hb; have h2 := wf_and_r hb
  have h11 := wf_and_l h1; have h12 := wf_and_r h1
  refine ⟨?_, ?_, ?_⟩
  · cases ht : c.isTerminator with | false => rfl | true => rw [ht] at h11; cases h11
  · cases hct : c.callTableInfo? with | none => rfl | some _ => rw [hct] at h12; cases h12
  · cases hci : c.callIndInfo? with | none => rfl | some _ => rw [hci] at h2; cases h2

/-- Soundness of `evalConstInstr` against `RB64.execIns`. -/
public theorem evalConstInstr_sound {fns : Array FnInfo} {fn : FnInfo}
    {vc : Array (Option UInt64)} {s : AVM.State} {ins : Instr} {v : UInt64}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    (hwf : ins.wf fns fn = true)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : evalConstInstr (fun sl => vc.getD sl.toNat none) ins = some v) :
    ∃ sd0, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
      instrCallInfo? ins = none ∧ instrCallTableInfo? ins = none ∧
      instrCallIndInfo? ins = none ∧
      isIncjlt? ins = none ∧ ins.isTerminator = false ∧
      execIns fns ins s callTables sp roBase =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 v } := by
  cases ins with
  | core c =>
    obtain ⟨sd0, hd0, hd1, hcall, hex⟩ :=
      coreOp_evalConst_sound (callTables := callTables) (sp := sp) (roBase := roBase) hwf hvc heval
    obtain ⟨hnt, hct, hci⟩ := coreOp_def0_props hd0
    exact ⟨sd0, hd0, hd1, hcall, hct, hci, rfl, hnt, hex⟩
  | opt o =>
    obtain ⟨sd0, hd0, hex⟩ := optOp_evalConst_sound hwf hvc heval
    exact ⟨sd0, hd0, rfl, rfl, rfl, rfl, rfl, rfl, hex⟩
  | amode _ | fbr _ => cases heval

private theorem coreOp_constBranchDir_cases {vc : Slot → Option UInt64} {c : CoreOp} {dir : Bool}
    (hbr : c.constBranchDir vc = some dir) :
    (∃ a tgt, c = .beqz a tgt ∨ c = .bnez a tgt) ∨
    (∃ a b tgt, c = .beq a b tgt ∨ c = .bne a b tgt ∨ c = .bltu a b tgt ∨ c = .bgeu a b tgt) := by
  cases c with
  | beqz a tgt => exact Or.inl ⟨a, tgt, Or.inl rfl⟩
  | bnez a tgt => exact Or.inl ⟨a, tgt, Or.inr rfl⟩
  | beq a b tgt => exact Or.inr ⟨a, b, tgt, Or.inl rfl⟩
  | bne a b tgt => exact Or.inr ⟨a, b, tgt, Or.inr (Or.inl rfl)⟩
  | bltu a b tgt => exact Or.inr ⟨a, b, tgt, Or.inr (Or.inr (Or.inl rfl))⟩
  | bgeu a b tgt => exact Or.inr ⟨a, b, tgt, Or.inr (Or.inr (Or.inr rfl))⟩
  | _ => exact False.elim (opt_none_ne_some hbr)

/-- Soundness of `constBranchDir` against `RB64.execIns`. -/
public theorem constBranchDir_sound {fns : Array FnInfo} {fn : FnInfo}
    {vc : Array (Option UInt64)} {s : AVM.State} {ins : Instr} {dir : Bool}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    (hwf : ins.wf fns fn = true)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (hbr : constBranchDir (fun sl => vc.getD sl.toNat none) ins = some dir) :
    ∃ tgt, instrTgt? ins = some tgt ∧ ins.isTerminator = false ∧
      instrDef0? ins = none ∧ instrDef1? ins = none ∧
      instrCallInfo? ins = none ∧ instrCallTableInfo? ins = none ∧
      instrCallIndInfo? ins = none ∧
      isIncjlt? ins = none ∧ isCopyInstr ins = none ∧
      execIns fns ins s callTables sp roBase =
        .next { s with pc := if dir then tgt.toNat else s.pc + 1 } := by
  cases ins with
  | core c =>
    rcases coreOp_constBranchDir_cases hbr with
      ⟨a, tgt, rfl | rfl⟩ | ⟨a, b, tgt, rfl | rfl | rfl | rfl⟩
    · exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execCore]
        rw [eval_un1_aux (of_decide_eq_true (wf_and_l hwf)) hvc hbr]⟩
    · exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execCore]
        rw [eval_un1_aux (of_decide_eq_true (wf_and_l hwf)) hvc hbr]⟩
    · exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execCore]
        rw [eval_sub_aux (of_decide_eq_true (wf_and_l (wf_and_l hwf)))
          (of_decide_eq_true (wf_and_r (wf_and_l hwf))) hvc beq_self_eq_true hbr]⟩
    · exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execCore]
        rw [eval_sub_aux (of_decide_eq_true (wf_and_l (wf_and_l hwf)))
          (of_decide_eq_true (wf_and_r (wf_and_l hwf))) hvc
          (fun x => by rw [bne, beq_self_eq_true]; rfl) hbr]⟩
    · exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execCore]
        rw [eval_sub_aux (of_decide_eq_true (wf_and_l (wf_and_l hwf)))
          (of_decide_eq_true (wf_and_r (wf_and_l hwf))) hvc
          (fun x => decide_eq_false (u64_lt_irrefl x)) hbr]⟩
    · exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execCore]
        rw [eval_sub_aux (of_decide_eq_true (wf_and_l (wf_and_l hwf)))
          (of_decide_eq_true (wf_and_r (wf_and_l hwf))) hvc
          (fun x => decide_eq_true (u64_le_refl x)) hbr]⟩
  | fbr f =>
    cases f with
    | jeqi a imm tgt | jnei a imm tgt | jsgt8 a tgt | jslt8 a tgt =>
      exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execFbr]
        rw [eval_un1_aux (of_decide_eq_true (wf_and_l hwf)) hvc hbr]⟩
    | jtst a imm tgt =>
      exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execFbr]
        rw [eval_un1_imm_absorb_aux (f := fun x y => (x &&& y) != 0)
          (of_decide_eq_true (wf_and_l hwf)) hvc (fun x => by rw [u64_and_zero]; rfl) hbr]⟩
    | jntst a imm tgt =>
      exact ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by
        dsimp only [execIns, execFbr]
        rw [eval_un1_imm_absorb_aux (f := fun x y => (x &&& y) == 0)
          (of_decide_eq_true (wf_and_l hwf)) hvc (fun x => by rw [u64_and_zero]; rfl) hbr]⟩
    | jvgt _ _ _ | jvge _ _ _ | incjlt _ _ _ => cases hbr
  | opt _ | amode _ => cases hbr

/-! ## 4. 19-Shape Semantic Factorization (`OpShape`) & Remapped/Specialized Step Simulation -/

/-- Uniform 19-shape semantic view of all 93 `RB64.Instr` leaves (private: zero pub `.olean`). -/
private inductive OpShape where
  | movi (d : Slot) (imm : UInt64)
  | un1 (d a : Slot) (f : UInt64 → UInt64)
  | bin1 (d a b : Slot) (f : UInt64 → UInt64 → UInt64)
  | bin1Trap (d a b : Slot) (f : UInt64 → UInt64 → Option UInt64)
  | select (d c a b : Slot)
  | bin2 (d0 d1 a b : Slot) (f : UInt64 → UInt64 → UInt64 × UInt64)
  | tern2 (d0 d1 a b c : Slot) (f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
  | ld1 (d b : Slot) (bytes : Nat) (disp mask : UInt64)
  | ldx (d b i : Slot) (bytes : Nat) (scale disp mask : UInt64)
  | st1 (v b : Slot) (bytes : Nat) (disp : UInt64)
  | stx (v b i : Slot) (bytes : Nat) (scale disp : UInt64)
  | jmp (tgt : UInt32)
  | br1 (a : Slot) (p : UInt64 → Bool) (tgt : UInt32)
  | br2 (a b : Slot) (p : UInt64 → UInt64 → Bool) (tgt : UInt32)
  | brMem (b i : Slot) (p : UInt64 → Bool) (tgt : UInt32)
  | incjlt (i lim : Slot) (tgt : UInt32)
  | bcall (fnIdx : UInt32) (argBase retBase : Slot)
  | bcallt (tblIdx : UInt32) (idxSlot argBase retBase : Slot) (arity retCount : UInt16)
  | bcalli (ptrSlot argBase retBase : Slot) (arity retCount : UInt16)
  | stackAddr (d : Slot) (off : UInt32)
  | roAddr (d : Slot) (off : UInt32)
  | bret (resBase : Slot)
  | trap

private def CoreOp.shape : CoreOp → OpShape
  | .add d a b => .bin1 d a b (· + ·)
  | .sub d a b => .bin1 d a b (· - ·)
  | .and d a b => .bin1 d a b (· &&& ·)
  | .or d a b => .bin1 d a b (· ||| ·)
  | .xor d a b => .bin1 d a b (· ^^^ ·)
  | .sll d a b => .bin1 d a b fun x y => x <<< (y &&& 63)
  | .srl d a b => .bin1 d a b fun x y => x >>> (y &&& 63)
  | .sra d a b => .bin1 d a b evalSra64
  | .mul d a b => .bin1 d a b (· * ·)
  | .rol d a b => .bin1 d a b evalRol64
  | .ror d a b => .bin1 d a b evalRor64
  | .addzw d a b => .bin1 d a b fun x y => (x + y) &&& mask32
  | .subzw d a b => .bin1 d a b fun x y => (x - y) &&& mask32
  | .mulzw d a b => .bin1 d a b fun x y => (x * y) &&& mask32
  | .sllzw d a b => .bin1 d a b fun x y => (x <<< (y &&& 31)) &&& mask32
  | .srazw d a b => .bin1 d a b evalSrazw
  | .srlzw d a b => .bin1 d a b fun x y => x >>> (y &&& 31)
  | .addi d a imm => .un1 d a (· + imm)
  | .andi d a imm => .un1 d a (· &&& imm)
  | .ori d a imm => .un1 d a (· ||| imm)
  | .xori d a imm => .un1 d a (· ^^^ imm)
  | .addizw d a imm => .un1 d a fun x => (x + imm) &&& mask32
  | .sllizw d a amt => .un1 d a fun x => (x <<< (amt &&& 31).toUInt64) &&& mask32
  | .sraiw d a amt => .un1 d a (evalSraiw amt)
  | .slli d a amt => .un1 d a (· <<< (amt &&& 63).toUInt64)
  | .srli d a amt => .un1 d a (· >>> (amt &&& 63).toUInt64)
  | .srai d a amt => .un1 d a (evalSrai64 amt)
  | .rori d a amt => .un1 d a (evalRori64 amt)
  | .mov d a => .un1 d a id
  | .movi d imm => .movi d imm
  | .neg d a => .un1 d a (0 - ·)
  | .not d a => .un1 d a (~~~ ·)
  | .sextb d a => .un1 d a sext8U
  | .sexth d a => .un1 d a sext16U
  | .sextw d a => .un1 d a sext32U
  | .zextw d a => .un1 d a zext32
  | .clz d a => .un1 d a clz64
  | .ctz d a => .un1 d a ctz64
  | .cpop d a => .un1 d a popcnt64
  | .rev8 d a => .un1 d a bswap64
  | .udivt d a b => .bin1Trap d a b fun x y => if y == 0 then none else some (x / y)
  | .uremt d a b => .bin1Trap d a b fun x y => if y == 0 then none else some (x % y)
  | .sdivt d a b w => .bin1Trap d a b (evalSdiv w.shift w.mask)
  | .sremt d a b w => .bin1Trap d a b (evalSrem w.shift w.mask)
  | .udivz d a b => .bin1 d a b fun x y => if y == 0 then 0 else x / y
  | .sdivz d a b w => .bin1 d a b (evalSdiv0 w.shift w.mask)
  | .lbu d b disp => .ld1 d b 1 disp 0xff
  | .lhu d b disp => .ld1 d b 2 disp 0xffff
  | .lwu d b disp => .ld1 d b 4 disp mask32
  | .ld d b disp => .ld1 d b 8 disp mask64
  | .sb v b disp => .st1 v b 1 disp
  | .sh v b disp => .st1 v b 2 disp
  | .sw v b disp => .st1 v b 4 disp
  | .sd v b disp => .st1 v b 8 disp
  | .jmp tgt => .jmp tgt
  | .beqz c tgt => .br1 c (· == 0) tgt
  | .bnez c tgt => .br1 c (· != 0) tgt
  | .beq a b tgt => .br2 a b (· == ·) tgt
  | .bne a b tgt => .br2 a b (· != ·) tgt
  | .bltu a b tgt => .br2 a b (· < ·) tgt
  | .bgeu a b tgt => .br2 a b (· ≥ ·) tgt
  | .select d c a b => .select d c a b
  | .addc d0 d1 a b c => .tern2 d0 d1 a b c (evalAddc 64 mask64)
  | .subb d0 d1 a b c => .tern2 d0 d1 a b c (evalSubb mask64)
  | .umulw d0 d1 a b => .bin2 d0 d1 a b umul64
  | .bcall fn ab rb => .bcall fn ab rb
  | .bcallt ti ix ab rb ar rc => .bcallt ti ix ab rb ar rc
  | .bcalli ptr ab rb ar rc => .bcalli ptr ab rb ar rc
  | .stackAddr d off => .stackAddr d off
  | .roAddr d off => .roAddr d off
  | .bret rb => .bret rb
  | .trap => .trap

private def OptOp.shape : OptOp → OpShape
  | .cmp o d a b w => .bin1 d a b (evalCmp o w.shift)
  | .cmpi o d a imm w => .un1 d a fun x => evalCmp o w.shift x imm
  | .muli d a imm => .un1 d a (· * imm)
  | .mulizw d a imm => .un1 d a fun x => (x * imm) &&& mask32
  | .subi d a imm => .un1 d a (· - imm)
  | .subizw d a imm => .un1 d a fun x => (x - imm) &&& mask32
  | .negzw d a => .un1 d a fun x => (0 - x) &&& mask32
  | .clzw d a sh => .un1 d a fun x => clz64 x - sh.toUInt64
  | .ctzw d a n => .un1 d a (evalCtz n)
  | .bswapw d a sh => .un1 d a fun x => bswap64 x >>> sh.toUInt64

private def AmodeOp.shape : AmodeOp → OpShape
  | .ld1x d b i disp => .ldx d b i 1 0 disp 0xff
  | .st1x v b i disp => .stx v b i 1 0 disp
  | .ld4x d b i disp => .ldx d b i 4 2 disp mask32
  | .st4x v b i disp => .stx v b i 4 2 disp
  | .ld8x d b i disp => .ldx d b i 8 3 disp mask64
  | .st8x v b i disp => .stx v b i 8 3 disp

private def FbrOp.shape : FbrOp → OpShape
  | .jeqi a imm tgt => .br1 a (· == imm) tgt
  | .jnei a imm tgt => .br1 a (· != imm) tgt
  | .jtst a imm tgt => .br1 a (fun x => (x &&& imm) != 0) tgt
  | .jntst a imm tgt => .br1 a (fun x => (x &&& imm) == 0) tgt
  | .jvgt b i tgt => .brMem b i isSgt8 tgt
  | .jvge b i tgt => .brMem b i isSge8 tgt
  | .jsgt8 a tgt => .br1 a isSgt8 tgt
  | .jslt8 a tgt => .br1 a isSlt8 tgt
  | .incjlt i lim tgt => .incjlt i lim tgt

private def Instr.shape : Instr → OpShape
  | .core i => i.shape
  | .opt i => i.shape
  | .amode i => i.shape
  | .fbr i => i.shape

private def OpShape.exec (fns : Array FnInfo) (callTables : Array (Array UInt32))
    (sp roBase : UInt64) (sh : OpShape) (s : AVM.State) : AVM.StepResult :=
  let get (r : Slot) : UInt64 := AVM.frameGet s.frame r
  let set1 (d : Slot) (v : UInt64) : AVM.StepResult :=
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
  let set2 (d0 d1 : Slot) (v0 v1 : UInt64) : AVM.StepResult :=
    .next { s with pc := s.pc + 1, frame := AVM.frameSet (AVM.frameSet s.frame d0 v0) d1 v1 }
  let doCall (callee : FnInfo) (argBase retBase : Slot) : AVM.StepResult :=
    let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
    let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
    .next { pc := callee.entry.toNat, frame := AVM.initFrame callee.numSlots.toNat args,
            retCount := callee.retCount.toNat, mem := s.mem, stk := saved :: s.stk }
  match sh with
  | .movi d imm => set1 d imm
  | .un1 d a f => set1 d (f (get a))
  | .bin1 d a b f => set1 d (f (get a) (get b))
  | .bin1Trap d a b f => match f (get a) (get b) with | none => .trap | some v => set1 d v
  | .select d c a b => set1 d (if get c != 0 then get a else get b)
  | .bin2 d0 d1 a b f => let (r0, r1) := f (get a) (get b); set2 d0 d1 r0 r1
  | .tern2 d0 d1 a b c f => let (r0, r1) := f (get a) (get b) (get c); set2 d0 d1 r0 r1
  | .ld1 d b bytes disp mask =>
    match AVM.memLoad s.mem bytes false (get b + disp) mask with
    | none => .trap | some v => set1 d v
  | .ldx d b i bytes scale disp mask =>
    match AVM.memLoad s.mem bytes false (get b + (get i <<< scale) + disp) mask with
    | none => .trap | some v => set1 d v
  | .st1 v b bytes disp =>
    match AVM.memStore s.mem bytes (get b + disp) (get v) with
    | none => .trap | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .stx v b i bytes scale disp =>
    match AVM.memStore s.mem bytes (get b + (get i <<< scale) + disp) (get v) with
    | none => .trap | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .jmp tgt => .next { s with pc := tgt.toNat }
  | .br1 a p tgt => .next { s with pc := if p (get a) then tgt.toNat else s.pc + 1 }
  | .br2 a b p tgt => .next { s with pc := if p (get a) (get b) then tgt.toNat else s.pc + 1 }
  | .brMem b i p tgt =>
    match AVM.memLoad s.mem 1 false (get b + get i) 0xff with
    | none => .trap | some v => .next { s with pc := if p v then tgt.toNat else s.pc + 1 }
  | .incjlt i lim tgt =>
    let vi := get i + 1; let f' := AVM.frameSet s.frame i vi
    .next { s with pc := if vi < AVM.frameGet f' lim then tgt.toNat else s.pc + 1, frame := f' }
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with | none => .trap | some callee => doCall callee argBase retBase
  | .bcallt tblIdx idxSlot argBase retBase arity retCount =>
    let idx := (get idxSlot).toNat
    if idx < 2 ^ 32 then
      match callTables[tblIdx.toNat]? with
      | none => .trap
      | some tbl =>
        match tbl[idx]? with
        | none => .trap
        | some fnIdx =>
          match fns[fnIdx.toNat]? with
          | none => .trap
          | some callee =>
            if callee.arity == arity && callee.retCount == retCount then
              doCall callee argBase retBase
            else .trap
    else .trap
  | .bcalli ptrSlot argBase retBase arity retCount =>
    match decodeFnHandle? (get ptrSlot) with
    | none => .trap
    | some fnIdx =>
      match fns[fnIdx.toNat]? with
      | none => .trap
      | some callee =>
        if callee.arity == arity && callee.retCount == retCount then
          doCall callee argBase retBase
        else .trap
  | .stackAddr d off => set1 d (sp + off.toUInt64)
  | .roAddr d off => set1 d (roBase + off.toUInt64)
  | .bret resBase =>
    let res := AVM.readSlice s.frame resBase.toNat s.retCount
    match s.stk with
    | [] => .done res s.mem
    | saved :: rest =>
      .next { pc := saved.pc, frame := AVM.writeSlice saved.frame saved.retBase.toNat res,
              retCount := saved.retCount, mem := s.mem, stk := rest }
  | .trap => .trap

private def OpShape.remap (src : Slot → Slot) (d0 d1 argB retB resB : Slot) : OpShape → OpShape
  | .movi _ imm => .movi d0 imm
  | .un1 _ a f => .un1 d0 (src a) f
  | .bin1 _ a b f => .bin1 d0 (src a) (src b) f
  | .bin1Trap _ a b f => .bin1Trap d0 (src a) (src b) f
  | .select _ c a b => .select d0 (src c) (src a) (src b)
  | .bin2 _ _ a b f => .bin2 d0 d1 (src a) (src b) f
  | .tern2 _ _ a b c f => .tern2 d0 d1 (src a) (src b) (src c) f
  | .ld1 _ b bytes disp mask => .ld1 d0 (src b) bytes disp mask
  | .ldx _ b i bytes scale disp mask => .ldx d0 (src b) (src i) bytes scale disp mask
  | .st1 v b bytes disp => .st1 (src v) (src b) bytes disp
  | .stx v b i bytes scale disp => .stx (src v) (src b) (src i) bytes scale disp
  | .jmp tgt => .jmp tgt
  | .br1 a p tgt => .br1 (src a) p tgt
  | .br2 a b p tgt => .br2 (src a) (src b) p tgt
  | .brMem b i p tgt => .brMem (src b) (src i) p tgt
  | .incjlt i lim tgt => .incjlt (src i) (src lim) tgt
  | .bcall fnIdx _ _ => .bcall fnIdx argB retB
  | .bcallt tblIdx idxSlot _ _ arity retCount =>
    .bcallt tblIdx (src idxSlot) argB retB arity retCount
  | .bcalli ptrSlot _ _ arity retCount =>
    .bcalli (src ptrSlot) argB retB arity retCount
  | .stackAddr _ off => .stackAddr d0 off
  | .roAddr _ off => .roAddr d0 off
  | .bret _ => .bret resB
  | .trap => .trap

private def OpShape.remapTgt (mapTgt : UInt32 → UInt32) : OpShape → OpShape
  | .jmp tgt => .jmp (mapTgt tgt)
  | .br1 a p tgt => .br1 a p (mapTgt tgt)
  | .br2 a b p tgt => .br2 a b p (mapTgt tgt)
  | .brMem b i p tgt => .brMem b i p (mapTgt tgt)
  | .incjlt i lim tgt => .incjlt i lim (mapTgt tgt)
  | other => other

private def OpShape.forEachUse (fns : Array FnInfo) (caller : FnInfo) (sh : OpShape)
    (p : Nat → Bool) : Bool :=
  match sh with
  | .movi _ _ | .stackAddr _ _ | .roAddr _ _ | .jmp _ | .trap => true
  | .un1 _ a _ | .ld1 _ a _ _ _ | .br1 a _ _ => p a.toNat
  | .bin1 _ a b _ | .bin1Trap _ a b _ | .bin2 _ _ a b _ | .ldx _ a b _ _ _ _
  | .st1 a b _ _ | .br2 a b _ _ | .brMem a b _ _ | .incjlt a b _ =>
    p a.toNat && p b.toNat
  | .select _ c a b => p c.toNat && p a.toNat && p b.toNat
  | .tern2 _ _ a b c _ | .stx a b c _ _ _ => p a.toNat && p b.toNat && p c.toNat
  | .bcall fnIdx argBase _ =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee => rangeAll argBase.toNat callee.arity.toNat p
  | .bcallt _ idxSlot argBase _ arity _ =>
    p idxSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .bcalli ptrSlot argBase _ arity _ =>
    p ptrSlot.toNat && rangeAll argBase.toNat arity.toNat p
  | .bret resBase => rangeAll resBase.toNat caller.retCount.toNat p

private def OpShape.slotWf (fns : Array FnInfo) (caller : FnInfo) (sh : OpShape) : Bool :=
  let ns := caller.numSlots.toNat
  let ok1 (a : Slot) := a.toNat < ns
  let ok2 (a b : Slot) := a.toNat < ns && b.toNat < ns
  let ok3 (a b c : Slot) := a.toNat < ns && b.toNat < ns && c.toNat < ns
  let ok4 (a b c d : Slot) := ok3 a b c && d.toNat < ns
  let ok5 (a b c d e : Slot) := ok4 a b c d && e.toNat < ns
  match sh with
  | .movi d _ | .stackAddr d _ | .roAddr d _ | .br1 d _ _ => ok1 d
  | .un1 d a _ | .ld1 d a _ _ _ | .st1 d a _ _ | .br2 d a _ _ | .brMem d a _ _ | .incjlt d a _ =>
    ok2 d a
  | .bin1 d a b _ | .bin1Trap d a b _ | .ldx d a b _ _ _ _ | .stx d a b _ _ _ => ok3 d a b
  | .select d c a b | .bin2 d c a b _ => ok4 d c a b
  | .tern2 d0 d1 a b c _ => ok5 d0 d1 a b c
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => false
    | some callee =>
      argBase.toNat + callee.arity.toNat ≤ ns && retBase.toNat + callee.retCount.toNat ≤ ns
  | .bcallt _ idxSlot argBase retBase arity retCount =>
    idxSlot.toNat < ns && argBase.toNat + arity.toNat ≤ ns && retBase.toNat + retCount.toNat ≤ ns
  | .bcalli ptrSlot argBase retBase arity retCount =>
    ptrSlot.toNat < ns && argBase.toNat + arity.toNat ≤ ns && retBase.toNat + retCount.toNat ≤ ns
  | .bret resBase => resBase.toNat + caller.retCount.toNat ≤ ns
  | .jmp _ | .trap => true

private theorem coreOp_exec_shape (fns : Array FnInfo) (callTables : Array (Array UInt32))
    (sp roBase : UInt64) (c : CoreOp) (s : AVM.State) :
    c.shape.exec fns callTables sp roBase s = execCore fns c s callTables sp roBase := by
  cases c <;> try rfl
  · rename_i d a b
    dsimp only [CoreOp.shape, OpShape.exec, execCore]
    by_cases hb0 : AVM.frameGet s.frame b = 0 <;> simp [hb0]
  · rename_i d a b
    dsimp only [CoreOp.shape, OpShape.exec, execCore]
    by_cases hb0 : AVM.frameGet s.frame b = 0 <;> simp [hb0]

private theorem execShape_eq (fns : Array FnInfo) (callTables : Array (Array UInt32))
    (sp roBase : UInt64) (ins : Instr) (s : AVM.State) :
    ins.shape.exec fns callTables sp roBase s = execIns fns ins s callTables sp roBase := by
  cases ins with
  | core c => exact coreOp_exec_shape fns callTables sp roBase c s
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_remapSlots (src : Slot → Slot) (d0 d1 argB retB resB : Slot) (ins : Instr) :
    (remapSlots src d0 d1 argB retB resB ins).shape =
      ins.shape.remap src d0 d1 argB retB resB := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private theorem shape_remapInstr (pcMap : Array Nat) (entry newEntry : Nat) (ins : Instr) :
    (remapInstr pcMap entry newEntry ins).shape =
      ins.shape.remapTgt fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0) := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private theorem shape_forEachUse (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (p : Nat → Bool) :
    forEachUse fns caller ins p = ins.shape.forEachUse fns caller p := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private def OpShape.def0? : OpShape → Option Slot
  | .movi d _ | .stackAddr d _ | .roAddr d _ | .un1 d _ _ | .bin1 d _ _ _ | .bin1Trap d _ _ _
  | .select d _ _ _ | .bin2 d _ _ _ _ | .tern2 d _ _ _ _ _ | .ld1 d _ _ _ _ | .ldx d _ _ _ _ _ _
  | .incjlt d _ _ => some d
  | .st1 .. | .stx .. | .jmp _ | .br1 .. | .br2 .. | .brMem ..
  | .bcall .. | .bcallt .. | .bcalli .. | .bret _ | .trap => none

private def OpShape.def1? : OpShape → Option Slot
  | .bin2 _ d1 _ _ _ | .tern2 _ d1 _ _ _ _ => some d1
  | _ => none

private def OpShape.tgt? : OpShape → Option UInt32
  | .jmp tgt | .br1 _ _ tgt | .br2 _ _ _ tgt | .brMem _ _ _ tgt | .incjlt _ _ tgt => some tgt
  | _ => none

private def OpShape.isTerm : OpShape → Bool
  | .jmp _ | .bret _ | .trap => true
  | _ => false

private theorem shape_def0? (ins : Instr) : ins.shape.def0? = instrDef0? ins := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private theorem shape_def1? (ins : Instr) : ins.shape.def1? = instrDef1? ins := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private theorem shape_tgt? (ins : Instr) : ins.shape.tgt? = ins.tgt? := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private theorem shape_isTerm (ins : Instr) : ins.shape.isTerm = ins.isTerminator := by
  cases ins with | core c => cases c <;> rfl | opt o => cases o <;> rfl
                 | amode a => cases a <;> rfl | fbr f => cases f <;> rfl

private theorem shape_slotWf (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (hwf : ins.wf fns caller = true) :
    ins.shape.slotWf fns caller = true := by
  cases ins with
  | core c =>
    cases c <;> dsimp only [Instr.wf, CoreOp.wf, Instr.shape, CoreOp.shape, OpShape.slotWf] at hwf ⊢
    all_goals first
      | exact hwf
      | exact ((Bool.and_eq_true _ _).mp hwf).1
  | opt o =>
    cases o <;> dsimp only [Instr.wf, OptOp.wf, Instr.shape, OptOp.shape, OpShape.slotWf] at hwf ⊢
    all_goals first
      | exact hwf
      | exact ((Bool.and_eq_true _ _).mp hwf).1
      | exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1).1
  | amode a =>
    cases a <;> exact hwf
  | fbr f =>
    cases f <;> dsimp only [Instr.wf, FbrOp.wf, Instr.shape, FbrOp.shape, OpShape.slotWf] at hwf ⊢
    all_goals exact ((Bool.and_eq_true _ _).mp hwf).1

/-- Helper: when `s` and `s'A` agree on every slot read by `ins`, extract slot value equality. -/
private theorem frame_agree_of_use {ns ns' : Nat} {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)} {f f' : List UInt64}
    (hfr : CertFrameRel ns ns' lrow row vc df pc pe f f')
    {a : Slot} (ha : a.toNat < ns)
    (hl : lrow.getD a.toNat false = true) (hm : df.getD a.toNat false = false) :
    AVM.frameGet f a = AVM.frameGet f' (row.getD a.toNat 0) :=
  (hfr.agree a.toNat ha hl hm).2

/-- Helper: target remapping preserves `UInt32.toNat` under `< 2^32`. -/
public theorem remapTgt_toNat {pcMap : Array Nat} {entry newEntry n preSize : Nat} {tgt : UInt32}
    (_hlo : entry ≤ tgt.toNat) (_hhi : tgt.toNat - entry < n)
    (hpm : pcMap.getD (tgt.toNat - entry) 0 < preSize)
    (hfit : newEntry + preSize < 2 ^ 32) :
    (UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).toNat =
      newEntry + pcMap.getD (tgt.toNat - entry) 0 := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hpm newEntry) hfit)]

/-- Postcondition shared by `step_remap_noncall_sim` and its shape helpers. -/
private abbrev RemapStepPost (fns fns' : Array FnInfo) (callTables : Array (Array UInt32))
    (sp roBase : UInt64) (pcMap : Array Nat)
    (s s'A : AVM.State) (ins ins' : Instr) (d0 d1 : Slot) (k entry newEntry : Nat) : Prop :=
  let insR := remapInstr pcMap entry newEntry ins'
  (execIns fns ins s callTables sp roBase = .trap) ∨
  (∃ f1 f1' m1 nextOff taken,
    execIns fns ins s callTables sp roBase =
      .next { s with pc := entry + nextOff, frame := f1, mem := m1 } ∧
    execIns fns' insR s'A callTables sp roBase =
      .next { s'A with
        pc := if taken then newEntry + pcMap.getD nextOff 0 else s'A.pc + 1
        frame := f1', mem := m1 } ∧
    (taken = false → nextOff = k + 1 ∧ ins'.isTerminator = false) ∧
    (taken = true → ∃ tgt, ins.tgt? = some tgt ∧ nextOff = tgt.toNat - entry) ∧
    ((f1 = s.frame ∧ f1' = s'A.frame ∧
       instrDef0? ins = none ∧ instrDef1? ins = none ∧
       instrDef0? ins' = none ∧ instrDef1? ins' = none) ∨
     (∃ sd0 v, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
       instrDef0? ins' = some d0 ∧ instrDef1? ins' = none ∧
       f1 = AVM.frameSet s.frame sd0 v ∧ f1' = AVM.frameSet s'A.frame d0 v) ∨
     (∃ sd0 sd1 v0 v1, instrDef0? ins = some sd0 ∧ instrDef1? ins = some sd1 ∧
       instrDef0? ins' = some d0 ∧ instrDef1? ins' = some d1 ∧ (sd0 ≠ sd1 → d0 ≠ d1) ∧
       f1 = AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1 ∧
       f1' = AVM.frameSet (AVM.frameSet s'A.frame d0 v0) d1 v1)))

private theorem remapPost_def0 {fns fns' : Array FnInfo} {callTables : Array (Array UInt32)}
    {sp roBase : UInt64} {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {sd0 d0 d1 : Slot} {v : UInt64} {k entry newEntry : Nat}
    (h1 : execIns fns ins s callTables sp roBase =
      .next { s with pc := entry + (k + 1), frame := AVM.frameSet s.frame sd0 v })
    (h2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      .next { s'A with pc := s'A.pc + 1, frame := AVM.frameSet s'A.frame d0 v, mem := s.mem })
    (hterm : ins'.isTerminator = false)
    (hd0 : instrDef0? ins = some sd0) (hd1 : instrDef1? ins = none)
    (hd0' : instrDef0? ins' = some d0) (hd1' : instrDef1? ins' = none) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry :=
  Or.inr ⟨AVM.frameSet s.frame sd0 v, AVM.frameSet s'A.frame d0 v, s.mem, k + 1, false,
    h1, h2, fun _ => ⟨rfl, hterm⟩, (fun h => by cases h),
    Or.inr (Or.inl ⟨sd0, v, hd0, hd1, hd0', hd1', rfl, rfl⟩)⟩

private theorem remapPost_def2 {fns fns' : Array FnInfo} {callTables : Array (Array UInt32)}
    {sp roBase : UInt64} {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {sd0 sd1 d0 d1 : Slot} {v0 v1 : UInt64} {k entry newEntry : Nat}
    (h1 : execIns fns ins s callTables sp roBase =
      .next { s with pc := entry + (k + 1),
                     frame := AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1 })
    (h2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      .next { s'A with pc := s'A.pc + 1,
                       frame := AVM.frameSet (AVM.frameSet s'A.frame d0 v0) d1 v1, mem := s.mem })
    (hterm : ins'.isTerminator = false)
    (hd0 : instrDef0? ins = some sd0) (hd1 : instrDef1? ins = some sd1)
    (hd0' : instrDef0? ins' = some d0) (hd1' : instrDef1? ins' = some d1)
    (hne : sd0 ≠ sd1 → d0 ≠ d1) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry :=
  Or.inr ⟨AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1,
    AVM.frameSet (AVM.frameSet s'A.frame d0 v0) d1 v1, s.mem, k + 1, false,
    h1, h2, fun _ => ⟨rfl, hterm⟩, (fun h => by cases h),
    Or.inr (Or.inr ⟨sd0, sd1, v0, v1, hd0, hd1, hd0', hd1', hne, rfl, rfl⟩)⟩

private theorem remapPost_nodef_fall {fns fns' : Array FnInfo} {callTables : Array (Array UInt32)}
    {sp roBase : UInt64} {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {m1 : Mem 64} {d0 d1 : Slot} {k entry newEntry : Nat}
    (h1 : execIns fns ins s callTables sp roBase =
      .next { s with pc := entry + (k + 1), mem := m1 })
    (h2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      .next { s'A with pc := s'A.pc + 1, mem := m1 })
    (hterm : ins'.isTerminator = false)
    (hd0 : instrDef0? ins = none) (hd1 : instrDef1? ins = none)
    (hd0' : instrDef0? ins' = none) (hd1' : instrDef1? ins' = none) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry :=
  Or.inr ⟨s.frame, s'A.frame, m1, k + 1, false,
    h1, h2, fun _ => ⟨rfl, hterm⟩, (fun h => by cases h),
    Or.inl ⟨rfl, rfl, hd0, hd1, hd0', hd1'⟩⟩

private theorem remapPost_nodef_taken {fns fns' : Array FnInfo} {callTables : Array (Array UInt32)}
    {sp roBase : UInt64} {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {d0 d1 : Slot} {k entry newEntry : Nat} {tgt : UInt32}
    (h1 : execIns fns ins s callTables sp roBase =
      .next { s with pc := entry + (tgt.toNat - entry) })
    (h2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      .next { s'A with pc := newEntry + pcMap.getD (tgt.toNat - entry) 0, mem := s.mem })
    (htgt : ins.tgt? = some tgt)
    (hd0 : instrDef0? ins = none) (hd1 : instrDef1? ins = none)
    (hd0' : instrDef0? ins' = none) (hd1' : instrDef1? ins' = none) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry :=
  Or.inr ⟨s.frame, s'A.frame, s.mem, tgt.toNat - entry, true,
    h1, h2, (fun h => by cases h), fun _ => ⟨tgt, htgt, rfl⟩,
    Or.inl ⟨rfl, rfl, hd0, hd1, hd0', hd1'⟩⟩

private theorem frame_agree_of_use_b {ns ns' : Nat} {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)} {f f' : List UInt64}
    (hfr : CertFrameRel ns ns' lrow row vc df pc pe f f')
    {a : Slot} (ha : decide (a.toNat < ns) = true)
    (hl : lrow.getD a.toNat false = true) (hm : (!(df.getD a.toNat false)) = true) :
    AVM.frameGet f a = AVM.frameGet f' (row.getD a.toNat 0) :=
  frame_agree_of_use hfr (of_decide_eq_true ha) hl (by
    cases hd : df.getD a.toNat false
    · rfl
    · rw [hd] at hm; cases hm)

private def OpShape.isCallOrRet : OpShape → Bool
  | .bcall .. | .bcallt .. | .bcalli .. | .bret _ => true | _ => false
private def OpShape.isIncjlt : OpShape → Bool | .incjlt .. => true | _ => false
private def CoreOp.isBret : CoreOp → Bool | .bret _ => true | _ => false
private theorem coreOp_isCallOrRet_eq (c : CoreOp) :
    c.shape.isCallOrRet =
      (c.callInfo?.isSome || c.callTableInfo?.isSome || c.callIndInfo?.isSome || c.isBret) := by
  cases c <;> rfl
private theorem coreOp_shape_not_incjlt (c : CoreOp) : c.shape.isIncjlt = false := by
  cases c <;> rfl
private theorem optOp_shape_not_incjlt (o : OptOp) : o.shape.isIncjlt = false := by
  cases o <;> rfl
private theorem amodeOp_shape_not_incjlt (a : AmodeOp) : a.shape.isIncjlt = false := by
  cases a <;> rfl

private theorem shape_not_call_or_ret {ins : Instr}
    (hnc : instrCallInfo? ins = none) (hnct : instrCallTableInfo? ins = none)
    (hnci : instrCallIndInfo? ins = none) (hnr : ∀ rb, ins ≠ .core (.bret rb)) :
    ins.shape.isCallOrRet = false := by
  cases ins with
  | core c =>
    rw [Instr.shape, coreOp_isCallOrRet_eq c]
    have h4 : c.isBret = false := by
      cases c with | bret rb => exact absurd rfl (hnr rb) | _ => rfl
    rw [show c.callInfo? = none from hnc, show c.callTableInfo? = none from hnct,
      show c.callIndInfo? = none from hnci, h4]; rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_eq_incjlt {ins : Instr} {i lim : Slot} {tgt : UInt32}
    (h : ins.shape = .incjlt i lim tgt) : ins = .fbr (.incjlt i lim tgt) := by
  cases ins with
  | core c => have hf : (Instr.core c).shape.isIncjlt = false := coreOp_shape_not_incjlt c
              rw [h] at hf; cases hf
  | opt o => have hf : (Instr.opt o).shape.isIncjlt = false := optOp_shape_not_incjlt o
             rw [h] at hf; cases hf
  | amode a => have hf : (Instr.amode a).shape.isIncjlt = false := amodeOp_shape_not_incjlt a
               rw [h] at hf; cases hf
  | fbr f => cases f <;> cases h; rfl

private theorem checkExtra_def01_ne {fns : Array FnInfo} {fn : FnInfo} {ins : Instr}
    {row : Array Slot} {d0 d1 argB resB sd0 sd1 : Slot}
    (hextra : checkExtraOperands fns fn ins row d0 d1 argB resB = true)
    (h0 : instrDef0? ins = some sd0) (h1 : instrDef1? ins = some sd1) (hne : sd0 ≠ sd1) :
    d0 ≠ d1 := by
  cases ins with
  | core c =>
    cases c with
    | addc _ _ _ _ _ | subb _ _ _ _ _ | umulw _ _ _ _ =>
      cases h0; cases h1
      dsimp only [checkExtraOperands, CoreOp.checkExtra] at hextra
      rw [beq_false_of_ne hne, ite_eq_right Bool.false_ne_true] at hextra
      exact bne_iff_ne.mp hextra
    | _ => exact False.elim (opt_none_ne_some h1)
  | opt _ | amode _ | fbr _ => cases h1

private theorem step_remap_incjlt_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {i lim : Slot} {tgt : UInt32}
    {d0 d1 argB retB resB : Slot} {k n preSize entry newEntry : Nat}
    (hs_pc : s.pc = entry + k) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hwf : (Instr.fbr (.incjlt i lim tgt)).wf fns fn = true)
    (huseL : forEachUse fns fn (.fbr (.incjlt i lim tgt)) (fun u => lrow.getD u false) = true)
    (huseM : forEachUse fns fn (.fbr (.incjlt i lim tgt)) (fun u => !(df.getD u false)) = true)
    (hextra : checkExtraOperands fns fn (.fbr (.incjlt i lim tgt)) row d0 d1 argB resB = true)
    (hd0_match : d0 = (instrDef0?
      (remapSlots (fun sl => row.getD sl.toNat 0)
        d0 d1 argB retB resB (.fbr (.incjlt i lim tgt)))).getD 0)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt', (Instr.fbr (.incjlt i lim tgt)).tgt? = some tgt' →
      entry ≤ tgt'.toNat ∧ tgt'.toNat - entry < n ∧ pcMap.getD (tgt'.toNat - entry) 0 < preSize) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A (.fbr (.incjlt i lim tgt))
      (remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB (.fbr (.incjlt i lim tgt)))
      d0 d1 k entry newEntry := by
  let ins : Instr := .fbr (.incjlt i lim tgt)
  let ins' := remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB ins
  have hsh_swf := shape_slotWf fns fn ins hwf
  rw [shape_forEachUse] at huseL huseM
  dsimp only [ins, Instr.shape, FbrOp.shape, OpShape.slotWf,
    OpShape.forEachUse] at hsh_swf huseL huseM
  have hi := frame_agree_of_use_b hfr (wf_and_l hsh_swf) (wf_and_l huseL) (wf_and_l huseM)
  have hlim := frame_agree_of_use_b hfr (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
  have hri_lt : (row.getD i.toNat 0).toNat < fn'.numSlots.toNat :=
    (hfr.agree i.toNat (of_decide_eq_true (wf_and_l hsh_swf)) (wf_and_l huseL) (by
      cases hd : df.getD i.toNat false
      · rfl
      · have hm := wf_and_l huseM; rw [hd] at hm; cases hm)).1
  dsimp only [checkExtraOperands, FbrOp.checkExtra] at hextra
  let vi := AVM.frameGet s.frame i + 1
  let f1 := AVM.frameSet s.frame i vi
  let f1' := AVM.frameSet s'A.frame (row.getD i.toNat 0) vi
  have hvlim_eq : AVM.frameGet f1 lim = AVM.frameGet f1' (row.getD lim.toNat 0) := by
    rcases (Bool.or_eq_true _ _).mp hextra with heq | hne
    · cases beq_iff_eq.mp heq
      rw [frameGet_frameSet_self s.frame i vi (hfr.f_len ▸ of_decide_eq_true (wf_and_l hsh_swf)),
        frameGet_frameSet_self s'A.frame (row.getD i.toNat 0) vi (hfr.f'_len ▸ hri_lt)]
    · have hne' := bne_iff_ne.mp hne
      have hil : i ≠ lim := fun heq => hne' (by rw [heq])
      rw [avm_frameGet_frameSet_ne s.frame vi hil,
        avm_frameGet_frameSet_ne s'A.frame vi hne', hlim]
  obtain ⟨hlo, hhi, hpm⟩ := htgt tgt rfl
  have hd0_i : d0 = row.getD i.toNat 0 := hd0_match
  have hd0'_eq : instrDef0? ins' = some d0 := by
    dsimp only [ins', remapSlots, FbrOp.remapSlots, instrDef0?, FbrOp.def0?]; rw [hd0_i]
  by_cases hlt : vi < AVM.frameGet f1 lim
  · refine Or.inr ⟨f1, AVM.frameSet s'A.frame d0 vi, s.mem, tgt.toNat - entry, true,
      ?_, ?_, (fun h => by cases h), fun _ => ⟨tgt, rfl, rfl⟩,
      Or.inr (Or.inl ⟨i, vi, rfl, rfl, hd0'_eq, rfl, rfl, rfl⟩)⟩
    · dsimp only [ins, execIns, execFbr]; rw [ite_eq_left hlt, Nat.add_sub_cancel' hlo]
    · dsimp only [ins, ins', remapSlots, FbrOp.remapSlots, remapInstr, FbrOp.remapTgt,
        execIns, execFbr]
      simp only [← hi, ← hmem, hd0_i]
      rw [ite_eq_left (hvlim_eq ▸ hlt), remapTgt_toNat hlo hhi hpm hfit, ite_true]
  · refine remapPost_def0 (v := vi) ?_ ?_ rfl rfl rfl hd0'_eq rfl
    · dsimp only [ins, execIns, execFbr]; rw [ite_eq_right hlt, hs_pc, Nat.add_assoc]
    · dsimp only [ins, ins', remapSlots, FbrOp.remapSlots, remapInstr, FbrOp.remapTgt,
        execIns, execFbr]
      simp only [← hi, ← hmem, hd0_i]; rw [ite_eq_right (hvlim_eq ▸ hlt)]

private theorem step_remap_shape_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {d0 d1 argB retB resB : Slot} {k n preSize entry newEntry : Nat}
    (sh : OpShape)
    (hs_pc : s.pc = entry + k) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hd01 : ∀ sd0 sd1, instrDef0? ins = some sd0 → instrDef1? ins = some sd1 →
      sd0 ≠ sd1 → d0 ≠ d1)
    (hsh_swf : sh.slotWf fns fn = true)
    (huseL : sh.forEachUse fns fn (fun u => lrow.getD u false) = true)
    (huseM : sh.forEachUse fns fn (fun u => !(df.getD u false)) = true)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt, ins.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize)
    (hex1 : execIns fns ins s callTables sp roBase = sh.exec fns callTables sp roBase s)
    (hex2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      (sh.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB |>.remapTgt
        fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).exec
          fns' callTables sp roBase s'A)
    (hd0_s : instrDef0? ins = sh.def0?)
    (hd1_s : instrDef1? ins = sh.def1?)
    (hd0'_s : instrDef0? ins' =
      (sh.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def0?)
    (hd1'_s : instrDef1? ins' =
      (sh.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def1?)
    (htgt_s : ins.tgt? = sh.tgt?)
    (hterm_eq : ins'.isTerminator = sh.isTerm)
    (hncr : sh.isCallOrRet = false)
    (hinc : ∀ i lim tgt, sh = .incjlt i lim tgt →
      RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry := by
  have huse := @frame_agree_of_use_b _ _ _ _ _ _ _ _ _ _ hfr
  cases sh with
  | movi d imm | stackAddr d off | roAddr d off =>
    exact remapPost_def0
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]; rw [hmem])
      hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | un1 d a f =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := huse (wf_and_r hsh_swf) huseL huseM
    exact remapPost_def0
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]; rw [← ha, hmem])
      hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | bin1 d a b f =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_l huseL) (wf_and_l huseM)
    have hb := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    exact remapPost_def0
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          rw [← ha, ← hb, hmem])
      hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | bin1Trap d a b f =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_l huseL) (wf_and_l huseM)
    have hb := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    cases hfv : f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => left; rw [hex1]; dsimp only [OpShape.exec]; rw [hfv]
    | some v =>
      exact remapPost_def0
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [hfv, hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [← ha, ← hb, hfv, hmem])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | select d c a b =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have hc := huse (wf_and_r (wf_and_l (wf_and_l hsh_swf)))
      (wf_and_l (wf_and_l huseL)) (wf_and_l (wf_and_l huseM))
    have ha := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_r (wf_and_l huseL))
      (wf_and_r (wf_and_l huseM))
    have hb := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    exact remapPost_def0
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          simp only [← hc, ← ha, ← hb, hmem])
      hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | bin2 sd0 sd1 a b f =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_l huseL) (wf_and_l huseM)
    have hb := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    exact remapPost_def2
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          rw [← ha, ← hb, hmem])
      hterm_eq hd0_s hd1_s hd0'_s hd1'_s (hd01 sd0 sd1 hd0_s hd1_s)
  | tern2 sd0 sd1 a b c f =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := huse (wf_and_r (wf_and_l (wf_and_l hsh_swf)))
      (wf_and_l (wf_and_l huseL)) (wf_and_l (wf_and_l huseM))
    have hb := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_r (wf_and_l huseL))
      (wf_and_r (wf_and_l huseM))
    have hc := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    exact remapPost_def2
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          rw [← ha, ← hb, ← hc, hmem])
      hterm_eq hd0_s hd1_s hd0'_s hd1'_s (hd01 sd0 sd1 hd0_s hd1_s)
  | ld1 d b bys disp mask =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have hb := huse (wf_and_r hsh_swf) huseL huseM
    cases hld : AVM.memLoad s.mem bys false (AVM.frameGet s.frame b + disp) mask with
    | none => left; rw [hex1]; dsimp only [OpShape.exec]; rw [hld]
    | some v =>
      exact remapPost_def0
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [hld, hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [← hmem, ← hb, hld])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | ldx d b i bys sc disp mask =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have hb := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_l huseL) (wf_and_l huseM)
    have hi := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    cases hld : AVM.memLoad s.mem bys false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sc) + disp) mask with
    | none => left; rw [hex1]; dsimp only [OpShape.exec]; rw [hld]
    | some v =>
      exact remapPost_def0
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [hld, hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [← hmem, ← hb, ← hi, hld])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | st1 v b bys disp =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have hv := huse (wf_and_l hsh_swf) (wf_and_l huseL) (wf_and_l huseM)
    have hb := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    cases hst : AVM.memStore s.mem bys (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => left; rw [hex1]; dsimp only [OpShape.exec]; rw [hst]
    | some m1 =>
      exact remapPost_nodef_fall
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [hst, hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [← hmem, ← hb, ← hv, hst])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | stx v b i bys sc disp =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have hv := huse (wf_and_l (wf_and_l hsh_swf))
      (wf_and_l (wf_and_l huseL)) (wf_and_l (wf_and_l huseM))
    have hb := huse (wf_and_r (wf_and_l hsh_swf)) (wf_and_r (wf_and_l huseL))
      (wf_and_r (wf_and_l huseM))
    have hi := huse (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    cases hst : AVM.memStore s.mem bys
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sc) + disp)
        (AVM.frameGet s.frame v) with
    | none => left; rw [hex1]; dsimp only [OpShape.exec]; rw [hst]
    | some m1 =>
      exact remapPost_nodef_fall
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [hst, hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [← hmem, ← hb, ← hi, ← hv, hst])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | jmp tgt =>
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    exact remapPost_nodef_taken
      (by rw [hex1]; dsimp only [OpShape.exec]; rw [Nat.add_sub_cancel' hlo])
      (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          rw [remapTgt_toNat hlo hhi hpm hfit, hmem])
      htgt_s hd0_s hd1_s hd0'_s hd1'_s
  | br1 a p tgt =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := frame_agree_of_use_b hfr hsh_swf huseL huseM
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    cases hp : p (AVM.frameGet s.frame a) with
    | true =>
      exact remapPost_nodef_taken
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [ite_eq_left hp, Nat.add_sub_cancel' hlo])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [ite_eq_left (by rw [← ha]; exact hp), remapTgt_toNat hlo hhi hpm hfit, hmem])
        htgt_s hd0_s hd1_s hd0'_s hd1'_s
    | false =>
      exact remapPost_nodef_fall
        (by rw [hex1]; dsimp only [OpShape.exec]
            rw [ite_eq_right (by rw [hp]; exact Bool.false_ne_true), hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [ite_eq_right (by rw [← ha, hp]; exact Bool.false_ne_true), hmem])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | br2 a b p tgt =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have ha := frame_agree_of_use_b hfr (wf_and_l hsh_swf) (wf_and_l huseL) (wf_and_l huseM)
    have hb := frame_agree_of_use_b hfr (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    cases hp : p (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | true =>
      exact remapPost_nodef_taken
        (by rw [hex1]; dsimp only [OpShape.exec]; rw [ite_eq_left hp, Nat.add_sub_cancel' hlo])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [ite_eq_left (by rw [← ha, ← hb]; exact hp), remapTgt_toNat hlo hhi hpm hfit, hmem])
        htgt_s hd0_s hd1_s hd0'_s hd1'_s
    | false =>
      exact remapPost_nodef_fall
        (by rw [hex1]; dsimp only [OpShape.exec]
            rw [ite_eq_right (by rw [hp]; exact Bool.false_ne_true), hs_pc, Nat.add_assoc])
        (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
            rw [ite_eq_right (by rw [← ha, ← hb, hp]; exact Bool.false_ne_true), hmem])
        hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | brMem b i p tgt =>
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    have hb := frame_agree_of_use_b hfr (wf_and_l hsh_swf) (wf_and_l huseL) (wf_and_l huseM)
    have hi := frame_agree_of_use_b hfr (wf_and_r hsh_swf) (wf_and_r huseL) (wf_and_r huseM)
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    cases hld :
        AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
    | none => left; rw [hex1]; dsimp only [OpShape.exec]; rw [hld]
    | some v =>
      cases hp : p v with
      | true =>
        exact remapPost_nodef_taken
          (by rw [hex1]; dsimp only [OpShape.exec]; rw [hld]; dsimp only
              rw [ite_eq_left hp, Nat.add_sub_cancel' hlo])
          (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
              rw [← hmem, ← hb, ← hi, hld]; dsimp only
              rw [ite_eq_left hp, remapTgt_toNat hlo hhi hpm hfit])
          htgt_s hd0_s hd1_s hd0'_s hd1'_s
      | false =>
        exact remapPost_nodef_fall
          (by rw [hex1]; dsimp only [OpShape.exec]; rw [hld]; dsimp only
              rw [ite_eq_right (by rw [hp]; exact Bool.false_ne_true), hs_pc, Nat.add_assoc])
          (by rw [hex2]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
              rw [← hmem, ← hb, ← hi, hld]; dsimp only
              rw [ite_eq_right (by rw [hp]; exact Bool.false_ne_true)])
          hterm_eq hd0_s hd1_s hd0'_s hd1'_s
  | incjlt i lim tgt => exact hinc i lim tgt rfl
  | bcall _ _ _ | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ | bret _ => cases hncr
  | trap => left; rw [hex1]; rfl

private theorem shape_remap_isTerm (src : Slot → Slot) (d0 d1 argB retB resB : Slot)
    (sh : OpShape) : (sh.remap src d0 d1 argB retB resB).isTerm = sh.isTerm := by
  cases sh <;> rfl

/-- Direct single-instruction simulation for an exact remapped instruction
`ins' = remapSlots (row.getD ·.toNat 0) d0 d1 argB retB resB ins` (non-`bcall`, non-`bcallt`,
non-`bret`) factored cleanly through `OpShape`. -/
public theorem step_remap_noncall_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {ins : Instr}
    {d0 d1 argB retB resB : Slot} {k n preSize entry newEntry : Nat}
    (hs_pc : s.pc = entry + k)
    (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hwf : ins.wf fns fn = true)
    (huseL : forEachUse fns fn ins (fun u => lrow.getD u false) = true)
    (huseM : forEachUse fns fn ins (fun u => !(df.getD u false)) = true)
    (hextra : checkExtraOperands fns fn ins row d0 d1 argB resB = true)
    (hnc : instrCallInfo? ins = none)
    (hnct : instrCallTableInfo? ins = none)
    (hnci : instrCallIndInfo? ins = none)
    (hnr : ∀ rb, ins ≠ .core (.bret rb))
    (hd0_match : d0 = (instrDef0?
      (remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB ins)).getD 0)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt, ins.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize) :
    let ins' := remapSlots (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB ins
    let insR := remapInstr pcMap entry newEntry ins'
    (execIns fns ins s callTables sp roBase = .trap) ∨
    (∃ f1 f1' m1 nextOff taken,
      execIns fns ins s callTables sp roBase =
        .next { s with pc := entry + nextOff, frame := f1, mem := m1 } ∧
      execIns fns' insR s'A callTables sp roBase =
        .next { s'A with
          pc := if taken then newEntry + pcMap.getD nextOff 0 else s'A.pc + 1
          frame := f1', mem := m1 } ∧
      (taken = false → nextOff = k + 1 ∧ ins'.isTerminator = false) ∧
      (taken = true → ∃ tgt, ins.tgt? = some tgt ∧ nextOff = tgt.toNat - entry) ∧
      ((f1 = s.frame ∧ f1' = s'A.frame ∧
         instrDef0? ins = none ∧ instrDef1? ins = none ∧
         instrDef0? ins' = none ∧ instrDef1? ins' = none) ∨
       (∃ sd0 v, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
         instrDef0? ins' = some d0 ∧ instrDef1? ins' = none ∧
         f1 = AVM.frameSet s.frame sd0 v ∧ f1' = AVM.frameSet s'A.frame d0 v) ∨
       (∃ sd0 sd1 v0 v1, instrDef0? ins = some sd0 ∧ instrDef1? ins = some sd1 ∧
         instrDef0? ins' = some d0 ∧ instrDef1? ins' = some d1 ∧ (sd0 ≠ sd1 → d0 ≠ d1) ∧
         f1 = AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1 ∧
         f1' = AVM.frameSet (AVM.frameSet s'A.frame d0 v0) d1 v1))) := by
  intro ins' _insR
  have hsh_swf := shape_slotWf fns fn ins hwf
  have huseL_sh := huseL
  have huseM_sh := huseM
  rw [shape_forEachUse] at huseL_sh huseM_sh
  have hex1 : execIns fns ins s callTables sp roBase = ins.shape.exec fns callTables sp roBase s :=
    (execShape_eq fns callTables sp roBase ins s).symm
  have hex2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB |>.remapTgt
        fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).exec
          fns' callTables sp roBase s'A := by
    rw [← execShape_eq, shape_remapInstr, shape_remapSlots]
  have hd0_s : instrDef0? ins = ins.shape.def0? := (shape_def0? ins).symm
  have hd1_s : instrDef1? ins = ins.shape.def1? := (shape_def1? ins).symm
  have hd0'_s : instrDef0? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def0? := by
    rw [← shape_def0?, shape_remapSlots]
  have hd1'_s : instrDef1? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def1? := by
    rw [← shape_def1?, shape_remapSlots]
  have htgt_s : ins.tgt? = ins.shape.tgt? := (shape_tgt? ins).symm
  have hterm_eq : ins'.isTerminator = ins.shape.isTerm := by
    rw [← shape_isTerm ins', shape_remapSlots, shape_remap_isTerm]
  exact step_remap_shape_sim ins.shape hs_pc hmem hfr
    (fun sd0 sd1 h0 h1 hne => checkExtra_def01_ne hextra h0 h1 hne)
    hsh_swf huseL_sh huseM_sh hfit htgt hex1 hex2 hd0_s hd1_s hd0'_s hd1'_s htgt_s hterm_eq
    (shape_not_call_or_ret hnc hnct hnci hnr)
    (fun i lim tgt hsh => by
      have hins := shape_eq_incjlt hsh
      subst hins
      exact step_remap_incjlt_sim hs_pc hmem hfr hwf huseL huseM hextra hd0_match hfit htgt)

end LeanQbe.T.FastInterp.RB64
