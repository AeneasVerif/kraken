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

public theorem optSubAux_spec {α : Type} [BEq α] [LawfulBEq α] (sub sup : Array (Option α)) :
    ∀ (i n : Nat), optSubAux sub sup i n = true →
      ∀ k, i ≤ k → k < n → ∀ c, sub.getD k none = some c → sup.getD k none = some c := by
  intro i n
  induction hn : n - i generalizing i with
  | zero =>
    intro _ k hlo hhi; omega
  | succ d ih =>
    intro h k hlo hhi c hc
    unfold optSubAux at h
    have hi : i < n := by omega
    simp only [hi, ↓reduceDIte] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · rw [hc] at h; dsimp only at h
      split at h
      · next heq => exact beq_iff_eq.mp heq
      · cases h
    · cases hsub : sub.getD i none with
      | none =>
        rw [hsub] at h; dsimp only at h
        exact ih (i + 1) (by omega) h k (by omega) hhi c hc
      | some c0 =>
        rw [hsub] at h; dsimp only at h
        split at h
        · exact ih (i + 1) (by omega) h k (by omega) hhi c hc
        · cases h

public theorem optSub_spec {α : Type} [BEq α] [LawfulBEq α] {sub sup : Array (Option α)} {n : Nat}
    (h : optSub sub sup n = true) :
    ∀ k, k < n → ∀ c, sub.getD k none = some c → sup.getD k none = some c := by
  unfold optSub at h
  simp only [Bool.or_eq_true] at h
  rcases h with he | haux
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
  | zero => intro _ v hlo hhi; omega
  | succ d ih =>
    intro h v hlo hhi hdf
    unfold checkDefdAux at h
    have hi : i < n := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · cases h
    · next hnot =>
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · simp only [hdf, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
          Option.isNone_iff_eq_none, not_or] at hnot
        have hl : lrow.getD i false = true := by
          cases hl0 : lrow.getD i false
          · exact absurd hl0 hnot.1
          · rfl
        have hvc : (vc.getD i none).isSome = true := by
          cases hv0 : vc.getD i none
          · exact absurd hv0 hnot.2
          · rfl
        exact ⟨hl, hvc⟩
      · exact ih (i + 1) (by omega) h v (by omega) hhi hdf

public theorem checkPeBoundsAux_spec (pe : Array (Option Slot)) :
    ∀ (i ns' : Nat), checkPeBoundsAux pe i ns' = true →
      ∀ p, i ≤ p → p < ns' → ∀ q, pe.getD p none = some q → q.toNat < ns' := by
  intro i ns'
  induction hn : ns' - i generalizing i with
  | zero => intro _ p hlo hhi; omega
  | succ d ih =>
    intro h p hlo hhi q hq
    unfold checkPeBoundsAux at h
    have hi : i < ns' := by omega
    simp only [hi, ↓reduceDIte] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · rw [hq] at h; dsimp only at h
      split at h
      · assumption
      · cases h
    · cases hpe : pe.getD i none with
      | none =>
        rw [hpe] at h; dsimp only at h
        exact ih (i + 1) (by omega) h p (by omega) hhi q hq
      | some q0 =>
        rw [hpe] at h; dsimp only at h
        split at h
        · exact ih (i + 1) (by omega) h p (by omega) hhi q hq
        · cases h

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
    have hge : ¬ i < n := by omega
    simp only [hge, ↓reduceDIte]
    rcases hor with hex | ⟨hlo, hhi, _⟩
    · exact hex
    · omega
  | succ d ih =>
    intro acc v hor
    unfold buildLiveListAux
    have hi : i < n := by omega
    simp only [hi, ↓reduceDIte]
    have hrem : n - (i + 1) = d := by rw [Nat.sub_add_eq, hn]; rfl
    refine ih (i + 1) hrem (if lrow.getD i false = true then acc.push i else acc) v ?_
    rcases hor with ⟨idx, hidx, hv⟩ | ⟨hlo, hhi, hl⟩
    · left
      by_cases hli : lrow.getD i false = true
      · simp only [hli, ↓reduceIte]
        exact ⟨idx, by simp; omega, by rw [Array.getElem_push_lt hidx]; exact hv⟩
      · simp only [hli, Bool.false_eq_true, ↓reduceIte]
        exact ⟨idx, hidx, hv⟩
    · rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · left
        simp only [hl, ↓reduceIte]
        exact ⟨acc.size, by simp, by simp⟩
      · right; exact ⟨by omega, hhi, hl⟩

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
  | zero => intro _ j hj hlo; omega
  | succ d ih =>
    intro h j hj hlo hdf
    unfold checkTouchedAux at h
    have hi : idx < liveList.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · cases h
    · next hnot =>
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · cases ht : touched.getD (row.getD liveList[idx] 0).toNat false
        · rfl
        · exact absurd (by rw [hdf, ht]; rfl) hnot
      · exact ih (idx + 1) (by omega) h j hj (by omega) hdf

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
    have hge : ¬ i < ns := by omega
    simp only [hge, ↓reduceDIte]
    exact ⟨hsz, fun _ _ => trivial, fun v hlo hhi => by omega⟩
  | succ d ih =>
    intro df hsz
    unfold dfPreClearAux
    have hi : i < ns := by omega
    simp only [hi, ↓reduceDIte]
    let df' :=
      if df.getD i false then
        match vc.getD i none, pcA.getD (row.getD i 0).toNat none with
        | some c1, some c2 => if c1 == c2 then df.setIfInBounds i false else df
        | _, _ => df
      else df
    have hdf'_sz : df'.size = ns := by
      dsimp only [df']
      split
      · split
        · split <;> simp [hsz]
        · exact hsz
      · exact hsz
    have hdf'_ne : ∀ v, v ≠ i → df'.getD v false = df.getD v false := by
      intro v hne
      dsimp only [df']
      split
      · split
        · split
          · exact array_getD_setIfInBounds_ne df i v false false (Ne.symm hne)
          · rfl
        · rfl
      · rfl
    have hdf'_eq : df'.getD i false =
        (df.getD i false &&
          match vc.getD i none, pcA.getD (row.getD i 0).toNat none with
          | some c1, some c2 => c1 != c2
          | _, _ => true) := by
      dsimp only [df']
      cases hdi : df.getD i false with
      | false => simp [hdi]
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        cases hvc : vc.getD i none <;> cases hpc : pcA.getD (row.getD i 0).toNat none
        · simp [hdi]
        · simp [hdi]
        · simp [hdi]
        · next c1 c2 =>
          dsimp only
          by_cases heq : (c1 == c2) = true
          · have hne : (c1 != c2) = false := by simp [bne, heq]
            simp [heq, hne, array_getD_setIfInBounds_self df i false false (hsz ▸ hi)]
          · have hne : (c1 != c2) = true := by
              simp only [bne, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr heq
            simp [heq, hne, hdi]
    obtain ⟨hsz1, hlt1, hge1⟩ := ih (i + 1) (by omega) df' hdf'_sz
    refine ⟨hsz1, ?_, ?_⟩
    · intro v hv
      change (dfPreClearAux ns vc pcA row (i + 1) df').getD v false = _
      rw [hlt1 v (by omega), hdf'_ne v (by omega)]
    · intro v hlo hhi
      change (dfPreClearAux ns vc pcA row (i + 1) df').getD v false = _
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · rw [hlt1 i (by omega), hdf'_eq]
      · rw [hge1 v (by omega) hhi, hdf'_ne v (by omega)]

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
  | zero => intro _ j hj hlo; omega
  | succ d ih =>
    intro h j hj hlo
    unfold checkFrameAux at h
    have hi : idx < liveList.size := by omega
    simp only [hi, ↓reduceDIte] at h
    split at h
    · next hcur =>
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · exact hcur
      · exact ih (idx + 1) (by omega) h j hj (by omega)
    · cases h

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
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact ⟨h.1.1, h.1.2⟩
    · exact checkSuccsFast_spec fns n ns ns' liveIdx cmap cert ins row dfPre
        outVC outPC outPE isFoldBr d0 d1 retB rest h.2 s hmem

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
  | zero => intro _ m hlo hhi; omega
  | succ d ih =>
    intro h m hlo hhi hr
    unfold checkAllStepsFast at h
    have hk : k < n := by omega
    simp only [hk, ↓reduceDIte] at h
    cases hok : (if !(cert.reach.getD k false) then true
        else checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k) with
    | false => rw [hok] at h; simp at h
    | true =>
      rw [hok] at h; simp only [↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · simpa [hr] using hok
      · exact ih (k + 1) (by omega) h m (by omega) hhi hr

public theorem checkSliceMap_spec {row : Array Slot} {base count : Nat} {base' : Slot}
    (h : checkSliceMap row base count base' = true) :
    ∀ i, i < count → (row.getD (base + i) 0).toNat = base'.toNat + i := by
  unfold checkSliceMap at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h0 | hall
  · intro i hi; omega
  · intro i hi
    exact beq_iff_eq.mp ((rangeAll_iff 0 count _).mp hall i (Nat.zero_le _) (by omega))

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
    exact ⟨s', Nat.le_refl _, by simp [stepMovIPrefixFast, runSteps], hpc, hlen, rfl, rfl, rfl,
      hpc_sz, hpe_sz, ht_sz, hpc_ok, hpe_ok, fun _ _ ht => ⟨ht, rfl⟩⟩
  | succ f ih =>
    intro j pc pe touched s' hpc hlen hpc_sz hpe_sz ht_sz hpc_ok hpe_ok
    dsimp only [stepMovIPrefixFast]
    cases hget : pre[j]? with
    | none =>
      dsimp only
      exact ⟨s', Nat.le_refl _, by simp [runSteps], hpc, hlen, rfl, rfl, rfl,
        hpc_sz, hpe_sz, ht_sz, hpc_ok, hpe_ok, fun _ _ ht => ⟨ht, rfl⟩⟩
    | some ins =>
      dsimp only
      cases hm : isMovI? ins with
      | none =>
        dsimp only
        exact ⟨s', Nat.le_refl _, by simp [runSteps], hpc, hlen, rfl, rfl, rfl,
          hpc_sz, hpe_sz, ht_sz, hpc_ok, hpe_ok, fun _ _ ht => ⟨ht, rfl⟩⟩
      | some pair =>
        dsimp only
        rcases pair with ⟨dst, imm⟩
        have hins : ins = .core (.movi dst imm) := by
          cases ins with
          | core c =>
            dsimp only [isMovI?] at hm
            cases c <;> first
              | (cases hm; done)
              | (rcases Prod.mk.inj (Option.some.inj hm) with ⟨rfl, rfl⟩; rfl)
          | opt _ | amode _ | fbr _ => cases hm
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
          Or.inr (by simp [pc', ensureOpt_size])
        have hpe'_sz : pe'.isEmpty = true ∨ pe'.size = ns' := by
          dsimp only [pe']; split
          · exact hpe_sz
          · exact peKill_isEmpty_or_size dst pe ns' hpe_sz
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
          split at hq
          · next hsame =>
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
          · obtain ⟨hpd, hqd, hq0⟩ := peKill_get dst pe hq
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
          ih (j + 1) pc' pe' touched' s1 (by dsimp [s1]; omega)
            (by dsimp [s1]; exact frameSet_length s'.frame dst imm ▸ hlen)
            hpc'_sz hpe'_sz (by simp [touched', ht_sz]) hpc'_ok hpe'_ok
        refine ⟨s'A, Nat.le_trans (Nat.le_succ j) hle', ?_, hpcA, hlenA, hrcA, hmA, hsA,
          hpcA_sz, hpeA_sz, htA_sz, hpcA_ok, hpeA_ok, ?_⟩
        · have hsub : (stepMovIPrefixFast pre ns' (j + 1) f pc' pe' touched').1 - j =
              1 + ((stepMovIPrefixFast pre ns' (j + 1) f pc' pe' touched').1 - (j + 1)) := by omega
          rw [hsub]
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

private theorem u64_sub_self (x : UInt64) : x - x = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_xor_self (x : UInt64) : x ^^^ x = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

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
  rw [UInt64.toBitVec_or,
    show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.allOnes_or

private theorem u64_or_allOnes (x : UInt64) :
    x ||| (0xffffffffffffffff : UInt64) = 0xffffffffffffffff := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_or,
    show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.or_allOnes

private theorem u64_zero_shl (y : UInt64) : (0 : UInt64) <<< y = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_zero_shr (y : UInt64) : (0 : UInt64) >>> y = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem cmpCode_lt_10_cases {o : CmpCode} (ho : o.toNat < 10) :
    o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7 ∨ o = 8 ∨ o = 9 := by
  have h : o.toNat = 0 ∨ o.toNat = 1 ∨ o.toNat = 2 ∨ o.toNat = 3 ∨ o.toNat = 4 ∨
      o.toNat = 5 ∨ o.toNat = 6 ∨ o.toNat = 7 ∨ o.toNat = 8 ∨ o.toNat = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (UInt8.toNat.inj h)
  · exact Or.inr (Or.inl (UInt8.toNat.inj h))
  · exact Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat.inj h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (UInt8.toNat.inj h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (UInt8.toNat.inj h)))))))))

private theorem evalCmp_self (o : CmpCode) (sh : UInt8) (x : UInt64) (ho : o.toNat < 10) :
    evalCmp o sh x x = if (o == 0 || o == 3 || o == 5 || o == 7 || o == 9) then 1 else 0 := by
  rcases cmpCode_lt_10_cases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalCmp, evalCmpBool]

public theorem evalCmp_swap (o : CmpCode) (sh : UInt8) (a b : UInt64) :
    evalCmp (swapCmpCode o) sh b a = evalCmp o sh a b := by
  by_cases ho : o.toNat < 10
  · rcases cmpCode_lt_10_cases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hab : a = b
      · subst hab; simp [swapCmpCode, evalCmp, evalCmpBool]
      · simp [swapCmpCode, evalCmp, evalCmpBool, hab, Ne.symm hab]
    · by_cases hab : a = b
      · subst hab; simp [swapCmpCode, evalCmp, evalCmpBool]
      · simp [swapCmpCode, evalCmp, evalCmpBool, hab, Ne.symm hab]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have hne : ∀ k : UInt8, k.toNat < 10 → o ≠ k := fun k hk heq => ho (heq ▸ hk)
    have hsw : swapCmpCode o = o := by
      unfold swapCmpCode
      split <;> first | rfl | (exfalso; exact ho (by decide))
    have h1 : evalCmpBool o sh b a = false := by
      unfold evalCmpBool
      split <;> first | rfl | (exfalso; exact ho (by decide))
    have h2 : evalCmpBool o sh a b = false := by
      unfold evalCmpBool
      split <;> first | rfl | (exfalso; exact ho (by decide))
    rw [hsw]; simp [evalCmp, h1, h2]

public theorem u64_and_63_of_nat_eq {y : UInt64} {amt : UInt8}
    (h : (y &&& 63).toNat = amt.toNat) :
    (amt &&& 63).toUInt64 = y &&& 63 := by
  have hlt : amt.toNat < 64 := by
    rw [← h, UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), h]

public theorem u64_and_31_of_nat_eq {y : UInt64} {amt : UInt8}
    (h : (y &&& 31).toNat = amt.toNat) :
    (amt &&& 31).toUInt64 = y &&& 31 := by
  have hlt : amt.toNat < 32 := by
    rw [← h, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, show (31 : UInt8).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), h]

public theorem u64_and_63_of_31_eq {y : UInt64} {amt : UInt8}
    (h : (y &&& 31).toNat = amt.toNat) :
    (amt &&& 63).toUInt64 = y &&& 31 := by
  have hlt : amt.toNat < 32 := by
    rw [← h, UInt64.toNat_and, show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), h]

private theorem eval_un1_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a : Slot} {f : UInt64 → UInt64} {v : UInt64}
    (ha : a.toNat < fn.numSlots.toNat)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : Option.map f (vc.getD a.toNat none) = some v) :
    f (AVM.frameGet s.frame a) = v := by
  cases h1 : vc.getD a.toNat none with
  | none => rw [h1] at heval; cases heval
  | some x =>
    rw [h1] at heval; cases heval
    exact congrArg f (hvc a.toNat ha x h1)

private theorem eval_bin1_aux {fn : FnInfo} {vc : Array (Option UInt64)} {s : AVM.State}
    {a b : Slot} {f : UInt64 → UInt64 → UInt64} {v : UInt64}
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
      rw [h1, h2] at heval; cases heval
      dsimp only [AVM.frameGet]
      rw [hvc a.toNat ha x h1, hvc b.toNat hb y h2]

private theorem coreOp_evalConst_sound {fns : Array FnInfo} {fn : FnInfo}
    {vc : Array (Option UInt64)} {s : AVM.State} {c : CoreOp} {v : UInt64}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    (hwf : c.wf fns fn = true)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : c.evalConst (fun sl => vc.getD sl.toNat none) = some v) :
    ∃ sd0, c.def0? = some sd0 ∧ c.def1? = none ∧ c.callInfo? = none ∧
      execCore fns c s callTables sp roBase =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 v } := by
  have hget : ∀ sl : Slot, sl.toNat < fn.numSlots.toNat → ∀ x,
      vc.getD sl.toNat none = some x → AVM.frameGet s.frame sl = x :=
    fun sl hsl x hx => hvc sl.toNat hsl x hx
  cases c with
  | mov d a =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf).2
    exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [hget a ha v heval]⟩
  | neg d a | not d a | sextb d a | sexth d a | sextw d a | zextw d a
  | clz d a | ctz d a | cpop d a | rev8 d a | addi d a _ | xori d a _ | addizw d a _ =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf).2
    exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [eval_un1_aux ha hvc heval]⟩
  | sllizw d a _ | sraiw d a _ | slli d a _ | srli d a _ | srai d a _ | rori d a _ =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1).2
    exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [eval_un1_aux ha hvc heval]⟩
  | movi d imm =>
    dsimp only [CoreOp.evalConst] at heval; cases heval
    exact ⟨d, rfl, rfl, rfl, rfl⟩
  | andi d a imm =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf).2
    dsimp only [CoreOp.evalConst] at heval
    by_cases h0 : imm = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at heval; cases heval
      exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [u64_and_zero]⟩
    · have hb : (imm == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval
      exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [eval_un1_aux ha hvc heval]⟩
  | ori d a imm =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf).2
    dsimp only [CoreOp.evalConst] at heval
    by_cases h0 : imm = 0xffffffffffffffff
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at heval; cases heval
      exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [u64_or_allOnes]⟩
    · have hb : (imm == 0xffffffffffffffff) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval
      exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [eval_un1_aux ha hvc heval]⟩
  | add d a b | addzw d a b | sra d a b | rol d a b | ror d a b | srazw d a b =>
    have hwf1 := (Bool.and_eq_true _ _).mp hwf
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf1.1).2
    have hb : b.toNat < fn.numSlots.toNat := of_decide_eq_true hwf1.2
    exact ⟨d, rfl, rfl, rfl, by dsimp only [execCore]; rw [eval_bin1_aux ha hb hvc heval]⟩
  | sub d a b | subzw d a b | xor d a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    by_cases hab : a = b
    · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at heval; cases heval
      refine ⟨d, rfl, rfl, rfl, ?_⟩
      dsimp only [execCore]
      first | rw [u64_sub_self] | rw [u64_xor_self]
      try rw [u64_zero_and]
    · have hb : (a == b) = false := beq_false_of_ne hab
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval
      cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
        rw [h1, h2] at heval <;> try cases heval
      rename_i x y
      exact ⟨d, rfl, rfl, rfl, by
        dsimp only [execCore]; rw [hget a hwf.1.2 x h1, hget b hwf.2 y h2]⟩
  | mul d a b | mulzw d a b | and d a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
      rw [h1, h2] at heval
    · cases heval
    · next y =>
      by_cases hy : y = 0
      · subst hy; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩; dsimp only [execCore]; rw [hget b hwf.2 0 h2]
        first | rw [u64_mul_zero] | rw [u64_and_zero]
        try rw [u64_zero_and]
      · simp [hy] at heval
    · next x =>
      by_cases hx : x = 0
      · subst hx; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩; dsimp only [execCore]; rw [hget a hwf.1.2 0 h1]
        first | rw [u64_zero_mul] | rw [u64_zero_and]
        try rw [u64_zero_and]
      · simp [hx] at heval
    · next x y =>
      by_cases hx : x = 0
      · subst hx; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩; dsimp only [execCore]; rw [hget a hwf.1.2 0 h1]
        first | rw [u64_zero_mul] | rw [u64_zero_and]
        try rw [u64_zero_and]
      · by_cases hy : y = 0
        · subst hy; simp [hx] at heval; subst v
          refine ⟨d, rfl, rfl, rfl, ?_⟩; dsimp only [execCore]; rw [hget b hwf.2 0 h2]
          first | rw [u64_mul_zero] | rw [u64_and_zero]
          try rw [u64_zero_and]
        · simp at heval; subst v
          exact ⟨d, rfl, rfl, rfl, by
            dsimp only [execCore]; rw [hget a hwf.1.2 x h1, hget b hwf.2 y h2]⟩
  | or d a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
      rw [h1, h2] at heval
    · cases heval
    · next y =>
      by_cases hy : y = 0xffffffffffffffff
      · subst hy; cases heval
        exact ⟨d, rfl, rfl, rfl, by
          dsimp only [execCore]; rw [hget b hwf.2 _ h2, u64_or_allOnes]⟩
      · simp [hy] at heval
    · next x =>
      by_cases hx : x = 0xffffffffffffffff
      · subst hx; cases heval
        exact ⟨d, rfl, rfl, rfl, by
          dsimp only [execCore]; rw [hget a hwf.1.2 _ h1, u64_allOnes_or]⟩
      · simp [hx] at heval
    · next x y =>
      by_cases hx : x = 0xffffffffffffffff
      · subst hx; cases heval
        exact ⟨d, rfl, rfl, rfl, by
          dsimp only [execCore]; rw [hget a hwf.1.2 _ h1, u64_allOnes_or]⟩
      · by_cases hy : y = 0xffffffffffffffff
        · subst hy; simp [hx] at heval; subst v
          exact ⟨d, rfl, rfl, rfl, by
            dsimp only [execCore]; rw [hget b hwf.2 _ h2, u64_or_allOnes]⟩
        · simp at heval; subst v
          exact ⟨d, rfl, rfl, rfl, by
            dsimp only [execCore]; rw [hget a hwf.1.2 x h1, hget b hwf.2 y h2]⟩
  | sll d a b | sllzw d a b | srl d a b | srlzw d a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
      rw [h1, h2] at heval
    · cases heval
    · cases heval
    · next x =>
      by_cases hx : x = 0
      · subst hx; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩; dsimp only [execCore]; rw [hget a hwf.1.2 0 h1]
        first | rw [u64_zero_shl] | rw [u64_zero_shr]
        try rw [u64_zero_and]
      · simp [hx] at heval
    · next x y =>
      by_cases hx : x = 0
      · subst hx; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩; dsimp only [execCore]; rw [hget a hwf.1.2 0 h1]
        first | rw [u64_zero_shl] | rw [u64_zero_shr]
        try rw [u64_zero_and]
      · simp at heval; subst v
        exact ⟨d, rfl, rfl, rfl, by
          dsimp only [execCore]; rw [hget a hwf.1.2 x h1, hget b hwf.2 y h2]⟩
  | udivt d a b | uremt d a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
      rw [h1, h2] at heval <;> try cases heval
    rename_i x y
    dsimp only at heval
    split at heval
    · next hne =>
      cases heval
      have h0 : (y == 0) = false := beq_false_of_ne (bne_iff_ne.mp hne)
      refine ⟨d, rfl, rfl, rfl, ?_⟩
      dsimp only [execCore]
      simp only [hget a hwf.1.2 x h1, hget b hwf.2 y h2, h0, Bool.false_eq_true, ↓reduceIte]
    · cases heval
  | sdivt d a b w | sremt d a b w =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
      rw [h1, h2] at heval <;> try cases heval
    rename_i x y
    dsimp only at heval
    exact ⟨d, rfl, rfl, rfl, by
      dsimp only [execCore]; rw [hget a hwf.1.2 x h1, hget b hwf.2 y h2, heval]⟩
  | udivz d a b | sdivz d a b _ =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
      rw [h1, h2] at heval
    · cases heval
    · next y =>
      by_cases hy : y = 0
      · subst hy; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩
        dsimp only [execCore]
        simp only [hget b hwf.2 0 h2, evalSdiv0]; simp
      · simp [hy] at heval
    · cases heval
    · next x y =>
      by_cases hy : y = 0
      · subst hy; cases heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩
        dsimp only [execCore]
        simp only [hget b hwf.2 0 h2, evalSdiv0]; simp
      · have h0 : (y == 0) = false := beq_false_of_ne hy
        simp at heval; subst v
        refine ⟨d, rfl, rfl, rfl, ?_⟩
        dsimp only [execCore]
        simp only [hget a hwf.1.2 x h1, hget b hwf.2 y h2, h0, Bool.false_eq_true, ↓reduceIte]
  | select d cond a b =>
    dsimp only [CoreOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.evalConst] at heval
    by_cases hab : a = b
    · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at heval
      refine ⟨d, rfl, rfl, rfl, ?_⟩
      dsimp only [execCore]; rw [hget a hwf.1.2 v heval]
      by_cases hc : (AVM.frameGet s.frame cond != 0) = true <;> simp [hc]
    · have hb : (a == b) = false := beq_false_of_ne hab
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval
      cases hc : vc.getD cond.toNat none with
      | none => rw [hc] at heval; cases heval
      | some cv =>
        rw [hc] at heval; dsimp only at heval
        refine ⟨d, rfl, rfl, rfl, ?_⟩
        dsimp only [execCore]
        simp only [hget cond hwf.1.1.2 cv hc]
        by_cases hne : (cv != 0) = true
        · simp only [hne, ↓reduceIte] at heval ⊢; rw [hget a hwf.1.2 v heval]
        · have hf : (cv != 0) = false := Bool.eq_false_iff.mpr hne
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at heval ⊢; rw [hget b hwf.2 v heval]
  | _ => cases heval

private theorem optOp_evalConst_sound {fn : FnInfo}
    {vc : Array (Option UInt64)} {s : AVM.State} {o : OptOp} {v : UInt64}
    (hwf : o.wf fn = true)
    (hvc : ∀ u, u < fn.numSlots.toNat → ∀ x, vc.getD u none = some x → s.frame.getD u 0 = x)
    (heval : o.evalConst (fun sl => vc.getD sl.toNat none) = some v) :
    ∃ sd0, o.def0? = some sd0 ∧
      execOpt o s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 v } := by
  have hget : ∀ sl : Slot, sl.toNat < fn.numSlots.toNat → ∀ x,
      vc.getD sl.toNat none = some x → AVM.frameGet s.frame sl = x :=
    fun sl hsl x hx => hvc sl.toNat hsl x hx
  cases o with
  | cmp code d a b w =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [OptOp.evalConst] at heval
    by_cases hab : a = b
    · subst hab
      have hcnd : ((a == a) && decide (code.toNat < 10)) = true := by simp [hwf.2]
      simp only [hcnd, ↓reduceIte] at heval; cases heval
      exact ⟨d, rfl, by dsimp only [execOpt]; rw [evalCmp_self code w.shift _ hwf.2]⟩
    · have hcnd : ((a == b) && decide (code.toNat < 10)) = false := by
        simp [beq_false_of_ne hab]
      simp only [hcnd, Bool.false_eq_true, ↓reduceIte] at heval
      cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
        rw [h1, h2] at heval <;> try cases heval
      rename_i x y
      simp only [hwf.2, ↓reduceIte] at heval; cases heval
      exact ⟨d, rfl, by dsimp only [execOpt]; rw [hget a hwf.1.1.2 x h1, hget b hwf.1.2 y h2]⟩
  | cmpi code d a imm w =>
    dsimp only [OptOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [OptOp.evalConst] at heval
    cases h1 : vc.getD a.toNat none with
    | none => rw [h1] at heval; cases heval
    | some x =>
      rw [h1] at heval; simp only [hwf.2, ↓reduceIte] at heval; cases heval
      exact ⟨d, rfl, by dsimp only [execOpt]; rw [hget a hwf.1.2 x h1]⟩
  | muli d a imm | mulizw d a imm =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf).2
    dsimp only [OptOp.evalConst] at heval
    by_cases h0 : imm = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at heval; cases heval
      refine ⟨d, rfl, ?_⟩; dsimp only [execOpt]; rw [u64_mul_zero]; try rw [u64_zero_and]
    · have hb : (imm == 0) = false := beq_false_of_ne h0
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at heval
      exact ⟨d, rfl, by dsimp only [execOpt]; rw [eval_un1_aux ha hvc heval]⟩
  | subi d a _ | subizw d a _ | negzw d a =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp hwf).2
    exact ⟨d, rfl, by dsimp only [execOpt]; rw [eval_un1_aux ha hvc heval]⟩
  | clzw d a _ | bswapw d a _ =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1).2
    exact ⟨d, rfl, by dsimp only [execOpt]; rw [eval_un1_aux ha hvc heval]⟩
  | ctzw d a _ =>
    have ha : a.toNat < fn.numSlots.toNat :=
      of_decide_eq_true ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwf).1).1).2
    exact ⟨d, rfl, by dsimp only [execOpt]; rw [eval_un1_aux ha hvc heval]⟩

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
    have hnt : c.isTerminator = false := by cases c <;> first | rfl | cases hd0
    have hct : c.callTableInfo? = none := by cases c <;> first | rfl | cases hd0
    have hci : c.callIndInfo? = none := by cases c <;> first | rfl | cases hd0
    exact ⟨sd0, hd0, hd1, hcall, hct, hci, rfl, hnt, hex⟩
  | opt o =>
    obtain ⟨sd0, hd0, hex⟩ := optOp_evalConst_sound hwf hvc heval
    exact ⟨sd0, hd0, rfl, rfl, rfl, rfl, rfl, rfl, hex⟩
  | amode _ | fbr _ => cases heval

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
  have hget : ∀ sl : Slot, sl.toNat < fn.numSlots.toNat → ∀ x,
      vc.getD sl.toNat none = some x → AVM.frameGet s.frame sl = x :=
    fun sl hsl x hx => hvc sl.toNat hsl x hx
  cases ins with
  | core c =>
    cases c with
    | beqz a tgt | bnez a tgt =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      dsimp only [constBranchDir, CoreOp.constBranchDir] at hbr
      cases h1 : vc.getD a.toNat none with
      | none => rw [h1] at hbr; cases hbr
      | some x =>
        rw [h1] at hbr; cases hbr
        refine ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        dsimp only [execIns, execCore]; simp only [hget a hwf.1 x h1]
    | beq a b tgt | bne a b tgt | bltu a b tgt | bgeu a b tgt =>
      dsimp only [Instr.wf, CoreOp.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      dsimp only [constBranchDir, CoreOp.constBranchDir] at hbr
      by_cases hab : a = b
      · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at hbr; cases hbr
        refine ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        dsimp only [execIns, execCore]; simp
      · have hb : (a == b) = false := beq_false_of_ne hab
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr
        cases h1 : vc.getD a.toNat none <;> cases h2 : vc.getD b.toNat none <;>
          rw [h1, h2] at hbr <;> try cases hbr
        rename_i x y
        refine ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        dsimp only [execIns, execCore]; simp only [hget a hwf.1.1 x h1, hget b hwf.1.2 y h2]
    | _ => cases hbr
  | fbr f =>
    cases f with
    | jeqi a imm tgt | jnei a imm tgt | jsgt8 a tgt | jslt8 a tgt =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      dsimp only [constBranchDir, FbrOp.constBranchDir] at hbr
      cases h1 : vc.getD a.toNat none with
      | none => rw [h1] at hbr; cases hbr
      | some x =>
        rw [h1] at hbr; cases hbr
        refine ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        dsimp only [execIns, execFbr]; simp only [hget a hwf.1 x h1]
    | jtst a imm tgt | jntst a imm tgt =>
      dsimp only [Instr.wf, FbrOp.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      dsimp only [constBranchDir, FbrOp.constBranchDir] at hbr
      by_cases h0 : imm = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hbr; cases hbr
        refine ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        dsimp only [execIns, execFbr]; rw [u64_and_zero]; rfl
      · have hb : (imm == 0) = false := beq_false_of_ne h0
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbr
        cases h1 : vc.getD a.toNat none with
        | none => rw [h1] at hbr; cases hbr
        | some x =>
          rw [h1] at hbr; cases hbr
          refine ⟨tgt, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
          dsimp only [execIns, execFbr]; simp only [hget a hwf.1 x h1]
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
  match sh with
  | .movi d imm => set1 d imm
  | .un1 d a f => set1 d (f (get a))
  | .bin1 d a b f => set1 d (f (get a) (get b))
  | .bin1Trap d a b f =>
    match f (get a) (get b) with
    | none => .trap
    | some v => set1 d v
  | .select d c a b => set1 d (if get c != 0 then get a else get b)
  | .bin2 d0 d1 a b f => let (r0, r1) := f (get a) (get b); set2 d0 d1 r0 r1
  | .tern2 d0 d1 a b c f => let (r0, r1) := f (get a) (get b) (get c); set2 d0 d1 r0 r1
  | .ld1 d b bytes disp mask =>
    match AVM.memLoad s.mem bytes false (get b + disp) mask with
    | none => .trap
    | some v => set1 d v
  | .ldx d b i bytes scale disp mask =>
    match AVM.memLoad s.mem bytes false (get b + (get i <<< scale) + disp) mask with
    | none => .trap
    | some v => set1 d v
  | .st1 v b bytes disp =>
    match AVM.memStore s.mem bytes (get b + disp) (get v) with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .stx v b i bytes scale disp =>
    match AVM.memStore s.mem bytes (get b + (get i <<< scale) + disp) (get v) with
    | none => .trap
    | some m' => .next { s with pc := s.pc + 1, mem := m' }
  | .jmp tgt => .next { s with pc := tgt.toNat }
  | .br1 a p tgt => .next { s with pc := if p (get a) then tgt.toNat else s.pc + 1 }
  | .br2 a b p tgt => .next { s with pc := if p (get a) (get b) then tgt.toNat else s.pc + 1 }
  | .brMem b i p tgt =>
    match AVM.memLoad s.mem 1 false (get b + get i) 0xff with
    | none => .trap
    | some v => .next { s with pc := if p v then tgt.toNat else s.pc + 1 }
  | .incjlt i lim tgt =>
    let vi := get i + 1
    let f' := AVM.frameSet s.frame i vi
    let vlim := AVM.frameGet f' lim
    .next { s with pc := if vi < vlim then tgt.toNat else s.pc + 1, frame := f' }
  | .bcall fnIdx argBase retBase =>
    match fns[fnIdx.toNat]? with
    | none => .trap
    | some callee =>
      let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
      let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
      .next {
        pc := callee.entry.toNat
        frame := AVM.initFrame callee.numSlots.toNat args
        retCount := callee.retCount.toNat
        mem := s.mem
        stk := saved :: s.stk
      }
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
              let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
              let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
              .next {
                pc := callee.entry.toNat
                frame := AVM.initFrame callee.numSlots.toNat args
                retCount := callee.retCount.toNat
                mem := s.mem
                stk := saved :: s.stk
              }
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
          let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
          let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
          .next {
            pc := callee.entry.toNat
            frame := AVM.initFrame callee.numSlots.toNat args
            retCount := callee.retCount.toNat
            mem := s.mem
            stk := saved :: s.stk
          }
        else .trap
  | .stackAddr d off => set1 d (sp + off.toUInt64)
  | .roAddr d off => set1 d (roBase + off.toUInt64)
  | .bret resBase =>
    let res := AVM.readSlice s.frame resBase.toNat s.retCount
    match s.stk with
    | [] => .done res s.mem
    | saved :: rest =>
      .next {
        pc := saved.pc
        frame := AVM.writeSlice saved.frame saved.retBase.toNat res
        retCount := saved.retCount
        mem := s.mem
        stk := rest
      }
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
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_remapInstr (pcMap : Array Nat) (entry newEntry : Nat) (ins : Instr) :
    (remapInstr pcMap entry newEntry ins).shape =
      ins.shape.remapTgt fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0) := by
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_forEachUse (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (p : Nat → Bool) :
    forEachUse fns caller ins p = ins.shape.forEachUse fns caller p := by
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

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
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_def1? (ins : Instr) : ins.shape.def1? = instrDef1? ins := by
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_tgt? (ins : Instr) : ins.shape.tgt? = ins.tgt? := by
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

private theorem shape_isTerm (ins : Instr) : ins.shape.isTerm = ins.isTerminator := by
  cases ins with
  | core c => cases c <;> rfl
  | opt o => cases o <;> rfl
  | amode a => cases a <;> rfl
  | fbr f => cases f <;> rfl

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
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Postcondition shared by `step_remap_noncall_sim` and its per-category helpers. -/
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

private theorem step_remap_alu_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {d0 d1 argB retB resB : Slot} {k entry newEntry : Nat}
    (hs_pc : s.pc = entry + k) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hextra : checkExtraOperands fns fn ins row d0 d1 argB resB = true)
    (hsh_swf : ins.shape.slotWf fns fn = true)
    (huseL : ins.shape.forEachUse fns fn (fun u => lrow.getD u false) = true)
    (huseM : ins.shape.forEachUse fns fn (fun u => !(df.getD u false)) = true)
    (hex1 : execIns fns ins s callTables sp roBase = ins.shape.exec fns callTables sp roBase s)
    (hex2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB |>.remapTgt
        fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).exec
          fns' callTables sp roBase s'A)
    (hd0_s : instrDef0? ins = ins.shape.def0?)
    (hd1_s : instrDef1? ins = ins.shape.def1?)
    (hd0'_s : instrDef0? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def0?)
    (hd1'_s : instrDef1? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def1?)
    (hterm_eq : ins'.isTerminator = ins.shape.isTerm)
    (halu : match ins.shape with
      | .movi _ _ | .stackAddr _ _ | .roAddr _ _ | .un1 .. | .bin1 .. | .bin1Trap .. | .select ..
      | .bin2 .. | .tern2 .. => True
      | _ => False) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry := by
  have hsh_use : ∀ (a : Slot), a.toNat < fn.numSlots.toNat →
      lrow.getD a.toNat false = true → (!(df.getD a.toNat false)) = true →
      AVM.frameGet s.frame a = AVM.frameGet s'A.frame (row.getD a.toNat 0) :=
    fun a ha hl hm =>
      frame_agree_of_use hfr ha hl (by cases h : df.getD a.toNat false <;> simp [h] at hm ⊢)
  have hd01_of_2def : ∀ sd0 sd1, instrDef0? ins = some sd0 → instrDef1? ins = some sd1 →
      sd0 ≠ sd1 → d0 ≠ d1 := by
    intro sd0 sd1 h0 h1 hne
    cases ins with
    | core c =>
      cases c <;> try cases h1
      all_goals (
        cases h0
        dsimp only [checkExtraOperands, CoreOp.checkExtra] at hextra
        have hb : (sd0 == sd1) = false := beq_false_of_ne hne
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hextra
        exact bne_iff_ne.mp hextra)
    | opt _ | amode _ | fbr _ => cases h1
  cases hsh : ins.shape with
  | movi d imm =>
    rw [hsh] at hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    right
    refine ⟨AVM.frameSet s.frame d imm, AVM.frameSet s'A.frame d0 imm, s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨d, imm, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]; rw [hmem]; rfl
  | stackAddr d off =>
    rw [hsh] at hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    right
    refine ⟨AVM.frameSet s.frame d (sp + off.toUInt64),
      AVM.frameSet s'A.frame d0 (sp + off.toUInt64), s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨d, sp + off.toUInt64, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]; rw [hmem]; rfl
  | roAddr d off =>
    rw [hsh] at hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    right
    refine ⟨AVM.frameSet s.frame d (roBase + off.toUInt64),
      AVM.frameSet s'A.frame d0 (roBase + off.toUInt64), s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨d, roBase + off.toUInt64, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]; rw [hmem]; rfl
  | un1 d a f =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf.2 huseL huseM
    right
    refine ⟨AVM.frameSet s.frame d (f (AVM.frameGet s.frame a)),
      AVM.frameSet s'A.frame d0 (f (AVM.frameGet s.frame a)), s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨d, f (AVM.frameGet s.frame a), hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
      rw [← ha, hmem]; rfl
  | bin1 d a b f =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf.1.2 huseL.1 huseM.1
    have hb := hsh_use b hsh_swf.2 huseL.2 huseM.2
    right
    refine ⟨AVM.frameSet s.frame d (f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)),
      AVM.frameSet s'A.frame d0 (f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)),
      s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨d, f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b),
        hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
      rw [← ha, ← hb, hmem]; rfl
  | bin1Trap d a b f =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf.1.2 huseL.1 huseM.1
    have hb := hsh_use b hsh_swf.2 huseL.2 huseM.2
    cases hfv : f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => left; rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hfv]
    | some v =>
      right
      refine ⟨AVM.frameSet s.frame d v, AVM.frameSet s'A.frame d0 v, s.mem, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
        Or.inr (Or.inl ⟨d, v, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hfv, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        rw [← ha, ← hb, hfv, hmem]; rfl
  | select d c a b =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have hc := hsh_use c hsh_swf.1.1.2 huseL.1.1 huseM.1.1
    have ha := hsh_use a hsh_swf.1.2 huseL.1.2 huseM.1.2
    have hb := hsh_use b hsh_swf.2 huseL.2 huseM.2
    let rv := if AVM.frameGet s.frame c != 0 then AVM.frameGet s.frame a else AVM.frameGet s.frame b
    right
    refine ⟨AVM.frameSet s.frame d rv, AVM.frameSet s'A.frame d0 rv, s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨d, rv, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
      simp only [← hc, ← ha, ← hb, hmem]; rfl
  | bin2 sd0 sd1 a b f =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf.1.2 huseL.1 huseM.1
    have hb := hsh_use b hsh_swf.2 huseL.2 huseM.2
    let pair := f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
    right
    refine ⟨AVM.frameSet (AVM.frameSet s.frame sd0 pair.1) sd1 pair.2,
      AVM.frameSet (AVM.frameSet s'A.frame d0 pair.1) d1 pair.2, s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩,
      (fun h => by cases h),
      Or.inr (Or.inr ⟨sd0, sd1, pair.1, pair.2, hd0_s, hd1_s, hd0'_s, hd1'_s,
        hd01_of_2def sd0 sd1 hd0_s hd1_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
      rw [← ha, ← hb, hmem]; rfl
  | tern2 sd0 sd1 a b c f =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf.1.1.2 huseL.1.1 huseM.1.1
    have hb := hsh_use b hsh_swf.1.2 huseL.1.2 huseM.1.2
    have hc := hsh_use c hsh_swf.2 huseL.2 huseM.2
    let pair := f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)
    right
    refine ⟨AVM.frameSet (AVM.frameSet s.frame sd0 pair.1) sd1 pair.2,
      AVM.frameSet (AVM.frameSet s'A.frame d0 pair.1) d1 pair.2, s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩,
      (fun h => by cases h),
      Or.inr (Or.inr ⟨sd0, sd1, pair.1, pair.2, hd0_s, hd1_s, hd0'_s, hd1'_s,
        hd01_of_2def sd0 sd1 hd0_s hd1_s, rfl, rfl⟩)⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hs_pc, Nat.add_assoc]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
      rw [← ha, ← hb, ← hc, hmem]; rfl
  | _ => rw [hsh] at halu; exact False.elim halu

private theorem step_remap_mem_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {d0 d1 argB retB resB : Slot} {k entry newEntry : Nat}
    (hs_pc : s.pc = entry + k) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hsh_swf : ins.shape.slotWf fns fn = true)
    (huseL : ins.shape.forEachUse fns fn (fun u => lrow.getD u false) = true)
    (huseM : ins.shape.forEachUse fns fn (fun u => !(df.getD u false)) = true)
    (hex1 : execIns fns ins s callTables sp roBase = ins.shape.exec fns callTables sp roBase s)
    (hex2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB |>.remapTgt
        fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).exec
          fns' callTables sp roBase s'A)
    (hd0_s : instrDef0? ins = ins.shape.def0?)
    (hd1_s : instrDef1? ins = ins.shape.def1?)
    (hd0'_s : instrDef0? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def0?)
    (hd1'_s : instrDef1? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def1?)
    (hterm_eq : ins'.isTerminator = ins.shape.isTerm)
    (hmemOp : match ins.shape with | .ld1 .. | .ldx .. | .st1 .. | .stx .. => True | _ => False) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry := by
  have hsh_use : ∀ (a : Slot), a.toNat < fn.numSlots.toNat →
      lrow.getD a.toNat false = true → (!(df.getD a.toNat false)) = true →
      AVM.frameGet s.frame a = AVM.frameGet s'A.frame (row.getD a.toNat 0) :=
    fun a ha hl hm =>
      frame_agree_of_use hfr ha hl (by cases h : df.getD a.toNat false <;> simp [h] at hm ⊢)
  cases hsh : ins.shape with
  | ld1 d b bys disp mask =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have hb := hsh_use b hsh_swf.2 huseL huseM
    cases hld : AVM.memLoad s.mem bys false (AVM.frameGet s.frame b + disp) mask with
    | none => left; rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hld]
    | some v =>
      right
      refine ⟨AVM.frameSet s.frame d v, AVM.frameSet s'A.frame d0 v, s.mem, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩,
        (fun h => by cases h), Or.inr (Or.inl ⟨d, v, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hld, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        rw [← hmem, ← hb, hld]; rfl
  | ldx d b i bys sc disp mask =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have hb := hsh_use b hsh_swf.1.2 huseL.1 huseM.1
    have hi := hsh_use i hsh_swf.2 huseL.2 huseM.2
    cases hld : AVM.memLoad s.mem bys false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sc) + disp) mask with
    | none => left; rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hld]
    | some v =>
      right
      refine ⟨AVM.frameSet s.frame d v, AVM.frameSet s'A.frame d0 v, s.mem, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩,
        (fun h => by cases h), Or.inr (Or.inl ⟨d, v, hd0_s, hd1_s, hd0'_s, hd1'_s, rfl, rfl⟩)⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hld, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        rw [← hmem, ← hb, ← hi, hld]; rfl
  | st1 v b bys disp =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have hv := hsh_use v hsh_swf.1 huseL.1 huseM.1
    have hb := hsh_use b hsh_swf.2 huseL.2 huseM.2
    cases hst : AVM.memStore s.mem bys (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => left; rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hst]
    | some m1 =>
      right
      refine ⟨s.frame, s'A.frame, m1, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩,
        (fun h => by cases h), Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hst, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        rw [← hmem, ← hb, ← hv, hst]; rfl
  | stx v b i bys sc disp =>
    rw [hsh] at hsh_swf huseL huseM hd0_s hd1_s hd0'_s hd1'_s hterm_eq
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have hv := hsh_use v hsh_swf.1.1 huseL.1.1 huseM.1.1
    have hb := hsh_use b hsh_swf.1.2 huseL.1.2 huseM.1.2
    have hi := hsh_use i hsh_swf.2 huseL.2 huseM.2
    cases hst : AVM.memStore s.mem bys
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sc) + disp)
        (AVM.frameGet s.frame v) with
    | none => left; rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hst]
    | some m1 =>
      right
      refine ⟨s.frame, s'A.frame, m1, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩,
        (fun h => by cases h), Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hst, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        rw [← hmem, ← hb, ← hi, ← hv, hst]; rfl
  | _ => rw [hsh] at hmemOp; exact False.elim hmemOp

private theorem step_remap_br_sim {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {callTables : Array (Array UInt32)} {sp roBase : UInt64}
    {lrow : Array Bool} {row : Array Slot}
    {vc : Array (Option UInt64)} {df : Array Bool}
    {pc : Array (Option UInt64)} {pe : Array (Option Slot)}
    {pcMap : Array Nat} {s s'A : AVM.State} {ins ins' : Instr}
    {d0 d1 argB retB resB : Slot} {k n preSize entry newEntry : Nat}
    (hs_pc : s.pc = entry + k) (hmem : s.mem = s'A.mem)
    (hfr : CertFrameRel fn.numSlots.toNat fn'.numSlots.toNat lrow row vc df pc pe s.frame s'A.frame)
    (hsh_swf : ins.shape.slotWf fns fn = true)
    (huseL : ins.shape.forEachUse fns fn (fun u => lrow.getD u false) = true)
    (huseM : ins.shape.forEachUse fns fn (fun u => !(df.getD u false)) = true)
    (hfit : newEntry + preSize < 2 ^ 32)
    (htgt : ∀ tgt, ins.tgt? = some tgt →
      entry ≤ tgt.toNat ∧ tgt.toNat - entry < n ∧ pcMap.getD (tgt.toNat - entry) 0 < preSize)
    (hex1 : execIns fns ins s callTables sp roBase = ins.shape.exec fns callTables sp roBase s)
    (hex2 : execIns fns' (remapInstr pcMap entry newEntry ins') s'A callTables sp roBase =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB |>.remapTgt
        fun tgt => UInt32.ofNat (newEntry + pcMap.getD (tgt.toNat - entry) 0)).exec
          fns' callTables sp roBase s'A)
    (hd0_s : instrDef0? ins = ins.shape.def0?)
    (hd1_s : instrDef1? ins = ins.shape.def1?)
    (hd0'_s : instrDef0? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def0?)
    (hd1'_s : instrDef1? ins' =
      (ins.shape.remap (fun sl => row.getD sl.toNat 0) d0 d1 argB retB resB).def1?)
    (htgt_s : ins.tgt? = ins.shape.tgt?)
    (hterm_eq : ins'.isTerminator = ins.shape.isTerm)
    (hbrOp : match ins.shape with | .jmp _ | .br1 .. | .br2 .. | .brMem .. => True | _ => False) :
    RemapStepPost fns fns' callTables sp roBase pcMap s s'A ins ins' d0 d1 k entry newEntry := by
  have hsh_use : ∀ (a : Slot), a.toNat < fn.numSlots.toNat →
      lrow.getD a.toNat false = true → (!(df.getD a.toNat false)) = true →
      AVM.frameGet s.frame a = AVM.frameGet s'A.frame (row.getD a.toNat 0) :=
    fun a ha hl hm =>
      frame_agree_of_use hfr ha hl (by cases h : df.getD a.toNat false <;> simp [h] at hm ⊢)
  cases hsh : ins.shape with
  | jmp tgt =>
    rw [hsh] at htgt_s hd0_s hd1_s hd0'_s hd1'_s
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    right
    refine ⟨s.frame, s'A.frame, s.mem, tgt.toNat - entry, true,
      ?_, ?_, (fun h => by cases h), fun _ => ⟨tgt, htgt_s, rfl⟩,
      Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
    · rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [Nat.add_sub_cancel' hlo]
    · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
      rw [remapTgt_toNat hlo hhi hpm hfit, hmem]; rfl
  | br1 a p tgt =>
    rw [hsh] at hsh_swf huseL huseM htgt_s hterm_eq hd0_s hd1_s hd0'_s hd1'_s
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf huseL huseM
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    right
    cases hp : p (AVM.frameGet s.frame a) with
    | true =>
      refine ⟨s.frame, s'A.frame, s.mem, tgt.toNat - entry, true,
        ?_, ?_, (fun h => by cases h), fun _ => ⟨tgt, htgt_s, rfl⟩,
        Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]
        simp only [hp, ↓reduceIte, Nat.add_sub_cancel' hlo]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        simp only [← ha, hp, ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit, hmem]
    | false =>
      refine ⟨s.frame, s'A.frame, s.mem, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
        Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]
        simp only [hp, Bool.false_eq_true, ↓reduceIte, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        simp only [← ha, hp, Bool.false_eq_true, ↓reduceIte, hmem]
  | br2 a b p tgt =>
    rw [hsh] at hsh_swf huseL huseM htgt_s hterm_eq hd0_s hd1_s hd0'_s hd1'_s
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have ha := hsh_use a hsh_swf.1 huseL.1 huseM.1
    have hb := hsh_use b hsh_swf.2 huseL.2 huseM.2
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    right
    cases hp : p (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | true =>
      refine ⟨s.frame, s'A.frame, s.mem, tgt.toNat - entry, true,
        ?_, ?_, (fun h => by cases h), fun _ => ⟨tgt, htgt_s, rfl⟩,
        Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]
        simp only [hp, ↓reduceIte, Nat.add_sub_cancel' hlo]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        simp only [← ha, ← hb, hp, ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit, hmem]
    | false =>
      refine ⟨s.frame, s'A.frame, s.mem, k + 1, false,
        ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
        Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
      · rw [hex1, hsh]; dsimp only [OpShape.exec]
        simp only [hp, Bool.false_eq_true, ↓reduceIte, hs_pc, Nat.add_assoc]
      · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
        simp only [← ha, ← hb, hp, Bool.false_eq_true, ↓reduceIte, hmem]
  | brMem b i p tgt =>
    rw [hsh] at hsh_swf huseL huseM htgt_s hterm_eq hd0_s hd1_s hd0'_s hd1'_s
    dsimp only [OpShape.slotWf, OpShape.forEachUse] at hsh_swf huseL huseM
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
    have hb := hsh_use b hsh_swf.1 huseL.1 huseM.1
    have hi := hsh_use i hsh_swf.2 huseL.2 huseM.2
    obtain ⟨hlo, hhi, hpm⟩ := htgt tgt htgt_s
    cases hld :
        AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
    | none => left; rw [hex1, hsh]; dsimp only [OpShape.exec]; rw [hld]
    | some v =>
      right
      cases hp : p v with
      | true =>
        refine ⟨s.frame, s'A.frame, s.mem, tgt.toNat - entry, true,
          ?_, ?_, (fun h => by cases h), fun _ => ⟨tgt, htgt_s, rfl⟩,
          Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
        · rw [hex1, hsh]; dsimp only [OpShape.exec]
          simp only [hld, hp, ↓reduceIte, Nat.add_sub_cancel' hlo]
        · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          simp only [← hmem, ← hb, ← hi, hld, hp, ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit]
      | false =>
        refine ⟨s.frame, s'A.frame, s.mem, k + 1, false,
          ?_, ?_, fun _ => ⟨rfl, hterm_eq⟩, (fun h => by cases h),
          Or.inl ⟨rfl, rfl, hd0_s, hd1_s, hd0'_s, hd1'_s⟩⟩
        · rw [hex1, hsh]; dsimp only [OpShape.exec]
          simp only [hld, hp, Bool.false_eq_true, ↓reduceIte, hs_pc, Nat.add_assoc]
        · rw [hex2, hsh]; dsimp only [OpShape.remap, OpShape.remapTgt, OpShape.exec]
          simp only [← hmem, ← hb, ← hi, hld, hp, Bool.false_eq_true, ↓reduceIte]
  | _ => rw [hsh] at hbrOp; exact False.elim hbrOp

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
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh_swf huseL huseM
  have hsh_use : ∀ (a : Slot), a.toNat < fn.numSlots.toNat →
      lrow.getD a.toNat false = true → (!(df.getD a.toNat false)) = true →
      AVM.frameGet s.frame a = AVM.frameGet s'A.frame (row.getD a.toNat 0) :=
    fun a ha hl hm =>
      frame_agree_of_use hfr ha hl (by cases h : df.getD a.toNat false <;> simp [h] at hm ⊢)
  have hi := hsh_use i hsh_swf.1 huseL.1 huseM.1
  have hlim := hsh_use lim hsh_swf.2 huseL.2 huseM.2
  have hri_lt : (row.getD i.toNat 0).toNat < fn'.numSlots.toNat :=
    (hfr.agree i.toNat hsh_swf.1 huseL.1
      (by cases h : df.getD i.toNat false <;> simp [h] at huseM ⊢)).1
  dsimp only [checkExtraOperands, FbrOp.checkExtra] at hextra
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hextra
  let vi := AVM.frameGet s.frame i + 1
  let f1 := AVM.frameSet s.frame i vi
  let f1' := AVM.frameSet s'A.frame (row.getD i.toNat 0) vi
  have hvlim_eq : AVM.frameGet f1 lim = AVM.frameGet f1' (row.getD lim.toNat 0) := by
    rcases hextra with rfl | hne
    · rw [frameGet_frameSet_self s.frame i vi (hfr.f_len ▸ hsh_swf.1),
        frameGet_frameSet_self s'A.frame (row.getD i.toNat 0) vi (hfr.f'_len ▸ hri_lt)]
    · have hil : i ≠ lim := fun heq => hne (by rw [heq])
      rw [avm_frameGet_frameSet_ne s.frame vi hil,
        avm_frameGet_frameSet_ne s'A.frame vi hne, hlim]
  obtain ⟨hlo, hhi, hpm⟩ := htgt tgt rfl
  have hd0_i : d0 = row.getD i.toNat 0 := hd0_match
  right
  by_cases hlt : vi < AVM.frameGet f1 lim
  · refine ⟨f1, AVM.frameSet s'A.frame d0 vi, s.mem, tgt.toNat - entry, true,
      ?_, ?_, (fun h => by cases h), fun _ => ⟨tgt, rfl, rfl⟩,
      Or.inr (Or.inl ⟨i, vi, rfl, rfl,
        by dsimp [ins', remapSlots, FbrOp.remapSlots, instrDef0?, FbrOp.def0?]; rw [hd0_i],
        rfl, rfl, rfl⟩)⟩
    · dsimp only [ins, execIns, execFbr]
      simp only [vi, f1, hlt, ↓reduceIte, Nat.add_sub_cancel' hlo]
    · dsimp only [ins, ins', remapSlots, FbrOp.remapSlots, remapInstr, FbrOp.remapTgt,
        execIns, execFbr]
      simp only [← hi, hmem, hd0_i]
      have hlt' : vi < AVM.frameGet f1' (row.getD lim.toNat 0) := hvlim_eq ▸ hlt
      simp only [vi, f1', hlt', ↓reduceIte, remapTgt_toNat hlo hhi hpm hfit]
  · refine ⟨f1, AVM.frameSet s'A.frame d0 vi, s.mem, k + 1, false,
      ?_, ?_, fun _ => ⟨rfl, rfl⟩, (fun h => by cases h),
      Or.inr (Or.inl ⟨i, vi, rfl, rfl,
        by dsimp [ins', remapSlots, FbrOp.remapSlots, instrDef0?, FbrOp.def0?]; rw [hd0_i],
        rfl, rfl, rfl⟩)⟩
    · dsimp only [ins, execIns, execFbr]
      simp only [vi, f1, hlt, ↓reduceIte, hs_pc, Nat.add_assoc]
    · dsimp only [ins, ins', remapSlots, FbrOp.remapSlots, remapInstr, FbrOp.remapTgt,
        execIns, execFbr]
      simp only [← hi, hmem, hd0_i]
      have hlt' : ¬ (vi < AVM.frameGet f1' (row.getD lim.toNat 0)) := hvlim_eq ▸ hlt
      simp only [vi, f1', hlt', Bool.false_eq_true, ↓reduceIte]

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
    rw [← shape_isTerm ins', shape_remapSlots]
    cases ins.shape <;> rfl
  cases hsh : ins.shape with
  | movi _ _ | stackAddr _ _ | roAddr _ _ | un1 _ _ _ | bin1 _ _ _ _ | bin1Trap _ _ _ _
  | select _ _ _ _ | bin2 _ _ _ _ _ | tern2 _ _ _ _ _ _ =>
    exact step_remap_alu_sim hs_pc hmem hfr hextra hsh_swf huseL_sh huseM_sh
      hex1 hex2 hd0_s hd1_s hd0'_s hd1'_s hterm_eq (by rw [hsh]; trivial)
  | ld1 _ _ _ _ _ | ldx _ _ _ _ _ _ _ | st1 _ _ _ _ | stx _ _ _ _ _ _ =>
    exact step_remap_mem_sim hs_pc hmem hfr hsh_swf huseL_sh huseM_sh
      hex1 hex2 hd0_s hd1_s hd0'_s hd1'_s hterm_eq (by rw [hsh]; trivial)
  | jmp _ | br1 _ _ _ | br2 _ _ _ _ | brMem _ _ _ _ =>
    exact step_remap_br_sim hs_pc hmem hfr hsh_swf huseL_sh huseM_sh hfit htgt
      hex1 hex2 hd0_s hd1_s hd0'_s hd1'_s htgt_s hterm_eq (by rw [hsh]; trivial)
  | incjlt i lim tgt =>
    have hins : ins = .fbr (.incjlt i lim tgt) := by
      cases ins with
      | core c => cases c <;> cases hsh
      | opt o => cases o <;> cases hsh
      | amode a => cases a <;> cases hsh
      | fbr f => cases f <;> cases hsh; rfl
    subst hins
    exact step_remap_incjlt_sim hs_pc hmem hfr hwf huseL huseM hextra hd0_match hfit htgt
  | bcall _ _ _ =>
    exfalso
    cases ins with
    | core c => cases c <;> cases hsh; cases hnc
    | opt o => cases o <;> cases hsh
    | amode a => cases a <;> cases hsh
    | fbr f => cases f <;> cases hsh
  | bcallt _ _ _ _ _ _ =>
    exfalso
    cases ins with
    | core c => cases c <;> cases hsh; cases hnct
    | opt o => cases o <;> cases hsh
    | amode a => cases a <;> cases hsh
    | fbr f => cases f <;> cases hsh
  | bcalli _ _ _ _ _ =>
    exfalso
    cases ins with
    | core c => cases c <;> cases hsh; cases hnci
    | opt o => cases o <;> cases hsh
    | amode a => cases a <;> cases hsh
    | fbr f => cases f <;> cases hsh
  | bret _ =>
    exfalso
    cases ins with
    | core c => cases c <;> cases hsh; exact hnr _ rfl
    | opt o => cases o <;> cases hsh
    | amode a => cases a <;> cases hsh
    | fbr f => cases f <;> cases hsh
  | trap =>
    left; rw [hex1, hsh]; rfl

end LeanQbe.T.FastInterp.RB64
