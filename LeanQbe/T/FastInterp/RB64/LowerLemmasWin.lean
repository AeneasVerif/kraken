/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.LowerLemmasOp

/-!
# Multi-Instruction Window Well-Formedness & Simulation (`RB64.LowerLemmasWin`)

Proves `<= std3` structural properties (`tryWindow_props`), well-formedness (`tryWindow_wf`),
and exact multi-step simulation (`tryWindow_sim`) for all `RB64.Lower` fusion windows
(`W2`, `W2'`, `W2''`, `W3`, `W4`) across `tryWindow4`, `tryWindow3`, and `tryWindow2`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Window Arithmetic & `matchSext?` Helpers -/

private theorem xor_one_ite (p : Prop) [Decidable p] :
    ((if p then (1 : UInt64) else 0) ^^^ 1) = if ¬p then 1 else 0 := by
  by_cases h : p <;> simp [h]

private theorem int64_not_lt_iff_le (x y : Int64) : (¬ x < y) ↔ y ≤ x := by
  rw [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le]; omega

private theorem u64_not_lt_iff_le (x y : UInt64) : (¬ x < y) ↔ y ≤ x := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; omega

private theorem getElem_idx_eq {α : Type} {xs : Array α} {i j : Nat}
    (hi : i < xs.size) (hj : j < xs.size) (heq : i = j) : xs[i]'hi = xs[j]'hj := by
  subst heq; rfl

theorem matchSext?_spec {ins : RB64.Instr} {d a : Slot} {sh : UInt8} {mask : UInt64}
    {lo hi : Int64} (h : matchSext? ins = some (d, a, sh, mask, lo, hi)) :
    sh.toNat < 64 ∧
    (∀ {R : RB64.Prog} {s : AVM.State}, R.code[s.pc]? = some ins →
      RB64.step R s = .next { s with
        pc := s.pc + 1
        frame := AVM.frameSet s.frame d (sext64 sh (AVM.frameGet s.frame a)).toUInt64 }) ∧
    (∀ {imm : UInt64}, lo ≤ imm.toInt64 → imm.toInt64 ≤ hi →
      sext64 sh (imm &&& mask) = imm.toInt64) ∧
    (∀ {rFns rFn}, ins.wf rFns rFn = true →
      d.toNat < rFn.numSlots.toNat ∧ a.toNat < rFn.numSlots.toNat) := by
  cases ins <;> simp only [matchSext?] at h <;> try cases h
  · refine ⟨by decide, fun hc => step_of_codeAt_sextb hc,
      fun hlo hhi => sext64_56_and_ff_eq hlo hhi, fun hwf => ?_⟩
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf
  · refine ⟨by decide, fun hc => step_of_codeAt_sexth hc,
      fun hlo hhi => sext64_48_and_ffff_eq hlo hhi, fun hwf => ?_⟩
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf
  · refine ⟨by decide, fun hc => step_of_codeAt_sextw hc,
      fun hlo hhi => sext64_32_and_mask32_eq hlo hhi, fun hwf => ?_⟩
    simp only [RB64.Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf

private theorem u8_cmp_lit :
    (0 : UInt8).toNat < 10 ∧ (1 : UInt8).toNat < 10 ∧ (5 : UInt8).toNat < 10 ∧
    (6 : UInt8).toNat < 10 ∧ (7 : UInt8).toNat < 10 ∧ (8 : UInt8).toNat < 10 ∧
    (9 : UInt8).toNat < 10 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. Structural Properties (`tryWindow_props`) -/

/-- Structural properties of any successful `tryWindow` match. -/
structure WindowProps (slice : Array RB64.Instr) (targets : Array Bool) (k len : Nat)
    (fis : List FastInterp.Instr) : Prop where
  len_lo : 2 ≤ len
  len_hi : len ≤ 4
  in_bounds : k + len ≤ slice.size
  no_interior : noInteriorTgt targets k len = true
  fis_nonempty : 0 < fis.length
  last_not_term : (slice[k + len - 1]'(by omega)).isTerminator = false
  tgt_from_slice : ∀ fi ∈ fis, ∀ tgt, FastInterp.instrTgt? fi = some tgt →
    ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt

private theorem windowProps_single_noTgt {slice : Array RB64.Instr} {targets : Array Bool}
    {k len : Nat} {fi : FastInterp.Instr} {lastIns : RB64.Instr}
    (hlo : 2 ≤ len) (hhi : len ≤ 4) (hin : k + len ≤ slice.size)
    (hno : noInteriorTgt targets k len = true)
    (hlast : slice[k + len - 1]'(by omega) = lastIns)
    (hnt : lastIns.isTerminator = false)
    (hntgt : FastInterp.instrTgt? fi = none) :
    WindowProps slice targets k len [fi] :=
  ⟨hlo, hhi, hin, hno, Nat.zero_lt_succ _, by rw [hlast]; exact hnt, fun fi' hmem tgt ht => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
    rw [hntgt] at ht; cases ht⟩

theorem tryWindow4_props {slice : Array RB64.Instr} {targets : Array Bool} {privBase : Slot}
    {k len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : tryWindow4 slice targets privBase k = some (len, kind, fis)) :
    WindowProps slice targets k len fis := by
  unfold tryWindow4 at h; dsimp only at h
  split at h
  · next h4 =>
    split at h
    · next hno =>
      split at h
      · next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi3 =>
        have hl : slice[k + 4 - 1]'(by omega) = _ :=
          (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi3
        split at h
        · split at h
          · cases h
            exact windowProps_single_noTgt (by omega) (by omega) h4 hno hl rfl rfl
          · split at h
            · cases h
              exact windowProps_single_noTgt (by omega) (by omega) h4 hno hl rfl rfl
            · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem tryWindow3_props {slice : Array RB64.Instr} {targets : Array Bool} {privBase : Slot}
    {k len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : tryWindow3 slice targets privBase k = some (len, kind, fis)) :
    WindowProps slice targets k len fis := by
  unfold tryWindow3 at h; dsimp only at h
  split at h
  · next h3 =>
    split at h
    · next hno =>
      split at h
      · cases h
      · split at h
        · next hi1 hi2 =>
          have hl : slice[k + 3 - 1]'(by omega) = _ :=
            (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi2
          split at h
          · cases h; exact windowProps_single_noTgt (by omega) (by omega) h3 hno hl rfl rfl
          · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases hi2 : slice[k + 2]'(by omega) <;> simp only [hi2] at h <;> try cases h
              case slt d1 x y =>
                have hl : slice[k + 3 - 1]'(by omega) = .slt d1 x y :=
                  (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi2
                split at h
                · split at h
                  · cases h
                    exact windowProps_single_noTgt (by omega) (by omega) h3 hno hl rfl rfl
                  · split at h
                    · cases h
                      exact windowProps_single_noTgt (by omega) (by omega) h3 hno hl rfl rfl
                    · cases h
                · cases h
              case blt x y tgt0 =>
                have hl : slice[k + 3 - 1]'(by omega) = .blt x y tgt0 :=
                  (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi2
                split at h
                · cases h
                  refine ⟨by omega, by omega, h3, hno, Nat.zero_lt_succ _, by rw [hl]; rfl, ?_⟩
                  intro fi hmem tgt ht
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · cases ht
                  · cases ht
                    refine ⟨2, by omega, ?_⟩
                    rw [Array.getElem?_eq_getElem (by omega), hi2]; rfl
                · cases h
              case bge x y tgt0 =>
                have hl : slice[k + 3 - 1]'(by omega) = .bge x y tgt0 :=
                  (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi2
                split at h
                · cases h
                  refine ⟨by omega, by omega, h3, hno, Nat.zero_lt_succ _, by rw [hl]; rfl, ?_⟩
                  intro fi hmem tgt ht
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · cases ht
                  · cases ht
                    refine ⟨2, by omega, ?_⟩
                    rw [Array.getElem?_eq_getElem (by omega), hi2]; rfl
                · cases h
    · cases h
  · cases h

theorem tryWindow2_props {slice : Array RB64.Instr} {targets : Array Bool} {privBase : Slot}
    {k len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : tryWindow2 slice targets privBase k = some (len, kind, fis)) :
    WindowProps slice targets k len fis := by
  unfold tryWindow2 at h; dsimp only at h
  split at h
  · next h2 =>
    split at h
    · next hno =>
      split at h
      · next _ _ _ _ _ _ _ _ _ _ hi1 =>
        have hl : slice[k + 2 - 1]'(by omega) = _ :=
          (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi1
        split at h
        · cases h; exact windowProps_single_noTgt (by omega) (by omega) h2 hno hl rfl rfl
        · cases h
      · split at h <;> try cases h
        all_goals
          rename_i hi1
          have hl : slice[k + 2 - 1]'(by omega) = _ :=
            (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi1
          split at h
          · try split at h
            all_goals first
              | (cases h; exact windowProps_single_noTgt (by omega) (by omega) h2 hno hl rfl rfl)
              | cases h
          · cases h
    · cases h
  · cases h

theorem tryWindow_props {slice : Array RB64.Instr} {targets : Array Bool} {privBase : Slot}
    {k len : Nat} {kind : WindowKind} {fis : List FastInterp.Instr}
    (h : tryWindow slice targets privBase k = some (len, kind, fis)) :
    WindowProps slice targets k len fis := by
  unfold tryWindow at h
  cases h4 : tryWindow4 slice targets privBase k with
  | some r =>
    rw [h4] at h; cases h; exact tryWindow4_props h4
  | none =>
    rw [h4] at h
    cases h3 : tryWindow3 slice targets privBase k with
    | some r =>
      rw [h3] at h; cases h; exact tryWindow3_props h3
    | none =>
      rw [h3] at h; exact tryWindow2_props h

/-! ## 3. Window Well-Formedness (`tryWindow_wf`) -/

theorem tryWindow4_wf {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow4 slice targets rFn.privBase k = some (len, kind, fis))
    (hpb : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt) :
    ∀ fi ∈ fis, (remap fi).wf pFns pFn = true := by
  have hc := u8_cmp_lit
  unfold tryWindow4 at h; dsimp only at h
  split at h
  · split at h
    · split at h
      · next d a sh1 _ _ _ s b sh2 _ _ _ d1 x y d2 d3 hm0 _ _ _ =>
        have hsh := (matchSext?_spec hm0).1
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hd⟩, ha⟩, hb⟩, _⟩, _⟩ := hcond
          split at h
          · cases h
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
            omega
          · split at h
            · cases h
              intro fi hmem
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
              rw [(hremap _).1 rfl]
              simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
              omega
            · cases h
        · cases h
      · cases h
    · cases h
  · cases h

private theorem parse_w3_guard {sh1 sh2 : UInt8} {a b s : Slot} {pb : Nat}
    (h : ¬((sh1 != sh2) || !(decide (a.toNat < pb) && decide (b.toNat < pb) &&
      decide (pb ≤ s.toNat))) = true) :
    sh1 = sh2 ∧ a.toNat < pb ∧ b.toNat < pb ∧ pb ≤ s.toNat := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, Bool.and_eq_false_iff, not_or] at h
  have hsh : sh1 = sh2 := by
    cases Decidable.em (sh1 = sh2) with
    | inl he => exact he
    | inr hne => exact absurd hne h.1
  have ha : a.toNat < pb := by cases hc : decide (a.toNat < pb) <;> simp_all
  have hb : b.toNat < pb := by cases hc : decide (b.toNat < pb) <;> simp_all
  have hs : pb ≤ s.toNat := by cases hc : decide (pb ≤ s.toNat) <;> simp_all
  exact ⟨hsh, ha, hb, hs⟩

theorem tryWindow3_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow3 slice targets rFn.privBase k = some (len, kind, fis))
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf rFns rFn = true)
    (hpb : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (htgt : ∀ t, RB64.tgtInRange rFn t = true → FastInterp.tgtInRange pFn (remapTgt t) = true) :
    ∀ fi ∈ fis, (remap fi).wf pFns pFn = true := by
  have hc := u8_cmp_lit
  unfold tryWindow3 at h; dsimp only at h
  split at h
  · next h3 =>
    split at h
    · split at h
      · cases h
      · next d0 a sh1 mask1 lo1 hi1 hm0 =>
        have hsh := (matchSext?_spec hm0).1
        split at h
        · split at h
          · next hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hd0⟩, ha⟩, _⟩, _⟩ := hcond
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
            omega
          · cases h
        · split at h
          · cases h
          · next s b sh2 _ _ _ _ =>
            split at h
            · cases h
            · next hok =>
              obtain ⟨_, ha_pb, hb_pb, _⟩ := parse_w3_guard hok
              cases hi2 : slice[k + 2]'(by omega) <;> simp only [hi2] at h <;> try cases h
              case slt d1 x y =>
                split at h
                · next hc1 =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
                  have hd0 : d0.toNat < rFn.privBase.toNat := hc1.1.2
                  split at h
                  · cases h
                    intro fi hmem
                    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
                    rw [(hremap _).1 rfl]
                    simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
                    omega
                  · split at h
                    · cases h
                      intro fi hmem
                      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
                      rw [(hremap _).1 rfl]
                      simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
                      omega
                    · cases h
                · cases h
              case blt x y tgt0 =>
                split at h
                · cases h
                  have hw0 := (matchSext?_spec hm0).2.2.2
                    (hwf 0 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                  have hw2 := hwf 2 (by omega) _ (by rw [Array.getElem?_eq_getElem (by omega), hi2])
                  simp only [RB64.Instr.wf, Bool.and_eq_true] at hw2
                  intro fi hmem
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · rw [(hremap _).1 rfl]
                    simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
                    omega
                  · rw [(hremap _).2 tgt0 rfl hw2.2]
                    simp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf, Bool.and_eq_true,
                      decide_eq_true_eq, htgt tgt0 hw2.2, and_true]
                    omega
                · cases h
              case bge x y tgt0 =>
                split at h
                · cases h
                  have hw0 := (matchSext?_spec hm0).2.2.2
                    (hwf 0 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                  have hw2 := hwf 2 (by omega) _ (by rw [Array.getElem?_eq_getElem (by omega), hi2])
                  simp only [RB64.Instr.wf, Bool.and_eq_true] at hw2
                  intro fi hmem
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · rw [(hremap _).1 rfl]
                    simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
                    omega
                  · rw [(hremap _).2 tgt0 rfl hw2.2]
                    simp only [FastInterp.jmpSetTgt, FastInterp.Instr.wf, Bool.and_eq_true,
                      decide_eq_true_eq, htgt tgt0 hw2.2, and_true]
                    omega
                · cases h
    · cases h
  · cases h

theorem tryWindow2_wf {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow2 slice targets rFn.privBase k = some (len, kind, fis))
    (hpb : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt) :
    ∀ fi ∈ fis, (remap fi).wf pFns pFn = true := by
  have hc := u8_cmp_lit
  have h0 : (0 : UInt8).toNat = 0 := rfl
  unfold tryWindow2 at h; dsimp only at h
  split at h
  · split at h
    · split at h
      · next d a sh _ _ _ _ _ _ hm0 _ =>
        have hsh := (matchSext?_spec hm0).1
        split at h
        · next hcond =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          intro fi hmem
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
          rw [(hremap _).1 rfl]
          simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
          omega
        · cases h
      · split at h <;> try cases h
        · split at h
          · next hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · split at h
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            split at h <;>
              (cases h
               intro fi hmem
               simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
               rw [(hremap _).1 rfl]
               simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, h0]
               omega)
          · cases h
        · split at h
          · next hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · split at h
          · next hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · split at h
          · next hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · split at h
          · next d a d1 d2 imm _ _ hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hlt : (0 - imm).toNat < 64 := UInt64.lt_iff_toNat_lt.mp hcond.2
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq, UInt8.toNat_ofNat']
            have hsz : UInt8.size = 256 := rfl
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          · cases h
        · split at h
          · next d a imm d1 d2 _ _ hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            split at h
            · next hbw =>
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
              have hlo : 1 ≤ (ctz64 imm).toNat := UInt64.le_iff_toNat_le.mp hbw.1
              have hhi : (ctz64 imm).toNat < 64 := UInt64.lt_iff_toNat_lt.mp hbw.2
              intro fi hmem
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
              rw [(hremap _).1 rfl]
              simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq,
                UInt8.toNat_ofNat']
              have hsz : UInt8.size = 256 := rfl
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · cases h
          · cases h
        · split at h
          · next d a d1 d2 amt _ _ hcond =>
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hamt : amt.toNat < 64 := UInt8.lt_iff_toNat_lt.mp hcond.2
            intro fi hmem
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; subst hmem
            rw [(hremap _).1 rfl]
            simp only [FastInterp.Instr.wf, Bool.and_eq_true, decide_eq_true_eq]
            omega
          · cases h
    · cases h
  · cases h

theorem tryWindow_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow slice targets rFn.privBase k = some (len, kind, fis))
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf rFns rFn = true)
    (hpb : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (htgt : ∀ t, RB64.tgtInRange rFn t = true → FastInterp.tgtInRange pFn (remapTgt t) = true) :
    ∀ fi ∈ fis, (remap fi).wf pFns pFn = true := by
  unfold tryWindow at h
  cases h4 : tryWindow4 slice targets rFn.privBase k with
  | some r =>
    rw [h4] at h; cases h; exact tryWindow4_wf h4 hpb hns hremap
  | none =>
    rw [h4] at h
    cases h3 : tryWindow3 slice targets rFn.privBase k with
    | some r =>
      rw [h3] at h; cases h; exact tryWindow3_wf h3 hwf hpb hns hremap htgt
    | none =>
      rw [h3] at h; exact tryWindow2_wf h hpb hns hremap

/-! ## 4. Multi-Step Window Simulation (`tryWindow4/3/2_sim`, `tryWindow_sim`) -/

private theorem win_post_set1 {R : RB64.Prog} {P : FastInterp.Prog}
    {rNs pNs bound len : Nat} {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {f1 : List UInt64} {d : Slot} {v : UInt64} {fi : FastInterp.Instr}
    (hrb : RB64.ReachIn R len s { s with pc := s.pc + len, frame := f1 })
    (hf1_len : f1.length = rNs)
    (hfa : FrameAgreeBelow bound f1 (AVM.frameSet s'.frame d v))
    (hc : P.code[s'.pc]? = some fi)
    (hd : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v })
    (hlp : s'.frame.length = pNs) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rNs pNs bound 1 (s.pc + len) remapTgt tgtMatch s s₁ s' :=
  ⟨{ s with pc := s.pc + len, frame := f1 }, hrb,
    ⟨{ s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v },
      fiReachIn_dstep hc hd, Or.inl ⟨rfl, rfl⟩,
      hf1_len, by simp [frameSet_length, hlp], hfa, hmem, rfl, rfl, rfl, rfl⟩⟩

theorem tryWindow4_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow4 slice targets rFn.privBase k = some (len, kind, fis))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf R.fns rFn = true)
    (hpb_le : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc (fis.map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow rFn.privBase.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat pFn.numSlots.toNat rFn.privBase.toNat fis.length
        (s.pc + len) remapTgt
        (fun tgt => ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
        s s₁ s' := by
  unfold tryWindow4 at hw; dsimp only at hw
  split at hw
  · next h4 =>
    split at hw
    · split at hw
      · next d a sh1 _ _ _ s0 b sh2 _ _ _ d1 x y d2 d3 hm0 hm1 hi2 hi3 =>
        split at hw
        · next hcond =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcond
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsh, heq1⟩, heq2⟩, heq3⟩, hd_pb⟩, ha_pb⟩, hb_pb⟩, hs0_pb⟩, hdb⟩ := hcond
          subst sh2; subst d1; subst d2; subst d3
          have hga := frameAgreeBelow_frameGet hagree ha_pb
          have hgb := frameAgreeBelow_frameGet hagree hb_pb
          have hdb_nat : d.toNat ≠ b.toNat := slot_toNat_ne_of_ne hdb
          have hds_nat : d.toNat ≠ s0.toNat := by omega
          have hd_lt : d.toNat < s.frame.length := by omega
          split at hw
          · next hxy =>
            cases hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hxy
            obtain ⟨hx, hy⟩ := hxy; subst x; subst y
            have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (slice[k + 1]'(by omega)) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size)] using
                hcode 1 (by omega)
            have hc2 : R.code[s.pc + 2]? = some (.slt d d s0) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                hcode 2 (by omega)
            have hc3 : R.code[s.pc + 3]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 3 < slice.size), hi3] using
                hcode 3 (by omega)
            have hs0_lt : s0.toNat < s.frame.length := by
              have := (matchSext?_spec hm1).2.2.2
                (hwf 1 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
              omega
            let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
            let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
            let f1 := AVM.frameSet s.frame d va
            let f2 := AVM.frameSet f1 s0 vb
            let sm1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
            let sm2 : AVM.State := { s with pc := s.pc + 2, frame := f2 }
            let res : UInt64 := evalCmp 9 sh1 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
            let f3 := AVM.frameSet f2 d (if va.toInt64 < vb.toInt64 then 1 else 0)
            let f4 := AVM.frameSet f2 d res
            let sm3 : AVM.State := { s with pc := s.pc + 3, frame := f3 }
            have hr0 : RB64.ReachIn R 1 s sm1 := reachIn_step ((matchSext?_spec hm0).2.1 hc0)
            have hr1 : RB64.ReachIn R 1 sm1 sm2 := by
              apply reachIn_step
              have hst := (matchSext?_spec hm1).2.1 (s := sm1) (by simpa [sm1] using hc1)
              simpa [sm1, sm2, f1, f2, vb, frameGet_frameSet_ne _ hdb_nat, Nat.add_assoc] using hst
            have hgd : AVM.frameGet f2 d = va := by
              rw [frameGet_frameSet_ne _ (Ne.symm hds_nat), frameGet_frameSet_self _ hd_lt]
            have hgs0 : AVM.frameGet f2 s0 = vb :=
              frameGet_frameSet_self _ (by simp [f1, frameSet_length, hs0_lt])
            have hr2 : RB64.ReachIn R 1 sm2 sm3 := by
              apply reachIn_step
              have hst := step_of_codeAt_slt (s := sm2) (by simpa [sm2] using hc2)
              simpa [sm2, sm3, f3, hgd, hgs0, Nat.add_assoc] using hst
            have hr3 : RB64.ReachIn R 1 sm3 { s with pc := s.pc + 4, frame := f4 } := by
              apply reachIn_step
              have hst := step_of_codeAt_xori (s := sm3) (by simpa [sm3] using hc3)
              have hres : ((if va.toInt64 < vb.toInt64 then (1 : UInt64) else 0) ^^^ 1) = res := by
                simp only [xor_one_ite, int64_not_lt_iff_le, res, evalCmp, evalCmpBool, va, vb,
                  Int64.toInt64_toUInt64, decide_eq_true_eq]
              have hd_lt2 : d.toNat < f2.length := by simp [f2, f1, frameSet_length, hd_lt]
              simpa [sm3, f3, f4, frameGet_frameSet_self _ hd_lt2,
                frameSet_frameSet_self, hres, Nat.add_assoc] using hst
            have hfa : FrameAgreeBelow rFn.privBase.toNat f4 (AVM.frameSet s'.frame d res) := by
              have hf2_eq : f4 = AVM.frameSet (AVM.frameSet s.frame s0 vb) d res := by
                dsimp only [f4, f2, f1]
                rw [frameSet_frameSet_comm _ hds_nat, frameSet_frameSet_self]
              rw [hf2_eq]
              exact frameAgreeBelow_frameSet_both
                (frameAgreeBelow_frameSet_ge_left hagree hs0_pb vb) d res
            exact win_post_set1 (reachIn_trans (reachIn_trans (reachIn_trans hr0 hr1) hr2) hr3)
              (by simp [f4, f2, f1, frameSet_length, hlr]) hfa
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga, ← hgb, res])
              hlp hmem
          · split at hw
            · next hxy =>
              cases hw
              simp only [Bool.and_eq_true, beq_iff_eq] at hxy
              obtain ⟨hx, hy⟩ := hxy; subst x; subst y
              have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (slice[k + 1]'(by omega)) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size)] using
                  hcode 1 (by omega)
              have hc2 : R.code[s.pc + 2]? = some (.slt d s0 d) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                  hcode 2 (by omega)
              have hc3 : R.code[s.pc + 3]? = some (.xori d d 1) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 3 < slice.size), hi3] using
                  hcode 3 (by omega)
              have hs0_lt : s0.toNat < s.frame.length := by
                have := (matchSext?_spec hm1).2.2.2
                  (hwf 1 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                omega
              let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
              let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
              let f1 := AVM.frameSet s.frame d va
              let f2 := AVM.frameSet f1 s0 vb
              let sm1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              let sm2 : AVM.State := { s with pc := s.pc + 2, frame := f2 }
              let res : UInt64 := evalCmp 7 sh1 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
              let f3 := AVM.frameSet f2 d (if vb.toInt64 < va.toInt64 then 1 else 0)
              let f4 := AVM.frameSet f2 d res
              let sm3 : AVM.State := { s with pc := s.pc + 3, frame := f3 }
              have hr0 : RB64.ReachIn R 1 s sm1 := reachIn_step ((matchSext?_spec hm0).2.1 hc0)
              have hr1 : RB64.ReachIn R 1 sm1 sm2 := by
                apply reachIn_step
                have hst := (matchSext?_spec hm1).2.1 (s := sm1) (by simpa [sm1] using hc1)
                simpa [sm1, sm2, f1, f2, vb, frameGet_frameSet_ne _ hdb_nat,
                  Nat.add_assoc] using hst
              have hgd : AVM.frameGet f2 d = va := by
                rw [frameGet_frameSet_ne _ (Ne.symm hds_nat), frameGet_frameSet_self _ hd_lt]
              have hgs0 : AVM.frameGet f2 s0 = vb :=
                frameGet_frameSet_self _ (by simp [f1, frameSet_length, hs0_lt])
              have hr2 : RB64.ReachIn R 1 sm2 sm3 := by
                apply reachIn_step
                have hst := step_of_codeAt_slt (s := sm2) (by simpa [sm2] using hc2)
                simpa [sm2, sm3, f3, hgd, hgs0, Nat.add_assoc] using hst
              have hr3 : RB64.ReachIn R 1 sm3 { s with pc := s.pc + 4, frame := f4 } := by
                apply reachIn_step
                have hst := step_of_codeAt_xori (s := sm3) (by simpa [sm3] using hc3)
                have hres :
                    ((if vb.toInt64 < va.toInt64 then (1 : UInt64) else 0) ^^^ 1) = res := by
                  simp only [xor_one_ite, int64_not_lt_iff_le, res, evalCmp, evalCmpBool, va, vb,
                    Int64.toInt64_toUInt64, decide_eq_true_eq]
                have hd_lt2 : d.toNat < f2.length := by simp [f2, f1, frameSet_length, hd_lt]
                simpa [sm3, f3, f4, frameGet_frameSet_self _ hd_lt2,
                  frameSet_frameSet_self, hres, Nat.add_assoc] using hst
              have hfa : FrameAgreeBelow rFn.privBase.toNat f4 (AVM.frameSet s'.frame d res) := by
                have hf2_eq : f4 = AVM.frameSet (AVM.frameSet s.frame s0 vb) d res := by
                  dsimp only [f4, f2, f1]
                  rw [frameSet_frameSet_comm _ hds_nat, frameSet_frameSet_self]
                rw [hf2_eq]
                exact frameAgreeBelow_frameSet_both
                  (frameAgreeBelow_frameSet_ge_left hagree hs0_pb vb) d res
              exact win_post_set1 (reachIn_trans (reachIn_trans (reachIn_trans hr0 hr1) hr2) hr3)
                (by simp [f4, f2, f1, frameSet_length, hlr]) hfa
                (fiCodeSliceAt_map_1 hremap hslice)
                (by simp [AVM.dstep, Instr.sem, ← hga, ← hgb, res])
                hlp hmem
            · cases hw
        · cases hw
      · cases hw
    · cases hw
  · cases hw

private theorem tryWindow3_sim_w2pp {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {k : Nat}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State} {d0 a s0 b : Slot} {sh1 : UInt8} {o : CmpCode} {tgt0 : UInt32}
    {cond : Bool} {i2 : RB64.Instr}
    (hk3 : k + 3 ≤ slice.size)
    (hi2_eq : slice[k + 2]'(by omega) = i2)
    (hi2_tgt : i2.tgt? = some tgt0)
    (htr : RB64.tgtInRange rFn tgt0 = true)
    (hstep0 : RB64.step R s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d0 (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64 })
    (hstep1 : ∀ f, RB64.step R { s with pc := s.pc + 1, frame := f } = .next { s with
      pc := s.pc + 2
      frame := AVM.frameSet f s0 (sext64 sh1 (AVM.frameGet f b)).toUInt64 })
    (hstep2_ok : let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
      let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
      let f2 := AVM.frameSet (AVM.frameSet s.frame d0 va) s0 vb
      RB64.step R { s with pc := s.pc + 2, frame := f2 } =
        .next { s with pc := if cond then tgt0.toNat else s.pc + 3, frame := f2 })
    (hcond : evalCmpBool o sh1 (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b) = cond)
    (hd0_pb : rFn.privBase.toNat ≤ d0.toNat) (hs0_pb : rFn.privBase.toNat ≤ s0.toNat)
    (hd0_lt : d0.toNat < s'.frame.length) (hb_pb : b.toNat < rFn.privBase.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ([.cmp o d0 a b sh1, .jnz d0 tgt0].map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat) (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow rFn.privBase.toNat s.frame s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R 3 s s₁ ∧
      StepPost P rFn.numSlots.toNat pFn.numSlots.toNat rFn.privBase.toNat 2 (s.pc + 3) remapTgt
        (fun tgt => ∃ j, j < 3 ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt) s s₁ s' := by
  let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
  let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
  let f1 := AVM.frameSet s.frame d0 va
  let f2 := AVM.frameSet f1 s0 vb
  have hd0b : d0.toNat ≠ b.toNat := by omega
  have hr0 : RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := f1 } := reachIn_step hstep0
  have hr1 : RB64.ReachIn R 1 { s with pc := s.pc + 1, frame := f1 }
      { s with pc := s.pc + 2, frame := f2 } := by
    apply reachIn_step
    simpa [f1, f2, vb, frameGet_frameSet_ne _ hd0b] using hstep1 f1
  have hr2 : RB64.ReachIn R 1 { s with pc := s.pc + 2, frame := f2 }
      { s with pc := if cond then tgt0.toNat else s.pc + 3, frame := f2 } :=
    reachIn_step hstep2_ok
  have hrb := reachIn_trans (reachIn_trans hr0 hr1) hr2
  obtain ⟨hfi0, hfi1⟩ := fiCodeSliceAt_map_2_tgt hremap hslice htr
  let cv : UInt64 := if cond then 1 else 0
  let sm' : AVM.State := { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d0 cv }
  have hfr0 : FiReachIn P 1 s' sm' := fiReachIn_dstep hfi0 (by
    simp [AVM.dstep, Instr.sem, evalCmp, hcond, cv, sm'])
  have hcv : (cv != 0) = cond := by cases cond <;> decide
  have hfr1 : FiReachIn P 1 sm'
      { sm' with pc := if cond then (remapTgt tgt0).toNat else s'.pc + 2 } := by
    apply fiReachIn_dstep (by simpa [sm'] using hfi1)
    simp [AVM.dstep, Instr.sem, FastInterp.jmpSetTgt, sm', frameGet_frameSet_self _ hd0_lt, hcv]
  have hfa : FrameAgreeBelow rFn.privBase.toNat f2 (AVM.frameSet s'.frame d0 cv) :=
    frameAgreeBelow_frameSet_ge_right
      (frameAgreeBelow_frameSet_ge_left
        (frameAgreeBelow_frameSet_ge_left hagree hd0_pb va) hs0_pb vb) hd0_pb cv
  refine ⟨{ s with pc := if cond then tgt0.toNat else s.pc + 3, frame := f2 }, hrb,
    { sm' with pc := if cond then (remapTgt tgt0).toNat else s'.pc + 2 },
    fiReachIn_trans hfr0 hfr1, ?_,
    by simp [f2, f1, frameSet_length, hlr], by simp [sm', frameSet_length, hlp],
    hfa, hmem, rfl, rfl, rfl, rfl⟩
  cases cond
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨tgt0, ⟨2, by omega, ?_⟩, rfl, rfl⟩
    rw [Array.getElem?_eq_getElem (by omega), hi2_eq]; exact hi2_tgt

private theorem tryWindow3_sim_slt {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {k : Nat}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State} {d0 a s0 b : Slot} {sh1 : UInt8} {o : CmpCode}
    (hstep0 : RB64.step R s = .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame d0 (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64 })
    (hstep1 : ∀ f, RB64.step R { s with pc := s.pc + 1, frame := f } = .next { s with
      pc := s.pc + 2
      frame := AVM.frameSet f s0 (sext64 sh1 (AVM.frameGet f b)).toUInt64 })
    (hstep2 : let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
      let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
      let f2 := AVM.frameSet (AVM.frameSet s.frame d0 va) s0 vb
      let res := evalCmp o sh1 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
      RB64.step R { s with pc := s.pc + 2, frame := f2 } =
        .next { s with pc := s.pc + 3, frame := AVM.frameSet f2 d0 res })
    (hd0b : d0.toNat ≠ b.toNat) (hd0s : d0.toNat ≠ s0.toNat)
    (ha_pb : a.toNat < rFn.privBase.toNat) (hb_pb : b.toNat < rFn.privBase.toNat)
    (hs0_pb : rFn.privBase.toNat ≤ s0.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc ([.cmp o d0 a b sh1].map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat) (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow rFn.privBase.toNat s.frame s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R 3 s s₁ ∧
      StepPost P rFn.numSlots.toNat pFn.numSlots.toNat rFn.privBase.toNat 1 (s.pc + 3) remapTgt
        (fun tgt => ∃ j, j < 3 ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt) s s₁ s' := by
  let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
  let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
  let f1 := AVM.frameSet s.frame d0 va
  let f2 := AVM.frameSet f1 s0 vb
  let res : UInt64 := evalCmp o sh1 (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
  let f3 := AVM.frameSet f2 d0 res
  have hga := frameAgreeBelow_frameGet hagree ha_pb
  have hgb := frameAgreeBelow_frameGet hagree hb_pb
  have hr0 : RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := f1 } := reachIn_step hstep0
  have hr1 : RB64.ReachIn R 1 { s with pc := s.pc + 1, frame := f1 }
      { s with pc := s.pc + 2, frame := f2 } := by
    apply reachIn_step
    simpa [f1, f2, vb, frameGet_frameSet_ne _ hd0b] using hstep1 f1
  have hr2 : RB64.ReachIn R 1 { s with pc := s.pc + 2, frame := f2 }
      { s with pc := s.pc + 3, frame := f3 } := reachIn_step hstep2
  have hfa : FrameAgreeBelow rFn.privBase.toNat f3 (AVM.frameSet s'.frame d0 res) := by
    have hf3_eq : f3 = AVM.frameSet (AVM.frameSet s.frame s0 vb) d0 res := by
      dsimp only [f3, f2, f1]
      rw [frameSet_frameSet_comm _ hd0s, frameSet_frameSet_self]
    rw [hf3_eq]
    exact frameAgreeBelow_frameSet_both (frameAgreeBelow_frameSet_ge_left hagree hs0_pb vb) d0 res
  exact win_post_set1 (reachIn_trans (reachIn_trans hr0 hr1) hr2)
    (by simp [f3, f2, f1, frameSet_length, hlr]) hfa
    (fiCodeSliceAt_map_1 hremap hslice)
    (by simp [AVM.dstep, Instr.sem, ← hga, ← hgb, res]) hlp hmem

theorem tryWindow3_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow3 slice targets rFn.privBase k = some (len, kind, fis))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf R.fns rFn = true)
    (hpb_le : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hns_le : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc (fis.map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow rFn.privBase.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat pFn.numSlots.toNat rFn.privBase.toNat fis.length
        (s.pc + len) remapTgt
        (fun tgt => ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
        s s₁ s' := by
  unfold tryWindow3 at hw; dsimp only at hw
  split at hw
  · next h3 =>
    split at hw
    · split at hw
      · cases hw
      · next d0 a sh1 mask1 lo1 hi1 hm0 =>
        split at hw
        · next d1 d2 imm d3 d4 hi1 hi2 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨⟨⟨⟨heq1, heq2⟩, heq3⟩, heq4⟩, hd0_pb⟩, ha_pb⟩, hlo⟩, hhi⟩ := hcond
            subst d1; subst d2; subst d3; subst d4
            have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.slti d0 d0 imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hc2 : R.code[s.pc + 2]? = some (.xori d0 d0 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                hcode 2 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hd0_lt : d0.toNat < s.frame.length := by omega
            have himm : sext64 sh1 (imm &&& mask1) = imm.toInt64 :=
              (matchSext?_spec hm0).2.2.1 hlo hhi
            let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
            let f1 := AVM.frameSet s.frame d0 va
            let sm1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
            let res : UInt64 := evalCmp 9 sh1 (AVM.frameGet s.frame a) (imm &&& mask1)
            let f2 := AVM.frameSet f1 d0 (if va.toInt64 < imm.toInt64 then 1 else 0)
            let sm2 : AVM.State := { s with pc := s.pc + 2, frame := f2 }
            let f3 := AVM.frameSet s.frame d0 res
            have hr0 : RB64.ReachIn R 1 s sm1 := reachIn_step ((matchSext?_spec hm0).2.1 hc0)
            have hr1 : RB64.ReachIn R 1 sm1 sm2 := by
              apply reachIn_step
              have hst := step_of_codeAt_slti (s := sm1) (by simpa [sm1] using hc1)
              simpa [sm1, sm2, f1, f2, frameGet_frameSet_self _ hd0_lt, Nat.add_assoc] using hst
            have hr2 : RB64.ReachIn R 1 sm2 { s with pc := s.pc + 3, frame := f3 } := by
              apply reachIn_step
              have hst := step_of_codeAt_xori (s := sm2) (by simpa [sm2] using hc2)
              have hgd0 : AVM.frameGet f2 d0 = if va.toInt64 < imm.toInt64 then 1 else 0 :=
                frameGet_frameSet_self _ (by simp [f1, frameSet_length, hd0_lt])
              have hres : ((if va.toInt64 < imm.toInt64 then (1 : UInt64) else 0) ^^^ 1) = res := by
                simp only [xor_one_ite, int64_not_lt_iff_le, res, evalCmp, evalCmpBool, himm, va,
                  Int64.toInt64_toUInt64, decide_eq_true_eq]
              dsimp only [sm2] at hst
              rw [hgd0, hres] at hst
              simpa [sm2, f2, f1, f3, frameSet_frameSet_self, Nat.add_assoc] using hst
            exact win_post_set1 (reachIn_trans (reachIn_trans hr0 hr1) hr2)
              (by simp [f3, frameSet_length, hlr]) (frameAgreeBelow_frameSet_both hagree d0 res)
              (fiCodeSliceAt_map_1 hremap hslice) (by simp [AVM.dstep, Instr.sem, ← hga, res])
              hlp hmem
          · cases hw
        · split at hw
          · cases hw
          · next s0 b sh2 _ _ _ hm1 =>
            split at hw
            · cases hw
            · next hok =>
              obtain ⟨hsh, ha_pb, hb_pb, hs0_pb⟩ := parse_w3_guard hok
              subst sh2
              have hga := frameAgreeBelow_frameGet hagree ha_pb
              have hgb := frameAgreeBelow_frameGet hagree hb_pb
              let va := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
              let vb := (sext64 sh1 (AVM.frameGet s.frame b)).toUInt64
              let f1 := AVM.frameSet s.frame d0 va
              let f2 := AVM.frameSet f1 s0 vb
              let sm1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              let sm2 : AVM.State := { s with pc := s.pc + 2, frame := f2 }
              cases hi2 : slice[k + 2]'(by omega) <;> simp only [hi2] at hw <;> try cases hw
              case slt d1 x y =>
                split at hw
                · next hc1' =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc1'
                  obtain ⟨⟨heq1, hd0_pb⟩, hd0b⟩ := hc1'
                  subst d1
                  have hd0b_nat : d0.toNat ≠ b.toNat := slot_toNat_ne_of_ne hd0b
                  have hd0s_nat : d0.toNat ≠ s0.toNat := by omega
                  have hd0_lt : d0.toNat < s.frame.length := by omega
                  split at hw
                  · next hxy =>
                    cases hw
                    simp only [Bool.and_eq_true, beq_iff_eq] at hxy
                    obtain ⟨hx, hy⟩ := hxy; subst x; subst y
                    have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
                      simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using
                        hcode 0 (by omega)
                    have hc1 : R.code[s.pc + 1]? = some (slice[k + 1]'(by omega)) := by
                      simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size)] using
                        hcode 1 (by omega)
                    have hc2 : R.code[s.pc + 2]? = some (.slt d0 d0 s0) := by
                      simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                        hcode 2 (by omega)
                    have hs0_lt : s0.toNat < s.frame.length := by
                      have := (matchSext?_spec hm1).2.2.2
                        (hwf 1 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                      omega
                    have hgd0 : AVM.frameGet f2 d0 = va := by
                      rw [frameGet_frameSet_ne _ (Ne.symm hd0s_nat),
                        frameGet_frameSet_self _ hd0_lt]
                    have hgs0 : AVM.frameGet f2 s0 = vb :=
                      frameGet_frameSet_self _ (by simp [f1, frameSet_length, hs0_lt])
                    exact tryWindow3_sim_slt (slice := slice) (k := k) (o := 6)
                      ((matchSext?_spec hm0).2.1 hc0)
                      (fun f => (matchSext?_spec hm1).2.1
                        (s := { s with pc := s.pc + 1, frame := f }) (by simpa using hc1))
                      (by
                        have hst := step_of_codeAt_slt (s := sm2) (by simpa [sm2] using hc2)
                        simpa [sm2, hgd0, hgs0, evalCmp, evalCmpBool, va, vb,
                          Int64.toInt64_toUInt64, decide_eq_true_eq, Nat.add_assoc] using hst)
                      hd0b_nat hd0s_nat ha_pb hb_pb hs0_pb hremap hslice hlr hlp hagree hmem
                  · split at hw
                    · next hxy =>
                      cases hw
                      simp only [Bool.and_eq_true, beq_iff_eq] at hxy
                      obtain ⟨hx, hy⟩ := hxy; subst x; subst y
                      have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
                        simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using
                          hcode 0 (by omega)
                      have hc1 : R.code[s.pc + 1]? = some (slice[k + 1]'(by omega)) := by
                        simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size)] using
                          hcode 1 (by omega)
                      have hc2 : R.code[s.pc + 2]? = some (.slt d0 s0 d0) := by
                        simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                          hcode 2 (by omega)
                      have hs0_lt : s0.toNat < s.frame.length := by
                        have := (matchSext?_spec hm1).2.2.2
                          (hwf 1 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                        omega
                      have hgd0 : AVM.frameGet f2 d0 = va := by
                        rw [frameGet_frameSet_ne _ (Ne.symm hd0s_nat),
                          frameGet_frameSet_self _ hd0_lt]
                      have hgs0 : AVM.frameGet f2 s0 = vb :=
                        frameGet_frameSet_self _ (by simp [f1, frameSet_length, hs0_lt])
                      exact tryWindow3_sim_slt (slice := slice) (k := k) (o := 8)
                        ((matchSext?_spec hm0).2.1 hc0)
                        (fun f => (matchSext?_spec hm1).2.1
                          (s := { s with pc := s.pc + 1, frame := f }) (by simpa using hc1))
                        (by
                          have hst := step_of_codeAt_slt (s := sm2) (by simpa [sm2] using hc2)
                          simpa [sm2, hgd0, hgs0, evalCmp, evalCmpBool, va, vb,
                            Int64.toInt64_toUInt64, decide_eq_true_eq, Nat.add_assoc] using hst)
                        hd0b_nat hd0s_nat ha_pb hb_pb hs0_pb hremap hslice hlr hlp hagree hmem
                    · cases hw
                · cases hw
              case blt x y tgt0 =>
                split at hw
                · next hc1' =>
                  cases hw
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc1'
                  obtain ⟨⟨⟨hd0_pb, hd0s⟩, hx⟩, hy⟩ := hc1'; subst x; subst y
                  have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
                    simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using
                      hcode 0 (by omega)
                  have hc1 : R.code[s.pc + 1]? = some (slice[k + 1]'(by omega)) := by
                    simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size)] using
                      hcode 1 (by omega)
                  have hc2 : R.code[s.pc + 2]? = some (.blt d0 s0 tgt0) := by
                    simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                      hcode 2 (by omega)
                  have hd0s_nat : d0.toNat ≠ s0.toNat := slot_toNat_ne_of_ne hd0s
                  have hd0_rlt : d0.toNat < s.frame.length := by
                    have := (matchSext?_spec hm0).2.2.2
                      (hwf 0 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                    omega
                  have hs0_lt : s0.toNat < s.frame.length := by
                    have := (matchSext?_spec hm1).2.2.2
                      (hwf 1 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                    omega
                  have hd0_plt : d0.toNat < s'.frame.length := by omega
                  have hw2 := hwf 2 (by omega) _ (by rw [Array.getElem?_eq_getElem (by omega), hi2])
                  simp only [RB64.Instr.wf, Bool.and_eq_true] at hw2
                  have hgd0 : AVM.frameGet f2 d0 = va := by
                    rw [frameGet_frameSet_ne _ (Ne.symm hd0s_nat), frameGet_frameSet_self _ hd0_rlt]
                  have hgs0 : AVM.frameGet f2 s0 = vb :=
                    frameGet_frameSet_self _ (by simp [f1, frameSet_length, hs0_lt])
                  exact tryWindow3_sim_w2pp (d0 := d0) (a := a) (s0 := s0) (b := b) (sh1 := sh1)
                    (o := 6) (tgt0 := tgt0) (cond := decide (va.toInt64 < vb.toInt64))
                    h3 hi2 rfl hw2.2
                    ((matchSext?_spec hm0).2.1 hc0)
                    (fun f => (matchSext?_spec hm1).2.1 (s := { s with pc := s.pc + 1, frame := f })
                      (by simpa using hc1))
                    (by
                      have hst := step_of_codeAt_blt (s := sm2) (by simpa [sm2] using hc2)
                      dsimp only [sm2] at hst
                      rw [hgd0, hgs0] at hst
                      simpa [Nat.add_assoc] using hst)
                    (by simp [evalCmpBool, ← hga, ← hgb, va, vb])
                    hd0_pb hs0_pb hd0_plt hb_pb hremap hslice hlr hlp hagree hmem
                · cases hw
              case bge x y tgt0 =>
                split at hw
                · next hc1' =>
                  cases hw
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc1'
                  obtain ⟨⟨⟨hd0_pb, hd0s⟩, hx⟩, hy⟩ := hc1'; subst x; subst y
                  have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
                    simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using
                      hcode 0 (by omega)
                  have hc1 : R.code[s.pc + 1]? = some (slice[k + 1]'(by omega)) := by
                    simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size)] using
                      hcode 1 (by omega)
                  have hc2 : R.code[s.pc + 2]? = some (.bge d0 s0 tgt0) := by
                    simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
                      hcode 2 (by omega)
                  have hd0s_nat : d0.toNat ≠ s0.toNat := slot_toNat_ne_of_ne hd0s
                  have hd0_rlt : d0.toNat < s.frame.length := by
                    have := (matchSext?_spec hm0).2.2.2
                      (hwf 0 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                    omega
                  have hs0_lt : s0.toNat < s.frame.length := by
                    have := (matchSext?_spec hm1).2.2.2
                      (hwf 1 (by omega) _ (Array.getElem?_eq_getElem (by omega)))
                    omega
                  have hd0_plt : d0.toNat < s'.frame.length := by omega
                  have hw2 := hwf 2 (by omega) _ (by rw [Array.getElem?_eq_getElem (by omega), hi2])
                  simp only [RB64.Instr.wf, Bool.and_eq_true] at hw2
                  have hgd0 : AVM.frameGet f2 d0 = va := by
                    rw [frameGet_frameSet_ne _ (Ne.symm hd0s_nat), frameGet_frameSet_self _ hd0_rlt]
                  have hgs0 : AVM.frameGet f2 s0 = vb :=
                    frameGet_frameSet_self _ (by simp [f1, frameSet_length, hs0_lt])
                  exact tryWindow3_sim_w2pp (d0 := d0) (a := a) (s0 := s0) (b := b) (sh1 := sh1)
                    (o := 9) (tgt0 := tgt0) (cond := decide (va.toInt64 ≥ vb.toInt64))
                    h3 hi2 rfl hw2.2
                    ((matchSext?_spec hm0).2.1 hc0)
                    (fun f => (matchSext?_spec hm1).2.1 (s := { s with pc := s.pc + 1, frame := f })
                      (by simpa using hc1))
                    (by
                      have hst := step_of_codeAt_bge (s := sm2) (by simpa [sm2] using hc2)
                      dsimp only [sm2] at hst
                      rw [hgd0, hgs0] at hst
                      simpa [Nat.add_assoc] using hst)
                    (by simp [evalCmpBool, ← hga, ← hgb, va, vb, ge_iff_le])
                    hd0_pb hs0_pb hd0_plt hb_pb hremap hslice hlr hlp hagree hmem
                · cases hw
    · cases hw
  · cases hw

private theorem win2_inplace_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rNs pNs bound : Nat} {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d : Slot} {v1 v2 : UInt64} {fi : FastInterp.Instr}
    (hr0 : RB64.step R s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v1 })
    (hr1 : RB64.step R { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v1 } =
      .next { s with pc := s.pc + 2, frame := AVM.frameSet (AVM.frameSet s.frame d v1) d v2 })
    (hc : P.code[s'.pc]? = some fi)
    (hd : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v2 })
    (hlr : s.frame.length = rNs) (hlp : s'.frame.length = pNs)
    (hagree : FrameAgreeBelow bound s.frame s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R 2 s s₁ ∧
      StepPost P rNs pNs bound 1 (s.pc + 2) remapTgt tgtMatch s s₁ s' := by
  have hrb : RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := AVM.frameSet s.frame d v2 } := by
    have h1 := reachIn_trans (reachIn_step hr0) (reachIn_step hr1)
    simpa [frameSet_frameSet_self] using h1
  exact win_post_set1 hrb (by simp [frameSet_length, hlr])
    (frameAgreeBelow_frameSet_both hagree d v2) hc hd hlp hmem

theorem tryWindow2_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow2 slice targets rFn.privBase k = some (len, kind, fis))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hpb_le : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc (fis.map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow rFn.privBase.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat pFn.numSlots.toNat rFn.privBase.toNat fis.length
        (s.pc + len) remapTgt
        (fun tgt => ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
        s s₁ s' := by
  unfold tryWindow2 at hw; dsimp only at hw
  split at hw
  · next h2 =>
    split at hw
    · split at hw
      · next d a sh mask lo hi d1 d2 imm hm0 hi1 =>
        split at hw
        · next hcond =>
          cases hw
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩, hlo⟩, hhi⟩ := hcond
          subst d1; subst d2
          have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
            simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using hcode 0 (by omega)
          have hc1 : R.code[s.pc + 1]? = some (.slti d d imm) := by
            simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
              hcode 1 (by omega)
          have hga := frameAgreeBelow_frameGet hagree ha_pb
          have hd_lt : d.toNat < s.frame.length := by omega
          have himm : sext64 sh (imm &&& mask) = imm.toInt64 := (matchSext?_spec hm0).2.2.1 hlo hhi
          exact win2_inplace_sim ((matchSext?_spec hm0).2.1 hc0)
            (by
              let f1 := AVM.frameSet s.frame d (sext64 sh (AVM.frameGet s.frame a)).toUInt64
              have hst := step_of_codeAt_slti (s := { s with pc := s.pc + 1, frame := f1 })
                (by simpa using hc1)
              simpa [f1, frameGet_frameSet_self _ hd_lt, Int64.toInt64_toUInt64,
                Nat.add_assoc] using hst)
            (fiCodeSliceAt_map_1 hremap hslice)
            (by simp [AVM.dstep, Instr.sem, ← hga, evalCmp, evalCmpBool, himm, decide_eq_true_eq])
            hlr hlp hagree hmem
        · cases hw
      · split at hw <;> try cases hw
        · next d a b d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩, hb_pb⟩ := hcond
            subst d1; subst d2
            have hc0 : R.code[s.pc]? = some (.sltu d a b) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hgb := frameAgreeBelow_frameGet hagree hb_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            exact win2_inplace_sim (step_of_codeAt_sltu hc0)
              (by
                let f1 := AVM.frameSet s.frame d
                  (if AVM.frameGet s.frame a < AVM.frameGet s.frame b then 1 else 0)
                have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, u64_not_lt_iff_le,
                  Nat.add_assoc] using hst)
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga, ← hgb, evalCmp, evalCmpBool,
                decide_eq_true_eq])
              hlr hlp hagree hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩ := hcond
            subst d1; subst d2
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            split at hw
            · next h1 =>
              cases hw
              have himm : imm = 1 := beq_iff_eq.mp h1
              have hc0 : R.code[s.pc]? = some (.sltiu d a imm) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                  hcode 1 (by omega)
              exact win2_inplace_sim (step_of_codeAt_sltiu hc0)
                (by
                  let f1 := AVM.frameSet s.frame d (if AVM.frameGet s.frame a < imm then 1 else 0)
                  have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                    (by simpa using hc1)
                  simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, himm,
                    u64_not_lt_one_iff_ne_zero, Nat.add_assoc] using hst)
                (fiCodeSliceAt_map_1 hremap hslice)
                (by simp [AVM.dstep, Instr.sem, ← hga, evalCmp, evalCmpBool])
                hlr hlp hagree hmem
            · cases hw
              have hc0 : R.code[s.pc]? = some (.sltiu d a imm) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                  hcode 1 (by omega)
              exact win2_inplace_sim (step_of_codeAt_sltiu hc0)
                (by
                  let f1 := AVM.frameSet s.frame d (if AVM.frameGet s.frame a < imm then 1 else 0)
                  have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                    (by simpa using hc1)
                  simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, u64_not_lt_iff_le,
                    Nat.add_assoc] using hst)
                (fiCodeSliceAt_map_1 hremap hslice)
                (by simp [AVM.dstep, Instr.sem, ← hga, evalCmp, evalCmpBool, decide_eq_true_eq])
                hlr hlp hagree hmem
          · cases hw
        · next d a b d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩, hb_pb⟩ := hcond
            subst d1; subst d2
            have hc0 : R.code[s.pc]? = some (.slt d a b) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hgb := frameAgreeBelow_frameGet hagree hb_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            exact win2_inplace_sim (step_of_codeAt_slt hc0)
              (by
                let f1 := AVM.frameSet s.frame d
                  (if (AVM.frameGet s.frame a).toInt64 < (AVM.frameGet s.frame b).toInt64
                   then 1 else 0)
                have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, int64_not_lt_iff_le,
                  Nat.add_assoc] using hst)
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga, ← hgb, evalCmp, evalCmpBool, sext64_0,
                decide_eq_true_eq])
              hlr hlp hagree hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩ := hcond
            subst d1; subst d2
            have hc0 : R.code[s.pc]? = some (.slti d a imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            exact win2_inplace_sim (step_of_codeAt_slti hc0)
              (by
                let f1 := AVM.frameSet s.frame d
                  (if (AVM.frameGet s.frame a).toInt64 < imm.toInt64 then 1 else 0)
                have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, int64_not_lt_iff_le,
                  Nat.add_assoc] using hst)
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga, evalCmp, evalCmpBool, sext64_0,
                decide_eq_true_eq])
              hlr hlp hagree hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩ := hcond
            subst d1; subst d2
            have hc0 : R.code[s.pc]? = some (.xori d a imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.sltiu d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            exact win2_inplace_sim (step_of_codeAt_xori hc0)
              (by
                let f1 := AVM.frameSet s.frame d (AVM.frameGet s.frame a ^^^ imm)
                have hst := step_of_codeAt_sltiu (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, u64_xor_lt_one_iff_eq,
                  Nat.add_assoc] using hst)
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga, evalCmp, evalCmpBool])
              hlr hlp hagree hmem
          · cases hw
        · next d a d1 d2 imm hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩, hneg⟩ := hcond
            subst d1; subst d2
            have hc0 : R.code[s.pc]? = some (.clz d a) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.addi d d imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            exact win2_inplace_sim (step_of_codeAt_clz hc0)
              (by
                let f1 := AVM.frameSet s.frame d (clz64 (AVM.frameGet s.frame a))
                have hst := step_of_codeAt_addi (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, u64_add_sub_of_neg_lt_64 hneg,
                  Nat.add_assoc] using hst)
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga])
              hlr hlp hagree hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩, _⟩, _⟩ := hcond
            subst d1; subst d2
            split at hw
            · next hbw =>
              cases hw
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
              have hc0 : R.code[s.pc]? = some (.ori d a imm) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (.ctz d d) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                  hcode 1 (by omega)
              have hga := frameAgreeBelow_frameGet hagree ha_pb
              have hd_lt : d.toNat < s.frame.length := by omega
              exact win2_inplace_sim (step_of_codeAt_ori hc0)
                (by
                  let f1 := AVM.frameSet s.frame d (AVM.frameGet s.frame a ||| imm)
                  have hst := step_of_codeAt_ctz (s := { s with pc := s.pc + 1, frame := f1 })
                    (by simpa using hc1)
                  simpa [f1, frameGet_frameSet_self _ hd_lt, ctz64_or_pow2_eq_evalCtz hbw.2,
                    Nat.add_assoc] using hst)
                (fiCodeSliceAt_map_1 hremap hslice)
                (by simp [AVM.dstep, Instr.sem, ← hga])
                hlr hlp hagree hmem
            · cases hw
          · cases hw
        · next d a d1 d2 amt hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨heq1, heq2⟩, hd_pb⟩, ha_pb⟩, hamt⟩ := hcond
            subst d1; subst d2
            have hamt_lt : amt.toNat < 64 := UInt8.lt_iff_toNat_lt.mp hamt
            have hc0 : R.code[s.pc]? = some (.rev8 d a) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.srli d d amt) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            have hga := frameAgreeBelow_frameGet hagree ha_pb
            have hd_lt : d.toNat < s.frame.length := by omega
            exact win2_inplace_sim (step_of_codeAt_rev8 hc0)
              (by
                let f1 := AVM.frameSet s.frame d (bswap64 (AVM.frameGet s.frame a))
                have hst := step_of_codeAt_srli (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, u8_and_63_of_lt hamt_lt,
                  Nat.add_assoc] using hst)
              (fiCodeSliceAt_map_1 hremap hslice)
              (by simp [AVM.dstep, Instr.sem, ← hga])
              hlr hlp hagree hmem
          · cases hw
    · cases hw
  · cases hw

theorem tryWindow_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fis : List FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow slice targets rFn.privBase k = some (len, kind, fis))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf R.fns rFn = true)
    (hpb_le : rFn.privBase.toNat ≤ rFn.numSlots.toNat)
    (hns_le : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hslice : FiCodeSliceAt P.code s'.pc (fis.map remap))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hlp : s'.frame.length = pFn.numSlots.toNat)
    (hagree : FrameAgreeBelow rFn.privBase.toNat s.frame s'.frame)
    (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat pFn.numSlots.toNat rFn.privBase.toNat fis.length
        (s.pc + len) remapTgt
        (fun tgt => ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
        s s₁ s' := by
  unfold tryWindow at hw
  cases h4 : tryWindow4 slice targets rFn.privBase k with
  | some r =>
    rw [h4] at hw; cases hw
    exact tryWindow4_sim h4 hcode hwf hpb_le hremap hslice hlr hlp hagree hmem
  | none =>
    rw [h4] at hw
    cases h3 : tryWindow3 slice targets rFn.privBase k with
    | some r =>
      rw [h3] at hw; cases hw
      exact tryWindow3_sim h3 hcode hwf hpb_le hns_le hremap hslice hlr hlp hagree hmem
    | none =>
      rw [h3] at hw
      exact tryWindow2_sim hw hcode hpb_le hremap hslice hlr hlp hagree hmem

end LeanQbe.T.FastInterp.RB64
