/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.LowerLemmasOp

/-!
# Multi-Instruction Window Well-Formedness & Simulation (`RB64.LowerLemmasWin`)

Proves `<= std3` structural properties (`tryWindow_props`), well-formedness (`tryWindow_wf`),
and exact multi-step simulation (`tryWindow_sim`) for all strictly in-place `RB64.Lower` fusion
windows (`W2`, `W3`, `W4`) across `tryWindow3` and `tryWindow2`.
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
    dsimp only [RB64.Instr.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf
  · refine ⟨by decide, fun hc => step_of_codeAt_sexth hc,
      fun hlo hhi => sext64_48_and_ffff_eq hlo hhi, fun hwf => ?_⟩
    dsimp only [RB64.Instr.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf
  · refine ⟨by decide, fun hc => step_of_codeAt_sextw hc,
      fun hlo hhi => sext64_32_and_mask32_eq hlo hhi, fun hwf => ?_⟩
    dsimp only [RB64.Instr.wf] at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact hwf

private theorem u8_cmp_lit :
    (0 : UInt8).toNat < 10 ∧ (1 : UInt8).toNat < 10 ∧ (5 : UInt8).toNat < 10 ∧
    (6 : UInt8).toNat < 10 ∧ (9 : UInt8).toNat < 10 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. Structural Properties (`tryWindow_props`) -/

/-- Structural properties of any successful in-place `tryWindow` match. -/
structure WindowProps (slice : Array RB64.Instr) (targets : Array Bool) (k len : Nat)
    (fi : FastInterp.Instr) : Prop where
  len_lo : 2 ≤ len
  len_hi : len ≤ 3
  in_bounds : k + len ≤ slice.size
  no_interior : noInteriorTgt targets k len = true
  last_not_term : (slice[k + len - 1]'(by omega)).isTerminator = false
  fi_no_tgt : FastInterp.instrTgt? fi = none

private theorem windowProps_mk {slice : Array RB64.Instr} {targets : Array Bool}
    {k len : Nat} {fi : FastInterp.Instr} {lastIns : RB64.Instr}
    (hlo : 2 ≤ len) (hhi : len ≤ 3) (hin : k + len ≤ slice.size)
    (hno : noInteriorTgt targets k len = true)
    (hlast : slice[k + len - 1]'(by omega) = lastIns)
    (hnt : lastIns.isTerminator = false)
    (hntgt : FastInterp.instrTgt? fi = none) :
    WindowProps slice targets k len fi :=
  ⟨hlo, hhi, hin, hno, by rw [hlast]; exact hnt, hntgt⟩

theorem tryWindow3_props {slice : Array RB64.Instr} {targets : Array Bool}
    {k len : Nat} {kind : WindowKind} {fi : FastInterp.Instr}
    (h : tryWindow3 slice targets k = some (len, kind, fi)) :
    WindowProps slice targets k len fi := by
  unfold tryWindow3 at h; dsimp only at h
  split at h
  · next h3 =>
    split at h
    · next hno =>
      split at h
      · next _ _ _ _ _ _ _ _ _ _ _ _ _ hi2 =>
        have hl : slice[k + 3 - 1]'(by omega) = _ :=
          (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi2
        split at h
        · cases h; exact windowProps_mk (by omega) (by omega) h3 hno hl rfl rfl
        · cases h
      · cases h
    · cases h
  · cases h

theorem tryWindow2_props {slice : Array RB64.Instr} {targets : Array Bool}
    {k len : Nat} {kind : WindowKind} {fi : FastInterp.Instr}
    (h : tryWindow2 slice targets k = some (len, kind, fi)) :
    WindowProps slice targets k len fi := by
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
        · cases h; exact windowProps_mk (by omega) (by omega) h2 hno hl rfl rfl
        · cases h
      · split at h <;> try cases h
        all_goals
          rename_i hi1
          have hl : slice[k + 2 - 1]'(by omega) = _ :=
            (getElem_idx_eq (by omega) (by omega) (by omega)).trans hi1
          split at h
          · try split at h
            all_goals first
              | (cases h; exact windowProps_mk (by omega) (by omega) h2 hno hl rfl rfl)
              | cases h
          · cases h
    · cases h
  · cases h

theorem tryWindow_props {slice : Array RB64.Instr} {targets : Array Bool}
    {k len : Nat} {kind : WindowKind} {fi : FastInterp.Instr}
    (h : tryWindow slice targets k = some (len, kind, fi)) :
    WindowProps slice targets k len fi := by
  unfold tryWindow at h
  cases h3 : tryWindow3 slice targets k with
  | some r => rw [h3] at h; cases h; exact tryWindow3_props h3
  | none => rw [h3] at h; exact tryWindow2_props h

/-! ## 3. Window Well-Formedness (`tryWindow_wf`) -/

theorem tryWindow3_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fi : FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow3 slice targets k = some (len, kind, fi))
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf rFns rFn = true)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt) :
    (remap fi).wf pFns pFn = true := by
  have hc := u8_cmp_lit
  unfold tryWindow3 at h; dsimp only at h
  split at h
  · next h3 =>
    split at h
    · split at h
      · next d0 a sh1 _ _ _ _ _ _ _ _ hm0 _ _ =>
        split at h
        · cases h
          have hwf0 : (slice[k]'(by omega)).wf rFns rFn = true :=
            hwf 0 (by omega) _ (by simp [Array.getElem?_eq_getElem (by omega : k < slice.size)])
          have hsh := (matchSext?_spec hm0).1
          have ⟨hd, ha⟩ := (matchSext?_spec hm0).2.2.2 hwf0
          rw [(hremap _).1 rfl]
          dsimp only [FastInterp.Instr.wf]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        · cases h
      · cases h
    · cases h
  · cases h

theorem tryWindow2_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fi : FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow2 slice targets k = some (len, kind, fi))
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf rFns rFn = true)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt) :
    (remap fi).wf pFns pFn = true := by
  have hc := u8_cmp_lit
  have h0 : (0 : UInt8).toNat = 0 := rfl
  unfold tryWindow2 at h; dsimp only at h
  split at h
  · next h2 =>
    split at h
    · split at h
      · next d a sh _ _ _ _ _ _ hm0 _ =>
        split at h
        · cases h
          have hwf0 : (slice[k]'(by omega)).wf rFns rFn = true :=
            hwf 0 (by omega) _ (by simp [Array.getElem?_eq_getElem (by omega : k < slice.size)])
          have hsh := (matchSext?_spec hm0).1
          have ⟨hd, ha⟩ := (matchSext?_spec hm0).2.2.2 hwf0
          rw [(hremap _).1 rfl]
          dsimp only [FastInterp.Instr.wf]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        · cases h
      · split at h <;> try cases h
        · next d a b _ _ hi0 _ =>
          split at h
          · cases h
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            rw [(hremap _).1 rfl]
            dsimp only [FastInterp.Instr.wf]
            simp only [Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · next d a imm _ _ hi0 _ =>
          split at h
          · split at h <;>
              (cases h
               have hwf0 := hwf 0 (by omega) _ (by
                 simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
               dsimp only [RB64.Instr.wf] at hwf0
               simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
               rw [(hremap _).1 rfl]
               dsimp only [FastInterp.Instr.wf]
               simp only [Bool.and_eq_true, decide_eq_true_eq, h0]
               omega)
          · cases h
        · next d a b _ _ hi0 _ =>
          split at h
          · cases h
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            rw [(hremap _).1 rfl]
            dsimp only [FastInterp.Instr.wf]
            simp only [Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · next d a imm _ _ hi0 _ =>
          split at h
          · cases h
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            rw [(hremap _).1 rfl]
            dsimp only [FastInterp.Instr.wf]
            simp only [Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · next d a imm _ _ hi0 _ =>
          split at h
          · cases h
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            rw [(hremap _).1 rfl]
            dsimp only [FastInterp.Instr.wf]
            simp only [Bool.and_eq_true, decide_eq_true_eq, h0]
            omega
          · cases h
        · next d a _ _ imm hi0 _ =>
          split at h
          · next hcond =>
            cases h
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hcond
            have hlt : (0 - imm).toNat < 64 := UInt64.lt_iff_toNat_lt.mp hcond.2
            rw [(hremap _).1 rfl]
            dsimp only [FastInterp.Instr.wf]
            simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.toNat_ofNat']
            have hsz : UInt8.size = 256 := rfl
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          · cases h
        · next d a imm _ _ hi0 _ =>
          split at h
          · split at h
            · next hbw =>
              cases h
              have hwf0 := hwf 0 (by omega) _ (by
                simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
              dsimp only [RB64.Instr.wf] at hwf0
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hbw
              have hlo : 1 ≤ (ctz64 imm).toNat := UInt64.le_iff_toNat_le.mp hbw.1
              have hhi : (ctz64 imm).toNat < 64 := UInt64.lt_iff_toNat_lt.mp hbw.2
              rw [(hremap _).1 rfl]
              dsimp only [FastInterp.Instr.wf]
              simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.toNat_ofNat']
              have hsz : UInt8.size = 256 := rfl
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · cases h
          · cases h
        · next d a _ _ amt hi0 _ =>
          split at h
          · next hcond =>
            cases h
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hcond
            have hamt : amt.toNat < 64 := UInt8.lt_iff_toNat_lt.mp hcond.2
            rw [(hremap _).1 rfl]
            dsimp only [FastInterp.Instr.wf]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            omega
          · cases h
    · cases h
  · cases h

theorem tryWindow_wf {rFns : Array RB64.FnInfo} {pFns : Array FastInterp.FnInfo}
    {rFn : RB64.FnInfo} {pFn : FastInterp.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fi : FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    (h : tryWindow slice targets k = some (len, kind, fi))
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf rFns rFn = true)
    (hns : rFn.numSlots.toNat ≤ pFn.numSlots.toNat)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt) :
    (remap fi).wf pFns pFn = true := by
  unfold tryWindow at h
  cases h3 : tryWindow3 slice targets k with
  | some r => rw [h3] at h; cases h; exact tryWindow3_wf h3 hwf hns hremap
  | none => rw [h3] at h; exact tryWindow2_wf h hwf hns hremap

/-! ## 4. Multi-Step Window Simulation (`tryWindow3_sim`, `tryWindow2_sim`, `tryWindow_sim`) -/

private theorem win_post_set1 {R : RB64.Prog} {P : FastInterp.Prog}
    {ns len : Nat} {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d : Slot} {v : UInt64} {fi : FastInterp.Instr}
    (hrb : RB64.ReachIn R len s { s with pc := s.pc + len, frame := AVM.frameSet s.frame d v })
    (hc : P.code[s'.pc]? = some fi)
    (hd : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v })
    (hlr : s.frame.length = ns) (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P ns (s.pc + len) remapTgt tgtMatch s s₁ s' :=
  ⟨{ s with pc := s.pc + len, frame := AVM.frameSet s.frame d v }, hrb,
    ⟨{ s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v },
      fiReachIn_dstep hc hd, Or.inl ⟨rfl, rfl⟩,
      by simp [frameSet_length, hlr], by rw [hframe], hmem, rfl, rfl, rfl, rfl⟩⟩

private theorem win2_inplace_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {ns : Nat} {remapTgt : UInt32 → UInt32} {tgtMatch : UInt32 → Prop}
    {s s' : AVM.State} {d : Slot} {v1 v2 : UInt64} {fi : FastInterp.Instr}
    (hr0 : RB64.step R s = .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v1 })
    (hr1 : RB64.step R { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v1 } =
      .next { s with pc := s.pc + 2, frame := AVM.frameSet (AVM.frameSet s.frame d v1) d v2 })
    (hc : P.code[s'.pc]? = some fi)
    (hd : AVM.dstep P fi.sem s' =
      .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v2 })
    (hlr : s.frame.length = ns) (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R 2 s s₁ ∧
      StepPost P ns (s.pc + 2) remapTgt tgtMatch s s₁ s' := by
  have hrb : RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := AVM.frameSet s.frame d v2 } := by
    have h1 := reachIn_trans (reachIn_step hr0) (reachIn_step hr1)
    simpa [frameSet_frameSet_self] using h1
  exact win_post_set1 hrb hc hd hlr hframe hmem

theorem tryWindow3_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fi : FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow3 slice targets k = some (len, kind, fi))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hpcode : P.code[s'.pc]? = some (remap fi))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat (s.pc + len) remapTgt
        (fun tgt => ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
        s s₁ s' := by
  unfold tryWindow3 at hw; dsimp only at hw
  split at hw
  · next h3 =>
    split at hw
    · split at hw
      · next d0 a sh1 mask1 lo1 hi1 d1 d2 imm d3 d4 hm0 hi1 hi2 =>
        split at hw
        · next hcond =>
          cases hw
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨⟨⟨⟨heq1, heq2⟩, heq3⟩, heq4⟩, hlo⟩, hhi⟩ := hcond
          subst d1; subst d2; subst d3; subst d4
          have hwf0 : (slice[k]'(by omega)).wf R.fns rFn = true :=
            hwf 0 (by omega) _ (by simp [Array.getElem?_eq_getElem (by omega : k < slice.size)])
          have ⟨hd_lt0, _⟩ := (matchSext?_spec hm0).2.2.2 hwf0
          have hd_lt : d0.toNat < s.frame.length := by omega
          have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
            simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using hcode 0 (by omega)
          have hc1 : R.code[s.pc + 1]? = some (.slti d0 d0 imm) := by
            simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
              hcode 1 (by omega)
          have hc2 : R.code[s.pc + 2]? = some (.xori d0 d0 1) := by
            simpa [Array.getElem?_eq_getElem (by omega : k + 2 < slice.size), hi2] using
              hcode 2 (by omega)
          have himm : sext64 sh1 (imm &&& mask1) = imm.toInt64 :=
            (matchSext?_spec hm0).2.2.1 hlo hhi
          let v0 := (sext64 sh1 (AVM.frameGet s.frame a)).toUInt64
          let f1 := AVM.frameSet s.frame d0 v0
          let v1 : UInt64 := if sext64 sh1 (AVM.frameGet s.frame a) < imm.toInt64 then 1 else 0
          let f2 := AVM.frameSet s.frame d0 v1
          let v2 : UInt64 := if imm.toInt64 ≤ sext64 sh1 (AVM.frameGet s.frame a) then 1 else 0
          have hr0 : RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := f1 } :=
            reachIn_step ((matchSext?_spec hm0).2.1 hc0)
          have hr1 : RB64.ReachIn R 1 { s with pc := s.pc + 1, frame := f1 }
              { s with pc := s.pc + 2, frame := f2 } := by
            have hst := step_of_codeAt_slti (s := { s with pc := s.pc + 1, frame := f1 })
              (by simpa using hc1)
            refine reachIn_step ?_
            simpa [f1, f2, v0, v1, frameGet_frameSet_self _ hd_lt, frameSet_frameSet_self,
              Int64.toInt64_toUInt64, Nat.add_assoc] using hst
          have hr2 : RB64.ReachIn R 1 { s with pc := s.pc + 2, frame := f2 }
              { s with pc := s.pc + 3, frame := AVM.frameSet s.frame d0 v2 } := by
            have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 2, frame := f2 })
              (by simpa using hc2)
            refine reachIn_step ?_
            simpa [f2, v1, v2, frameGet_frameSet_self _ hd_lt, frameSet_frameSet_self,
              xor_one_ite, int64_not_lt_iff_le, Nat.add_assoc] using hst
          have hrb : RB64.ReachIn R 3 s
              { s with pc := s.pc + 3, frame := AVM.frameSet s.frame d0 v2 } :=
            reachIn_trans (reachIn_trans hr0 hr1) hr2
          rw [(hremap _).1 rfl] at hpcode
          exact win_post_set1 hrb hpcode
            (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, himm, v2,
              decide_eq_true_eq])
            hlr hframe hmem
        · cases hw
      · cases hw
    · cases hw
  · cases hw

theorem tryWindow2_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fi : FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow2 slice targets k = some (len, kind, fi))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hpcode : P.code[s'.pc]? = some (remap fi))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat (s.pc + len) remapTgt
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
          obtain ⟨⟨⟨heq1, heq2⟩, hlo⟩, hhi⟩ := hcond
          subst d1; subst d2
          have hwf0 : (slice[k]'(by omega)).wf R.fns rFn = true :=
            hwf 0 (by omega) _ (by simp [Array.getElem?_eq_getElem (by omega : k < slice.size)])
          have ⟨hd_lt0, _⟩ := (matchSext?_spec hm0).2.2.2 hwf0
          have hd_lt : d.toNat < s.frame.length := by omega
          have hc0 : R.code[s.pc]? = some (slice[k]'(by omega)) := by
            simpa [Array.getElem?_eq_getElem (by omega : k < slice.size)] using hcode 0 (by omega)
          have hc1 : R.code[s.pc + 1]? = some (.slti d d imm) := by
            simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
              hcode 1 (by omega)
          have himm : sext64 sh (imm &&& mask) = imm.toInt64 := (matchSext?_spec hm0).2.2.1 hlo hhi
          rw [(hremap _).1 rfl] at hpcode
          exact win2_inplace_sim ((matchSext?_spec hm0).2.1 hc0)
            (by
              let f1 := AVM.frameSet s.frame d (sext64 sh (AVM.frameGet s.frame a)).toUInt64
              have hst := step_of_codeAt_slti (s := { s with pc := s.pc + 1, frame := f1 })
                (by simpa using hc1)
              simpa [f1, frameGet_frameSet_self _ hd_lt, Int64.toInt64_toUInt64,
                Nat.add_assoc] using hst)
            hpcode
            (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, himm,
              decide_eq_true_eq])
            hlr hframe hmem
        · cases hw
      · split at hw <;> try cases hw
        · next d a b d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨heq1, heq2⟩ := hcond; subst d1; subst d2
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            have hd_lt : d.toNat < s.frame.length := by omega
            have hc0 : R.code[s.pc]? = some (.sltu d a b) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            rw [(hremap _).1 rfl] at hpcode
            exact win2_inplace_sim (step_of_codeAt_sltu hc0)
              (by
                let f1 := AVM.frameSet s.frame d
                  (if AVM.frameGet s.frame a < AVM.frameGet s.frame b then 1 else 0)
                have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, u64_not_lt_iff_le,
                  Nat.add_assoc] using hst)
              hpcode
              (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, decide_eq_true_eq])
              hlr hframe hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨heq1, heq2⟩ := hcond; subst d1; subst d2
            split at hw
            · next h1 =>
              cases hw
              have hwf0 := hwf 0 (by omega) _ (by
                simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
              dsimp only [RB64.Instr.wf] at hwf0
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
              have hd_lt : d.toNat < s.frame.length := by omega
              have himm : imm = 1 := beq_iff_eq.mp h1
              have hc0 : R.code[s.pc]? = some (.sltiu d a imm) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                  hcode 1 (by omega)
              rw [(hremap _).1 rfl] at hpcode
              exact win2_inplace_sim (step_of_codeAt_sltiu hc0)
                (by
                  let f1 := AVM.frameSet s.frame d (if AVM.frameGet s.frame a < imm then 1 else 0)
                  have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                    (by simpa using hc1)
                  simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, himm,
                    u64_not_lt_one_iff_ne_zero, Nat.add_assoc] using hst)
                hpcode
                (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool])
                hlr hframe hmem
            · cases hw
              have hwf0 := hwf 0 (by omega) _ (by
                simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
              dsimp only [RB64.Instr.wf] at hwf0
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
              have hd_lt : d.toNat < s.frame.length := by omega
              have hc0 : R.code[s.pc]? = some (.sltiu d a imm) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                  hcode 1 (by omega)
              rw [(hremap _).1 rfl] at hpcode
              exact win2_inplace_sim (step_of_codeAt_sltiu hc0)
                (by
                  let f1 := AVM.frameSet s.frame d (if AVM.frameGet s.frame a < imm then 1 else 0)
                  have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                    (by simpa using hc1)
                  simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, u64_not_lt_iff_le,
                    Nat.add_assoc] using hst)
                hpcode
                (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, decide_eq_true_eq])
                hlr hframe hmem
          · cases hw
        · next d a b d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨heq1, heq2⟩ := hcond; subst d1; subst d2
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            have hd_lt : d.toNat < s.frame.length := by omega
            have hc0 : R.code[s.pc]? = some (.slt d a b) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            rw [(hremap _).1 rfl] at hpcode
            exact win2_inplace_sim (step_of_codeAt_slt hc0)
              (by
                let f1 := AVM.frameSet s.frame d
                  (if (AVM.frameGet s.frame a).toInt64 < (AVM.frameGet s.frame b).toInt64
                   then 1 else 0)
                have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, int64_not_lt_iff_le,
                  Nat.add_assoc] using hst)
              hpcode
              (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, sext64_0,
                decide_eq_true_eq])
              hlr hframe hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨heq1, heq2⟩ := hcond; subst d1; subst d2
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            have hd_lt : d.toNat < s.frame.length := by omega
            have hc0 : R.code[s.pc]? = some (.slti d a imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.xori d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            rw [(hremap _).1 rfl] at hpcode
            exact win2_inplace_sim (step_of_codeAt_slti hc0)
              (by
                let f1 := AVM.frameSet s.frame d
                  (if (AVM.frameGet s.frame a).toInt64 < imm.toInt64 then 1 else 0)
                have hst := step_of_codeAt_xori (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, xor_one_ite, int64_not_lt_iff_le,
                  Nat.add_assoc] using hst)
              hpcode
              (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool, sext64_0,
                decide_eq_true_eq])
              hlr hframe hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨heq1, heq2⟩ := hcond; subst d1; subst d2
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            have hd_lt : d.toNat < s.frame.length := by omega
            have hc0 : R.code[s.pc]? = some (.xori d a imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.sltiu d d 1) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            rw [(hremap _).1 rfl] at hpcode
            exact win2_inplace_sim (step_of_codeAt_xori hc0)
              (by
                let f1 := AVM.frameSet s.frame d (AVM.frameGet s.frame a ^^^ imm)
                have hst := step_of_codeAt_sltiu (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, u64_xor_lt_one_iff_eq,
                  Nat.add_assoc] using hst)
              hpcode
              (by simp [AVM.dstep, Instr.sem, ← hframe, evalCmp, evalCmpBool])
              hlr hframe hmem
          · cases hw
        · next d a d1 d2 imm hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨heq1, heq2⟩, hneg⟩ := hcond; subst d1; subst d2
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            have hd_lt : d.toNat < s.frame.length := by omega
            have hc0 : R.code[s.pc]? = some (.clz d a) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.addi d d imm) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            rw [(hremap _).1 rfl] at hpcode
            exact win2_inplace_sim (step_of_codeAt_clz hc0)
              (by
                let f1 := AVM.frameSet s.frame d (clz64 (AVM.frameGet s.frame a))
                have hst := step_of_codeAt_addi (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, u64_add_sub_of_neg_lt_64 hneg,
                  Nat.add_assoc] using hst)
              hpcode
              (by simp [AVM.dstep, Instr.sem, ← hframe])
              hlr hframe hmem
          · cases hw
        · next d a imm d1 d2 hi0 hi1 =>
          split at hw
          · next hcond =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨⟨heq1, heq2⟩, _⟩, _⟩ := hcond; subst d1; subst d2
            split at hw
            · next hbw =>
              cases hw
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbw
              have hwf0 := hwf 0 (by omega) _ (by
                simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
              dsimp only [RB64.Instr.wf] at hwf0
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
              have hd_lt : d.toNat < s.frame.length := by omega
              have hc0 : R.code[s.pc]? = some (.ori d a imm) := by
                simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                  hcode 0 (by omega)
              have hc1 : R.code[s.pc + 1]? = some (.ctz d d) := by
                simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                  hcode 1 (by omega)
              rw [(hremap _).1 rfl] at hpcode
              exact win2_inplace_sim (step_of_codeAt_ori hc0)
                (by
                  let f1 := AVM.frameSet s.frame d (AVM.frameGet s.frame a ||| imm)
                  have hst := step_of_codeAt_ctz (s := { s with pc := s.pc + 1, frame := f1 })
                    (by simpa using hc1)
                  simpa [f1, frameGet_frameSet_self _ hd_lt, ctz64_or_pow2_eq_evalCtz hbw.2,
                    Nat.add_assoc] using hst)
                hpcode
                (by simp [AVM.dstep, Instr.sem, ← hframe])
                hlr hframe hmem
            · cases hw
          · cases hw
        · next d a d1 d2 amt hi0 hi1 =>
          split at hw
          · next hcond =>
            cases hw
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨heq1, heq2⟩, hamt⟩ := hcond; subst d1; subst d2
            have hwf0 := hwf 0 (by omega) _ (by
              simpa [hi0] using Array.getElem?_eq_getElem (by omega : k < slice.size))
            dsimp only [RB64.Instr.wf] at hwf0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
            have hd_lt : d.toNat < s.frame.length := by omega
            have hamt_lt : amt.toNat < 64 := UInt8.lt_iff_toNat_lt.mp hamt
            have hc0 : R.code[s.pc]? = some (.rev8 d a) := by
              simpa [Array.getElem?_eq_getElem (by omega : k < slice.size), hi0] using
                hcode 0 (by omega)
            have hc1 : R.code[s.pc + 1]? = some (.srli d d amt) := by
              simpa [Array.getElem?_eq_getElem (by omega : k + 1 < slice.size), hi1] using
                hcode 1 (by omega)
            rw [(hremap _).1 rfl] at hpcode
            exact win2_inplace_sim (step_of_codeAt_rev8 hc0)
              (by
                let f1 := AVM.frameSet s.frame d (bswap64 (AVM.frameGet s.frame a))
                have hst := step_of_codeAt_srli (s := { s with pc := s.pc + 1, frame := f1 })
                  (by simpa using hc1)
                simpa [f1, frameGet_frameSet_self _ hd_lt, u8_and_63_of_lt hamt_lt,
                  Nat.add_assoc] using hst)
              hpcode
              (by simp [AVM.dstep, Instr.sem, ← hframe])
              hlr hframe hmem
          · cases hw
    · cases hw
  · cases hw

theorem tryWindow_sim {R : RB64.Prog} {P : FastInterp.Prog}
    {rFn : RB64.FnInfo}
    {slice : Array RB64.Instr} {targets : Array Bool} {k len : Nat}
    {kind : WindowKind} {fi : FastInterp.Instr}
    {remap : FastInterp.Instr → FastInterp.Instr} {remapTgt : UInt32 → UInt32}
    {s s' : AVM.State}
    (hw : tryWindow slice targets k = some (len, kind, fi))
    (hcode : ∀ j, j < len → R.code[s.pc + j]? = slice[k + j]?)
    (hwf : ∀ j, j < len → ∀ ins, slice[k + j]? = some ins → ins.wf R.fns rFn = true)
    (hremap : RemapCompatOn (fun t => RB64.tgtInRange rFn t = true) remap remapTgt)
    (hpcode : P.code[s'.pc]? = some (remap fi))
    (hlr : s.frame.length = rFn.numSlots.toNat)
    (hframe : s.frame = s'.frame) (hmem : s.mem = s'.mem) :
    ∃ s₁ : AVM.State, RB64.ReachIn R len s s₁ ∧
      StepPost P rFn.numSlots.toNat (s.pc + len) remapTgt
        (fun tgt => ∃ j, j < len ∧ (slice[k + j]?.bind RB64.Instr.tgt?) = some tgt)
        s s₁ s' := by
  unfold tryWindow at hw
  cases h3 : tryWindow3 slice targets k with
  | some r =>
    rw [h3] at hw; cases hw
    exact tryWindow3_sim h3 hcode hwf hremap hpcode hlr hframe hmem
  | none =>
    rw [h3] at hw
    exact tryWindow2_sim hw hcode hwf hremap hpcode hlr hframe hmem

end LeanQbe.T.FastInterp.RB64
