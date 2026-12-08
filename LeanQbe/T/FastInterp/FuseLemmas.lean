/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.CleanJmpCfgLemmas
public import LeanQbe.T.FastInterp.FuseChunkLemmas
public import LeanQbe.T.FastInterp.FuseAmodeLemmas

/-!
# Soundness of Superinstruction Fusion (`LeanQbe.T.FastInterp.FuseLemmas`)

Completes multi-instruction chunk simulation (`tryMatch3_sim`, `tryMatch2_sim`, `tryMatch_sim`),
proves single-fused-step simulation (`step_fused_sim`), proves `fuseCore_sound` /
`fuseCore_fn_spec`, and composes them with `cleanProgJmps_sound` / `cleanProgJmps_fn_spec` for the
post-compile soundness theorem:
```
public theorem fuse_sound {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {n : Nat} {rs : List UInt64} :
    Prog.wf P = true →
    AVM.run P n (AVM.init P fn args m) = .done rs m' →
    ∃ n', AVM.run (fuse P) n' (AVM.init (fuse P) fn args m) = .done rs m'
```
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

private theorem evalCmpBool_9_56_1 (x : UInt64) : evalCmpBool 9 56 x 1 = isSgt8 x := by
  rw [← evalCmpBool_8_56 x]
  dsimp only [evalCmpBool]
  apply decide_eq_decide.mpr
  have h0 : (sext64 56 0).toInt = 0 := by decide
  have h1 : (sext64 56 1).toInt = 1 := by decide
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, h0, h1]
  omega

/-! ## 1. 3-Instruction Peephole Dispatcher (`tryMatch3_sim`) -/

public theorem tryMatch3_sim {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k len : Nat} {ins : Instr}
    (hk : k < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hm : tryMatch3 (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k =
      some (len, ins))
    (hpm_lt : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size)
    (heq : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hpm_lt = ins)
    (hbr_next : (ctx.b hidx).bounds.getD (k + len) false = true ∧
      (ctx.b hidx).pcMap.getD (k + len) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (htgt_ok : ∀ tgt, instrTgt? ins = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  have hc'_fused := ctx.code'_get hidx hpm_lt
  rw [heq] at hc'_fused
  unfold tryMatch3 at hm
  split at hm
  · next hk3 =>
    simp only [Option.map_eq_some_iff] at hm
    rcases hm with ⟨fused, hf, hpair⟩
    cases hpair
    unfold tryMatch3Body at hf
    rw [slice_bang_eq _ (by omega : k < (ctx.b hidx).slice.size),
      slice_bang_eq _ (by omega : k + 1 < (ctx.b hidx).slice.size),
      slice_bang_eq _ (by omega : k + 2 < (ctx.b hidx).slice.size)] at hf
    cases hk0 : (ctx.b hidx).slice[k]'(by omega) <;>
      (simp only [hk0] at hf; try cases hf)
    case shlI t i amt m1 =>
      by_cases hamt : amt = 2
      · subst hamt
        cases hk1 : (ctx.b hidx).slice[k + 1]'(by omega) <;>
          (simp only [hk1] at hf; try cases hf)
        case addM p a1 a2 m2 =>
          cases hk2 : (ctx.b hidx).slice[k + 2]'(by omega) <;>
            (simp only [hk2] at hf; try cases hf)
          case ld4 d p' m =>
            by_cases hcond : (p' == p && m1 == fullMask64 && m2 == fullMask64) = true
            · simp only [hcond, ↓reduceIte] at hf
              cases hmac : matchAddComm a1 a2 t with
              | none => simp [hmac] at hf
              | some b =>
                rw [hmac] at hf
                by_cases hchk : (t != b &&
                    (t == d || deadAt (ctx.b hidx).liveIn (k + 3) t) &&
                    (p == d || deadAt (ctx.b hidx).liveIn (k + 3) p)) = true
                · simp only [hchk, ↓reduceIte] at hf
                  cases hf
                  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
                    beq_iff_eq] at hcond hchk
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
                  exact sim3_ld4x ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                    hk0 hk1 hk2 (matchAddComm_eq hmac)
                    hchk.1.1 hchk.1.2 hchk.2 hc'_fused
                · simp [Bool.eq_false_iff.mpr hchk] at hf
            · simp [Bool.eq_false_iff.mpr hcond] at hf
          case st4 v p' =>
            by_cases hcond : (p' == p && m1 == fullMask64 && m2 == fullMask64) = true
            · simp only [hcond, ↓reduceIte] at hf
              cases hmac : matchAddComm a1 a2 t with
              | none => simp [hmac] at hf
              | some b =>
                rw [hmac] at hf
                by_cases hchk : (t != b && t != v && p != v &&
                    deadAt (ctx.b hidx).liveIn (k + 3) t &&
                    deadAt (ctx.b hidx).liveIn (k + 3) p) = true
                · simp only [hchk, ↓reduceIte] at hf
                  cases hf
                  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond hchk
                  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
                  exact sim3_st4x ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                    hk0 hk1 hk2 (matchAddComm_eq hmac)
                    hchk.1.1.1.1 hchk.1.1.1.2 hchk.1.1.2
                    hchk.1.2 hchk.2 hc'_fused
                · simp [Bool.eq_false_iff.mpr hchk] at hf
            · simp [Bool.eq_false_iff.mpr hcond] at hf
      · split at hf <;> simp_all
    case addI u i imm m0 =>
      cases hk1 : (ctx.b hidx).slice[k + 1]'(by omega) <;>
        (simp only [hk1] at hf; try cases hf)
      case addM p a1 a2 m1 =>
        cases hk2 : (ctx.b hidx).slice[k + 2]'(by omega) <;>
          (simp only [hk2] at hf; try cases hf)
        case ld1 d p' m =>
          by_cases hcond : (p' == p && m0 == fullMask64 && m1 == fullMask64) = true
          · simp only [hcond, ↓reduceIte] at hf
            cases hmac : matchAddComm a1 a2 u with
            | none => simp [hmac] at hf
            | some b =>
              rw [hmac] at hf
              by_cases hchk : (u != b &&
                  (u == d || deadAt (ctx.b hidx).liveIn (k + 3) u) &&
                  (p == d || deadAt (ctx.b hidx).liveIn (k + 3) p)) = true
              · simp only [hchk, ↓reduceIte] at hf
                cases hf
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hcond hchk
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
                exact sim3_ld1x ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                  hk0 hk1 hk2 (matchAddComm_eq hmac)
                  hchk.1.1 hchk.1.2 hchk.2 hc'_fused
              · simp [Bool.eq_false_iff.mpr hchk] at hf
          · simp [Bool.eq_false_iff.mpr hcond] at hf
        case st1 v p' =>
          by_cases hcond : (p' == p && m0 == fullMask64 && m1 == fullMask64) = true
          · simp only [hcond, ↓reduceIte] at hf
            cases hmac : matchAddComm a1 a2 u with
            | none => simp [hmac] at hf
            | some b =>
              rw [hmac] at hf
              by_cases hchk : (u != b && u != v && p != v &&
                  deadAt (ctx.b hidx).liveIn (k + 3) u &&
                  deadAt (ctx.b hidx).liveIn (k + 3) p) = true
              · simp only [hchk, ↓reduceIte] at hf
                cases hf
                simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond hchk
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
                exact sim3_st1x ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                  hk0 hk1 hk2 (matchAddComm_eq hmac)
                  hchk.1.1.1.1 hchk.1.1.1.2 hchk.1.1.2
                  hchk.1.2 hchk.2 hc'_fused
              · simp [Bool.eq_false_iff.mpr hchk] at hf
          · simp [Bool.eq_false_iff.mpr hcond] at hf
      case cmp o c a b sh =>
        let br := (ctx.b hidx).slice[k + 2]'(by omega)
        have hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = br := rfl
        by_cases himm : imm = 1
        · subst himm
          simp only [beq_self_eq_true, ↓reduceIte] at hf
          cases hmbr : matchZeroBr? br with
          | none => simp [br, hmbr] at hf
          | some val =>
            rcases val with ⟨c', pos, tgt⟩
            rw [show matchZeroBr? ((ctx.b hidx).slice[k + 2]'(by omega)) = some (c', pos, tgt)
              from hmbr] at hf
            dsimp only at hf
            by_cases hcond : (i == u && m0 == fullMask64 && c' == c && c != u) = true
            · simp only [hcond, ↓reduceIte] at hf
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
              obtain ⟨⟨⟨heq_u, rfl⟩, rfl⟩, hne_ci⟩ := hcond
              subst heq_u
              cases pos
              · simp only [Bool.false_eq_true, ↓reduceIte] at hf
                by_cases h1 : (o == 5 && a == i) = true
                · simp only [h1, ↓reduceIte] at hf
                  by_cases hdb : deadBr (ctx.b hidx).liveIn (k + 3)
                      (tgt.toNat - P.fns[idx].entry.toNat) c' = true
                  · simp only [hdb, ↓reduceIte] at hf; cases hf
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    exact sim3_incjlt ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                      hk0 hk1 hk2 hmbr hne_ci (Or.inr ⟨rfl, Or.inl ⟨h1.1, h1.2, rfl⟩⟩) hdb
                      (htgt_ok tgt (by simp [instrTgt?])) hc'_fused
                  · simp [Bool.eq_false_iff.mpr hdb] at hf
                · have h1f : (o == 5 && a == i) = false := Bool.eq_false_iff.mpr h1
                  simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hf
                  by_cases h2 : (o == 3 && b == i) = true
                  · simp only [h2, ↓reduceIte] at hf
                    by_cases hdb : deadBr (ctx.b hidx).liveIn (k + 3)
                        (tgt.toNat - P.fns[idx].entry.toNat) c' = true
                    · simp only [hdb, ↓reduceIte] at hf; cases hf
                      simp only [Bool.and_eq_true, beq_iff_eq] at h2
                      exact sim3_incjlt ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk
                        hbr_next hk0 hk1 hk2 hmbr hne_ci (Or.inr ⟨rfl, Or.inr ⟨h2.1, h2.2, rfl⟩⟩)
                        hdb (htgt_ok tgt (by simp [instrTgt?])) hc'_fused
                    · simp [Bool.eq_false_iff.mpr hdb] at hf
                  · simp [Bool.eq_false_iff.mpr h2] at hf
              · simp only [↓reduceIte] at hf
                by_cases h1 : (o == 2 && a == i) = true
                · simp only [h1, ↓reduceIte] at hf
                  by_cases hdb : deadBr (ctx.b hidx).liveIn (k + 3)
                      (tgt.toNat - P.fns[idx].entry.toNat) c' = true
                  · simp only [hdb, ↓reduceIte] at hf; cases hf
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    exact sim3_incjlt ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                      hk0 hk1 hk2 hmbr hne_ci (Or.inl ⟨rfl, Or.inl ⟨h1.1, h1.2, rfl⟩⟩) hdb
                      (htgt_ok tgt (by simp [instrTgt?])) hc'_fused
                  · simp [Bool.eq_false_iff.mpr hdb] at hf
                · have h1f : (o == 2 && a == i) = false := Bool.eq_false_iff.mpr h1
                  simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hf
                  by_cases h2 : (o == 4 && b == i) = true
                  · simp only [h2, ↓reduceIte] at hf
                    by_cases hdb : deadBr (ctx.b hidx).liveIn (k + 3)
                        (tgt.toNat - P.fns[idx].entry.toNat) c' = true
                    · simp only [hdb, ↓reduceIte] at hf; cases hf
                      simp only [Bool.and_eq_true, beq_iff_eq] at h2
                      exact sim3_incjlt ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk
                        hbr_next hk0 hk1 hk2 hmbr hne_ci (Or.inl ⟨rfl, Or.inr ⟨h2.1, h2.2, rfl⟩⟩)
                        hdb (htgt_ok tgt (by simp [instrTgt?])) hc'_fused
                    · simp [Bool.eq_false_iff.mpr hdb] at hf
                  · simp [Bool.eq_false_iff.mpr h2] at hf
            · simp [Bool.eq_false_iff.mpr hcond] at hf
        · simp [himm] at hf
    case andI t a imm =>
      cases hk1 : (ctx.b hidx).slice[k + 1]'(by omega) <;>
        (simp only [hk1] at hf; try cases hf)
      case cmpI o c t' imm0 sh =>
        by_cases himm0 : imm0 = 0
        · subst himm0
          simp only [beq_self_eq_true, ↓reduceIte] at hf
          let br := (ctx.b hidx).slice[k + 2]'(by omega)
          have hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = br := rfl
          cases hmbr : matchZeroBr? br with
          | none => simp [br, hmbr] at hf
          | some val =>
            rcases val with ⟨c', pos, tgt⟩
            rw [show matchZeroBr? ((ctx.b hidx).slice[k + 2]'(by omega)) = some (c', pos, tgt)
              from hmbr] at hf
            dsimp only at hf
            by_cases hcond : (t' == t && c' == c && (o == 1 || o == 0)) = true
            · simp only [hcond, ↓reduceIte] at hf
              by_cases hdb :
                  (deadBr (ctx.b hidx).liveIn (k + 3) (tgt.toNat - P.fns[idx].entry.toNat) t &&
                  deadBr (ctx.b hidx).liveIn (k + 3) (tgt.toNat - P.fns[idx].entry.toNat) c) = true
              · simp only [hdb, ↓reduceIte] at hf
                cases hf
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond hdb
                obtain ⟨⟨rfl, rfl⟩, ho⟩ := hcond
                have htgt := htgt_ok tgt
                  (by cases pos <;> rcases ho with rfl | rfl <;> simp [instrTgt?])
                exact sim3_jtst ctx hidx hk3 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                  hk0 hk1 hk2 hmbr ho hdb.1 hdb.2 htgt
                  (by cases pos <;> rcases ho with rfl | rfl <;> simp_all)
              · simp [Bool.eq_false_iff.mpr hdb] at hf
            · simp [Bool.eq_false_iff.mpr hcond] at hf
        · simp [himm0] at hf
  · cases hm

/-! ## 2. 2-Instruction Superinstruction Simulation
  (`ld1x`, `st1x`, `ld8d`, `st8d`, `jtst`, `brc`, `brcI`) -/

private theorem sim2_ld1x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {p b i d : Slot} {m : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addM p b i fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .ld1 d p m)
    (hd_p : p = d ∨ deadAt (ctx.b hidx).liveIn (k + 2) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.ld1x d b i 0 m)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  simp only [Bool.and_eq_true] at hlive0
  have hb_eq := frameAgree_get hfa hwf0.1.2 hlive0.1
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0.2
  let vp := AVM.frameGet s'.frame b + AVM.frameGet s'.frame i
  let f1 := AVM.frameSet s.frame p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, hb_eq, hi_eq, u64_and_fullMask, vp, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_p : AVM.frameGet f1 p = vp :=
    frameGet_frameSet_self vp (by rw [hfa.f_len]; exact hwf0.1.1)
  cases hld : AVM.memLoad s'.mem 1 false (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i) m with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } = .trap := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, vp, hmem, hld]
    exact absurd hrun1 (run_step_trap htrap n1 rs m')
  | some v =>
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := AVM.frameSet f1 d v } := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, vp, hmem, hld]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' =
        .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.ld1x d b i 0 m) by rw [hs'_pc, hc'_fused]]
      dsimp only
      simp [AVM.dstep, Instr.sem, hld]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], by simp [AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx hk2, ?_⟩
    intro w hw hlive2
    by_cases hwd : w = d.toNat
    · subst hwd
      rw [frameSet_getD_eq (by simp [f1, AVM.frameSet, hfa.f_len]; exact hwf1.1) v,
        frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf1.1) v]
    · have hwp : w ≠ p.toNat := by
        rcases hd_p with rfl | hd_p
        · exact hwd
        · exact deadAt_ne hd_p hlive2
      rw [frameSet_getD_ne _ d v hwd, frameSet_getD_ne _ p vp hwp, frameSet_getD_ne _ d v hwd]
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2 (by rw [hk1]; rfl) hw hlive2
        (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwd)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
      exact hfa.agree w hw hl0

private theorem sim2_st1x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {p b i v : Slot}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addM p b i fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .st1 v p)
    (hne_pv : p ≠ v)
    (hd_p : deadAt (ctx.b hidx).liveIn (k + 2) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.st1x v b i 0)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1
  dsimp only [forEachUse] at hlive0 hlive1
  simp only [Bool.and_eq_true] at hlive0 hlive1
  have hv_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hwf1.1 hlive1.1
    (by
      rw [hk0]; dsimp only [isDefSlot]
      exact beq_false_of_ne (fun h => hne_pv (UInt16.toNat.inj h).symm))
  have hb_eq := frameAgree_get hfa hwf0.1.2 hlive0.1
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0.2
  have hv_eq := frameAgree_get hfa hwf1.1 hv_live0
  let vp := AVM.frameGet s'.frame b + AVM.frameGet s'.frame i
  let f1 := AVM.frameSet s.frame p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, hb_eq, hi_eq, u64_and_fullMask, vp, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_p : AVM.frameGet f1 p = vp :=
    frameGet_frameSet_self vp (by rw [hfa.f_len]; exact hwf0.1.1)
  have h1_v : AVM.frameGet f1 v = AVM.frameGet s'.frame v := by
    dsimp only [f1]; rw [frameGet_set_ne _ hne_pv.symm, hv_eq]
  cases hst : AVM.memStore s'.mem 1 (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i)
      (AVM.frameGet s'.frame v) with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } = .trap := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, h1_v, vp, hmem, hst]
    exact absurd hrun1 (run_step_trap htrap n1 rs m')
  | some m1 =>
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f1, mem := m1 } := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, h1_v, vp, hmem, hst]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1, mem := m1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.st1x v b i 0) by rw [hs'_pc, hc'_fused]]
      dsimp only
      simp [AVM.dstep, Instr.sem, hst]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len, ctx.liveRow_sz hidx hk2, ?_⟩
    intro w hw hlive2
    have hwp := deadAt_ne hd_p hlive2
    rw [frameSet_getD_ne _ p vp hwp]
    have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2 (by rw [hk1]; rfl) hw hlive2
      (by rw [hk1]; rfl)
    have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
      hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
    exact hfa.agree w hw hl0

private theorem sim2_ld8d {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {p b d : Slot} {disp m : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI p b disp fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .ld8 d p m)
    (hd_p : p = d ∨ deadAt (ctx.b hidx).liveIn (k + 2) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.ld8d d b disp m)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  have hb_eq := frameAgree_get hfa hwf0.2 hlive0
  let vp := AVM.frameGet s'.frame b + disp
  let f1 := AVM.frameSet s.frame p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, hb_eq, u64_and_fullMask, vp, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_p : AVM.frameGet f1 p = vp := frameGet_frameSet_self vp (by rw [hfa.f_len]; exact hwf0.1)
  cases hld : AVM.memLoad s'.mem 8 false (AVM.frameGet s'.frame b + disp) m with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } = .trap := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, vp, hmem, hld]
    exact absurd hrun1 (run_step_trap htrap n1 rs m')
  | some v =>
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := AVM.frameSet f1 d v } := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, vp, hmem, hld]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' =
        .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.ld8d d b disp m) by rw [hs'_pc, hc'_fused]]
      dsimp only
      simp [AVM.dstep, Instr.sem, hld]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], by simp [AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx hk2, ?_⟩
    intro w hw hlive2
    by_cases hwd : w = d.toNat
    · subst hwd
      rw [frameSet_getD_eq (by simp [f1, AVM.frameSet, hfa.f_len]; exact hwf1.1) v,
        frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf1.1) v]
    · have hwp : w ≠ p.toNat := by
        rcases hd_p with rfl | hd_p
        · exact hwd
        · exact deadAt_ne hd_p hlive2
      rw [frameSet_getD_ne _ d v hwd, frameSet_getD_ne _ p vp hwp, frameSet_getD_ne _ d v hwd]
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2 (by rw [hk1]; rfl) hw hlive2
        (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwd)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
      exact hfa.agree w hw hl0

private theorem sim2_st8d {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {p b v : Slot} {disp : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI p b disp fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .st8 v p)
    (hne_pv : p ≠ v)
    (hd_p : deadAt (ctx.b hidx).liveIn (k + 2) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.st8d v b disp)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1
  dsimp only [forEachUse] at hlive0 hlive1
  simp only [Bool.and_eq_true] at hlive0 hlive1
  have hv_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hwf1.1 hlive1.1
    (by
      rw [hk0]; dsimp only [isDefSlot]
      exact beq_false_of_ne (fun h => hne_pv (UInt16.toNat.inj h).symm))
  have hb_eq := frameAgree_get hfa hwf0.2 hlive0
  have hv_eq := frameAgree_get hfa hwf1.1 hv_live0
  let vp := AVM.frameGet s'.frame b + disp
  let f1 := AVM.frameSet s.frame p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, hb_eq, u64_and_fullMask, vp, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_p : AVM.frameGet f1 p = vp := frameGet_frameSet_self vp (by rw [hfa.f_len]; exact hwf0.1)
  have h1_v : AVM.frameGet f1 v = AVM.frameGet s'.frame v := by
    dsimp only [f1]; rw [frameGet_set_ne _ hne_pv.symm, hv_eq]
  cases hst : AVM.memStore s'.mem 8 (AVM.frameGet s'.frame b + disp)
      (AVM.frameGet s'.frame v) with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } = .trap := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, h1_v, vp, hmem, hst]
    exact absurd hrun1 (run_step_trap htrap n1 rs m')
  | some m1 =>
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f1, mem := m1 } := by
      simp [AVM.step, hc1, AVM.dstep, Instr.sem, h1_p, h1_v, vp, hmem, hst]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1, mem := m1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.st8d v b disp) by rw [hs'_pc, hc'_fused]]
      dsimp only
      simp [AVM.dstep, Instr.sem, hst]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len, ctx.liveRow_sz hidx hk2, ?_⟩
    intro w hw hlive2
    have hwp := deadAt_ne hd_p hlive2
    rw [frameSet_getD_ne _ p vp hwp]
    have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2 (by rw [hk1]; rfl) hw hlive2
      (by rw [hk1]; rfl)
    have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
      hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
    exact hfa.agree w hw hl0

private theorem sim2_jtst {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {t a : Slot} {imm : UInt64} {br : Instr} {pos : Bool} {tgt : UInt32}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .andI t a imm)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = br)
    (hbr : matchZeroBr? br = some (t, pos, tgt))
    (hd_t : deadBr (ctx.b hidx).liveIn (k + 2) (tgt.toNat - P.fns[idx].entry.toNat) t = true)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat
        (if pos then .jtst a imm tgt else .jntst a imm tgt))) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  have ha_eq := frameAgree_get hfa hwf0.2 hlive0
  let vt := AVM.frameGet s'.frame a &&& imm
  let f1 := AVM.frameSet s.frame t vt
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, ha_eq, vt, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_t : AVM.frameGet f1 t = vt := frameGet_frameSet_self vt (by rw [hfa.f_len]; exact hwf0.1)
  have htgt32 := tgt_new_u32 ctx hidx htgt_ok.2.1 htgt_ok.2.2
  have hd_off : ∀ w, w < P.fns[idx].numSlots.toNat →
      (((ctx.b hidx).liveIn.getD (k + 2) #[]).getD w false = true →
        f1.getD w 0 = s'.frame.getD w 0) ∧
      (((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD w false = true →
        f1.getD w 0 = s'.frame.getD w 0) := by
    intro w hw
    have hwt := deadBr_ne hd_t (v := w)
    constructor
    · intro hl2
      rw [frameSet_getD_ne _ t vt (hwt.1 hl2)]
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2
        (by rw [hk1]; exact matchZeroBr_isTerm hbr) hw hl2
        (by rw [hk1]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwt.1 hl2))
      exact hfa.agree w hw hl0
    · intro hlt_live
      rw [frameSet_getD_ne _ t vt (hwt.2 hlt_live)]
      have hl1 := live_back_tgt ctx hidx (r := k + 1) (by omega)
        (by rw [hk1]; exact matchZeroBr_tgt hbr) hw hlt_live
        (by rw [hk1]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwt.2 hlt_live))
      exact hfa.agree w hw hl0
  by_cases hcond : ((vt != 0) == pos) = true
  · have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := tgt.toNat, frame := f1 } := by
      unfold AVM.step
      rw [hc1]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h1_t, hcond]
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next
        { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (if pos then .jtst a imm tgt else .jntst a imm tgt))
        by rw [hs'_pc, hc'_fused]]
      dsimp only
      cases pos <;> simp [remapInstr, AVM.dstep, Instr.sem] <;> simp_all [vt]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
      htgt_ok.2.1, htgt_ok.2.2, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx htgt_ok.2.1, fun w hw hlt_l => (hd_off w hw).2 hlt_l⟩
  · have hcf : ((vt != 0) == pos) = false := Bool.eq_false_iff.mpr hcond
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f1 } := by
      unfold AVM.step
      rw [hc1]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h1_t, hcf]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (if pos then .jtst a imm tgt else .jntst a imm tgt))
        by rw [hs'_pc, hc'_fused]]
      dsimp only
      cases pos <;> simp [remapInstr, AVM.dstep, Instr.sem] <;> simp_all [vt]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hs'_pc, hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx hk2, fun w hw hl2 => (hd_off w hw).1 hl2⟩

private theorem sim2_brc {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {c a b x y : Slot} {o : CmpCode} {sh : UInt8} {br : Instr} {pos : Bool} {tgt : UInt32}
    {ins : Instr} {p : UInt64 → UInt64 → Bool}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .cmp o c a b sh)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = br)
    (hbr : matchZeroBr? br = some (c, pos, tgt))
    (hd_c : deadBr (ctx.b hidx).liveIn (k + 2) (tgt.toNat - P.fns[idx].entry.toNat) c = true)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hsem : ins.sem = .brc p x y tgt)
    (hpred_eq :
      ((evalCmpBool o sh (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b)) == pos) =
        p (AVM.frameGet s'.frame x) (AVM.frameGet s'.frame y))
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  simp only [Bool.and_eq_true] at hlive0
  have ha_eq := frameAgree_get hfa hwf0.1.1.1.2 hlive0.1
  have hb_eq := frameAgree_get hfa hwf0.1.1.2 hlive0.2
  let vc := evalCmp o sh (AVM.frameGet s'.frame a) (AVM.frameGet s'.frame b)
  let f1 := AVM.frameSet s.frame c vc
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, ha_eq, hb_eq, vc, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_c : AVM.frameGet f1 c = vc :=
    frameGet_frameSet_self vc (by rw [hfa.f_len]; exact hwf0.1.1.1.1)
  have hpred : ((vc != 0) == pos) = p (AVM.frameGet s'.frame x) (AVM.frameGet s'.frame y) := by
    dsimp only [vc, evalCmp]; rw [cmpBool_nz, hpred_eq]
  have htgt32 := tgt_new_u32 ctx hidx htgt_ok.2.1 htgt_ok.2.2
  have hd_off : ∀ w, w < P.fns[idx].numSlots.toNat →
      (((ctx.b hidx).liveIn.getD (k + 2) #[]).getD w false = true →
        f1.getD w 0 = s'.frame.getD w 0) ∧
      (((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD w false = true →
        f1.getD w 0 = s'.frame.getD w 0) := by
    intro w hw
    have hwc := deadBr_ne hd_c (v := w)
    constructor
    · intro hl2
      rw [frameSet_getD_ne _ c vc (hwc.1 hl2)]
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2
        (by rw [hk1]; exact matchZeroBr_isTerm hbr) hw hl2
        (by rw [hk1]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.1 hl2))
      exact hfa.agree w hw hl0
    · intro hlt_live
      rw [frameSet_getD_ne _ c vc (hwc.2 hlt_live)]
      have hl1 := live_back_tgt ctx hidx (r := k + 1) (by omega)
        (by rw [hk1]; exact matchZeroBr_tgt hbr) hw hlt_live
        (by rw [hk1]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.2 hlt_live))
      exact hfa.agree w hw hl0
  by_cases hcond : p (AVM.frameGet s'.frame x) (AVM.frameGet s'.frame y) = true
  · have hvc : ((vc != 0) == pos) = true := by rw [hpred, hcond]
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := tgt.toNat, frame := f1 } := by
      unfold AVM.step
      rw [hc1]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h1_c, hvc]
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next
        { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat ins) by rw [hs'_pc, hc'_fused]]
      dsimp only
      rw [ins_remap_descr, hsem]
      simp [descrRemap, AVM.dstep, hcond]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
      htgt_ok.2.1, htgt_ok.2.2, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx htgt_ok.2.1, fun w hw hlt_l => (hd_off w hw).2 hlt_l⟩
  · have hcf : p (AVM.frameGet s'.frame x) (AVM.frameGet s'.frame y) = false :=
      Bool.eq_false_iff.mpr hcond
    have hvc : ((vc != 0) == pos) = false := by rw [hpred, hcf]
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f1 } := by
      unfold AVM.step
      rw [hc1]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h1_c, hvc]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat ins) by rw [hs'_pc, hc'_fused]]
      dsimp only
      rw [ins_remap_descr, hsem]
      simp [descrRemap, AVM.dstep, hcf]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hs'_pc, hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx hk2, fun w hw hl2 => (hd_off w hw).1 hl2⟩

private theorem sim2_brcI {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk2 : k + 2 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 2) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 2) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {c a : Slot} {o : CmpCode} {imm imm' : UInt64} {sh : UInt8} {br : Instr} {pos : Bool}
    {tgt : UInt32} {ins : Instr} {p : UInt64 → UInt64 → Bool}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .cmpI o c a imm sh)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = br)
    (hbr : matchZeroBr? br = some (c, pos, tgt))
    (hd_c : deadBr (ctx.b hidx).liveIn (k + 2) (tgt.toNat - P.fns[idx].entry.toNat) c = true)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hsem : ins.sem = .brcI p a imm' tgt)
    (hpred_eq :
      ((evalCmpBool o sh (AVM.frameGet s'.frame a) imm) == pos) =
        p (AVM.frameGet s'.frame a) imm')
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat ins)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1
  dsimp only [Instr.wf] at hwf0 hwf1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0 hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  have ha_eq := frameAgree_get hfa hwf0.1.1.2 hlive0
  let vc := evalCmp o sh (AVM.frameGet s'.frame a) imm
  let f1 := AVM.frameSet s.frame c vc
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    simp [AVM.step, hs_pc, hc0, AVM.dstep, Instr.sem, ha_eq, vc, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_c : AVM.frameGet f1 c = vc :=
    frameGet_frameSet_self vc (by rw [hfa.f_len]; exact hwf0.1.1.1)
  have hpred : ((vc != 0) == pos) = p (AVM.frameGet s'.frame a) imm' := by
    dsimp only [vc, evalCmp]; rw [cmpBool_nz, hpred_eq]
  have htgt32 := tgt_new_u32 ctx hidx htgt_ok.2.1 htgt_ok.2.2
  have hd_off : ∀ w, w < P.fns[idx].numSlots.toNat →
      (((ctx.b hidx).liveIn.getD (k + 2) #[]).getD w false = true →
        f1.getD w 0 = s'.frame.getD w 0) ∧
      (((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD w false = true →
        f1.getD w 0 = s'.frame.getD w 0) := by
    intro w hw
    have hwc := deadBr_ne hd_c (v := w)
    constructor
    · intro hl2
      rw [frameSet_getD_ne _ c vc (hwc.1 hl2)]
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) hk2
        (by rw [hk1]; exact matchZeroBr_isTerm hbr) hw hl2
        (by rw [hk1]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.1 hl2))
      exact hfa.agree w hw hl0
    · intro hlt_live
      rw [frameSet_getD_ne _ c vc (hwc.2 hlt_live)]
      have hl1 := live_back_tgt ctx hidx (r := k + 1) (by omega)
        (by rw [hk1]; exact matchZeroBr_tgt hbr) hw hlt_live
        (by rw [hk1]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.2 hlt_live))
      exact hfa.agree w hw hl0
  by_cases hcond : p (AVM.frameGet s'.frame a) imm' = true
  · have hvc : ((vc != 0) == pos) = true := by rw [hpred, hcond]
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := tgt.toNat, frame := f1 } := by
      unfold AVM.step
      rw [hc1]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h1_c, hvc]
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next
        { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat ins) by rw [hs'_pc, hc'_fused]]
      dsimp only
      rw [ins_remap_descr, hsem]
      simp [descrRemap, AVM.dstep, hcond]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
      htgt_ok.2.1, htgt_ok.2.2, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx htgt_ok.2.1, fun w hw hlt_l => (hd_off w hw).2 hlt_l⟩
  · have hcf : p (AVM.frameGet s'.frame a) imm' = false := Bool.eq_false_iff.mpr hcond
    have hvc : ((vc != 0) == pos) = false := by rw [hpred, hcf]
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f1 } := by
      unfold AVM.step
      rw [hc1]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h1_c, hvc]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat ins) by rw [hs'_pc, hc'_fused]]
      dsimp only
      rw [ins_remap_descr, hsem]
      simp [descrRemap, AVM.dstep, hcf]
    refine ⟨_, _, n2, by omega, hrun2, hs', idx, hidx, k + 2, hk2, hbr_next.1, rfl,
      by dsimp only; rw [hs'_pc, hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx hk2, fun w hw hl2 => (hd_off w hw).1 hl2⟩

private theorem u64_lt_false_eq (x y : UInt64) : (decide (x < y) == false) = decide (y ≤ x) := by
  apply Bool.eq_iff_iff.mpr
  simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

private theorem u64_le_false_eq (x y : UInt64) : (decide (x ≤ y) == false) = decide (y < x) := by
  apply Bool.eq_iff_iff.mpr
  simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]

private theorem beq_true_eq (b : Bool) : (b == true) = b := by
  cases b <;> rfl

private theorem u64_le_zero_eq (x : UInt64) : decide (x ≤ 0) = (x == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_zero, beq_iff_eq]
  exact ⟨fun h => UInt64.toNat_inj.mp (by simp; omega), fun h => by subst h; simp⟩

private theorem u64_zero_lt_eq (x : UInt64) : decide ((0 : UInt64) < x) = (x != 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero, bne_iff_ne, ne_eq]
  exact ⟨fun h => fun h0 => by subst h0; simp at h,
    fun h => Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp (by simp [hz]))⟩

public theorem tryMatch2_sim {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k len : Nat} {ins : Instr}
    (hk : k < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hm : tryMatch2 (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k =
      some (len, ins))
    (hpm_lt : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size)
    (heq : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hpm_lt = ins)
    (hbr_next : (ctx.b hidx).bounds.getD (k + len) false = true ∧
      (ctx.b hidx).pcMap.getD (k + len) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (htgt_ok : ∀ tgt, instrTgt? ins = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  have hc'_fused := ctx.code'_get hidx hpm_lt
  rw [heq] at hc'_fused
  unfold tryMatch2 at hm
  split at hm
  · next hk2 =>
    simp only [Option.map_eq_some_iff] at hm
    rcases hm with ⟨fused, hf, hpair⟩
    cases hpair
    unfold tryMatch2Body at hf
    rw [slice_bang_eq _ (by omega : k < (ctx.b hidx).slice.size),
      slice_bang_eq _ (by omega : k + 1 < (ctx.b hidx).slice.size)] at hf
    cases hk0 : (ctx.b hidx).slice[k]'(by omega) <;>
      (simp only [hk0] at hf; try cases hf)
    case addM p b i m0 =>
      cases hk1 : (ctx.b hidx).slice[k + 1]'(by omega) <;>
        (simp only [hk1] at hf; try cases hf)
      case ld1 d p' m =>
        by_cases hcond : (p' == p && m0 == fullMask64 &&
            (p == d || deadAt (ctx.b hidx).liveIn (k + 2) p)) = true
        · simp only [hcond, ↓reduceIte] at hf
          cases hf
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨rfl, rfl⟩, hd⟩ := hcond
          exact sim2_ld1x ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
            hk0 hk1 hd hc'_fused
        · simp [Bool.eq_false_iff.mpr hcond] at hf
      case st1 v p' =>
        by_cases hcond : (p' == p && m0 == fullMask64 && p != v &&
            deadAt (ctx.b hidx).liveIn (k + 2) p) = true
        · simp only [hcond, ↓reduceIte] at hf
          cases hf
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
          obtain ⟨⟨⟨rfl, rfl⟩, hne⟩, hd⟩ := hcond
          exact sim2_st1x ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
            hk0 hk1 hne hd hc'_fused
        · simp [Bool.eq_false_iff.mpr hcond] at hf
    case addI p b disp m0 =>
      cases hk1 : (ctx.b hidx).slice[k + 1]'(by omega) <;>
        (simp only [hk1] at hf; try cases hf)
      case ld8 d p' m =>
        by_cases hcond : (p' == p && m0 == fullMask64 &&
            (p == d || deadAt (ctx.b hidx).liveIn (k + 2) p)) = true
        · simp only [hcond, ↓reduceIte] at hf
          cases hf
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨rfl, rfl⟩, hd⟩ := hcond
          exact sim2_ld8d ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
            hk0 hk1 hd hc'_fused
        · simp [Bool.eq_false_iff.mpr hcond] at hf
      case st8 v p' =>
        by_cases hcond : (p' == p && m0 == fullMask64 && p != v &&
            deadAt (ctx.b hidx).liveIn (k + 2) p) = true
        · simp only [hcond, ↓reduceIte] at hf
          cases hf
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
          obtain ⟨⟨⟨rfl, rfl⟩, hne⟩, hd⟩ := hcond
          exact sim2_st8d ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
            hk0 hk1 hne hd hc'_fused
        · simp [Bool.eq_false_iff.mpr hcond] at hf
    case andI t a imm =>
      let br := (ctx.b hidx).slice[k + 1]'(by omega)
      have hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = br := rfl
      cases hmbr : matchZeroBr? br with
      | none => simp [br, hmbr] at hf
      | some val =>
        rcases val with ⟨t', pos, tgt⟩
        rw [show matchZeroBr? ((ctx.b hidx).slice[k + 1]'(by omega)) = some (t', pos, tgt)
          from hmbr] at hf
        dsimp only at hf
        by_cases hcond : (t' == t && deadBr (ctx.b hidx).liveIn (k + 2)
            (tgt.toNat - P.fns[idx].entry.toNat) t) = true
        · simp only [hcond, ↓reduceIte] at hf
          cases hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hd⟩ := hcond
          exact sim2_jtst ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
            hk0 hk1 hmbr hd (htgt_ok tgt (by cases pos <;> simp [instrTgt?])) hc'_fused
        · simp [Bool.eq_false_iff.mpr hcond] at hf
    case cmp o c a b sh =>
      let br := (ctx.b hidx).slice[k + 1]'(by omega)
      have hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = br := rfl
      cases hmbr : matchZeroBr? br with
      | none => simp [br, hmbr] at hf
      | some val =>
        rcases val with ⟨c', pos, tgt⟩
        rw [show matchZeroBr? ((ctx.b hidx).slice[k + 1]'(by omega)) = some (c', pos, tgt)
          from hmbr] at hf
        dsimp only at hf
        by_cases hcond : (c' == c && deadBr (ctx.b hidx).liveIn (k + 2)
            (tgt.toNat - P.fns[idx].entry.toNat) c) = true
        · simp only [hcond, ↓reduceIte] at hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hd⟩ := hcond
          cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte] at hf
            by_cases ho0 : o = 0
            · subst ho0; cases hf
              exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0 hk1
                hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· != ·)) rfl
                (by cases h : (AVM.frameGet s'.frame a == AVM.frameGet s'.frame b) <;>
                  (dsimp only [evalCmpBool]; simp only [bne, h]) <;> rfl) hc'_fused
            · by_cases ho1 : o = 1
              · subst ho1; cases hf
                exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0 hk1
                  hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· == ·)) rfl
                  (by cases h : (AVM.frameGet s'.frame a == AVM.frameGet s'.frame b) <;>
                    (dsimp only [evalCmpBool]; simp only [bne, h]) <;> rfl) hc'_fused
              · by_cases ho2 : o = 2
                · subst ho2; cases hf
                  exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                    hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· ≥ ·)) rfl
                    (by dsimp only [evalCmpBool]; exact u64_lt_false_eq _ _) hc'_fused
                · by_cases ho3 : o = 3
                  · subst ho3; cases hf
                    exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                      hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· < ·)) rfl
                      (by dsimp only [evalCmpBool]; exact u64_le_false_eq _ _) hc'_fused
                  · by_cases ho4 : o = 4
                    · subst ho4; cases hf
                      exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                        hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· ≥ ·)) rfl
                        (by dsimp only [evalCmpBool]; exact u64_lt_false_eq _ _) hc'_fused
                    · by_cases ho5 : o = 5
                      · subst ho5; cases hf
                        exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                          hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· < ·)) rfl
                          (by dsimp only [evalCmpBool]; exact u64_le_false_eq _ _) hc'_fused
                      · split at hf <;> simp_all
          · simp only [↓reduceIte] at hf
            by_cases ho0 : o = 0
            · subst ho0; cases hf
              exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0 hk1
                hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· == ·)) rfl rfl hc'_fused
            · by_cases ho1 : o = 1
              · subst ho1; cases hf
                exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0 hk1
                  hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· != ·)) rfl rfl hc'_fused
              · by_cases ho2 : o = 2
                · subst ho2; cases hf
                  exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                    hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· < ·)) rfl rfl hc'_fused
                · by_cases ho3 : o = 3
                  · subst ho3; cases hf
                    exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                      hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· ≥ ·)) rfl rfl
                      hc'_fused
                  · by_cases ho4 : o = 4
                    · subst ho4; cases hf
                      exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                        hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· < ·)) rfl rfl
                        hc'_fused
                    · by_cases ho5 : o = 5
                      · subst ho5; cases hf
                        exact sim2_brc ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                          hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· ≥ ·)) rfl
                          rfl hc'_fused
                      · split at hf <;> simp_all
        · simp [Bool.eq_false_iff.mpr hcond] at hf
    case cmpI o c a imm sh =>
      let br := (ctx.b hidx).slice[k + 1]'(by omega)
      have hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = br := rfl
      cases hmbr : matchZeroBr? br with
      | none => simp [br, hmbr] at hf
      | some val =>
        rcases val with ⟨c', pos, tgt⟩
        rw [show matchZeroBr? ((ctx.b hidx).slice[k + 1]'(by omega)) = some (c', pos, tgt)
          from hmbr] at hf
        dsimp only at hf
        by_cases hcond : (c' == c && deadBr (ctx.b hidx).liveIn (k + 2)
            (tgt.toNat - P.fns[idx].entry.toNat) c) = true
        · simp only [hcond, ↓reduceIte] at hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hd⟩ := hcond
          cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte] at hf
            by_cases ho0 : o = 0
            · subst ho0; cases hf
              exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0 hk1
                hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· != ·)) rfl
                (by cases h : (AVM.frameGet s'.frame a == imm) <;>
                  (dsimp only [evalCmpBool]; simp only [bne, h]) <;> rfl) hc'_fused
            · by_cases ho1 : o = 1
              · subst ho1; cases hf
                exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                  hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· == ·)) rfl
                  (by cases h : (AVM.frameGet s'.frame a == imm) <;>
                    (dsimp only [evalCmpBool]; simp only [bne, h]) <;> rfl) hc'_fused
              · have h0f : (o == 0) = false := beq_false_of_ne ho0
                have h1f : (o == 1) = false := beq_false_of_ne ho1
                simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte] at hf
                by_cases hc3 : (o == 3 && imm == 0) = true
                · simp only [hc3, ↓reduceIte] at hf; cases hf
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc3
                  obtain ⟨rfl, rfl⟩ := hc3
                  exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                    hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· != ·)) rfl
                    (by cases hx : (AVM.frameGet s'.frame a == 0) <;>
                      (dsimp only [evalCmpBool]; simp only [u64_le_zero_eq, bne, hx]) <;> rfl)
                    hc'_fused
                · have hc3f : (o == 3 && imm == 0) = false := Bool.eq_false_iff.mpr hc3
                  simp only [hc3f, Bool.false_eq_true, ↓reduceIte] at hf
                  by_cases hc4 : (o == 4 && imm == 0) = true
                  · simp only [hc4, ↓reduceIte] at hf; cases hf
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc4
                    obtain ⟨rfl, rfl⟩ := hc4
                    exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                      hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· == ·)) rfl
                      (by cases hx : (AVM.frameGet s'.frame a == 0) <;>
                        (dsimp only [evalCmpBool]; simp only [u64_zero_lt_eq, bne, hx]) <;> rfl)
                      hc'_fused
                  · simp [Bool.eq_false_iff.mpr hc4] at hf
          · simp only [↓reduceIte] at hf
            by_cases ho0 : o = 0
            · subst ho0; cases hf
              exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0 hk1
                hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· == ·)) rfl rfl hc'_fused
            · by_cases ho1 : o = 1
              · subst ho1; cases hf
                exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                  hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· != ·)) rfl rfl hc'_fused
              · have h0f : (o == 0) = false := beq_false_of_ne ho0
                have h1f : (o == 1) = false := beq_false_of_ne ho1
                simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte] at hf
                by_cases hc3 : (o == 3 && imm == 0) = true
                · simp only [hc3, ↓reduceIte] at hf; cases hf
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc3
                  obtain ⟨rfl, rfl⟩ := hc3
                  exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next hk0
                    hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· == ·)) rfl
                    (by dsimp only [evalCmpBool]; simp only [beq_true_eq, u64_le_zero_eq]) hc'_fused
                · have hc3f : (o == 3 && imm == 0) = false := Bool.eq_false_iff.mpr hc3
                  simp only [hc3f, Bool.false_eq_true, ↓reduceIte] at hf
                  by_cases hc4 : (o == 4 && imm == 0) = true
                  · simp only [hc4, ↓reduceIte] at hf; cases hf
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc4
                    obtain ⟨rfl, rfl⟩ := hc4
                    exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                      hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?])) (p := (· != ·)) rfl
                      (by dsimp only [evalCmpBool]; simp only [beq_true_eq, u64_zero_lt_eq])
                      hc'_fused
                  · have hc4f : (o == 4 && imm == 0) = false := Bool.eq_false_iff.mpr hc4
                    simp only [hc4f, Bool.false_eq_true, ↓reduceIte] at hf
                    by_cases hc8 :
                        (((o == 8 && imm == 0) || (o == 9 && imm == 1)) && sh == 56) = true
                    · simp only [hc8, ↓reduceIte] at hf; cases hf
                      have hev : evalCmpBool o sh (AVM.frameGet s'.frame a) imm =
                          isSgt8 (AVM.frameGet s'.frame a) := by
                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc8
                        rcases hc8 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
                        · exact evalCmpBool_8_56 (AVM.frameGet s'.frame a)
                        · exact evalCmpBool_9_56_1 (AVM.frameGet s'.frame a)
                      exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
                        hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?]))
                        (p := fun x _ => isSgt8 x) rfl (by simpa using hev) hc'_fused
                    · have hc8f :
                          (((o == 8 && imm == 0) || (o == 9 && imm == 1)) && sh == 56) = false :=
                        Bool.eq_false_iff.mpr hc8
                      simp only [hc8f, Bool.false_eq_true, ↓reduceIte] at hf
                      by_cases hc6 : (o == 6 && imm == 0 && sh == 56) = true
                      · simp only [hc6, ↓reduceIte] at hf; cases hf
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc6
                        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc6
                        exact sim2_brcI ctx hidx hk2 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk
                          hbr_next hk0 hk1 hmbr hd (htgt_ok tgt (by simp [instrTgt?]))
                          (p := fun x _ => isSlt8 x) rfl
                          (by simpa using evalCmpBool_6_56 (AVM.frameGet s'.frame a)) hc'_fused
                      · simp [Bool.eq_false_iff.mpr hc6] at hf
        · simp [Bool.eq_false_iff.mpr hcond] at hf
  · cases hm

/-! ## 3. Combined Fused Step Simulation & Post-Compile Soundness (`fuse_sound`) -/

private theorem tryMatch_sim {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k len : Nat} {ins : Instr}
    (hk : k < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hm : tryMatch (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k =
      some (len, ins))
    (hpm_lt : (ctx.b hidx).pcMap.getD k 0 < (ctx.b hidx).pre.size)
    (heq : (ctx.b hidx).pre[(ctx.b hidx).pcMap.getD k 0]'hpm_lt = ins)
    (hbr_next : (ctx.b hidx).bounds.getD (k + len) false = true ∧
      (ctx.b hidx).pcMap.getD (k + len) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    (htgt_ok : ∀ tgt, instrTgt? ins = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  unfold tryMatch at hm
  cases hm4 : tryMatch4 (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k with
  | some r =>
    rw [hm4] at hm; cases hm
    exact tryMatch4_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hm4 hpm_lt heq
      hbr_next htgt_ok
  | none =>
    rw [hm4] at hm; dsimp only at hm
    cases hm3 : tryMatch3 (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k with
    | some r =>
      rw [hm3] at hm; cases hm
      exact tryMatch3_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hm3 hpm_lt heq
        hbr_next htgt_ok
    | none =>
      rw [hm3] at hm
      exact tryMatch2_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hm hpm_lt heq
        hbr_next htgt_ok

private theorem fuse_sound_aux {P : Prog} (ctx : FuseCtx P) {rs : List UInt64} {m' : Mem 64}
    (n : Nat) (s s' : AVM.State) (hrel : StateRel_L ctx s s')
    (hrun : AVM.run P n s = .done rs m') :
    ∃ n', AVM.run ctx.P' n' s' = .done rs m' := by
  obtain ⟨idx, hidx, k, hk, hb, hs_pc, hs'_pc, hs_rc, hs'_rc, hmem, hfa, hstk⟩ := hrel
  obtain ⟨hj, hdisj, htgt_ok⟩ := verifyScan_at ctx hidx hk hb
  rcases hdisj with ⟨heq1, hfall, hlast⟩ | ⟨len, _, _, htm, hbn, hpmn⟩
  · rcases step_len1_sim ctx hidx hk hb hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hj
        heq1 hfall hlast htgt_ok with
        ⟨res, m_d, hdone1, hdone2⟩ | ⟨htrap1, _⟩ | ⟨s₁, s₁', hs1, hs1', hrel1⟩
    · cases n with
      | zero => simp [AVM.run] at hrun
      | succ m =>
        simp only [AVM.run, hdone1] at hrun
        cases hrun
        exact ⟨1, by simp [AVM.run, hdone2]⟩
    · exact absurd hrun (run_step_trap htrap1 _ rs m')
    · obtain ⟨n_rem, rfl, _, hrun1⟩ := run_step_next hs1 n rs m' hrun
      obtain ⟨n', hn'⟩ := fuse_sound_aux ctx n_rem s₁ s₁' hrel1 hrun1
      exact ⟨n' + 1, by simp [AVM.run, hs1', hn']⟩
  · obtain ⟨s₁, s₁', n_rem, hlt, hrun1, hs1', hrel1⟩ :=
      tryMatch_sim ctx hidx hk hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk htm hj rfl
        ⟨hbn, hpmn⟩ htgt_ok n rs m' hrun
    obtain ⟨n', hn'⟩ := fuse_sound_aux ctx n_rem s₁ s₁' hrel1 hrun1
    exact ⟨n' + 1, by simp [AVM.run, hs1', hn']⟩
termination_by n

/-- Post-compile fusion core `fuseCore P` preserves total-correctness `AVM.run` semantics. -/
public theorem fuseCore_sound {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {n : Nat} {rs : List UInt64}
    (hwf : Prog.wf P = true)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    ∃ n', AVM.run (fuseCore P) n' (AVM.init (fuseCore P) fn args m) = .done rs m' := by
  unfold fuseCore
  by_cases hguard : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hguard, ↓reduceIte]; exact ⟨n, hrun⟩
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have hcl : P.closed = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
      rw [← progClosed_eq_closed]; exact hgf.1.2
    have hpos : 0 < P.fns.size := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hgf
      exact Nat.pos_of_ne_zero hgf.2
    cases hb : buildAllFns P 0 #[] 0 false with
    | none => exact ⟨n, hrun⟩
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      dsimp only
      let ctx : FuseCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      cases hfind : P.findFn fn with
      | none => exact False.elim (run_of_init_none_false fn args m m' n rs hfind hrun)
      | some idx =>
        have ⟨_, hrel0⟩ := stateRel_of_init_ok ctx fn args m hfind
        exact fuse_sound_aux ctx n _ _ hrel0 hrun

/-- `fuseCore P` preserves function indices, signatures (`arity`, `retCount`), and frame slot
counts (`numSlots`). -/
public theorem fuseCore_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (fuseCore P).fns[idx]?.getD default
    (fuseCore P).findFn name = some idx ∧
    (fuseCore P).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧
    fn'.retCount = fn.retCount ∧
    fn'.numSlots = fn.numSlots := by
  have hlt : idx < P.fns.size := by
    rcases Nat.lt_or_ge idx P.fns.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hfn; cases hfn
  have hfn_eq : P.fns[idx]'hlt = fn := by
    have := Array.getElem?_eq_getElem hlt
    rw [this] at hfn; exact Option.some.inj hfn
  unfold fuseCore
  by_cases hguard : (!P.wf || !progClosed P || P.fns.size == 0) = true
  · simp only [hguard, ↓reduceIte, hfn, Option.getD_some, hfind, and_self]
  · have hgf : (!P.wf || !progClosed P || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    have hwf : P.wf = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf; exact hgf.1.1
    have hcl : P.closed = true := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
      rw [← progClosed_eq_closed]; exact hgf.1.2
    have hpos : 0 < P.fns.size := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hgf
      exact Nat.pos_of_ne_zero hgf.2
    cases hb : buildAllFns P 0 #[] 0 false with
    | none =>
      simp only [hfn, Option.getD_some, hfind, and_self]
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      dsimp only
      let ctx : FuseCtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      have hfind' : ctx.P'.findFn name = some idx := by
        unfold Prog.findFn; rw [ctx.P'_fnNames]; exact hfind
      have hlt' : idx < ctx.P'.fns.size := ctx.P'_fns_sz ▸ hlt
      have hget' : ctx.P'.fns[idx]? = some (ctx.fn' hlt) :=
        Array.getElem?_eq_getElem hlt'
      have har : (ctx.fn' hlt).arity = fn.arity := hfn_eq ▸ ctx.fn'_arity hlt
      have hrc : (ctx.fn' hlt).retCount = fn.retCount := hfn_eq ▸ ctx.fn'_retCount hlt
      have hns : (ctx.fn' hlt).numSlots = fn.numSlots := hfn_eq ▸ ctx.fn'_numSlots hlt
      change let fn' := ctx.P'.fns[idx]?.getD default
        ctx.P'.findFn name = some idx ∧ ctx.P'.fns[idx]? = some fn' ∧
        fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots
      dsimp only
      rw [hget', Option.getD_some]
      exact ⟨hfind', rfl, har, hrc, hns⟩

/-- Post-compile bytecode fusion `fuse P` preserves total-correctness `AVM.run` semantics. -/
public theorem fuse_sound {P : Prog} {fn : String} {args : List UInt64} {m m' : Mem 64}
    {n : Nat} {rs : List UInt64}
    (hwf : Prog.wf P = true)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    ∃ n', AVM.run (fuse P) n' (AVM.init (fuse P) fn args m) = .done rs m' := by
  unfold fuse
  split
  · exact ⟨n, hrun⟩
  · have hwf1 : (cleanProgJmps (fuseCore P)).wf = true :=
      cleanProgJmps_wf (fuseCore P) (fuseCore_wf P hwf)
    obtain ⟨n1, hrun1⟩ := fuseCore_sound hwf hrun
    obtain ⟨n2, hrun2⟩ := cleanProgJmps_sound hrun1
    exact fuseAmode_sound hwf1 hrun2

/-- `fuse P` preserves function indices, signatures (`arity`, `retCount`), and frame slot
counts (`numSlots`). -/
public theorem fuse_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (fuse P).fns[idx]?.getD default
    (fuse P).findFn name = some idx ∧
    (fuse P).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧
    fn'.retCount = fn.retCount ∧
    fn'.numSlots = fn.numSlots := by
  unfold fuse
  split
  · simp only [hfind, hfn, Option.getD_some, and_self]
  · obtain ⟨hfind1, hfn1, har1, hrc1, hns1⟩ := fuseCore_fn_spec P name hfind hfn
    obtain ⟨hfind2, hfn2, har2, hrc2, hns2⟩ :=
      cleanProgJmps_fn_spec (fuseCore P) name hfind1 hfn1
    obtain ⟨hfind3, hfn3, har3, hrc3, hns3⟩ :=
      fuseAmode_fn_spec (cleanProgJmps (fuseCore P)) name hfind2 hfn2
    exact ⟨hfind3, hfn3, har3.trans (har2.trans har1), hrc3.trans (hrc2.trans hrc1),
      hns3.trans (hns2.trans hns1)⟩

end LeanQbe.T.FastInterp
