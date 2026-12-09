/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FuseStepLemmas

/-!
# Chunk Simulation Lemmas (`LeanQbe.T.FastInterp.FuseChunkLemmas`)

Proves simulation for 4-instruction (`tryMatch4_sim`: `ld4x`, `st4x`, `jvgt`, `jvge`) and
3-instruction (`tryMatch3_sim`: `ld4x`, `st4x`, `ld1x`, `st1x`, `jtst`, `jntst`, `incjlt`)
fused chunks, plus shared frame/liveness/slice micro-helpers exported to
`LeanQbe.T.FastInterp.FuseLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Frame, Liveness & Slice Micro-Helpers -/

@[grind →] public theorem deadAt_ne {liveIn : Array (Array Bool)} {off v : Nat} {x : Slot}
    (hd : deadAt liveIn off x = true)
    (hl : (liveIn.getD off #[]).getD v false = true) :
    v ≠ x.toNat := by
  intro heq
  simp only [deadAt, liveAt, Bool.not_eq_true'] at hd
  rw [heq, hd] at hl
  cases hl

public theorem deadBr_ne {liveIn : Array (Array Bool)} {o1 o2 v : Nat} {x : Slot}
    (hd : deadBr liveIn o1 o2 x = true) :
    ((liveIn.getD o1 #[]).getD v false = true → v ≠ x.toNat) ∧
    ((liveIn.getD o2 #[]).getD v false = true → v ≠ x.toNat) := by
  simp only [deadBr, Bool.and_eq_true] at hd
  exact ⟨fun hl => deadAt_ne hd.1 hl, fun hl => deadAt_ne hd.2 hl⟩

public theorem slice_bang_eq (slice : Array Instr) {r : Nat} (hr : r < slice.size) :
    slice[r]! = slice[r]'hr := by
  simp [hr]

public theorem live_back_fall {P : Prog} (ctx : FuseCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) {r : Nat} (hr : r < (ctx.b hidx).slice.size)
    (hr1 : r + 1 < (ctx.b hidx).slice.size)
    (hnt : isTerm ((ctx.b hidx).slice[r]'hr) = false)
    {v : Nat} (hv : v < P.fns[idx].numSlots.toNat)
    (hl1 : ((ctx.b hidx).liveIn.getD (r + 1) #[]).getD v false = true)
    (hnd : isDefSlot P.fns ((ctx.b hidx).slice[r]'hr) v = false) :
    ((ctx.b hidx).liveIn.getD r #[]).getD v false = true := by
  rw [ins_isTerm_descr] at hnt
  exact (ctx.liveSucc_at hidx hr (descr_succ_fall hnt hr1)).2.2 v hv hl1 hnd

public theorem live_back_tgt {P : Prog} (ctx : FuseCtx P) {idx : Nat}
    (hidx : idx < P.fns.size) {r : Nat} (hr : r < (ctx.b hidx).slice.size)
    {tgt : UInt32} (htgt : instrTgt? ((ctx.b hidx).slice[r]'hr) = some tgt)
    {v : Nat} (hv : v < P.fns[idx].numSlots.toNat)
    (hl_t : ((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD v false = true)
    (hnd : isDefSlot P.fns ((ctx.b hidx).slice[r]'hr) v = false) :
    ((ctx.b hidx).liveIn.getD r #[]).getD v false = true := by
  rw [ins_tgt_descr] at htgt
  exact (ctx.liveSucc_at hidx hr (descr_succ_tgt htgt)).2.2 v hv hl_t hnd

public theorem matchAddComm_eq {a1 a2 t b : Slot} (h : matchAddComm a1 a2 t = some b) :
    (b = a1 ∧ a2 = t) ∨ (b = a2 ∧ a1 = t) := by
  unfold matchAddComm at h
  split at h
  · next heq => cases h; exact Or.inl ⟨rfl, beq_iff_eq.mp heq⟩
  · split at h
    · next heq2 => cases h; exact Or.inr ⟨rfl, beq_iff_eq.mp heq2⟩
    · cases h

public theorem cmpBool_nz (o : CmpCode) (sh : UInt8) (x y : UInt64) :
    ((if evalCmpBool o sh x y then (1 : UInt64) else 0) != 0) = evalCmpBool o sh x y := by
  cases evalCmpBool o sh x y <;> rfl

public theorem matchZeroBr_isDefSlot {br : Instr} {c : Slot} {pos : Bool} {tgt : UInt32}
    (hbr : matchZeroBr? br = some (c, pos, tgt)) (fns : Array FnInfo) (v : Nat) :
    isDefSlot fns br v = false := by
  unfold matchZeroBr? at hbr
  split at hbr <;> cases hbr <;> rfl

public theorem matchZeroBr_isTerm {br : Instr} {c : Slot} {pos : Bool} {tgt : UInt32}
    (hbr : matchZeroBr? br = some (c, pos, tgt)) :
    isTerm br = false := by
  unfold matchZeroBr? at hbr
  split at hbr <;> cases hbr <;> rfl

public theorem matchZeroBr_tgt {br : Instr} {c : Slot} {pos : Bool} {tgt : UInt32}
    (hbr : matchZeroBr? br = some (c, pos, tgt)) :
    instrTgt? br = some tgt := by
  unfold matchZeroBr? at hbr
  split at hbr <;> cases hbr <;> rfl

public theorem matchZeroBr_dstep {P : Prog} {br : Instr} {c : Slot} {pos : Bool} {tgt : UInt32}
    (hbr : matchZeroBr? br = some (c, pos, tgt)) (s : AVM.State) :
    AVM.dstep P br.sem s =
      .next { s with pc := if ((AVM.frameGet s.frame c != 0) == pos) then tgt.toNat
        else s.pc + 1 } := by
  unfold matchZeroBr? at hbr
  split at hbr <;> cases hbr <;>
    (by_cases hc : AVM.frameGet s.frame c = 0 <;> dsimp only [Instr.sem, AVM.dstep] <;> simp [hc])

private theorem and_decide2 {p q : Prop} [Decidable p] [Decidable q]
    (h : (decide p && decide q) = true) : p ∧ q := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h

private theorem and_decide3 {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : ((decide p && decide q) && decide r) = true) : p ∧ q ∧ r := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩

/-- Extract slot bounds from `Instr.wf` for `.addI`. -/
public theorem wf_addI {fns : Array FnInfo} {caller : FnInfo} {d a : Slot} {imm m : UInt64}
    (h : Instr.wf fns caller (.addI d a imm m) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.andI`. -/
public theorem wf_andI {fns : Array FnInfo} {caller : FnInfo} {d a : Slot} {imm : UInt64}
    (h : Instr.wf fns caller (.andI d a imm) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.shlI`. -/
public theorem wf_shlI {fns : Array FnInfo} {caller : FnInfo} {d a : Slot} {amt : UInt8}
    {m : UInt64} (h : Instr.wf fns caller (.shlI d a amt m) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 (Bool.and_eq_true_iff.mp h).1

/-- Extract slot bounds from `Instr.wf` for `.addM`. -/
public theorem wf_addM {fns : Array FnInfo} {caller : FnInfo} {d a b : Slot} {m : UInt64}
    (h : Instr.wf fns caller (.addM d a b m) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat ∧
      b.toNat < caller.numSlots.toNat :=
  and_decide3 h

/-- Extract slot bounds from `Instr.wf` for `.cmp`. -/
public theorem wf_cmp {fns : Array FnInfo} {caller : FnInfo} {o : CmpCode} {d a b : Slot}
    {sh : UInt8} (h : Instr.wf fns caller (.cmp o d a b sh) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat ∧
      b.toNat < caller.numSlots.toNat :=
  and_decide3 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- Extract slot bounds from `Instr.wf` for `.cmpI`. -/
public theorem wf_cmpI {fns : Array FnInfo} {caller : FnInfo} {o : CmpCode} {d a : Slot}
    {imm : UInt64} {sh : UInt8} (h : Instr.wf fns caller (.cmpI o d a imm sh) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

/-- Extract slot bounds from `Instr.wf` for `.ld1`. -/
public theorem wf_ld1 {fns : Array FnInfo} {caller : FnInfo} {d a : Slot} {m : UInt64}
    (h : Instr.wf fns caller (.ld1 d a m) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.ld4`. -/
public theorem wf_ld4 {fns : Array FnInfo} {caller : FnInfo} {d a : Slot} {m : UInt64}
    (h : Instr.wf fns caller (.ld4 d a m) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.ld8`. -/
public theorem wf_ld8 {fns : Array FnInfo} {caller : FnInfo} {d a : Slot} {m : UInt64}
    (h : Instr.wf fns caller (.ld8 d a m) = true) :
    d.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.st1`. -/
public theorem wf_st1 {fns : Array FnInfo} {caller : FnInfo} {v a : Slot}
    (h : Instr.wf fns caller (.st1 v a) = true) :
    v.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.st4`. -/
public theorem wf_st4 {fns : Array FnInfo} {caller : FnInfo} {v a : Slot}
    (h : Instr.wf fns caller (.st4 v a) = true) :
    v.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-- Extract slot bounds from `Instr.wf` for `.st8`. -/
public theorem wf_st8 {fns : Array FnInfo} {caller : FnInfo} {v a : Slot}
    (h : Instr.wf fns caller (.st8 v a) = true) :
    v.toNat < caller.numSlots.toNat ∧ a.toNat < caller.numSlots.toNat :=
  and_decide2 h

/-! ## 2. 4-Instruction Superinstruction Simulation (`ld4x`, `st4x`, `jvgt`, `jvge`) -/

private theorem sim4_ld4x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk4 : k + 4 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 4) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 4) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {u i t p a1 a2 d b : Slot} {imm m : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI u i imm fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .shlI t u 2 fullMask64)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .addM p a1 a2 fullMask64)
    (hk3 : (ctx.b hidx).slice[k + 3]'(by omega) = .ld4 d p m)
    (hmac : (b = a1 ∧ a2 = t) ∨ (b = a2 ∧ a1 = t))
    (hne_ub : u ≠ b) (hne_tb : t ≠ b)
    (hd_u : u = d ∨ deadAt (ctx.b hidx).liveIn (k + 4) u = true)
    (hd_t : t = d ∨ deadAt (ctx.b hidx).liveIn (k + 4) t = true)
    (hd_p : p = d ∨ deadAt (ctx.b hidx).liveIn (k + 4) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.ld4x d b i (imm <<< 2) m)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  have ⟨hc3, hwf3⟩ := ctx.code_get hidx (by omega : k + 3 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2; rw [hk3] at hc3 hwf3
  replace hwf0 := wf_addI hwf0; replace hwf1 := wf_shlI hwf1
  replace hwf2 := wf_addM hwf2; replace hwf3 := wf_ld4 hwf3
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive2 := ctx.liveUse_at hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk2] at hlive2
  dsimp only [forEachUse] at hlive0 hlive2
  simp only [Bool.and_eq_true] at hlive0 hlive2
  have hb_live2 : ((ctx.b hidx).liveIn.getD (k + 2) #[]).getD b.toNat false = true := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hlive2.1
    · exact hlive2.2
  have hb_wf2 : b.toNat < P.fns[idx].numSlots.toNat := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwf2.2.1
    · exact hwf2.2.2
  have hb_live1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
    hb_wf2 hb_live2
    (by rw [hk1]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_tb (UInt16.toNat.inj h).symm))
  have hb_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hb_wf2 hb_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_ub (UInt16.toNat.inj h).symm))
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  have hb_eq := frameAgree_get hfa hb_wf2 hb_live0
  let vu := AVM.frameGet s'.frame i + imm
  let vt := vu <<< 2
  let vp := AVM.frameGet s'.frame b + vt
  let f1 := AVM.frameSet s.frame u vu
  let f2 := AVM.frameSet f1 t vt
  let f3 := AVM.frameSet f2 p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vu, f1]; omega
  obtain ⟨n1, rfl, hn1_pos, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_u : AVM.frameGet f1 u = vu := frameGet_frameSet_self vu (by rw [hfa.f_len]; exact hwf0.1)
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [h1_u, u64_and_fullMask, vt, f2]; omega
  obtain ⟨n2, rfl, hn2_pos, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_t : AVM.frameGet f2 t = vt :=
    frameGet_frameSet_self vt (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have h2_b : AVM.frameGet f2 b = AVM.frameGet s'.frame b := by
    dsimp only [f2, f1]
    rw [frameGet_set_ne _ hne_tb.symm, frameGet_set_ne _ hne_ub.symm, hb_eq]
  have ha12 : AVM.frameGet f2 a1 + AVM.frameGet f2 a2 = vp := by
    rcases hmac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h2_b, h2_t]
    · rw [h2_t, h2_b]; exact UInt64.add_comm vt (AVM.frameGet s'.frame b)
  have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } := by
    unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha12, u64_and_fullMask, vp, f3]; omega
  obtain ⟨n3, rfl, hn3_pos, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
  have h3_p : AVM.frameGet f3 p = vp :=
    frameGet_frameSet_self vp (by rw [frameSet_length, frameSet_length, hfa.f_len]; exact hwf2.1)
  have haddr : vp = AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2) + (imm <<< 2) := by
    dsimp only [vp, vt, vu]; rw [u64_shl_add_disp, UInt64.add_assoc]
  cases hld : AVM.memLoad s'.mem 4 false
      (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2) + (imm <<< 2)) m with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc3]; dsimp only [Instr.sem, AVM.dstep]
      simp [h3_p, haddr, hmem, hld]
    exact absurd hrun3 (run_step_trap htrap n3 rs m')
  | some v =>
    have hs3 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 4), frame := AVM.frameSet f3 d v } := by
      unfold AVM.step; dsimp only; rw [hc3]; dsimp only [Instr.sem, AVM.dstep]
      simp [h3_p, haddr, hmem, hld]; omega
    obtain ⟨n4, rfl, _, hrun4⟩ := run_step_next hs3 n3 rs m' hrun3
    have hs' : AVM.step ctx.P' s' =
        .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.ld4x d b i (imm <<< 2) m) by rw [hs'_pc, hc'_fused]]
      dsimp only [Instr.sem, AVM.dstep]
      simp [hld]
    refine ⟨_, _, n4, by omega, hrun4, hs', idx, hidx, k + 4, hk4, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f3, f2, f1, AVM.frameSet, hfa.f_len], by simp [AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx hk4, ?_⟩
    intro w hw hlive4
    by_cases hwd : w = d.toNat
    · subst hwd
      rw [frameSet_getD_eq (by simp [f3, f2, f1, AVM.frameSet, hfa.f_len]; exact hwf3.1) v,
        frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf3.1) v]
    · have hwu : w ≠ u.toNat := by
        rcases hd_u with rfl | hd_u
        · exact hwd
        · exact deadAt_ne hd_u hlive4
      have hwt : w ≠ t.toNat := by
        rcases hd_t with rfl | hd_t
        · exact hwd
        · exact deadAt_ne hd_t hlive4
      have hwp : w ≠ p.toNat := by
        rcases hd_p with rfl | hd_p
        · exact hwd
        · exact deadAt_ne hd_p hlive4
      rw [frameSet_getD_ne _ d v hwd, frameSet_getD_ne _ p vp hwp,
        frameSet_getD_ne _ t vt hwt, frameSet_getD_ne _ u vu hwu,
        frameSet_getD_ne _ d v hwd]
      have hl3 := live_back_fall ctx hidx (r := k + 3) (by omega) hk4 (by rw [hk3]; rfl) hw hlive4
        (by rw [hk3]; dsimp only [isDefSlot]; exact beq_false_of_ne hwd)
      have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) (by omega) (by rw [hk2]; rfl) hw
        hl3 (by rw [hk2]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
        hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwt)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwu)
      exact hfa.agree w hw hl0

private theorem sim4_st4x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk4 : k + 4 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 4) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 4) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {u i t p a1 a2 v b : Slot} {imm : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI u i imm fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .shlI t u 2 fullMask64)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .addM p a1 a2 fullMask64)
    (hk3 : (ctx.b hidx).slice[k + 3]'(by omega) = .st4 v p)
    (hmac : (b = a1 ∧ a2 = t) ∨ (b = a2 ∧ a1 = t))
    (hne_ub : u ≠ b) (hne_uv : u ≠ v)
    (hne_tb : t ≠ b) (hne_tv : t ≠ v) (hne_pv : p ≠ v)
    (hd_u : deadAt (ctx.b hidx).liveIn (k + 4) u = true)
    (hd_t : deadAt (ctx.b hidx).liveIn (k + 4) t = true)
    (hd_p : deadAt (ctx.b hidx).liveIn (k + 4) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.st4x v b i (imm <<< 2))) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  have ⟨hc3, hwf3⟩ := ctx.code_get hidx (by omega : k + 3 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2; rw [hk3] at hc3 hwf3
  replace hwf0 := wf_addI hwf0; replace hwf1 := wf_shlI hwf1
  replace hwf2 := wf_addM hwf2; replace hwf3 := wf_st4 hwf3
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive2 := ctx.liveUse_at hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  have hlive3 := ctx.liveUse_at hidx (by omega : k + 3 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk2] at hlive2; rw [hk3] at hlive3
  dsimp only [forEachUse] at hlive0 hlive2 hlive3
  simp only [Bool.and_eq_true] at hlive0 hlive2 hlive3
  have hb_live2 : ((ctx.b hidx).liveIn.getD (k + 2) #[]).getD b.toNat false = true := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hlive2.1
    · exact hlive2.2
  have hb_wf2 : b.toNat < P.fns[idx].numSlots.toNat := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwf2.2.1
    · exact hwf2.2.2
  have hb_live1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
    hb_wf2 hb_live2
    (by rw [hk1]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_tb (UInt16.toNat.inj h).symm))
  have hb_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hb_wf2 hb_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_ub (UInt16.toNat.inj h).symm))
  have hv_live2 := live_back_fall ctx hidx (r := k + 2) (by omega) (by omega) (by rw [hk2]; rfl)
    hwf3.1 hlive3.1
    (by rw [hk2]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_pv (UInt16.toNat.inj h).symm))
  have hv_live1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
    hwf3.1 hv_live2
    (by rw [hk1]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_tv (UInt16.toNat.inj h).symm))
  have hv_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hwf3.1 hv_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_uv (UInt16.toNat.inj h).symm))
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  have hb_eq := frameAgree_get hfa hb_wf2 hb_live0
  have hv_eq := frameAgree_get hfa hwf3.1 hv_live0
  let vu := AVM.frameGet s'.frame i + imm
  let vt := vu <<< 2
  let vp := AVM.frameGet s'.frame b + vt
  let f1 := AVM.frameSet s.frame u vu
  let f2 := AVM.frameSet f1 t vt
  let f3 := AVM.frameSet f2 p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vu, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_u : AVM.frameGet f1 u = vu := frameGet_frameSet_self vu (by rw [hfa.f_len]; exact hwf0.1)
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [h1_u, u64_and_fullMask, vt, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_t : AVM.frameGet f2 t = vt :=
    frameGet_frameSet_self vt (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have h2_b : AVM.frameGet f2 b = AVM.frameGet s'.frame b := by
    dsimp only [f2, f1]
    rw [frameGet_set_ne _ hne_tb.symm, frameGet_set_ne _ hne_ub.symm, hb_eq]
  have ha12 : AVM.frameGet f2 a1 + AVM.frameGet f2 a2 = vp := by
    rcases hmac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h2_b, h2_t]
    · rw [h2_t, h2_b]; exact UInt64.add_comm vt (AVM.frameGet s'.frame b)
  have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } := by
    unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha12, u64_and_fullMask, vp, f3]; omega
  obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
  have h3_p : AVM.frameGet f3 p = vp :=
    frameGet_frameSet_self vp (by rw [frameSet_length, frameSet_length, hfa.f_len]; exact hwf2.1)
  have h3_v : AVM.frameGet f3 v = AVM.frameGet s'.frame v := by
    dsimp only [f3, f2, f1]
    rw [frameGet_set_ne _ hne_pv.symm, frameGet_set_ne _ hne_tv.symm,
      frameGet_set_ne _ hne_uv.symm, hv_eq]
  have haddr : vp = AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2) + (imm <<< 2) := by
    dsimp only [vp, vt, vu]; rw [u64_shl_add_disp, UInt64.add_assoc]
  cases hst : AVM.memStore s'.mem 4
      (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2) + (imm <<< 2))
      (AVM.frameGet s'.frame v) with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc3]; dsimp only [Instr.sem, AVM.dstep]
      simp [h3_p, h3_v, haddr, hmem, hst]
    exact absurd hrun3 (run_step_trap htrap n3 rs m')
  | some m1 =>
    have hs3 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 4), frame := f3, mem := m1 } := by
      unfold AVM.step; dsimp only; rw [hc3]; dsimp only [Instr.sem, AVM.dstep]
      simp [h3_p, h3_v, haddr, hmem, hst]; omega
    obtain ⟨n4, rfl, _, hrun4⟩ := run_step_next hs3 n3 rs m' hrun3
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1, mem := m1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.st4x v b i (imm <<< 2)) by rw [hs'_pc, hc'_fused]]
      dsimp only [Instr.sem, AVM.dstep]
      simp [hst]
    refine ⟨_, _, n4, by omega, hrun4, hs', idx, hidx, k + 4, hk4, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
    refine ⟨by simp [f3, f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len, ctx.liveRow_sz hidx hk4, ?_⟩
    intro w hw hlive4
    have hwu := deadAt_ne hd_u hlive4
    have hwt := deadAt_ne hd_t hlive4
    have hwp := deadAt_ne hd_p hlive4
    rw [frameSet_getD_ne _ p vp hwp, frameSet_getD_ne _ t vt hwt, frameSet_getD_ne _ u vu hwu]
    have hl3 := live_back_fall ctx hidx (r := k + 3) (by omega) hk4 (by rw [hk3]; rfl) hw hlive4
      (by rw [hk3]; rfl)
    have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) (by omega) (by rw [hk2]; rfl) hw
      hl3 (by rw [hk2]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
    have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
      hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwt)
    have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
      hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwu)
    exact hfa.agree w hw hl0

private theorem evalCmpBool_9_56_1 (x : UInt64) : evalCmpBool 9 56 x 1 = isSgt8 x := by
  rw [← evalCmpBool_8_56 x]
  dsimp only [evalCmpBool]
  apply decide_eq_decide.mpr
  have h0 : (sext64 56 0).toInt = 0 := by decide
  have h1 : (sext64 56 1).toInt = 1 := by decide
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, h0, h1]
  omega

private theorem sim4_jv {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk4 : k + 4 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 4) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 4) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {p b i v c : Slot} {m1 imm : UInt64} {o : CmpCode} {tgt : UInt32}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addM p b i fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .ld1 v p m1)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .cmpI o c v imm 56)
    (hk3 : (ctx.b hidx).slice[k + 3]'(by omega) = .jnz c tgt)
    (hm1 : m1 &&& 0xff = 0xff)
    (ho : (imm = 0 ∧ (o = 8 ∨ o = 9)) ∨ (o = 9 ∧ imm = 1))
    (hd_p : deadBr (ctx.b hidx).liveIn (k + 4) (tgt.toNat - P.fns[idx].entry.toNat) p = true)
    (hd_v : deadBr (ctx.b hidx).liveIn (k + 4) (tgt.toNat - P.fns[idx].entry.toNat) v = true)
    (hd_c : deadBr (ctx.b hidx).liveIn (k + 4) (tgt.toNat - P.fns[idx].entry.toNat) c = true)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat
        (if o == 8 || imm == 1 then .jvgt b i tgt else .jvge b i tgt))) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  have ⟨hc3, hwf3⟩ := ctx.code_get hidx (by omega : k + 3 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2; rw [hk3] at hc3 hwf3
  replace hwf0 := wf_addM hwf0; replace hwf1 := wf_ld1 hwf1; replace hwf2 := wf_cmpI hwf2
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  simp only [Bool.and_eq_true] at hlive0
  have hb_eq := frameAgree_get hfa hwf0.2.1 hlive0.1
  have hi_eq := frameAgree_get hfa hwf0.2.2 hlive0.2
  let vp := AVM.frameGet s'.frame b + AVM.frameGet s'.frame i
  let f1 := AVM.frameSet s.frame p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hb_eq, hi_eq, u64_and_fullMask, vp, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_p : AVM.frameGet f1 p = vp :=
    frameGet_frameSet_self vp (by rw [hfa.f_len]; exact hwf0.1)
  cases hld : AVM.memLoad s'.mem 1 false vp 0xff with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
      simp [h1_p, hmem, memLoad_1_mask s'.mem vp m1 hm1, hld]
    exact absurd hrun1 (run_step_trap htrap n1 rs m')
  | some lv =>
    let f2 := AVM.frameSet f1 v lv
    have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
      unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
      simp [h1_p, hmem, memLoad_1_mask s'.mem vp m1 hm1, hld, f2]; omega
    obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
    have h2_v : AVM.frameGet f2 v = lv :=
      frameGet_frameSet_self lv (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
    let vc := evalCmp o 56 lv imm
    let f3 := AVM.frameSet f2 c vc
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_v, vc, f3]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have h3_c : AVM.frameGet f3 c = vc :=
      frameGet_frameSet_self vc
        (by rw [frameSet_length, frameSet_length, hfa.f_len]; exact hwf2.1)
    have hpred : (vc != 0) = (if o == 8 || imm == 1 then isSgt8 lv else isSge8 lv) := by
      dsimp only [vc, evalCmp]; rw [cmpBool_nz]
      rcases ho with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · simp [evalCmpBool_8_56]
      · simp [evalCmpBool_9_56]
      · simp [evalCmpBool_9_56_1]
    have htgt32 := tgt_new_u32 ctx hidx htgt_ok.2.1 htgt_ok.2.2
    have hd_off : ∀ w, w < P.fns[idx].numSlots.toNat →
        (((ctx.b hidx).liveIn.getD (k + 4) #[]).getD w false = true →
          f3.getD w 0 = s'.frame.getD w 0 ∧
          ((ctx.b hidx).liveIn.getD k #[]).getD w false = true) ∧
        (((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD w false = true →
          f3.getD w 0 = s'.frame.getD w 0 ∧
          ((ctx.b hidx).liveIn.getD k #[]).getD w false = true) := by
      intro w hw
      have hwp := deadBr_ne hd_p (v := w)
      have hwv := deadBr_ne hd_v (v := w)
      have hwc := deadBr_ne hd_c (v := w)
      constructor
      · intro hl4
        have hl3 := live_back_fall ctx hidx (r := k + 3) (by omega) hk4 (by rw [hk3]; rfl) hw hl4
          (by rw [hk3]; rfl)
        have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) (by omega) (by rw [hk2]; rfl) hw
          hl3 (by rw [hk2]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.1 hl4))
        have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
          hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwv.1 hl4))
        have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
          hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwp.1 hl4))
        rw [frameSet_getD_ne _ c vc (hwc.1 hl4), frameSet_getD_ne _ v lv (hwv.1 hl4),
          frameSet_getD_ne _ p vp (hwp.1 hl4)]
        exact ⟨hfa.agree w hw hl0, hl0⟩
      · intro hlt_live
        have hl3 := live_back_tgt ctx hidx (r := k + 3) (by omega) (by rw [hk3]; rfl) hw hlt_live
          (by rw [hk3]; rfl)
        have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) (by omega) (by rw [hk2]; rfl) hw
          hl3 (by rw [hk2]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.2 hlt_live))
        have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
          hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwv.2 hlt_live))
        have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
          hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwp.2 hlt_live))
        rw [frameSet_getD_ne _ c vc (hwc.2 hlt_live), frameSet_getD_ne _ v lv (hwv.2 hlt_live),
          frameSet_getD_ne _ p vp (hwp.2 hlt_live)]
        exact ⟨hfa.agree w hw hl0, hl0⟩
    have hld' : AVM.memLoad s'.mem 1 false
        (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i) 255 = some lv := hld
    by_cases hcond : (if o == 8 || imm == 1 then isSgt8 lv else isSge8 lv) = true
    · have hvc : (vc != 0) = true := by rw [hpred, hcond]
      have hs3 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } =
          .next { s with pc := tgt.toNat, frame := f3 } := by
        unfold AVM.step; dsimp only; rw [hc3]; dsimp only [Instr.sem, AVM.dstep]
        simp [h3_c, hvc]
      obtain ⟨n4, rfl, _, hrun4⟩ := run_step_next hs3 n3 rs m' hrun3
      have hs' : AVM.step ctx.P' s' = .next
          { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
            (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
        unfold AVM.step
        have hcf' : ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
            (ctx.fn' hidx).entry.toNat
            (if o == 8 || imm == 1 then .jvgt b i tgt else .jvge b i tgt)) := by
          rw [hs'_pc, hc'_fused]
        rw [hcf']
        dsimp only
        rcases ho with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp [hld']; simp at hcond; simp [hcond]
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp [hld']; simp at hcond; simp [hcond]
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp [hld']; simp at hcond; simp [hcond]
      refine ⟨_, _, n4, by omega, hrun4, hs', idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
        htgt_ok.2.1, htgt_ok.2.2, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
      refine ⟨by simp [f3, f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
        ctx.liveRow_sz hidx htgt_ok.2.1, fun w hw hlt_l => (hd_off w hw).2 hlt_l |>.1⟩
    · have hcf : (if o == 8 || imm == 1 then isSgt8 lv else isSge8 lv) = false :=
        Bool.eq_false_iff.mpr hcond
      have hvc : (vc != 0) = false := by rw [hpred, hcf]
      have hs3 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f3 } =
          .next { s with pc := P.fns[idx].entry.toNat + (k + 4), frame := f3 } := by
        unfold AVM.step; dsimp only; rw [hc3]; dsimp only [Instr.sem, AVM.dstep]
        simp [h3_c, hvc]; omega
      obtain ⟨n4, rfl, _, hrun4⟩ := run_step_next hs3 n3 rs m' hrun3
      have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1 } := by
        unfold AVM.step
        have hcf' : ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
            (ctx.fn' hidx).entry.toNat
            (if o == 8 || imm == 1 then .jvgt b i tgt else .jvge b i tgt)) := by
          rw [hs'_pc, hc'_fused]
        rw [hcf']
        dsimp only
        rcases ho with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp [hld']; simp at hcf; simp [hcf]
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp [hld']; simp at hcf; simp [hcf]
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp [hld']; simp at hcf; simp [hcf]
      refine ⟨_, _, n4, by omega, hrun4, hs', idx, hidx, k + 4, hk4, hbr_next.1,
        rfl, by dsimp only; rw [hs'_pc, hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
      refine ⟨by simp [f3, f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
        ctx.liveRow_sz hidx hk4, fun w hw hl4 => (hd_off w hw).1 hl4 |>.1⟩

public theorem tryMatch4_sim {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k len : Nat} {ins : Instr}
    (hk : k < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hm : tryMatch4 (ctx.b hidx).slice (ctx.b hidx).liveIn P.fns[idx].entry.toNat k =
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
  unfold tryMatch4 at hm
  split at hm
  · next hk4 =>
    simp only [Option.map_eq_some_iff] at hm
    rcases hm with ⟨fused, hf, hpair⟩
    cases hpair
    unfold tryMatch4Body at hf
    rw [slice_bang_eq _ (by omega : k < (ctx.b hidx).slice.size),
      slice_bang_eq _ (by omega : k + 1 < (ctx.b hidx).slice.size),
      slice_bang_eq _ (by omega : k + 2 < (ctx.b hidx).slice.size),
      slice_bang_eq _ (by omega : k + 3 < (ctx.b hidx).slice.size)] at hf
    generalize hk0 : (ctx.b hidx).slice[k]'(by omega) = i0 at hf
    generalize hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = i1 at hf
    generalize hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = i2 at hf
    generalize hk3 : (ctx.b hidx).slice[k + 3]'(by omega) = i3 at hf
    split at hf
    · next u i imm m0 t u' m1 p a1 a2 m2 d p' m =>
      by_cases hcond : (u' == u && p' == p && m0 == fullMask64 &&
          m1 == fullMask64 && m2 == fullMask64) = true
      · simp only [hcond, ↓reduceIte] at hf
        cases hmac : matchAddComm a1 a2 t with
        | none => simp [hmac] at hf
        | some b =>
          rw [hmac] at hf
          by_cases hchk : (u != b && t != b &&
              (u == d || deadAt (ctx.b hidx).liveIn (k + 4) u) &&
              (t == d || deadAt (ctx.b hidx).liveIn (k + 4) t) &&
              (p == d || deadAt (ctx.b hidx).liveIn (k + 4) p)) = true
          · simp only [hchk, ↓reduceIte] at hf
            cases hf
            simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
              beq_iff_eq] at hcond hchk
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
            exact sim4_ld4x ctx hidx hk4 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
              hk0 hk1 hk2 hk3 (matchAddComm_eq hmac)
              hchk.1.1.1.1 hchk.1.1.1.2 hchk.1.1.2 hchk.1.2 hchk.2 hc'_fused
          · have hcf : (u != b && t != b &&
                (u == d || deadAt (ctx.b hidx).liveIn (k + 4) u) &&
                (t == d || deadAt (ctx.b hidx).liveIn (k + 4) t) &&
                (p == d || deadAt (ctx.b hidx).liveIn (k + 4) p)) = false :=
              Bool.eq_false_iff.mpr hchk
            simp [hcf] at hf
      · have hcf : (u' == u && p' == p && m0 == fullMask64 && m1 == fullMask64 &&
            m2 == fullMask64) = false := Bool.eq_false_iff.mpr hcond
        simp [hcf] at hf
    · next u i imm m0 t u' m1 p a1 a2 m2 v p' =>
      by_cases hcond : (u' == u && p' == p && m0 == fullMask64 &&
          m1 == fullMask64 && m2 == fullMask64) = true
      · simp only [hcond, ↓reduceIte] at hf
        cases hmac : matchAddComm a1 a2 t with
        | none => simp [hmac] at hf
        | some b =>
          rw [hmac] at hf
          by_cases hchk : (u != b && u != v && t != b && t != v &&
              p != v && deadAt (ctx.b hidx).liveIn (k + 4) u &&
              deadAt (ctx.b hidx).liveIn (k + 4) t &&
              deadAt (ctx.b hidx).liveIn (k + 4) p) = true
          · simp only [hchk, ↓reduceIte] at hf
            cases hf
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond hchk
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hcond
            exact sim4_st4x ctx hidx hk4 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
              hk0 hk1 hk2 hk3 (matchAddComm_eq hmac)
              hchk.1.1.1.1.1.1.1 hchk.1.1.1.1.1.1.2 hchk.1.1.1.1.1.2
              hchk.1.1.1.1.2 hchk.1.1.1.2
              hchk.1.1.2 hchk.1.2 hchk.2 hc'_fused
          · have hcf : (u != b && u != v && t != b && t != v &&
                p != v && deadAt (ctx.b hidx).liveIn (k + 4) u &&
                deadAt (ctx.b hidx).liveIn (k + 4) t &&
                deadAt (ctx.b hidx).liveIn (k + 4) p) = false :=
              Bool.eq_false_iff.mpr hchk
            simp [hcf] at hf
      · have hcf : (u' == u && p' == p && m0 == fullMask64 && m1 == fullMask64 &&
            m2 == fullMask64) = false := Bool.eq_false_iff.mpr hcond
        simp [hcf] at hf
    · next p b i m0 v p' m1 o c v' imm c' tgt =>
      by_cases hcond : (p' == p && v' == v && c' == c && m0 == fullMask64 &&
          (m1 &&& 0xff) == 0xff &&
          ((imm == 0 && (o == 8 || o == 9)) || (o == 9 && imm == 1))) = true
      · simp only [hcond, ↓reduceIte] at hf
        split at hf
        · next hbr =>
          cases hf
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond hbr
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hm1⟩, ho⟩ := hcond
          have htgt := htgt_ok tgt (by rcases ho with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
          exact sim4_jv ctx hidx hk4 hs_pc hs'_pc hs_rc hs'_rc hmem hfa hstk hbr_next
            hk0 hk1 hk2 hk3 hm1 ho hbr.1.1 hbr.1.2 hbr.2 htgt
            (by rcases ho with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hc'_fused)
        · cases hf
      · have hcf : (p' == p && v' == v && c' == c && m0 == fullMask64 &&
            (m1 &&& 0xff) == 0xff &&
            ((imm == 0 && (o == 8 || o == 9)) || (o == 9 && imm == 1))) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hcf] at hf
    · cases hf
  · cases hm

/-! ## 3. 3-Instruction Superinstruction Simulation
  (`ld4x`, `st4x`, `ld1x`, `st1x`, `jtst`, `jntst`, `incjlt`) -/

public theorem sim3_ld4x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk3 : k + 3 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 3) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 3) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {t i p a1 a2 d b : Slot} {m : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .shlI t i 2 fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .addM p a1 a2 fullMask64)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .ld4 d p m)
    (hmac : (b = a1 ∧ a2 = t) ∨ (b = a2 ∧ a1 = t))
    (hne_tb : t ≠ b)
    (hd_t : t = d ∨ deadAt (ctx.b hidx).liveIn (k + 3) t = true)
    (hd_p : p = d ∨ deadAt (ctx.b hidx).liveIn (k + 3) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.ld4x d b i 0 m)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2
  replace hwf0 := wf_shlI hwf0; replace hwf1 := wf_addM hwf1; replace hwf2 := wf_ld4 hwf2
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1
  dsimp only [forEachUse] at hlive0 hlive1
  simp only [Bool.and_eq_true] at hlive0 hlive1
  have hb_live1 : ((ctx.b hidx).liveIn.getD (k + 1) #[]).getD b.toNat false = true := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hlive1.1
    · exact hlive1.2
  have hb_wf1 : b.toNat < P.fns[idx].numSlots.toNat := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwf1.2.1
    · exact hwf1.2.2
  have hb_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hb_wf1 hb_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_tb (UInt16.toNat.inj h).symm))
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  have hb_eq := frameAgree_get hfa hb_wf1 hb_live0
  let vt := AVM.frameGet s'.frame i <<< 2
  let vp := AVM.frameGet s'.frame b + vt
  let f1 := AVM.frameSet s.frame t vt
  let f2 := AVM.frameSet f1 p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vt, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_t : AVM.frameGet f1 t = vt :=
    frameGet_frameSet_self vt (by rw [hfa.f_len]; exact hwf0.1)
  have h1_b : AVM.frameGet f1 b = AVM.frameGet s'.frame b := by
    dsimp only [f1]; rw [frameGet_set_ne _ hne_tb.symm, hb_eq]
  have ha12 : AVM.frameGet f1 a1 + AVM.frameGet f1 a2 = vp := by
    rcases hmac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1_b, h1_t]
    · rw [h1_t, h1_b]; exact UInt64.add_comm vt (AVM.frameGet s'.frame b)
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha12, u64_and_fullMask, vp, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_p : AVM.frameGet f2 p = vp :=
    frameGet_frameSet_self vp (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have haddr : vp = AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2) := by rfl
  cases hld :
      AVM.memLoad s'.mem 4 false (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2)) m with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, haddr, hmem, hld]
    exact absurd hrun2 (run_step_trap htrap n2 rs m')
  | some v =>
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := AVM.frameSet f2 d v } := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, haddr, hmem, hld]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' =
        .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.ld4x d b i 0 m) by rw [hs'_pc, hc'_fused]]
      dsimp only [Instr.sem, AVM.dstep]
      simp [hld]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, k + 3, hk3, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], by simp [AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx hk3, ?_⟩
    intro w hw hlive3
    by_cases hwd : w = d.toNat
    · subst hwd
      rw [frameSet_getD_eq (by simp [f2, f1, AVM.frameSet, hfa.f_len]; exact hwf2.1) v,
        frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf2.1) v]
    · have hwt : w ≠ t.toNat := by
        rcases hd_t with rfl | hd_t
        · exact hwd
        · exact deadAt_ne hd_t hlive3
      have hwp : w ≠ p.toNat := by
        rcases hd_p with rfl | hd_p
        · exact hwd
        · exact deadAt_ne hd_p hlive3
      rw [frameSet_getD_ne _ d v hwd, frameSet_getD_ne _ p vp hwp,
        frameSet_getD_ne _ t vt hwt, frameSet_getD_ne _ d v hwd]
      have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) hk3 (by rw [hk2]; rfl) hw hlive3
        (by rw [hk2]; dsimp only [isDefSlot]; exact beq_false_of_ne hwd)
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
        hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwt)
      exact hfa.agree w hw hl0

public theorem sim3_st4x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk3 : k + 3 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 3) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 3) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {t i p a1 a2 v b : Slot}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .shlI t i 2 fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .addM p a1 a2 fullMask64)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .st4 v p)
    (hmac : (b = a1 ∧ a2 = t) ∨ (b = a2 ∧ a1 = t))
    (hne_tb : t ≠ b) (hne_tv : t ≠ v) (hne_pv : p ≠ v)
    (hd_t : deadAt (ctx.b hidx).liveIn (k + 3) t = true)
    (hd_p : deadAt (ctx.b hidx).liveIn (k + 3) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.st4x v b i 0)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2
  replace hwf0 := wf_shlI hwf0; replace hwf1 := wf_addM hwf1; replace hwf2 := wf_st4 hwf2
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have hlive2 := ctx.liveUse_at hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1; rw [hk2] at hlive2
  dsimp only [forEachUse] at hlive0 hlive1 hlive2
  simp only [Bool.and_eq_true] at hlive0 hlive1 hlive2
  have hb_live1 : ((ctx.b hidx).liveIn.getD (k + 1) #[]).getD b.toNat false = true := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hlive1.1
    · exact hlive1.2
  have hb_wf1 : b.toNat < P.fns[idx].numSlots.toNat := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwf1.2.1
    · exact hwf1.2.2
  have hb_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hb_wf1 hb_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_tb (UInt16.toNat.inj h).symm))
  have hv_live1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
    hwf2.1 hlive2.1
    (by rw [hk1]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_pv (UInt16.toNat.inj h).symm))
  have hv_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hwf2.1 hv_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_tv (UInt16.toNat.inj h).symm))
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  have hb_eq := frameAgree_get hfa hb_wf1 hb_live0
  have hv_eq := frameAgree_get hfa hwf2.1 hv_live0
  let vt := AVM.frameGet s'.frame i <<< 2
  let vp := AVM.frameGet s'.frame b + vt
  let f1 := AVM.frameSet s.frame t vt
  let f2 := AVM.frameSet f1 p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vt, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_t : AVM.frameGet f1 t = vt :=
    frameGet_frameSet_self vt (by rw [hfa.f_len]; exact hwf0.1)
  have h1_b : AVM.frameGet f1 b = AVM.frameGet s'.frame b := by
    dsimp only [f1]; rw [frameGet_set_ne _ hne_tb.symm, hb_eq]
  have ha12 : AVM.frameGet f1 a1 + AVM.frameGet f1 a2 = vp := by
    rcases hmac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1_b, h1_t]
    · rw [h1_t, h1_b]; exact UInt64.add_comm vt (AVM.frameGet s'.frame b)
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha12, u64_and_fullMask, vp, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_p : AVM.frameGet f2 p = vp :=
    frameGet_frameSet_self vp (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have h2_v : AVM.frameGet f2 v = AVM.frameGet s'.frame v := by
    dsimp only [f2, f1]; rw [frameGet_set_ne _ hne_pv.symm, frameGet_set_ne _ hne_tv.symm, hv_eq]
  have haddr : vp = AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2) := by rfl
  cases hst : AVM.memStore s'.mem 4 (AVM.frameGet s'.frame b + (AVM.frameGet s'.frame i <<< 2))
      (AVM.frameGet s'.frame v) with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, h2_v, haddr, hmem, hst]
    exact absurd hrun2 (run_step_trap htrap n2 rs m')
  | some m1 =>
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f2, mem := m1 } := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, h2_v, haddr, hmem, hst]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1, mem := m1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.st4x v b i 0) by rw [hs'_pc, hc'_fused]]
      dsimp only [Instr.sem, AVM.dstep]
      simp [hst]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, k + 3, hk3, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len, ctx.liveRow_sz hidx hk3, ?_⟩
    intro w hw hlive3
    have hwt := deadAt_ne hd_t hlive3
    have hwp := deadAt_ne hd_p hlive3
    rw [frameSet_getD_ne _ p vp hwp, frameSet_getD_ne _ t vt hwt]
    have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) hk3 (by rw [hk2]; rfl) hw hlive3
      (by rw [hk2]; rfl)
    have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
      hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
    have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
      hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwt)
    exact hfa.agree w hw hl0

public theorem sim3_ld1x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk3 : k + 3 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 3) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 3) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {u i p a1 a2 d b : Slot} {imm m : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI u i imm fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .addM p a1 a2 fullMask64)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .ld1 d p m)
    (hmac : (b = a1 ∧ a2 = u) ∨ (b = a2 ∧ a1 = u))
    (hne_ub : u ≠ b)
    (hd_u : u = d ∨ deadAt (ctx.b hidx).liveIn (k + 3) u = true)
    (hd_p : p = d ∨ deadAt (ctx.b hidx).liveIn (k + 3) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.ld1x d b i imm m)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2
  replace hwf0 := wf_addI hwf0; replace hwf1 := wf_addM hwf1; replace hwf2 := wf_ld1 hwf2
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1
  dsimp only [forEachUse] at hlive0 hlive1
  simp only [Bool.and_eq_true] at hlive0 hlive1
  have hb_live1 : ((ctx.b hidx).liveIn.getD (k + 1) #[]).getD b.toNat false = true := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hlive1.1
    · exact hlive1.2
  have hb_wf1 : b.toNat < P.fns[idx].numSlots.toNat := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwf1.2.1
    · exact hwf1.2.2
  have hb_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hb_wf1 hb_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_ub (UInt16.toNat.inj h).symm))
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  have hb_eq := frameAgree_get hfa hb_wf1 hb_live0
  let vu := AVM.frameGet s'.frame i + imm
  let vp := AVM.frameGet s'.frame b + vu
  let f1 := AVM.frameSet s.frame u vu
  let f2 := AVM.frameSet f1 p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vu, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_u : AVM.frameGet f1 u = vu := frameGet_frameSet_self vu (by rw [hfa.f_len]; exact hwf0.1)
  have h1_b : AVM.frameGet f1 b = AVM.frameGet s'.frame b := by
    dsimp only [f1]; rw [frameGet_set_ne _ hne_ub.symm, hb_eq]
  have ha12 : AVM.frameGet f1 a1 + AVM.frameGet f1 a2 = vp := by
    rcases hmac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1_b, h1_u]
    · rw [h1_u, h1_b]; exact UInt64.add_comm vu (AVM.frameGet s'.frame b)
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha12, u64_and_fullMask, vp, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_p : AVM.frameGet f2 p = vp :=
    frameGet_frameSet_self vp (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have haddr : vp = AVM.frameGet s'.frame b + AVM.frameGet s'.frame i + imm := by
    dsimp only [vp, vu]; exact (UInt64.add_assoc _ _ _).symm
  cases hld : AVM.memLoad s'.mem 1 false
      (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i + imm) m with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, haddr, hmem, hld]
    exact absurd hrun2 (run_step_trap htrap n2 rs m')
  | some v =>
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := AVM.frameSet f2 d v } := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, haddr, hmem, hld]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' =
        .next { s' with pc := s'.pc + 1, frame := AVM.frameSet s'.frame d v } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.ld1x d b i imm m) by rw [hs'_pc, hc'_fused]]
      dsimp only [Instr.sem, AVM.dstep]
      simp [hld]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, k + 3, hk3, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], by simp [AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx hk3, ?_⟩
    intro w hw hlive3
    by_cases hwd : w = d.toNat
    · subst hwd
      rw [frameSet_getD_eq (by simp [f2, f1, AVM.frameSet, hfa.f_len]; exact hwf2.1) v,
        frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf2.1) v]
    · have hwu : w ≠ u.toNat := by
        rcases hd_u with rfl | hd_u
        · exact hwd
        · exact deadAt_ne hd_u hlive3
      have hwp : w ≠ p.toNat := by
        rcases hd_p with rfl | hd_p
        · exact hwd
        · exact deadAt_ne hd_p hlive3
      rw [frameSet_getD_ne _ d v hwd, frameSet_getD_ne _ p vp hwp,
        frameSet_getD_ne _ u vu hwu, frameSet_getD_ne _ d v hwd]
      have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) hk3 (by rw [hk2]; rfl) hw hlive3
        (by rw [hk2]; dsimp only [isDefSlot]; exact beq_false_of_ne hwd)
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
        hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwu)
      exact hfa.agree w hw hl0

public theorem sim3_st1x {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk3 : k + 3 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 3) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 3) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {u i p a1 a2 v b : Slot} {imm : UInt64}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI u i imm fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .addM p a1 a2 fullMask64)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = .st1 v p)
    (hmac : (b = a1 ∧ a2 = u) ∨ (b = a2 ∧ a1 = u))
    (hne_ub : u ≠ b) (hne_uv : u ≠ v) (hne_pv : p ≠ v)
    (hd_u : deadAt (ctx.b hidx).liveIn (k + 3) u = true)
    (hd_p : deadAt (ctx.b hidx).liveIn (k + 3) p = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (Instr.st1x v b i imm)) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2
  replace hwf0 := wf_addI hwf0; replace hwf1 := wf_addM hwf1; replace hwf2 := wf_st1 hwf2
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have hlive2 := ctx.liveUse_at hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1; rw [hk2] at hlive2
  dsimp only [forEachUse] at hlive0 hlive1 hlive2
  simp only [Bool.and_eq_true] at hlive0 hlive1 hlive2
  have hb_live1 : ((ctx.b hidx).liveIn.getD (k + 1) #[]).getD b.toNat false = true := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hlive1.1
    · exact hlive1.2
  have hb_wf1 : b.toNat < P.fns[idx].numSlots.toNat := by
    rcases hmac with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwf1.2.1
    · exact hwf1.2.2
  have hb_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hb_wf1 hb_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_ub (UInt16.toNat.inj h).symm))
  have hv_live1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
    hwf2.1 hlive2.1
    (by rw [hk1]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_pv (UInt16.toNat.inj h).symm))
  have hv_live0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
    hwf2.1 hv_live1
    (by rw [hk0]; dsimp only [isDefSlot]
        exact beq_false_of_ne (fun h => hne_uv (UInt16.toNat.inj h).symm))
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  have hb_eq := frameAgree_get hfa hb_wf1 hb_live0
  have hv_eq := frameAgree_get hfa hwf2.1 hv_live0
  let vu := AVM.frameGet s'.frame i + imm
  let vp := AVM.frameGet s'.frame b + vu
  let f1 := AVM.frameSet s.frame u vu
  let f2 := AVM.frameSet f1 p vp
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vu, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_u : AVM.frameGet f1 u = vu := frameGet_frameSet_self vu (by rw [hfa.f_len]; exact hwf0.1)
  have h1_b : AVM.frameGet f1 b = AVM.frameGet s'.frame b := by
    dsimp only [f1]; rw [frameGet_set_ne _ hne_ub.symm, hb_eq]
  have ha12 : AVM.frameGet f1 a1 + AVM.frameGet f1 a2 = vp := by
    rcases hmac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h1_b, h1_u]
    · rw [h1_u, h1_b]; exact UInt64.add_comm vu (AVM.frameGet s'.frame b)
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha12, u64_and_fullMask, vp, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_p : AVM.frameGet f2 p = vp :=
    frameGet_frameSet_self vp (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have h2_v : AVM.frameGet f2 v = AVM.frameGet s'.frame v := by
    dsimp only [f2, f1]; rw [frameGet_set_ne _ hne_pv.symm, frameGet_set_ne _ hne_uv.symm, hv_eq]
  have haddr : vp = AVM.frameGet s'.frame b + AVM.frameGet s'.frame i + imm := by
    dsimp only [vp, vu]; exact (UInt64.add_assoc _ _ _).symm
  cases hst : AVM.memStore s'.mem 1 (AVM.frameGet s'.frame b + AVM.frameGet s'.frame i + imm)
      (AVM.frameGet s'.frame v) with
  | none =>
    have htrap :
        AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } = .trap := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, h2_v, haddr, hmem, hst]
    exact absurd hrun2 (run_step_trap htrap n2 rs m')
  | some m1 =>
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f2, mem := m1 } := by
      unfold AVM.step; dsimp only; rw [hc2]; dsimp only [Instr.sem, AVM.dstep]
      simp [h2_p, h2_v, haddr, hmem, hst]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1, mem := m1 } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (.st1x v b i imm) by rw [hs'_pc, hc'_fused]]
      dsimp only [Instr.sem, AVM.dstep]
      simp [hst]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, k + 3, hk3, hbr_next.1, rfl,
      by dsimp only; rw [hbr_next.2]; omega, hs_rc, hs'_rc, rfl, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len, ctx.liveRow_sz hidx hk3, ?_⟩
    intro w hw hlive3
    have hwu := deadAt_ne hd_u hlive3
    have hwp := deadAt_ne hd_p hlive3
    rw [frameSet_getD_ne _ p vp hwp, frameSet_getD_ne _ u vu hwu]
    have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) hk3 (by rw [hk2]; rfl) hw hlive3
      (by rw [hk2]; rfl)
    have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
      hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne hwp)
    have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
      hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwu)
    exact hfa.agree w hw hl0

public theorem sim3_jtst {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk3 : k + 3 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 3) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 3) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {t a c : Slot} {imm : UInt64} {o : CmpCode} {sh : UInt8} {br : Instr} {pos : Bool}
    {tgt : UInt32}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .andI t a imm)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .cmpI o c t 0 sh)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = br)
    (hbr : matchZeroBr? br = some (c, pos, tgt))
    (ho : o = 1 ∨ o = 0)
    (hd_t : deadBr (ctx.b hidx).liveIn (k + 3) (tgt.toNat - P.fns[idx].entry.toNat) t = true)
    (hd_c : deadBr (ctx.b hidx).liveIn (k + 3) (tgt.toNat - P.fns[idx].entry.toNat) c = true)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat
        (if pos == (o == 1) then .jtst a imm tgt else .jntst a imm tgt))) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2
  replace hwf0 := wf_andI hwf0; replace hwf1 := wf_cmpI hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0
  dsimp only [forEachUse] at hlive0
  have ha_eq := frameAgree_get hfa hwf0.2 hlive0
  let vt := AVM.frameGet s'.frame a &&& imm
  let f1 := AVM.frameSet s.frame t vt
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [ha_eq, vt, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_t : AVM.frameGet f1 t = vt := frameGet_frameSet_self vt (by rw [hfa.f_len]; exact hwf0.1)
  let vc := evalCmp o sh vt 0
  let f2 := AVM.frameSet f1 c vc
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [h1_t, vc, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_c : AVM.frameGet f2 c = vc :=
    frameGet_frameSet_self vc (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have hpred : ((vc != 0) == pos) = (if (pos == (o == 1)) then (vt != 0) else (vt == 0)) := by
    dsimp only [vc, evalCmp]; rw [cmpBool_nz]
    cases pos <;> rcases ho with rfl | rfl <;> cases h : (vt == 0) <;>
      (dsimp only [evalCmpBool, bne]; simp [h])
  have htgt32 := tgt_new_u32 ctx hidx htgt_ok.2.1 htgt_ok.2.2
  have hd_off : ∀ w, w < P.fns[idx].numSlots.toNat →
      (((ctx.b hidx).liveIn.getD (k + 3) #[]).getD w false = true →
        f2.getD w 0 = s'.frame.getD w 0 ∧ ((ctx.b hidx).liveIn.getD k #[]).getD w false = true) ∧
      (((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD w false = true →
        f2.getD w 0 = s'.frame.getD w 0 ∧
        ((ctx.b hidx).liveIn.getD k #[]).getD w false = true) := by
    intro w hw
    have hwt := deadBr_ne hd_t (v := w)
    have hwc := deadBr_ne hd_c (v := w)
    constructor
    · intro hl3
      have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) hk3
        (by rw [hk2]; exact matchZeroBr_isTerm hbr) hw hl3
        (by rw [hk2]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
        hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.1 hl3))
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwt.1 hl3))
      rw [frameSet_getD_ne _ c vc (hwc.1 hl3), frameSet_getD_ne _ t vt (hwt.1 hl3)]
      exact ⟨hfa.agree w hw hl0, hl0⟩
    · intro hlt_live
      have hl2 := live_back_tgt ctx hidx (r := k + 2) (by omega)
        (by rw [hk2]; exact matchZeroBr_tgt hbr) hw hlt_live
        (by rw [hk2]; exact matchZeroBr_isDefSlot hbr _ _)
      have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl) hw
        hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.2 hlt_live))
      have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
        hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwt.2 hlt_live))
      rw [frameSet_getD_ne _ c vc (hwc.2 hlt_live), frameSet_getD_ne _ t vt (hwt.2 hlt_live)]
      exact ⟨hfa.agree w hw hl0, hl0⟩
  by_cases hcond : (if (pos == (o == 1)) then (vt != 0) else (vt == 0)) = true
  · have hvc : ((vc != 0) == pos) = true := by rw [hpred, hcond]
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := tgt.toNat, frame := f2 } := by
      unfold AVM.step
      rw [hc2]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h2_c, hvc]
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' = .next
        { s' with pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat } := by
      unfold AVM.step
      have hcf' : ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat
          (if (pos == (o == 1)) then .jtst a imm tgt else .jntst a imm tgt)) := by
        rw [hs'_pc, hc'_fused]
      rw [hcf']; dsimp only
      cases pos <;> rcases ho with rfl | rfl <;>
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp; simp at hcond; simp [vt, hcond]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
      htgt_ok.2.1, htgt_ok.2.2, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx htgt_ok.2.1, fun w hw hlt_l => (hd_off w hw).2 hlt_l |>.1⟩
  · have hcf : (if (pos == (o == 1)) then (vt != 0) else (vt == 0)) = false :=
      Bool.eq_false_iff.mpr hcond
    have hvc : ((vc != 0) == pos) = false := by rw [hpred, hcf]
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f2 } := by
      unfold AVM.step
      rw [hc2]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h2_c, hvc]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1 } := by
      unfold AVM.step
      have hcf' : ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat
          (if (pos == (o == 1)) then .jtst a imm tgt else .jntst a imm tgt)) := by
        rw [hs'_pc, hc'_fused]
      rw [hcf']; dsimp only
      cases pos <;> rcases ho with rfl | rfl <;>
        · dsimp only [remapInstr, Instr.sem, AVM.dstep]; simp; simp at hcf; simp [vt, hcf]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, k + 3, hk3, hbr_next.1, rfl,
      by dsimp only; rw [hs'_pc, hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], hfa.f'_len,
      ctx.liveRow_sz hidx hk3, fun w hw hl3 => (hd_off w hw).1 hl3 |>.1⟩

public theorem sim3_incjlt {P : Prog} (ctx : FuseCtx P) {s s' : AVM.State}
    {idx : Nat} (hidx : idx < P.fns.size) {k : Nat} (hk3 : k + 3 < (ctx.b hidx).slice.size)
    (hs_pc : s.pc = P.fns[idx].entry.toNat + k)
    (hs'_pc : s'.pc = (ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0)
    (hs_rc : s.retCount = P.fns[idx].retCount.toNat)
    (hs'_rc : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfa : FrameAgree P.fns[idx].numSlots.toNat ((ctx.b hidx).liveIn.getD k #[]) s.frame s'.frame)
    (hstk : StackRel_L ctx s.retCount s.stk s'.stk)
    (hbr_next : (ctx.b hidx).bounds.getD (k + 3) false = true ∧
      (ctx.b hidx).pcMap.getD (k + 3) 0 = (ctx.b hidx).pcMap.getD k 0 + 1)
    {i c a b lim : Slot} {o : CmpCode} {sh : UInt8} {br : Instr} {pos : Bool} {tgt : UInt32}
    (hk0 : (ctx.b hidx).slice[k]'(by omega) = .addI i i 1 fullMask64)
    (hk1 : (ctx.b hidx).slice[k + 1]'(by omega) = .cmp o c a b sh)
    (hk2 : (ctx.b hidx).slice[k + 2]'(by omega) = br)
    (hbr : matchZeroBr? br = some (c, pos, tgt))
    (hne_ci : c ≠ i)
    (hlim : (pos = true ∧ ((o = 2 ∧ a = i ∧ lim = b) ∨ (o = 4 ∧ b = i ∧ lim = a))) ∨
      (pos = false ∧ ((o = 5 ∧ a = i ∧ lim = b) ∨ (o = 3 ∧ b = i ∧ lim = a))))
    (hd_c : deadBr (ctx.b hidx).liveIn (k + 3) (tgt.toNat - P.fns[idx].entry.toNat) c = true)
    (htgt_ok : P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.b hidx).slice.size ∧
      (ctx.b hidx).bounds.getD (tgt.toNat - P.fns[idx].entry.toNat) false = true)
    (hc'_fused : ctx.P'.code[(ctx.fn' hidx).entry.toNat + (ctx.b hidx).pcMap.getD k 0]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat (ctx.fn' hidx).entry.toNat
        (.incjlt i lim tgt))) :
    ∀ n rs m', AVM.run P n s = .done rs m' →
      ∃ s₁ s₁' n_rem, n_rem < n ∧ AVM.run P n_rem s₁ = .done rs m' ∧
        AVM.step ctx.P' s' = .next s₁' ∧ StateRel_L ctx s₁ s₁' := by
  intro n rs m' hrun
  have ⟨hc0, hwf0⟩ := ctx.code_get hidx (by omega : k < (ctx.b hidx).slice.size)
  have ⟨hc1, hwf1⟩ := ctx.code_get hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  have ⟨hc2, hwf2⟩ := ctx.code_get hidx (by omega : k + 2 < (ctx.b hidx).slice.size)
  rw [hk0] at hc0 hwf0; rw [hk1] at hc1 hwf1; rw [hk2] at hc2 hwf2
  replace hwf0 := wf_addI hwf0; replace hwf1 := wf_cmp hwf1
  have hlive0 := ctx.liveUse_at hidx (by omega : k < (ctx.b hidx).slice.size)
  have hlive1 := ctx.liveUse_at hidx (by omega : k + 1 < (ctx.b hidx).slice.size)
  rw [hk0] at hlive0; rw [hk1] at hlive1
  dsimp only [forEachUse] at hlive0 hlive1
  simp only [Bool.and_eq_true] at hlive0 hlive1
  have hi_eq := frameAgree_get hfa hwf0.2 hlive0
  let vi := AVM.frameGet s'.frame i + 1
  let f1 := AVM.frameSet s.frame i vi
  let f1' := AVM.frameSet s'.frame i vi
  have hs0 :
      AVM.step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
    unfold AVM.step; rw [hs_pc, hc0]; dsimp only [Instr.sem, AVM.dstep]
    simp [hi_eq, u64_and_fullMask, vi, f1]; omega
  obtain ⟨n1, rfl, _, hrun1⟩ := run_step_next hs0 n rs m' hrun
  have h1_i : AVM.frameGet f1 i = vi := frameGet_frameSet_self vi (by rw [hfa.f_len]; exact hwf0.1)
  have hlim_live1 : ((ctx.b hidx).liveIn.getD (k + 1) #[]).getD lim.toNat false = true := by
    rcases hlim with ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact hlive1.2
    · exact hlive1.1
    · exact hlive1.2
    · exact hlive1.1
  have hlim_wf1 : lim.toNat < P.fns[idx].numSlots.toNat := by
    rcases hlim with ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩
    · exact hwf1.2.2
    · exact hwf1.2.1
    · exact hwf1.2.2
    · exact hwf1.2.1
  have hlim_eq : AVM.frameGet f1 lim = AVM.frameGet f1' lim := by
    by_cases hli : lim = i
    · subst hli
      rw [h1_i]; exact (frameGet_frameSet_self vi (by rw [hfa.f'_len]; exact hwf0.1)).symm
    · have hlim_l0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl)
        hlim_wf1 hlim_live1
        (by rw [hk0]; dsimp only [isDefSlot]
            exact beq_false_of_ne (fun h => hli (UInt16.toNat.inj h)))
      dsimp only [f1, f1']
      rw [frameGet_set_ne _ hli, frameGet_set_ne _ hli]
      exact frameAgree_get hfa hlim_wf1 hlim_l0
  let vlim := AVM.frameGet f1' lim
  let vc := evalCmp o sh (AVM.frameGet f1 a) (AVM.frameGet f1 b)
  let f2 := AVM.frameSet f1 c vc
  have hs1 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } =
      .next { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } := by
    unfold AVM.step; dsimp only; rw [hc1]; dsimp only [Instr.sem, AVM.dstep]
    simp [vc, f2]; omega
  obtain ⟨n2, rfl, _, hrun2⟩ := run_step_next hs1 n1 rs m' hrun1
  have h2_c : AVM.frameGet f2 c = vc :=
    frameGet_frameSet_self vc (by rw [frameSet_length, hfa.f_len]; exact hwf1.1)
  have hpred : ((vc != 0) == pos) = decide (vi < vlim) := by
    dsimp only [vc, evalCmp]; rw [cmpBool_nz]
    rcases hlim with ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ |
        ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · rw [h1_i, hlim_eq]; rfl
    · rw [h1_i, hlim_eq]; rfl
    · rw [h1_i, hlim_eq, show AVM.frameGet f1' lim = vlim from rfl]
      dsimp only [evalCmpBool]
      by_cases hlt : vi < vlim
      · have hnl : ¬ (vlim ≤ vi) := by
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [UInt64.le_iff_toNat_le]; omega
        simp [hlt, hnl]
      · have hle : vlim ≤ vi := by
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [UInt64.le_iff_toNat_le]; omega
        simp [hlt, hle]
    · rw [h1_i, hlim_eq, show AVM.frameGet f1' lim = vlim from rfl]
      dsimp only [evalCmpBool]
      by_cases hlt : vi < vlim
      · have hnl : ¬ (vlim ≤ vi) := by
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [UInt64.le_iff_toNat_le]; omega
        simp [hlt, hnl]
      · have hle : vlim ≤ vi := by
          rw [UInt64.lt_iff_toNat_lt] at hlt
          rw [UInt64.le_iff_toNat_le]; omega
        simp [hlt, hle]
  have htgt32 := tgt_new_u32 ctx hidx htgt_ok.2.1 htgt_ok.2.2
  have hd_off : ∀ w, w < P.fns[idx].numSlots.toNat →
      (((ctx.b hidx).liveIn.getD (k + 3) #[]).getD w false = true →
        f2.getD w 0 = f1'.getD w 0) ∧
      (((ctx.b hidx).liveIn.getD (tgt.toNat - P.fns[idx].entry.toNat) #[]).getD w false = true →
        f2.getD w 0 = f1'.getD w 0) := by
    intro w hw
    have hwc := deadBr_ne hd_c (v := w)
    constructor
    · intro hl3
      rw [frameSet_getD_ne _ c vc (hwc.1 hl3)]
      by_cases hwi : w = i.toNat
      · subst hwi
        rw [frameSet_getD_eq (by rw [hfa.f_len]; exact hwf0.1) vi,
          frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf0.1) vi]
      · rw [frameSet_getD_ne _ i vi hwi, frameSet_getD_ne _ i vi hwi]
        have hl2 := live_back_fall ctx hidx (r := k + 2) (by omega) hk3
          (by rw [hk2]; exact matchZeroBr_isTerm hbr) hw hl3
          (by rw [hk2]; exact matchZeroBr_isDefSlot hbr _ _)
        have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
          hw hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.1 hl3))
        have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
          hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwi)
        exact hfa.agree w hw hl0
    · intro hlt_live
      rw [frameSet_getD_ne _ c vc (hwc.2 hlt_live)]
      by_cases hwi : w = i.toNat
      · subst hwi
        rw [frameSet_getD_eq (by rw [hfa.f_len]; exact hwf0.1) vi,
          frameSet_getD_eq (by rw [hfa.f'_len]; exact hwf0.1) vi]
      · rw [frameSet_getD_ne _ i vi hwi, frameSet_getD_ne _ i vi hwi]
        have hl2 := live_back_tgt ctx hidx (r := k + 2) (by omega)
          (by rw [hk2]; exact matchZeroBr_tgt hbr) hw hlt_live
          (by rw [hk2]; exact matchZeroBr_isDefSlot hbr _ _)
        have hl1 := live_back_fall ctx hidx (r := k + 1) (by omega) (by omega) (by rw [hk1]; rfl)
          hw hl2 (by rw [hk1]; dsimp only [isDefSlot]; exact beq_false_of_ne (hwc.2 hlt_live))
        have hl0 := live_back_fall ctx hidx (r := k) (by omega) (by omega) (by rw [hk0]; rfl) hw
          hl1 (by rw [hk0]; dsimp only [isDefSlot]; exact beq_false_of_ne hwi)
        exact hfa.agree w hw hl0
  by_cases hlt : vi < vlim
  · have hvc : ((vc != 0) == pos) = true := by rw [hpred]; exact decide_eq_true hlt
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := tgt.toNat, frame := f2 } := by
      unfold AVM.step
      rw [hc2]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h2_c, hvc]
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' = .next { s' with
        pc := (UInt32.ofNat ((ctx.fn' hidx).entry.toNat +
          (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0)).toNat
        frame := f1' } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (.incjlt i lim tgt)) by rw [hs'_pc, hc'_fused]]
      dsimp only [remapInstr, Instr.sem, AVM.dstep]
      simp [vi, f1', vlim, hlt]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, tgt.toNat - P.fns[idx].entry.toNat,
      htgt_ok.2.1, htgt_ok.2.2, by dsimp only; omega, htgt32, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], by simp [f1', AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx htgt_ok.2.1, fun w hw hlt_l => (hd_off w hw).2 hlt_l⟩
  · have hvc : ((vc != 0) == pos) = false := by rw [hpred]; exact decide_eq_false hlt
    have hs2 : AVM.step P { s with pc := P.fns[idx].entry.toNat + (k + 2), frame := f2 } =
        .next { s with pc := P.fns[idx].entry.toNat + (k + 3), frame := f2 } := by
      unfold AVM.step
      rw [hc2]; dsimp only
      rw [matchZeroBr_dstep hbr]; simp [h2_c, hvc]; omega
    obtain ⟨n3, rfl, _, hrun3⟩ := run_step_next hs2 n2 rs m' hrun2
    have hs' : AVM.step ctx.P' s' = .next { s' with pc := s'.pc + 1, frame := f1' } := by
      unfold AVM.step
      rw [show ctx.P'.code[s'.pc]? = some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
          (ctx.fn' hidx).entry.toNat (.incjlt i lim tgt)) by rw [hs'_pc, hc'_fused]]
      dsimp only [remapInstr, Instr.sem, AVM.dstep]
      simp [vi, f1', vlim, hlt]
    refine ⟨_, _, n3, by omega, hrun3, hs', idx, hidx, k + 3, hk3, hbr_next.1, rfl,
      by dsimp only; rw [hs'_pc, hbr_next.2]; omega, hs_rc, hs'_rc, hmem, ?_, hstk⟩
    refine ⟨by simp [f2, f1, AVM.frameSet, hfa.f_len], by simp [f1', AVM.frameSet, hfa.f'_len],
      ctx.liveRow_sz hidx hk3, fun w hw hl3 => (hd_off w hw).1 hl3⟩

end LeanQbe.T.FastInterp
