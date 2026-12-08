module

public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.CodeAtLemmas
public import LeanQbe.T.FastInterp.EnvRelLemmas
public import LeanQbe.T.FastInterp.Word
public import LeanQbe.T.FlatInterp

/-!
# Operator Emitter Execution Helpers (`LeanQbe.T.FastInterp.OpEmitLemmas`)

Generic execution helpers (`reachIn_emit*`) for every emitter shape used by `emitOp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## Generic Emitter Execution Helpers -/

theorem reachIn_emitMovI_zero {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (t : Ty) (r : Val t) (hr : encVal r = 0)
    (hcode : CodeSliceAt P.code s.pc [.movI (UInt16.ofNat vs.length) 0])
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + 1 ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    ∃ frame',
      ReachIn P 1 s { s with pc := s.pc + 1, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t]) (r, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hwf0 := codeSliceAt_wf hwf hcode hlo (by simpa only [List.length_singleton] using hhi)
    (List.mem_singleton.mpr rfl)
  dsimp only [Instr.wf] at hwf0
  simp only [decide_eq_true_eq] at hwf0
  rw [u16_toNat_ofNat_lt (by omega)] at hwf0
  have hget := codeSliceAt_singleton_get hcode
  let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0
  have hdstep : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) 0).sem s =
      .next { s with pc := s.pc + 1, frame := frame' } := rfl
  refine ⟨frame', reachIn_dstep hget hdstep, by simp [frame', frameSet_length, hlen],
    by omega, ?_, fun k hk => ?_⟩
  · have hc := envRel_cons hrel (by omega) (by omega) t r
    simpa [pushTup, frame', hr] using hc
  · dsimp only [frame', AVM.frameSet]
    exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)

theorem reachIn_emitMovI2_zero {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (t0 t1 : Ty) (r0 : Val t0) (r1 : Val t1) (hr0 : encVal r0 = 0) (hr1 : encVal r1 = 0)
    (hcode : CodeSliceAt P.code s.pc
      [.movI (UInt16.ofNat vs.length) 0, .movI (UInt16.ofNat (vs.length + 1)) 0])
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + 2 ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) :
    ∃ frame',
      ReachIn P 2 s { s with pc := s.pc + 2, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t0, t1]) (r0, r1, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hwf0 := codeSliceAt_idx_wf hwf hcode hlo
    (by simpa only [List.length_cons, List.length_nil] using hhi)
    (i := 0) (by simp)
  have hwf1 := codeSliceAt_idx_wf hwf hcode hlo
    (by simpa only [List.length_cons, List.length_nil] using hhi)
    (i := 1) (by simp)
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, Instr.wf] at hwf0 hwf1
  simp only [decide_eq_true_eq] at hwf0 hwf1
  rw [u16_toNat_ofNat_lt (by omega)] at hwf0
  rw [u16_toNat_ofNat_lt (by omega)] at hwf1
  have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) 0])
    (ys := [.movI (UInt16.ofNat (vs.length + 1)) 0]) hcode
  have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) 0])
    (ys := [.movI (UInt16.ofNat (vs.length + 1)) 0]) hcode
  simp only [List.length_singleton] at hc1
  let s1 : AVM.State :=
    { s with pc := s.pc + 1, frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) 0 }
  let frame' := AVM.frameSet s1.frame (UInt16.ofNat (vs.length + 1)) 0
  have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) 0).sem s = .next s1 := rfl
  have hd1 : AVM.dstep P (Instr.movI (UInt16.ofNat (vs.length + 1)) 0).sem s1 =
      .next { s1 with pc := s1.pc + 1, frame := frame' } := rfl
  have hreach := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
    (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
  have heq_st : { s1 with pc := s1.pc + 1, frame := frame' } =
      { s with pc := s.pc + 2, frame := frame' } := by
    simp [s1, Nat.add_assoc]
  rw [heq_st] at hreach
  refine ⟨frame', hreach, by simp [frame', s1, frameSet_length, hlen], by omega, ?_, fun k hk => ?_⟩
  · have hc0' := envRel_cons hrel (by omega) (by omega) t0 r0
    rw [hr0] at hc0'
    have hc1' := envRel_cons hc0'
      (by rw [frameSet_length, hlen]; simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) t1 r1
    simp only [List.length_cons, hr1] at hc1'
    exact hc1'
  · dsimp only [frame', s1, AVM.frameSet]
    rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
      List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]

theorem reachIn_emitMoveArg {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {ta tr : Ty} (a : Arg K ta) (va : Val ta) (vr : Val tr) (hval : encVal vr = encVal va)
    (hcode : CodeSliceAt P.code s.pc (emitMoveArg vs.length a))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + 1 ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (hev : evalArg vs a = some va) :
    ∃ frame',
      ReachIn P 1 s { s with pc := s.pc + 1, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
  cases a with
  | var i =>
    dsimp only [emitMoveArg, jumpSrcOfArg, emitSrcMove] at hcode hhi
    have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
    dsimp only [Instr.wf] at hwf0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
    rw [u16_toNat_ofNat_lt (by omega)] at hwf0
    have hget := codeSliceAt_singleton_get hcode
    have hl := envRel_lookupV hrel (by omega) hev
    have hdstep : AVM.dstep P (Instr.mov (UInt16.ofNat vs.length) (slotOf vs.length i)).sem s =
        .next { s with pc := s.pc + 1, frame := frame' } := by
      dsimp only [Instr.sem, AVM.dstep]
      rw [hl, ← hval]; rfl
    refine ⟨frame', reachIn_dstep hget hdstep, by simp [frame', frameSet_length, hlen],
      by omega, envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
    dsimp only [frame', AVM.frameSet]
    exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
  | imm c =>
    dsimp only [evalArg] at hev
    have hce := Option.some.inj hev; subst c
    dsimp only [emitMoveArg, jumpSrcOfArg, emitSrcMove] at hcode hhi
    have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
    dsimp only [Instr.wf] at hwf0
    simp only [decide_eq_true_eq] at hwf0
    have hget := codeSliceAt_singleton_get hcode
    rw [u16_toNat_ofNat_lt (by omega)] at hwf0
    have hdstep : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
        .next { s with pc := s.pc + 1, frame := frame' } := by
      dsimp only [Instr.sem, AVM.dstep]
      rw [← hval]
    refine ⟨frame', reachIn_dstep hget hdstep, by simp [frame', frameSet_length, hlen],
      by omega, envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
    dsimp only [frame', AVM.frameSet]
    exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)

theorem reachIn_materializeArg_ex {P : Prog} {s : AVM.State} {vs : List ((t : Ty) × Val t)}
    {scratch numSlots : Nat} {t : Ty} {a : Arg K t} {v : Val t}
    (hcode : CodeSliceAt P.code s.pc (materializeArg vs.length scratch a).1)
    (hrel : EnvRel vs s.frame)
    (ha : evalArg vs a = some v)
    (hsc_ge : vs.length ≤ scratch)
    (hsc_lt : scratch + argImmCost a ≤ numSlots)
    (h65 : numSlots < 65536)
    (hlen : s.frame.length = numSlots) :
    let res := materializeArg vs.length scratch a
    ∃ s',
      ReachIn P (argImmCost a) s s' ∧
      s'.pc = s.pc + argImmCost a ∧
      s'.stk = s.stk ∧
      s'.mem = s.mem ∧
      s'.retCount = s.retCount ∧
      s'.frame.length = numSlots ∧
      EnvRel vs s'.frame ∧
      (∀ k, k < scratch → s'.frame[k]? = s.frame[k]?) ∧
      AVM.frameGet s'.frame res.2.1 = encVal v ∧
      res.2.2 = scratch + argImmCost a := by
  have h := reachIn_materializeArg hcode hrel ha hsc_ge hsc_lt h65 hlen
  dsimp only at h
  cases a with
  | var i =>
    dsimp only [materializeArg, argImmCost] at h ⊢
    exact ⟨s, h.1, rfl, rfl, rfl, rfl, hlen, h.2.2.2.2.2.1, fun _ _ => rfl, h.2.2.2.2.2.2.2.1, rfl⟩
  | imm c =>
    dsimp only [materializeArg, argImmCost] at h ⊢
    exact ⟨_, h.1, rfl, rfl, rfl, rfl, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, rfl⟩

theorem reachIn_emitUnary {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {ta tr : Ty} (a : Arg K ta) (va : Val ta) (vr : Val tr)
    (mk : Slot → Slot → Instr) (f : UInt64 → UInt64)
    (hsem : ∀ d sa, (mk d sa).sem = .un f d sa)
    (hdwf : ∀ d sa, (mk d sa).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hf : f (encVal va) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitUnary vs.length a mk))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitUnary vs.length a mk).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (hev : evalArg vs a = some va) :
    ∃ frame',
      ReachIn P (emitUnary vs.length a mk).length s
        { s with pc := s.pc + (emitUnary vs.length a mk).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitUnary vs.length a mk).length = argImmCost a + 1 :=
    emitUnary_length vs.length a mk
  dsimp only [emitUnary] at hcode
  have h1 := codeSliceAt_append_left hcode
  have h2 := codeSliceAt_append_right hcode
  have hlen1 := materializeArg_length vs.length vs.length a
  have hwfLast := codeSliceAt_wf hwf h2 (by omega)
    (by rw [hlenTot] at hhi; rw [hlen1]; exact hhi)
    (List.mem_singleton.mpr rfl)
  have hltNum := hdwf _ _ hwfLast
  rw [u16_toNat_ofNat_lt (by omega)] at hltNum
  have hmat := reachIn_materializeArg_ex h1 hrel hev (Nat.le_refl _)
    (by cases a <;> dsimp only [argImmCost] <;> omega) h65 hlen
  dsimp only at hmat
  rcases hmat with ⟨s1, hrmat, hpc1, hstk, hmem, hrc, hflen, hrel1, hpres, hfget, _⟩
  let frame' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
  have hget2 := codeSliceAt_singleton_get (by simpa only [hlen1, ← hpc1] using h2)
  have hd2 : AVM.dstep P
      (mk (UInt16.ofNat vs.length) (materializeArg vs.length vs.length a).2.1).sem s1 =
      .next { s1 with pc := s1.pc + 1, frame := frame' } := by
    rw [hsem]
    dsimp only [AVM.dstep]
    rw [hfget, hf]
  have hcomb := reachIn_trans hrmat (reachIn_dstep hget2 hd2)
  have heq_st : { s1 with pc := s1.pc + 1, frame := frame' } =
      { s with pc := s.pc + (argImmCost a + 1), frame := frame' } := by
    simp only [hpc1, hstk, hmem, hrc, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  refine ⟨frame', hcomb, by simp [frame', frameSet_length, hflen], by omega, ?_, fun k hk => ?_⟩
  · exact envRel_cons hrel1 (by omega) (by omega) tr vr
  · dsimp only [frame', AVM.frameSet]
    rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
    exact hpres k hk

theorem reachIn_emitBinComm {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t tr : Ty} (a b : Arg K t) (va vb : Val t) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt64 → Instr)
    (f : UInt64 → UInt64 → UInt64)
    (hsemRR : ∀ d sa sb, (mkRR d sa sb).sem = .bin f d sa sb)
    (hsemRI : ∀ d sa imm, (mkRI d sa imm).sem = .binI f d sa imm)
    (hdwfRR : ∀ d sa sb, (mkRR d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hdwfRI : ∀ d sa imm, (mkRI d sa imm).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hf : f (encVal va) (encVal vb) = encVal vr)
    (hf_swap : f (encVal vb) (encVal va) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitBinComm vs.length a b mkRR mkRI))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitBinComm vs.length a b mkRR mkRI).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitBinComm vs.length a b mkRR mkRI).length s
        { s with pc := s.pc + (emitBinComm vs.length a b mkRR mkRI).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
  cases a with
  | var i =>
    cases b with
    | imm c =>
      dsimp only [emitBinComm] at hcode hhi ⊢
      dsimp only [evalArg] at hevb; have hce := Option.some.inj hevb; subst c
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      have hltNum := hdwfRI _ _ _ hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hdstep : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (slotOf vs.length i)
          (encVal vb)).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        rw [hsemRI]; dsimp only [AVM.dstep]
        rw [envRel_lookupV hrel (by omega) heva, hf]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
    | var j =>
      dsimp only [emitBinComm] at hcode hhi ⊢
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      have hltNum := hdwfRR _ _ _ hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hdstep : AVM.dstep P (mkRR (UInt16.ofNat vs.length) (slotOf vs.length i)
          (slotOf vs.length j)).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        rw [hsemRR]; dsimp only [AVM.dstep]
        rw [envRel_lookupV hrel (by omega) heva, envRel_lookupV hrel (by omega) hevb, hf]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
  | imm c =>
    cases b with
    | var j =>
      dsimp only [emitBinComm] at hcode hhi ⊢
      dsimp only [evalArg] at heva; have hce := Option.some.inj heva; subst c
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      have hltNum := hdwfRI _ _ _ hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hdstep : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (slotOf vs.length j)
          (encVal va)).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        rw [hsemRI]; dsimp only [AVM.dstep]
        rw [envRel_lookupV hrel (by omega) hevb, hf_swap]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
    | imm c2 =>
      dsimp only [emitBinComm] at hcode hhi ⊢
      dsimp only [evalArg] at heva hevb
      have hce1 := Option.some.inj heva; subst c
      have hce2 := Option.some.inj hevb; subst c2
      have hwf1 := codeSliceAt_idx_wf hwf hcode hlo hhi (i := 1) (by simp)
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hwf1
      have hltNum := hdwfRI _ _ _ hwf1
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (encVal vb)]) hcode
      have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (encVal vb)]) hcode
      simp only [List.length_singleton] at hc1
      let s1 : AVM.State :=
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va) }
      let frame'' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
      have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
          .next s1 := rfl
      have hd1 : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
          (encVal vb)).sem s1 =
          .next { s1 with pc := s1.pc + 1, frame := frame'' } := by
        rw [hsemRI]; dsimp only [AVM.dstep]
        rw [frameGet_frameSet_self (encVal va)
          (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega), hf]
      have hcomb := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
        (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
      have heq_st : { s1 with pc := s1.pc + 1, frame := frame'' } =
          { s with pc := s.pc + 2, frame := frame'' } := by
        simp [s1, Nat.add_assoc]
      rw [heq_st] at hcomb
      have hrel1 := envRel_frameSet_ge hrel (s := UInt16.ofNat vs.length)
        (by rw [u16_toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (encVal va)
      refine ⟨frame'', hcomb, by simp [frame'', s1, frameSet_length, hlen], by omega,
        envRel_cons hrel1 (by rw [frameSet_length, hlen]; omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame'', s1, AVM.frameSet]
      rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
        List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]

theorem reachIn_emitBinNonComm {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t tr : Ty} (a b : Arg K t) (va vb : Val t) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt64 → Instr)
    (f : UInt64 → UInt64 → UInt64)
    (hsemRR : ∀ d sa sb, (mkRR d sa sb).sem = .bin f d sa sb)
    (hsemRI : ∀ d sa imm, (mkRI d sa imm).sem = .binI f d sa imm)
    (hdwfRR : ∀ d sa sb, (mkRR d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hdwfRI : ∀ d sa imm, (mkRI d sa imm).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hf : f (encVal va) (encVal vb) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitBinNonComm vs.length a b mkRR mkRI))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitBinNonComm vs.length a b mkRR mkRI).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitBinNonComm vs.length a b mkRR mkRI).length s
        { s with pc := s.pc + (emitBinNonComm vs.length a b mkRR mkRI).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
  cases a with
  | var i =>
    cases b with
    | imm c =>
      dsimp only [emitBinNonComm] at hcode hhi ⊢
      dsimp only [evalArg] at hevb; have hce := Option.some.inj hevb; subst c
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      have hltNum := hdwfRI _ _ _ hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hdstep : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (slotOf vs.length i)
          (encVal vb)).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        rw [hsemRI]; dsimp only [AVM.dstep]
        rw [envRel_lookupV hrel (by omega) heva, hf]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
    | var j =>
      dsimp only [emitBinNonComm] at hcode hhi ⊢
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      have hltNum := hdwfRR _ _ _ hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hdstep : AVM.dstep P (mkRR (UInt16.ofNat vs.length) (slotOf vs.length i)
          (slotOf vs.length j)).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        rw [hsemRR]; dsimp only [AVM.dstep]
        rw [envRel_lookupV hrel (by omega) heva, envRel_lookupV hrel (by omega) hevb, hf]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
  | imm c =>
    cases b with
    | var j =>
      dsimp only [emitBinNonComm] at hcode hhi ⊢
      dsimp only [evalArg] at heva; have hce := Option.some.inj heva; subst c
      have hwf1 := codeSliceAt_idx_wf hwf hcode hlo hhi (i := 1) (by simp)
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hwf1
      have hltNum := hdwfRR _ _ _ hwf1
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [mkRR (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (slotOf vs.length j)]) hcode
      have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [mkRR (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (slotOf vs.length j)]) hcode
      simp only [List.length_singleton] at hc1
      let s1 : AVM.State :=
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va) }
      let frame'' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
      have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
          .next s1 := rfl
      have hrel1 := envRel_frameSet_ge hrel (s := UInt16.ofNat vs.length)
        (by rw [u16_toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (encVal va)
      have hslotj : AVM.frameGet s1.frame (slotOf vs.length j) = encVal vb := by
        exact envRel_lookupV hrel1 (by omega) hevb
      have hd1 : AVM.dstep P (mkRR (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
          (slotOf vs.length j)).sem s1 =
          .next { s1 with pc := s1.pc + 1, frame := frame'' } := by
        rw [hsemRR]; dsimp only [AVM.dstep]
        rw [frameGet_frameSet_self (encVal va) (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega),
          hslotj, hf]
      have hcomb := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
        (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
      have heq_st : { s1 with pc := s1.pc + 1, frame := frame'' } =
          { s with pc := s.pc + 2, frame := frame'' } := by
        simp [s1, Nat.add_assoc]
      rw [heq_st] at hcomb
      refine ⟨frame'', hcomb, by simp [frame'', s1, frameSet_length, hlen], by omega,
        envRel_cons hrel1 (by rw [frameSet_length, hlen]; omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame'', s1, AVM.frameSet]
      rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
        List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
    | imm c2 =>
      dsimp only [emitBinNonComm] at hcode hhi ⊢
      dsimp only [evalArg] at heva hevb
      have hce1 := Option.some.inj heva; subst c
      have hce2 := Option.some.inj hevb; subst c2
      have hwf1 := codeSliceAt_idx_wf hwf hcode hlo hhi (i := 1) (by simp)
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hwf1
      have hltNum := hdwfRI _ _ _ hwf1
      rw [u16_toNat_ofNat_lt (by omega)] at hltNum
      have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (encVal vb)]) hcode
      have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (encVal vb)]) hcode
      simp only [List.length_singleton] at hc1
      let s1 : AVM.State :=
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va) }
      let frame'' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
      have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
          .next s1 := rfl
      have hd1 : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
          (encVal vb)).sem s1 =
          .next { s1 with pc := s1.pc + 1, frame := frame'' } := by
        rw [hsemRI]; dsimp only [AVM.dstep]
        rw [frameGet_frameSet_self (encVal va)
          (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega), hf]
      have hcomb := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
        (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
      have heq_st : { s1 with pc := s1.pc + 1, frame := frame'' } =
          { s with pc := s.pc + 2, frame := frame'' } := by
        simp [s1, Nat.add_assoc]
      rw [heq_st] at hcomb
      have hrel1 := envRel_frameSet_ge hrel (s := UInt16.ofNat vs.length)
        (by rw [u16_toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (encVal va)
      refine ⟨frame'', hcomb, by simp [frame'', s1, frameSet_length, hlen], by omega,
        envRel_cons hrel1 (by rw [frameSet_length, hlen]; omega) (by omega) tr vr, fun k hk => ?_⟩
      dsimp only [frame'', s1, AVM.frameSet]
      rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
        List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]

theorem reachIn_emitShift {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (hn : n ≤ 64) (a b : Arg K (.bits n)) (va vb vr : Val (.bits n))
    (mkRR : Slot → Slot → Slot → Instr) (mkRI : Slot → Slot → UInt8 → Instr)
    (fRR : UInt64 → UInt64 → UInt64) (fRI : UInt8 → UInt64 → UInt64)
    (hsemRR : ∀ d sa sb, (mkRR d sa sb).sem = .bin fRR d sa sb)
    (hsemRI : ∀ d sa amt, (mkRI d sa amt).sem = .un (fRI amt) d sa)
    (hdwfRR : ∀ d sa sb, (mkRR d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hdwfRI : ∀ d sa amt, (mkRI d sa amt).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hzero : n = 0 → encVal vr = 0)
    (hfRR : 0 < n → fRR (encVal va) (encVal vb) = encVal vr)
    (hfRI : 0 < n → fRI (UInt8.ofNat (vb.toNat % n)) (encVal va) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitShift vs.length n a b mkRR mkRI))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitShift vs.length n a b mkRR mkRI).length ≤
      info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitShift vs.length n a b mkRR mkRI).length s
        { s with pc := s.pc + (emitShift vs.length n a b mkRR mkRI).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  by_cases hn0 : n = 0
  · subst hn0
    dsimp only [emitShift] at hcode hhi ⊢
    simp only [beq_self_eq_true, ↓reduceIte] at hcode hhi ⊢
    exact reachIn_emitMovI_zero hwf h65 s vs (.bits 0) vr (hzero rfl) hcode hlo hhi
      hrel hdepth hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne : (n == 0) = false := beq_false_of_ne hn0
    dsimp only [emitShift] at hcode hhi ⊢
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcode hhi ⊢
    cases a with
    | var i =>
      cases b with
      | imm c =>
        dsimp only [evalArg] at hevb; have hce := Option.some.inj hevb; subst c
        have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
        have hltNum := hdwfRI _ _ _ hwf0
        rw [u16_toNat_ofNat_lt (by omega)] at hltNum
        let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
        have hdstep : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (slotOf vs.length i)
            (UInt8.ofNat (vb.toNat % n))).sem s =
            .next { s with pc := s.pc + 1, frame := frame' } := by
          rw [hsemRI]; dsimp only [AVM.dstep]
          rw [envRel_lookupV hrel (by omega) heva, hfRI hpos]
        refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
          by simp [frame', frameSet_length, hlen], by omega,
          envRel_cons hrel (by omega) (by omega) (.bits n) vr, fun k hk => ?_⟩
        dsimp only [frame', AVM.frameSet]
        exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
      | var j =>
        have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
        have hltNum := hdwfRR _ _ _ hwf0
        rw [u16_toNat_ofNat_lt (by omega)] at hltNum
        let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
        have hdstep : AVM.dstep P (mkRR (UInt16.ofNat vs.length) (slotOf vs.length i)
            (slotOf vs.length j)).sem s =
            .next { s with pc := s.pc + 1, frame := frame' } := by
          rw [hsemRR]; dsimp only [AVM.dstep]
          rw [envRel_lookupV hrel (by omega) heva, envRel_lookupV hrel (by omega) hevb, hfRR hpos]
        refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
          by simp [frame', frameSet_length, hlen], by omega,
          envRel_cons hrel (by omega) (by omega) (.bits n) vr, fun k hk => ?_⟩
        dsimp only [frame', AVM.frameSet]
        exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
    | imm c1 =>
      cases b with
      | var j =>
        dsimp only [evalArg] at heva; have hce := Option.some.inj heva; subst c1
        have hwf1 := codeSliceAt_idx_wf hwf hcode hlo hhi (i := 1) (by simp)
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hwf1
        have hltNum := hdwfRR _ _ _ hwf1
        rw [u16_toNat_ofNat_lt (by omega)] at hltNum
        have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
          (ys := [mkRR (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (slotOf vs.length j)]) hcode
        have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
          (ys := [mkRR (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (slotOf vs.length j)]) hcode
        simp only [List.length_singleton] at hc1
        let s1 : AVM.State :=
          { s with
            pc := s.pc + 1
            frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va) }
        let frame' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
        have hrel1 := envRel_frameSet_ge hrel (s := UInt16.ofNat vs.length)
          (by rw [u16_toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (encVal va)
        have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
            .next s1 := rfl
        have hd1 : AVM.dstep P (mkRR (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (slotOf vs.length j)).sem s1 =
            .next { s1 with pc := s1.pc + 1, frame := frame' } := by
          rw [hsemRR]; dsimp only [AVM.dstep]
          rw [frameGet_frameSet_self (encVal va)
              (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega),
            envRel_lookupV hrel1 (by omega) hevb, hfRR hpos]
        have hcomb := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
          (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
        have heq_st : { s1 with pc := s1.pc + 1, frame := frame' } =
            { s with pc := s.pc + 2, frame := frame' } := by
          simp [s1, Nat.add_assoc]
        rw [heq_st] at hcomb
        refine ⟨frame', hcomb, by simp [frame', s1, frameSet_length, hlen], by omega,
          envRel_cons hrel1 (by rw [frameSet_length, hlen]; omega) (by omega) (.bits n) vr,
          fun k hk => ?_⟩
        dsimp only [frame', s1, AVM.frameSet]
        rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
          List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]
      | imm c2 =>
        dsimp only [evalArg] at heva hevb
        have hce1 := Option.some.inj heva; subst c1
        have hce2 := Option.some.inj hevb; subst c2
        have hwf1 := codeSliceAt_idx_wf hwf hcode hlo hhi (i := 1) (by simp)
        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hwf1
        have hltNum := hdwfRI _ _ _ hwf1
        rw [u16_toNat_ofNat_lt (by omega)] at hltNum
        have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
          (ys := [mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (UInt8.ofNat (vb.toNat % n))]) hcode
        have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
          (ys := [mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (UInt8.ofNat (vb.toNat % n))]) hcode
        simp only [List.length_singleton] at hc1
        let s1 : AVM.State :=
          { s with
            pc := s.pc + 1
            frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va) }
        let frame' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
        have hrel1 := envRel_frameSet_ge hrel (s := UInt16.ofNat vs.length)
          (by rw [u16_toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (encVal va)
        have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
            .next s1 := rfl
        have hd1 : AVM.dstep P (mkRI (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
            (UInt8.ofNat (vb.toNat % n))).sem s1 =
            .next { s1 with pc := s1.pc + 1, frame := frame' } := by
          rw [hsemRI]; dsimp only [AVM.dstep]
          rw [frameGet_frameSet_self (encVal va)
              (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega),
            hfRI hpos]
        have hcomb := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
          (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
        have heq_st : { s1 with pc := s1.pc + 1, frame := frame' } =
            { s with pc := s.pc + 2, frame := frame' } := by
          simp [s1, Nat.add_assoc]
        rw [heq_st] at hcomb
        refine ⟨frame', hcomb, by simp [frame', s1, frameSet_length, hlen], by omega,
          envRel_cons hrel1 (by rw [frameSet_length, hlen]; omega) (by omega) (.bits n) vr,
          fun k hk => ?_⟩
        dsimp only [frame', s1, AVM.frameSet]
        rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
          List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]

theorem reachIn_emitCmp {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (o : CmpOp) {t dst : Ty} (_ : dst = t.mask) (sh : UInt8)
    (a b : Arg K t) (va vb : Val t) (vr : Val dst)
    (hf1 : evalCmp (cmpCode o) sh (encVal va) (encVal vb) = encVal vr)
    (hf2 : evalCmp (cmpCode o.swap) sh (encVal vb) (encVal va) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitCmp vs.length o sh a b))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitCmp vs.length o sh a b).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitCmp vs.length o sh a b).length s
        { s with pc := s.pc + (emitCmp vs.length o sh a b).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [dst]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  let frame' := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
  cases a with
  | var i =>
    cases b with
    | imm c =>
      dsimp only [emitCmp] at hcode hhi ⊢
      dsimp only [evalArg] at hevb; have hce := Option.some.inj hevb; subst c
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      dsimp only [Instr.wf] at hwf0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hwf0
      have hdstep : AVM.dstep P (Instr.cmpI (cmpCode o) (UInt16.ofNat vs.length)
          (slotOf vs.length i) (encVal vb) sh).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        dsimp only [Instr.sem, AVM.dstep]
        rw [envRel_lookupV hrel (by omega) heva, hf1]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) dst vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
    | var j =>
      dsimp only [emitCmp] at hcode hhi ⊢
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      dsimp only [Instr.wf] at hwf0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hwf0
      have hdstep : AVM.dstep P (Instr.cmp (cmpCode o) (UInt16.ofNat vs.length)
          (slotOf vs.length i) (slotOf vs.length j) sh).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        dsimp only [Instr.sem, AVM.dstep]
        rw [envRel_lookupV hrel (by omega) heva, envRel_lookupV hrel (by omega) hevb, hf1]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) dst vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
  | imm c =>
    cases b with
    | var j =>
      dsimp only [emitCmp] at hcode hhi ⊢
      dsimp only [evalArg] at heva; have hce := Option.some.inj heva; subst c
      have hwf0 := codeSliceAt_wf hwf hcode hlo hhi (List.mem_singleton.mpr rfl)
      dsimp only [Instr.wf] at hwf0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf0
      rw [u16_toNat_ofNat_lt (by omega)] at hwf0
      have hdstep : AVM.dstep P (Instr.cmpI (cmpCode o.swap) (UInt16.ofNat vs.length)
          (slotOf vs.length j) (encVal va) sh).sem s =
          .next { s with pc := s.pc + 1, frame := frame' } := by
        dsimp only [Instr.sem, AVM.dstep]
        rw [envRel_lookupV hrel (by omega) hevb, hf2]
      refine ⟨frame', reachIn_dstep (codeSliceAt_singleton_get hcode) hdstep,
        by simp [frame', frameSet_length, hlen], by omega,
        envRel_cons hrel (by omega) (by omega) dst vr, fun k hk => ?_⟩
      dsimp only [frame', AVM.frameSet]
      exact List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)
    | imm c2 =>
      dsimp only [emitCmp] at hcode hhi ⊢
      dsimp only [evalArg] at heva hevb
      have hce1 := Option.some.inj heva; subst c
      have hce2 := Option.some.inj hevb; subst c2
      have hwf1 := codeSliceAt_idx_wf hwf hcode hlo hhi (i := 1) (by simp)
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, Instr.wf] at hwf1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf1
      rw [u16_toNat_ofNat_lt (by omega)] at hwf1
      have hc0 := codeSliceAt_append_left (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [.cmpI (cmpCode o) (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (encVal vb) sh])
        hcode
      have hc1 := codeSliceAt_append_right (xs := [.movI (UInt16.ofNat vs.length) (encVal va)])
        (ys := [.cmpI (cmpCode o) (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (encVal vb) sh])
        hcode
      simp only [List.length_singleton] at hc1
      let s1 : AVM.State :=
        { s with
          pc := s.pc + 1
          frame := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal va) }
      let frame'' := AVM.frameSet s1.frame (UInt16.ofNat vs.length) (encVal vr)
      have hrel1 := envRel_frameSet_ge hrel (s := UInt16.ofNat vs.length)
        (by rw [u16_toNat_ofNat_lt (by omega)]; exact Nat.le_refl _) (encVal va)
      have hd0 : AVM.dstep P (Instr.movI (UInt16.ofNat vs.length) (encVal va)).sem s =
          .next s1 := rfl
      have hd1 : AVM.dstep P (Instr.cmpI (cmpCode o) (UInt16.ofNat vs.length)
          (UInt16.ofNat vs.length) (encVal vb) sh).sem s1 =
          .next { s1 with pc := s1.pc + 1, frame := frame'' } := by
        dsimp only [Instr.sem, AVM.dstep]
        rw [frameGet_frameSet_self (encVal va) (by rw [u16_toNat_ofNat_lt (by omega), hlen]; omega),
          hf1]
      have hcomb := reachIn_trans (reachIn_dstep (codeSliceAt_singleton_get hc0) hd0)
        (reachIn_dstep (codeSliceAt_singleton_get hc1) hd1)
      have heq_st : { s1 with pc := s1.pc + 1, frame := frame'' } =
          { s with pc := s.pc + 2, frame := frame'' } := by
        simp [s1, Nat.add_assoc]
      rw [heq_st] at hcomb
      refine ⟨frame'', hcomb, by simp [frame'', s1, frameSet_length, hlen], by omega,
        envRel_cons hrel1 (by rw [frameSet_length, hlen]; omega) (by omega) dst vr, fun k hk => ?_⟩
      dsimp only [frame'', s1, AVM.frameSet]
      rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
        List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega)]

private theorem materializeArg_step_wf {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (depth scratch pc hi : Nat) {t : Ty} (a : Arg K t)
    (hcode : CodeSliceAt P.code pc (materializeArg depth scratch a).1)
    (hlo : info.entry.toNat ≤ pc) (hhi : pc + argImmCost a ≤ hi)
    (hhi2 : hi ≤ info.entry.toNat + info.codeLen.toNat)
    (hsc : scratch ≤ info.numSlots.toNat) :
    scratch + argImmCost a ≤ info.numSlots.toNat := by
  cases a with
  | var _ => simp [argImmCost]; exact hsc
  | imm c =>
    dsimp only [materializeArg, argImmCost] at hcode hhi ⊢
    have hwf0 := codeSliceAt_wf hwf hcode hlo
      (by simp only [List.length_singleton]; omega) (List.mem_singleton.mpr rfl)
    dsimp only [Instr.wf] at hwf0
    simp only [decide_eq_true_eq] at hwf0
    rw [u16_toNat_ofNat_lt (by omega)] at hwf0
    omega

private theorem materializeArg_slot_lt {vs : List ((t : Ty) × Val t)} {scratch numSlots : Nat}
    {t : Ty} {a : Arg K t} {va : Val t}
    (ha : evalArg vs a = some va) (hle : vs.length ≤ scratch)
    (hsc : scratch + argImmCost a ≤ numSlots)
    (h65 : numSlots < 65536) :
    (materializeArg vs.length scratch a).2.1.toNat < (materializeArg vs.length scratch a).2.2 ∧
      (materializeArg vs.length scratch a).2.2 = scratch + argImmCost a := by
  cases a with
  | var i =>
    have hlt_i : i < vs.length := by
      dsimp only [evalArg, lookupV] at ha
      rw [listGet?_eq_getElem?] at ha
      cases hg : vs[i]? with
      | none => rw [hg] at ha; cases ha
      | some _ =>
        exact Nat.lt_of_not_ge (fun hge => by rw [List.getElem?_eq_none hge] at hg; cases hg)
    dsimp only [materializeArg, argImmCost]
    have hst := slotOf_toNat hlt_i (by omega)
    rw [hst.1]
    exact ⟨by omega, rfl⟩
  | imm _ =>
    dsimp only [materializeArg, argImmCost]
    rw [u16_toNat_ofNat_lt (by omega)]
    exact ⟨by omega, rfl⟩

theorem reachIn_mat2 {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t1 t2 : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2) (hi : Nat)
    (hcode : CodeSliceAt P.code s.pc
      ((materializeArg vs.length vs.length a).1 ++
        (materializeArg vs.length (materializeArg vs.length vs.length a).2.2 b).1))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + argImmCost a + argImmCost b ≤ hi)
    (hhi2 : hi ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    let m1 := materializeArg vs.length vs.length a
    let m2 := materializeArg vs.length m1.2.2 b
    ∃ s2,
      ReachIn P (argImmCost a + argImmCost b) s s2 ∧
      s2.pc = s.pc + argImmCost a + argImmCost b ∧
      s2.stk = s.stk ∧ s2.mem = s.mem ∧ s2.retCount = s.retCount ∧
      s2.frame.length = info.numSlots.toNat ∧
      EnvRel vs s2.frame ∧
      (∀ k, k < vs.length → s2.frame[k]? = s.frame[k]?) ∧
      AVM.frameGet s2.frame m1.2.1 = encVal va ∧
      AVM.frameGet s2.frame m2.2.1 = encVal vb ∧
      m2.2.2 = vs.length + argImmCost a + argImmCost b ∧
      m2.2.2 ≤ info.numSlots.toNat := by
  have h1 := codeSliceAt_append_left hcode
  have h2 := codeSliceAt_append_right hcode
  rw [materializeArg_length] at h2
  have hsc1 : vs.length + argImmCost a ≤ info.numSlots.toNat :=
    materializeArg_step_wf hwf h65 vs.length vs.length s.pc hi a h1 hlo (by omega) hhi2 hdepth
  have hmat1 := reachIn_materializeArg_ex h1 hrel heva (Nat.le_refl _) hsc1 h65 hlen
  dsimp only at hmat1
  rcases hmat1 with ⟨s1, hr1, hpc1, hstk1, hmem1, hrc1, hflen1, hrel1, hpres1, hfget1, hm1eq⟩
  have h2' : CodeSliceAt P.code s1.pc
      (materializeArg vs.length (materializeArg vs.length vs.length a).2.2 b).1 := by
    rw [hpc1]; exact h2
  have hsc2 : (materializeArg vs.length vs.length a).2.2 + argImmCost b ≤ info.numSlots.toNat :=
    materializeArg_step_wf hwf h65 vs.length _ (s.pc + argImmCost a) hi b
      h2 (by omega) (by omega) hhi2 (by rw [hm1eq]; exact hsc1)
  have hmat2 := reachIn_materializeArg_ex h2' hrel1 hevb
    (by rw [hm1eq]; omega) hsc2 h65 hflen1
  dsimp only at hmat2
  rcases hmat2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hflen2, hrel2, hpres2, hfget2, hm2eq⟩
  have hslt1 := materializeArg_slot_lt heva (Nat.le_refl _) hsc1 h65
  have hfget1' : AVM.frameGet s2.frame (materializeArg vs.length vs.length a).2.1 = encVal va := by
    dsimp only [AVM.frameGet, List.getD]
    rw [hpres2 _ hslt1.1]
    exact hfget1
  have hcomb := reachIn_trans hr1 hr2
  refine ⟨s2, hcomb, by rw [hpc2, hpc1, Nat.add_assoc],
    hstk2.trans hstk1, hmem2.trans hmem1, hrc2.trans hrc1, hflen2, hrel2, fun k hk => ?_,
    hfget1', hfget2, by omega, by omega⟩
  rw [hpres2 k (by rw [hm1eq]; omega), hpres1 k hk]

private theorem reachIn_mat3 {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t0 t1 t2 : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (v0 : Val t0) (v1 : Val t1) (v2 : Val t2) (hi : Nat)
    (hcode : CodeSliceAt P.code s.pc
      ((materializeArg vs.length vs.length a0).1 ++
        (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).1 ++
        (materializeArg vs.length (materializeArg vs.length
          (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + argImmCost a0 + argImmCost a1 + argImmCost a2 ≤ hi)
    (hhi2 : hi ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hev0 : evalArg vs a0 = some v0) (hev1 : evalArg vs a1 = some v1)
    (hev2 : evalArg vs a2 = some v2) :
    let m0 := materializeArg vs.length vs.length a0
    let m1 := materializeArg vs.length m0.2.2 a1
    let m2 := materializeArg vs.length m1.2.2 a2
    ∃ s3,
      ReachIn P (argImmCost a0 + argImmCost a1 + argImmCost a2) s s3 ∧
      s3.pc = s.pc + argImmCost a0 + argImmCost a1 + argImmCost a2 ∧
      s3.stk = s.stk ∧ s3.mem = s.mem ∧ s3.retCount = s.retCount ∧
      s3.frame.length = info.numSlots.toNat ∧
      EnvRel vs s3.frame ∧
      (∀ k, k < vs.length → s3.frame[k]? = s.frame[k]?) ∧
      AVM.frameGet s3.frame m0.2.1 = encVal v0 ∧
      AVM.frameGet s3.frame m1.2.1 = encVal v1 ∧
      AVM.frameGet s3.frame m2.2.1 = encVal v2 := by
  have h12 := codeSliceAt_append_left hcode
  have h3 := codeSliceAt_append_right hcode
  rw [List.length_append, materializeArg_length, materializeArg_length] at h3
  have hm2 := reachIn_mat2 hwf h65 s vs a0 a1 v0 v1 hi h12 hlo (by omega) hhi2 hrel hdepth hlen
    hev0 hev1
  dsimp only at hm2
  rcases hm2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hflen2, hrel2, hpres2, hf0, hf1, hm2eq, hsc2⟩
  have h3' : CodeSliceAt P.code s2.pc
      (materializeArg vs.length (materializeArg vs.length
        (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1 := by
    rw [hpc2]; simpa [Nat.add_assoc] using h3
  have hsc3 : (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).2.2 +
      argImmCost a2 ≤ info.numSlots.toNat :=
    materializeArg_step_wf hwf h65 vs.length _ s2.pc hi a2 h3' (by omega) (by omega) hhi2 hsc2
  have hmat3 := reachIn_materializeArg_ex h3' hrel2 hev2 (by rw [hm2eq]; omega) hsc3 h65 hflen2
  dsimp only at hmat3
  rcases hmat3 with ⟨s3, hr3, hpc3, hstk3, hmem3, hrc3, hflen3, hrel3, hpres3, hf2, _⟩
  have hm0 : (materializeArg vs.length vs.length a0).2.2 = vs.length + argImmCost a0 := by
    cases a0 <;> rfl
  have hm0ge : vs.length ≤ (materializeArg vs.length vs.length a0).2.2 := by
    rw [hm0]; omega
  have hsc0 : vs.length + argImmCost a0 ≤ info.numSlots.toNat := by
    rw [hm2eq] at hsc2; omega
  have hsc1 : (materializeArg vs.length vs.length a0).2.2 + argImmCost a1 ≤
      info.numSlots.toNat := by
    rw [hm0]; rw [hm2eq] at hsc2; omega
  have hslt0 := materializeArg_slot_lt hev0 (Nat.le_refl _) hsc0 h65
  have hslt1 := materializeArg_slot_lt hev1 hm0ge hsc1 h65
  have hf0' : AVM.frameGet s3.frame (materializeArg vs.length vs.length a0).2.1 = encVal v0 := by
    dsimp only [AVM.frameGet, List.getD]
    rw [hpres3 _ (by omega)]
    exact hf0
  have hf1' : AVM.frameGet s3.frame (materializeArg vs.length
      (materializeArg vs.length vs.length a0).2.2 a1).2.1 = encVal v1 := by
    dsimp only [AVM.frameGet, List.getD]
    rw [hpres3 _ hslt1.1]
    exact hf1
  have hcomb := reachIn_trans hr2 hr3
  refine ⟨s3, hcomb, by rw [hpc3, hpc2],
    hstk3.trans hstk2, hmem3.trans hmem2, hrc3.trans hrc2, hflen3, hrel3, fun k hk => ?_,
    hf0', hf1', hf2⟩
  rw [hpres3 k (by rw [hm2eq]; omega), hpres2 k hk]

theorem reachIn_emitBinNoImmGen {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t1 t2 tr : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → Instr)
    (hdwf : ∀ d sa sb, (mkRR d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hstep : ∀ s' sa sb, AVM.frameGet s'.frame sa = encVal va →
      AVM.frameGet s'.frame sb = encVal vb →
      AVM.dstep P (mkRR (UInt16.ofNat vs.length) sa sb).sem s' = .next
        { s' with
          pc := s'.pc + 1
          frame := AVM.frameSet s'.frame (UInt16.ofNat vs.length) (encVal vr) })
    (hcode : CodeSliceAt P.code s.pc (emitBinNoImm vs.length a b mkRR))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitBinNoImm vs.length a b mkRR).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitBinNoImm vs.length a b mkRR).length s
        { s with pc := s.pc + (emitBinNoImm vs.length a b mkRR).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitBinNoImm vs.length a b mkRR).length = argImmCost a + argImmCost b + 1 :=
    emitBinNoImm_length vs.length a b mkRR
  dsimp only [emitBinNoImm] at hcode
  have h12 := codeSliceAt_append_left hcode
  have h3 := codeSliceAt_append_right hcode
  simp only [List.length_append, materializeArg_length] at h3
  have hm2 := reachIn_mat2 hwf h65 s vs a b va vb (s.pc + argImmCost a + argImmCost b + 1)
    h12 hlo (by omega) (by rw [hlenTot] at hhi; omega)
    hrel hdepth hlen heva hevb
  dsimp only at hm2
  rcases hm2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hflen2, hrel2, hpres2, hf1, hf2, _, _⟩
  have hwfLast := codeSliceAt_wf hwf (by simpa only [Nat.add_assoc, ← hpc2] using h3)
    (by omega) (by rw [List.length_singleton]; omega) (List.mem_singleton.mpr rfl)
  have hltNum := hdwf _ _ _ hwfLast
  rw [u16_toNat_ofNat_lt (by omega)] at hltNum
  let frame' := AVM.frameSet s2.frame (UInt16.ofNat vs.length) (encVal vr)
  have hget3 := codeSliceAt_singleton_get h3
  rw [← Nat.add_assoc, ← hpc2] at hget3
  have hd3 := hstep s2 _ _ hf1 hf2
  have hcomb := reachIn_trans hr2 (reachIn_dstep hget3 hd3)
  have heq_st : { s2 with pc := s2.pc + 1, frame := frame' } =
      { s with pc := s.pc + (argImmCost a + argImmCost b + 1), frame := frame' } := by
    simp only [hpc2, hstk2, hmem2, hrc2, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  refine ⟨frame', hcomb, by simp [frame', frameSet_length, hflen2], by omega,
    envRel_cons hrel2 (by omega) (by omega) tr vr, fun k hk => ?_⟩
  dsimp only [frame', AVM.frameSet]
  rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega), hpres2 k hk]

theorem reachIn_emitBinNoImm {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t1 t2 tr : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → Instr) (f : UInt64 → UInt64 → UInt64)
    (hsem : ∀ d sa sb, (mkRR d sa sb).sem = .bin f d sa sb)
    (hdwf : ∀ d sa sb, (mkRR d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hf : f (encVal va) (encVal vb) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitBinNoImm vs.length a b mkRR))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitBinNoImm vs.length a b mkRR).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitBinNoImm vs.length a b mkRR).length s
        { s with pc := s.pc + (emitBinNoImm vs.length a b mkRR).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) :=
  reachIn_emitBinNoImmGen hwf h65 s vs a b va vb vr mkRR hdwf
    (fun s' sa sb h1 h2 => by rw [hsem]; dsimp only [AVM.dstep]; rw [h1, h2, hf])
    hcode hlo hhi hrel hdepth hlen heva hevb

theorem reachIn_emitBinNoImm_trap {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t1 t2 tr : Ty} (a : Arg K t1) (b : Arg K t2) (va : Val t1) (vb : Val t2) (vr : Val tr)
    (mkRR : Slot → Slot → Slot → Instr) (f : UInt64 → UInt64 → Option UInt64)
    (hsem : ∀ d sa sb, (mkRR d sa sb).sem = .binTrap f d sa sb)
    (hdwf : ∀ d sa sb, (mkRR d sa sb).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hf : f (encVal va) (encVal vb) = some (encVal vr))
    (hcode : CodeSliceAt P.code s.pc (emitBinNoImm vs.length a b mkRR))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitBinNoImm vs.length a b mkRR).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitBinNoImm vs.length a b mkRR).length s
        { s with pc := s.pc + (emitBinNoImm vs.length a b mkRR).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) :=
  reachIn_emitBinNoImmGen hwf h65 s vs a b va vb vr mkRR hdwf
    (fun s' sa sb h1 h2 => by rw [hsem]; dsimp only [AVM.dstep]; rw [h1, h2, hf])
    hcode hlo hhi hrel hdepth hlen heva hevb

theorem reachIn_emitBin2 {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t t0 t1 : Ty} (a b : Arg K t) (va vb : Val t) (r0 : Val t0) (r1 : Val t1)
    (mk : Slot → Slot → Slot → Slot → Instr) (f : UInt64 → UInt64 → UInt64 × UInt64)
    (hsem : ∀ d0 d1 sa sb, (mk d0 d1 sa sb).sem = .bin2 f d0 d1 sa sb)
    (hdwf : ∀ d0 d1 sa sb, (mk d0 d1 sa sb).wf P.fns info = true →
      d0.toNat < info.numSlots.toNat ∧ d1.toNat < info.numSlots.toNat)
    (hf : f (encVal va) (encVal vb) = (encVal r0, encVal r1))
    (hcode : CodeSliceAt P.code s.pc (emitBin2 vs.length a b mk))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitBin2 vs.length a b mk).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heva : evalArg vs a = some va) (hevb : evalArg vs b = some vb) :
    ∃ frame',
      ReachIn P (emitBin2 vs.length a b mk).length s
        { s with pc := s.pc + (emitBin2 vs.length a b mk).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [t0, t1]) (r0, r1, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitBin2 vs.length a b mk).length = argImmCost a + argImmCost b + 1 :=
    emitBin2_length vs.length a b mk
  dsimp only [emitBin2] at hcode
  have hcode' : CodeSliceAt P.code s.pc (((materializeArg vs.length vs.length a).1 ++
      (materializeArg vs.length (materializeArg vs.length vs.length a).2.2 b).1) ++
      [mk (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
        (materializeArg vs.length vs.length a).2.1
        (materializeArg vs.length (materializeArg vs.length vs.length a).2.2 b).2.1]) := by
    simpa only [List.append_assoc] using hcode
  have h12 := codeSliceAt_append_left hcode'
  have h3 := codeSliceAt_append_right hcode'
  simp only [List.length_append, materializeArg_length] at h3
  have hm2 := reachIn_mat2 hwf h65 s vs a b va vb (s.pc + argImmCost a + argImmCost b + 1)
    h12 hlo (by omega) (by rw [hlenTot] at hhi; omega)
    hrel hdepth hlen heva hevb
  dsimp only at hm2
  rcases hm2 with ⟨s2, hr2, hpc2, hstk2, hmem2, hrc2, hflen2, hrel2, hpres2, hf1, hf2, _, _⟩
  have hwfLast := codeSliceAt_wf hwf (by simpa only [Nat.add_assoc, ← hpc2] using h3)
    (by omega) (by rw [List.length_singleton]; omega) (List.mem_singleton.mpr rfl)
  rcases hdwf _ _ _ _ hwfLast with ⟨hd0, hd1⟩
  rw [u16_toNat_ofNat_lt (by omega)] at hd0
  rw [u16_toNat_ofNat_lt (by omega)] at hd1
  let f1 := AVM.frameSet s2.frame (UInt16.ofNat vs.length) (encVal r0)
  let frame' := AVM.frameSet f1 (UInt16.ofNat (vs.length + 1)) (encVal r1)
  have hget3 := codeSliceAt_singleton_get h3
  rw [← Nat.add_assoc, ← hpc2] at hget3
  have hd3 : AVM.dstep P (mk (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
      (materializeArg vs.length vs.length a).2.1
      (materializeArg vs.length (materializeArg vs.length vs.length a).2.2 b).2.1).sem s2 =
      .next { s2 with pc := s2.pc + 1, frame := frame' } := by
    rw [hsem]; dsimp only [AVM.dstep]
    rw [hf1, hf2, hf]
  have hcomb := reachIn_trans hr2 (reachIn_dstep hget3 hd3)
  have heq_st : { s2 with pc := s2.pc + 1, frame := frame' } =
      { s with pc := s.pc + (argImmCost a + argImmCost b + 1), frame := frame' } := by
    simp only [hpc2, hstk2, hmem2, hrc2, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  have hc0 := envRel_cons hrel2 (by omega) (by omega) t0 r0
  have hc1 := envRel_cons hc0
    (by rw [frameSet_length, hflen2]; simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) t1 r1
  simp only [List.length_cons] at hc1
  refine ⟨frame', hcomb, by simp [frame', f1, frameSet_length, hflen2], by omega, hc1,
    fun k hk => ?_⟩
  dsimp only [frame', f1, AVM.frameSet]
  rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
    List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega), hpres2 k hk]

theorem reachIn_emitTern {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t0 t1 t2 tr : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (v0 : Val t0) (v1 : Val t1) (v2 : Val t2) (vr : Val tr)
    (mk : Slot → Slot → Slot → Slot → Instr) (f : UInt64 → UInt64 → UInt64 → UInt64)
    (hsem : ∀ d s0 s1 s2, (mk d s0 s1 s2).sem = .tern f d s0 s1 s2)
    (hdwf : ∀ d s0 s1 s2, (mk d s0 s1 s2).wf P.fns info = true → d.toNat < info.numSlots.toNat)
    (hf : f (encVal v0) (encVal v1) (encVal v2) = encVal vr)
    (hcode : CodeSliceAt P.code s.pc (emitTern vs.length a0 a1 a2 mk))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitTern vs.length a0 a1 a2 mk).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hev0 : evalArg vs a0 = some v0) (hev1 : evalArg vs a1 = some v1)
    (hev2 : evalArg vs a2 = some v2) :
    ∃ frame',
      ReachIn P (emitTern vs.length a0 a1 a2 mk).length s
        { s with pc := s.pc + (emitTern vs.length a0 a1 a2 mk).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitTern vs.length a0 a1 a2 mk).length =
      argImmCost a0 + argImmCost a1 + argImmCost a2 + 1 := emitTern_length vs.length a0 a1 a2 mk
  dsimp only [emitTern] at hcode
  have h123 := codeSliceAt_append_left (xs := (materializeArg vs.length vs.length a0).1 ++
    (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).1 ++
    (materializeArg vs.length (materializeArg vs.length
      (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1)
    (ys := [_]) (by simpa only [List.append_assoc] using hcode)
  have h4 := codeSliceAt_append_right (xs := (materializeArg vs.length vs.length a0).1 ++
    (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).1 ++
    (materializeArg vs.length (materializeArg vs.length
      (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1)
    (ys := [_]) (by simpa only [List.append_assoc] using hcode)
  simp only [List.length_append, materializeArg_length] at h4
  have hm3 := reachIn_mat3 hwf h65 s vs a0 a1 a2 v0 v1 v2
    (s.pc + argImmCost a0 + argImmCost a1 + argImmCost a2 + 1) h123 hlo (by omega)
    (by rw [hlenTot] at hhi; omega) hrel hdepth hlen hev0 hev1 hev2
  dsimp only at hm3
  rcases hm3 with ⟨s3, hr3, hpc3, hstk3, hmem3, hrc3, hflen3, hrel3, hpres3, hf0, hf1, hf2⟩
  have hwfLast := codeSliceAt_wf hwf
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← hpc3] at h4; exact h4)
    (by omega) (by rw [List.length_singleton]; omega) (List.mem_singleton.mpr rfl)
  have hltNum := hdwf _ _ _ _ hwfLast
  rw [u16_toNat_ofNat_lt (by omega)] at hltNum
  let frame' := AVM.frameSet s3.frame (UInt16.ofNat vs.length) (encVal vr)
  have hget4 := codeSliceAt_singleton_get h4
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← hpc3] at hget4
  have hd4 : AVM.dstep P (mk (UInt16.ofNat vs.length)
      (materializeArg vs.length vs.length a0).2.1
      (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).2.1
      (materializeArg vs.length (materializeArg vs.length
        (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).2.1).sem s3 =
      .next { s3 with pc := s3.pc + 1, frame := frame' } := by
    rw [hsem]; dsimp only [AVM.dstep]
    rw [hf0, hf1, hf2, hf]
  have hcomb := reachIn_trans hr3 (reachIn_dstep hget4 hd4)
  have heq_st : { s3 with pc := s3.pc + 1, frame := frame' } =
      { s with
        pc := s.pc + (argImmCost a0 + argImmCost a1 + argImmCost a2 + 1)
        frame := frame' } := by
    simp only [hpc3, hstk3, hmem3, hrc3, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  refine ⟨frame', hcomb, by simp [frame', frameSet_length, hflen3], by omega,
    envRel_cons hrel3 (by omega) (by omega) tr vr, fun k hk => ?_⟩
  dsimp only [frame', AVM.frameSet]
  rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega), hpres3 k hk]

theorem reachIn_emitTern2 {P : Prog} {info : FnInfo}
    (hwf : wfRange P.code P.fns info info.entry.toNat info.codeLen.toNat = true)
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t0 t1 t2 r0t r1t : Ty} (a0 : Arg K t0) (a1 : Arg K t1) (a2 : Arg K t2)
    (v0 : Val t0) (v1 : Val t1) (v2 : Val t2) (r0 : Val r0t) (r1 : Val r1t)
    (mk : Slot → Slot → Slot → Slot → Slot → Instr)
    (f : UInt64 → UInt64 → UInt64 → UInt64 × UInt64)
    (hsem : ∀ d0 d1 s0 s1 s2, (mk d0 d1 s0 s1 s2).sem = .tern2 f d0 d1 s0 s1 s2)
    (hdwf : ∀ d0 d1 s0 s1 s2, (mk d0 d1 s0 s1 s2).wf P.fns info = true →
      d0.toNat < info.numSlots.toNat ∧ d1.toNat < info.numSlots.toNat)
    (hf : f (encVal v0) (encVal v1) (encVal v2) = (encVal r0, encVal r1))
    (hcode : CodeSliceAt P.code s.pc (emitTern2 vs.length a0 a1 a2 mk))
    (hlo : info.entry.toNat ≤ s.pc)
    (hhi : s.pc + (emitTern2 vs.length a0 a1 a2 mk).length ≤ info.entry.toNat + info.codeLen.toNat)
    (hrel : EnvRel vs s.frame) (hdepth : vs.length ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (hev0 : evalArg vs a0 = some v0) (hev1 : evalArg vs a1 = some v1)
    (hev2 : evalArg vs a2 = some v2) :
    ∃ frame',
      ReachIn P (emitTern2 vs.length a0 a1 a2 mk).length s
        { s with pc := s.pc + (emitTern2 vs.length a0 a1 a2 mk).length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 2 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [r0t, r1t]) (r0, r1, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  have hlenTot : (emitTern2 vs.length a0 a1 a2 mk).length =
      argImmCost a0 + argImmCost a1 + argImmCost a2 + 1 := emitTern2_length vs.length a0 a1 a2 mk
  dsimp only [emitTern2] at hcode
  have h123 := codeSliceAt_append_left (xs := (materializeArg vs.length vs.length a0).1 ++
    (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).1 ++
    (materializeArg vs.length (materializeArg vs.length
      (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1)
    (ys := [_]) (by simpa only [List.append_assoc] using hcode)
  have h4 := codeSliceAt_append_right (xs := (materializeArg vs.length vs.length a0).1 ++
    (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).1 ++
    (materializeArg vs.length (materializeArg vs.length
      (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).1)
    (ys := [_]) (by simpa only [List.append_assoc] using hcode)
  simp only [List.length_append, materializeArg_length] at h4
  have hm3 := reachIn_mat3 hwf h65 s vs a0 a1 a2 v0 v1 v2
    (s.pc + argImmCost a0 + argImmCost a1 + argImmCost a2 + 1) h123 hlo (by omega)
    (by rw [hlenTot] at hhi; omega) hrel hdepth hlen hev0 hev1 hev2
  dsimp only at hm3
  rcases hm3 with ⟨s3, hr3, hpc3, hstk3, hmem3, hrc3, hflen3, hrel3, hpres3, hf0, hf1, hf2⟩
  have hwfLast := codeSliceAt_wf hwf
    (by rw [← Nat.add_assoc, ← Nat.add_assoc, ← hpc3] at h4; exact h4)
    (by omega) (by rw [List.length_singleton]; omega) (List.mem_singleton.mpr rfl)
  rcases hdwf _ _ _ _ _ hwfLast with ⟨hd0, hd1⟩
  rw [u16_toNat_ofNat_lt (by omega)] at hd0
  rw [u16_toNat_ofNat_lt (by omega)] at hd1
  let f1 := AVM.frameSet s3.frame (UInt16.ofNat vs.length) (encVal r0)
  let frame' := AVM.frameSet f1 (UInt16.ofNat (vs.length + 1)) (encVal r1)
  have hget4 := codeSliceAt_singleton_get h4
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← hpc3] at hget4
  have hd4 : AVM.dstep P (mk (UInt16.ofNat vs.length) (UInt16.ofNat (vs.length + 1))
      (materializeArg vs.length vs.length a0).2.1
      (materializeArg vs.length (materializeArg vs.length vs.length a0).2.2 a1).2.1
      (materializeArg vs.length (materializeArg vs.length
        (materializeArg vs.length vs.length a0).2.2 a1).2.2 a2).2.1).sem s3 =
      .next { s3 with pc := s3.pc + 1, frame := frame' } := by
    rw [hsem]; dsimp only [AVM.dstep]
    rw [hf0, hf1, hf2, hf]
  have hcomb := reachIn_trans hr3 (reachIn_dstep hget4 hd4)
  have heq_st : { s3 with pc := s3.pc + 1, frame := frame' } =
      { s with
        pc := s.pc + (argImmCost a0 + argImmCost a1 + argImmCost a2 + 1)
        frame := frame' } := by
    simp only [hpc3, hstk3, hmem3, hrc3, Nat.add_assoc]
  rw [heq_st] at hcomb
  rw [hlenTot]
  have hc0 := envRel_cons hrel3 (by omega) (by omega) r0t r0
  have hc1 := envRel_cons hc0
    (by rw [frameSet_length, hflen3]; simp only [List.length_cons]; omega)
    (by simp only [List.length_cons]; omega) r1t r1
  simp only [List.length_cons] at hc1
  refine ⟨frame', hcomb, by simp [frame', f1, frameSet_length, hflen3], by omega, hc1,
    fun k hk => ?_⟩
  dsimp only [frame', f1, AVM.frameSet]
  rw [List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega),
    List.getElem?_set_ne (by rw [u16_toNat_ofNat_lt (by omega)]; omega), hpres3 k hk]

end LeanQbe.T.FastInterp
