/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatDivKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.LayoutLemmas
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.FuseLemmas
public import LeanQbe.T.FastInterp.CodeLemmas
public import LeanQbe.T.FastInterp.CompileSoundCall
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod

/-!
# `NatDivKernel` Proofs Part 3: `BnDivModAt`, Pipeline Transport & Slice Validator
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 4. `BnDivModAt P fnIdx`, Pipeline Transport & Structural Bytecode Validator -/

/-- Semantic witness that function `fnIdx` (with descriptor `info`) in compiled bytecode `P`
implements `bnDivModSpec`. -/
public structure BnDivModAt (P : Prog) (fnIdx : Nat) (info : FnInfo) : Prop where
  wf : Prog.wf P = true
  closed : P.closed = true
  hname : ∃ nm, P.findFn nm = some fnIdx
  hinfo : P.fns[fnIdx]? = some info
  harity : info.arity = 6
  hret : info.retCount = 0
  hspec : ∀ (a na b nb q r : BitVec 64)
    (aXs bXs qXs rXs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64),
    0 < na.toNat → 0 < nb.toNat →
    na.toNat ≤ aXs.length → nb.toNat ≤ bXs.length →
    na.toNat ≤ qXs.length → nb.toNat ≤ rXs.length →
    bXs[nb.toNat - 1]! ≠ 0#64 →
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m →
    ∃ (steps : Nat) (qXs' rXs' : List (BitVec 64)) (m' : Mem 64),
      AVM.run P steps
        { pc := info.entry.toNat,
          frame := AVM.initFrame info.numSlots.toNat
            [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
             UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r],
          retCount := 0,
          mem := m,
          stk := [] } = .done [] m' ∧
      qXs'.length = qXs.length ∧ rXs'.length = rXs.length ∧
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) ∧
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m'

/-- Build `BnDivModAt P fnIdx info` from any `ModuleOk Γ M` containing `bn_divmod` satisfying
`bnDivModSpec` (reusing `bn_divmod_wp` via `ModuleOk` + `interpFn_terminates_of_wp` +
`compile_sound`, with zero re-verification of restoring division). -/
public theorem bnDivModAt_of_module {Γ : Env} {M : Module} {P : Prog} {fn : Fn}
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hc : compile M = .ok P)
    (hfn : fn ∈ M.fns) (hname : fn.name = "bn_divmod")
    (has : fn.as = [i64, i64, i64, i64, i64, i64]) (hrs : fn.rs = [])
    (hdiv : Γ.Has "bn_divmod" bnDivModSpec) :
    ∃ idx info, P.findFn "bn_divmod" = some idx ∧
      P.fns[idx]? = some info ∧ BnDivModAt P idx info := by
  rcases compile_fn_info hc hfn with
    ⟨idx, info, _, hpfns, _, hfind, _, _, _, _, _, _, _, _, _, harEq, hrcEq, _, _, _⟩
  rw [hname] at hfind
  have har6 : info.arity = 6 := by
    apply UInt16.toNat.inj
    rw [harEq, has]; rfl
  have hrc0 : info.retCount = 0 := by
    apply UInt16.toNat.inj
    rw [hrcEq, hrs]; rfl
  refine ⟨idx, info, hfind, hpfns, ⟨compile_wf hc, compile_closed hc, ⟨"bn_divmod", hfind⟩, hpfns,
    har6, hrc0, ?_⟩⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  let Post : Post [] := fun _ m' =>
    ∃ qXs' rXs', qXs'.length = qXs.length ∧ rXs'.length = rXs.length ∧
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) ∧
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) ∧
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m'
  let args : Tup Val [i64, i64, i64, i64, i64, i64] := (a, na, b, nb, q, r, ())
  have hspecΓ : Γ "bn_divmod" [i64, i64, i64, i64, i64, i64] []
      args m Post (fun _ _ _ _ => False) :=
    hdiv args m Post (fun _ _ _ _ => False)
      ⟨aXs, bXs, qXs, rXs, R, hnaPos, hnbPos, hna, hnb, hnq, hnr, htop, hm,
        fun qXs' rXs' m' hql hrl hqv hrv hm' => ⟨qXs', rXs', hql, hrl, hqv, hrv, hm'⟩⟩
  have hwp : Func.wp (Env.ofModule M Γ) fn.body (has.symm ▸ args) m
      (fun r m' => Post (hrs ▸ r) m') (fun _ _ _ _ => False) := by
    refine hM.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), ?_⟩
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at hname has hrs ⊢
      subst hname; subst has; subst hrs
      exact hspecΓ
  obtain ⟨fuel, res, m', hinterp, hpost⟩ := interpFn_terminates_of_wp hM hext hfn hwp
  obtain ⟨steps, hrun⟩ := compile_sound hc hfn hinterp
  have hencArgs : encTup (has.symm ▸ args) =
      [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
       UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r] := by
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at has ⊢
      subst has
      have hbv : ∀ x : BitVec 64, UInt64.ofNat x.toNat = UInt64.ofBitVec x := fun x =>
        UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by simp))
      simp [args, encTup, encVal, hbv]
  have hencRes : encTup res = [] := by
    cases fn with
    | mk nm as_ rs_ body_ =>
      dsimp only at hrs ⊢
      subst hrs
      cases res; rfl
  rw [hname, hencArgs, hencRes] at hrun
  simp only [AVM.init, hfind, hpfns, hrc0] at hrun
  obtain ⟨qXs', rXs', hql, hrl, hqv, hrv, hm'⟩ := hpost
  exact ⟨steps, qXs', rXs', m', hrun, hql, hrl, hqv, hrv, hm'⟩

/-- `FastInterp.slotAlloc` preserves `BnDivModAt`. -/
public theorem bnDivModAt_slotAlloc {P : Prog} {idx : Nat} {info : FnInfo}
    (h : BnDivModAt P idx info) :
    ∃ info', (slotAlloc P).fns[idx]? = some info' ∧ BnDivModAt (slotAlloc P) idx info' := by
  obtain ⟨nm, hfind⟩ := h.hname
  obtain ⟨hfind', hinfo', har', hrc'⟩ := slotAlloc_fn_spec P nm hfind h.hinfo
  refine ⟨_, hinfo', ⟨slotAlloc_wf P h.wf, slotAlloc_closed P h.closed, ⟨nm, hfind'⟩,
    hinfo', har'.trans h.harity, hrc'.trans h.hret, ?_⟩⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  obtain ⟨steps, qXs', rXs', m', hrun, hql, hrl, hqv, hrv, hm'⟩ :=
    h.hspec a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  have hrunInit : AVM.run P steps (AVM.init P nm
      [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
       UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r] m) = .done [] m' := by
    simp only [AVM.init, hfind, h.hinfo, h.hret]; exact hrun
  obtain ⟨steps', hrun'⟩ := slotAlloc_avm_sim h.wf hrunInit
  unfold AVM.init at hrun'
  rw [hfind'] at hrun'; dsimp only at hrun'
  rw [hinfo'] at hrun'; dsimp only at hrun'
  rw [hrc'.trans h.hret] at hrun'
  exact ⟨steps', qXs', rXs', m', hrun', hql, hrl, hqv, hrv, hm'⟩

/-- `FastInterp.fuse` preserves `BnDivModAt`. -/
public theorem bnDivModAt_fuse {P : Prog} {idx : Nat} {info : FnInfo}
    (h : BnDivModAt P idx info) :
    ∃ info', (fuse P).fns[idx]? = some info' ∧ BnDivModAt (fuse P) idx info' := by
  obtain ⟨nm, hfind⟩ := h.hname
  obtain ⟨hfind', hinfo', har', hrc', _⟩ := fuse_fn_spec P nm hfind h.hinfo
  refine ⟨_, hinfo', ⟨fuse_wf P h.wf, fuse_closed P h.closed, ⟨nm, hfind'⟩,
    hinfo', har'.trans h.harity, hrc'.trans h.hret, ?_⟩⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  obtain ⟨steps, qXs', rXs', m', hrun, hql, hrl, hqv, hrv, hm'⟩ :=
    h.hspec a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  have hrunInit : AVM.run P steps (AVM.init P nm
      [UInt64.ofBitVec a, UInt64.ofBitVec na, UInt64.ofBitVec b,
       UInt64.ofBitVec nb, UInt64.ofBitVec q, UInt64.ofBitVec r] m) = .done [] m' := by
    simp only [AVM.init, hfind, h.hinfo, h.hret]; exact hrun
  obtain ⟨steps', hrun'⟩ := fuse_sound h.wf hrunInit
  unfold AVM.init at hrun'
  rw [hfind'] at hrun'; dsimp only at hrun'
  rw [hinfo'] at hrun'; dsimp only at hrun'
  rw [hrc'.trans h.hret] at hrun'
  exact ⟨steps', qXs', rXs', m', hrun', hql, hrl, hqv, hrv, hm'⟩

private theorem checkCodeSegAtAux_sound (code : Array Instr) (base : Nat) (seg : Array Instr)
    (hle : base + seg.size ≤ code.size) :
    ∀ idx, checkCodeSegAtAux code base seg hle idx = true →
      ∀ i, idx ≤ i → (hi : i < seg.size) → code[base + i]'(by omega) = seg[i]'hi
  | idx, hchk, i, hle_i, hi => by
    unfold checkCodeSegAtAux at hchk
    have hidx : idx < seg.size := Nat.lt_of_le_of_lt hle_i hi
    simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases heq : i = idx
    · subst heq; exact hchk.1
    · exact checkCodeSegAtAux_sound code base seg hle (idx + 1) hchk.2 i (by omega) hi
termination_by idx => seg.size - idx

public theorem checkCodeSegAt_sound {code seg : Array Instr} {base : Nat}
    (h : checkCodeSegAt code base seg = true) :
    ∃ hle : base + seg.size ≤ code.size,
      ∀ i (hi : i < seg.size), code[base + i]'(by omega) = seg[i]'hi := by
  unfold checkCodeSegAt at h
  split at h
  · next hle =>
    exact ⟨hle, fun i hi => checkCodeSegAtAux_sound code base seg hle 0 h i (Nat.zero_le _) hi⟩
  · cases h

private theorem avm_dstep_irrel_nonCall {P1 P2 : Prog} {ins : Instr} {s : AVM.State}
    (hnc : instrNotCall ins = true) :
    AVM.dstep P1 ins.sem s = AVM.dstep P2 ins.sem s := by
  cases ins <;> first | rfl | (simp [instrNotCall] at hnc)
namespace NatDivImpl

public theorem instr_nonCallRet_sem {ins : Instr} (hcr : isCallOrRet ins = false) :
    (∀ fnIdx ab rb, ins.sem ≠ .call fnIdx ab rb) ∧ (∀ rb, ins.sem ≠ .ret rb) := by
  cases ins <;>
    first
    | (simp [isCallOrRet] at hcr; done)
    | exact ⟨fun _ _ _ h => by simp [Instr.sem] at h, fun _ h => by simp [Instr.sem] at h⟩

public theorem dstep_nonCallRet_stk_append (P : Prog) (d : Descr) (s : AVM.State)
    (ext : List AVM.SavedFrame)
    (hnc : ∀ fnIdx ab rb, d ≠ .call fnIdx ab rb) (hnr : ∀ rb, d ≠ .ret rb) :
    match AVM.dstep P d s with
    | .next s1 =>
      AVM.dstep P d { s with stk := s.stk ++ ext } = .next { s1 with stk := s1.stk ++ ext } ∧
      s1.stk = s.stk
    | .done _ _ => False
    | .trap => True := by
  cases d with
  | call fnIdx ab rb => exact False.elim (hnc fnIdx ab rb rfl)
  | ret rb => exact False.elim (hnr rb rfl)
  | trap => trivial
  | const d v => exact ⟨rfl, rfl⟩
  | un f d a => exact ⟨rfl, rfl⟩
  | bin f d a b => exact ⟨rfl, rfl⟩
  | binI f d a imm => exact ⟨rfl, rfl⟩
  | tern f d a b c => exact ⟨rfl, rfl⟩
  | bin2 f d0 d1 a b => exact ⟨rfl, rfl⟩
  | tern2 f d0 d1 a b c => exact ⟨rfl, rfl⟩
  | brc p a b tgt => exact ⟨rfl, rfl⟩
  | brcI p a imm tgt => exact ⟨rfl, rfl⟩
  | incbr i lim tgt => exact ⟨rfl, rfl⟩
  | br cond tgt =>
    cases cond <;> exact ⟨rfl, rfl⟩
  | binTrap f d a b =>
    dsimp only [AVM.dstep]
    cases f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | ld bytes isBool d a m =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem bytes isBool (AVM.frameGet s.frame a) m <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | st bytes v a =>
    dsimp only [AVM.dstep]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | ldx bytes scale d b i disp mask =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem bytes false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp) mask <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | stx bytes scale v b i disp =>
    dsimp only [AVM.dstep]
    cases AVM.memStore s.mem bytes
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp)
        (AVM.frameGet s.frame v) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | ldd bytes d b disp mask =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem bytes false (AVM.frameGet s.frame b + disp) mask <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | std bytes v b disp =>
    dsimp only [AVM.dstep]
    cases AVM.memStore s.mem bytes (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) <;>
      first | trivial | exact ⟨rfl, rfl⟩
  | brv p b i tgt =>
    dsimp only [AVM.dstep]
    cases AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff <;>
      first | trivial | exact ⟨rfl, rfl⟩
end NatDivImpl
open NatDivImpl

private theorem avm_step_nonCall_in_range {P : Prog} {info : FnInfo} {s s1 : AVM.State}
    {ins : Instr} (hcl : P.closed = true) (hfn : info ∈ P.fns.toList)
    (hlen : 0 < info.codeLen.toNat)
    (hlo : info.entry.toNat ≤ s.pc) (hhi : s.pc < info.entry.toNat + info.codeLen.toNat)
    (hget : P.code[s.pc]? = some ins) (hwf : ins.wf P.fns info = true)
    (hnc : instrNotCall ins = true) (hstk : s.stk = [])
    (hstep : AVM.dstep P ins.sem s = .next s1) :
    info.entry.toNat ≤ s1.pc ∧ s1.pc < info.entry.toNat + info.codeLen.toNat ∧ s1.stk = [] := by
  have hfall : ins.isTerminator = false →
      info.entry.toNat ≤ s.pc + 1 ∧ s.pc + 1 < info.entry.toNat + info.codeLen.toNat := fun ht =>
    ⟨by omega, closed_next_in_range (prog_closed_fn hcl hfn) hlen hlo hhi hget ht⟩
  cases ins <;>
    first
    | (simp [instrNotCall] at hnc; done)
    | (simp [Instr.sem, AVM.dstep, hstk] at hstep; done)
    | (simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       exact ⟨hwf.1, hwf.2, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       exact ⟨hf.1, hf.2, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep, AVM.StepResult.next.injEq] at hstep
       rw [← hstep]; dsimp only
       simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       split <;> exact ⟨by omega, by omega, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep] at hstep
       split at hstep
       · cases hstep
       · simp only [AVM.StepResult.next.injEq] at hstep
         rw [← hstep]; dsimp only; exact ⟨hf.1, hf.2, hstk⟩)
    | (have hf := hfall rfl
       simp only [Instr.sem, AVM.dstep] at hstep
       split at hstep
       · cases hstep
       · simp only [AVM.StepResult.next.injEq] at hstep
         rw [← hstep]; dsimp only
         simp only [Instr.wf, tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
         split <;> exact ⟨by omega, by omega, hstk⟩)

private theorem avm_run_leaf_transfer {P0 P : Prog} {info0 : FnInfo}
    (hwf0 : Prog.wf P0 = true) (hcl0 : P0.closed = true) (hfn0 : info0 ∈ P0.fns.toList)
    (hnc : sliceHasNoCalls (extractSlice P0.code info0) = true)
    (hcodeEq : ∀ k, k < info0.codeLen.toNat →
      P.code[info0.entry.toNat + k]? = P0.code[info0.entry.toNat + k]?) :
    ∀ (steps : Nat) (s : AVM.State) {rs : List UInt64} {m' : Mem 64},
      info0.entry.toNat ≤ s.pc →
      s.pc < info0.entry.toNat + info0.codeLen.toNat →
      s.stk = [] →
      AVM.run P0 steps s = .done rs m' →
      AVM.run P steps s = .done rs m' := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ k ih =>
    intro s rs m' hlo hhi hstk hrun
    have ⟨_, hlen, hbound, _, hwfr⟩ := prog_wf_fn_props hwf0 hfn0
    have hpc0 : s.pc < P0.code.size := by omega
    have hget0 : P0.code[s.pc]? = some (P0.code[s.pc]'hpc0) := Array.getElem?_eq_getElem hpc0
    have hgetP : P.code[s.pc]? = some (P0.code[s.pc]'hpc0) := by
      have h1 := hcodeEq (s.pc - info0.entry.toNat) (by omega)
      rw [show info0.entry.toNat + (s.pc - info0.entry.toNat) = s.pc by omega] at h1
      exact h1.trans hget0
    have hsl : (extractSlice P0.code info0)[s.pc - info0.entry.toNat]'(by
        rw [extractSlice_size]; omega) = P0.code[s.pc]'hpc0 := by
      simp [extractSlice, show info0.entry.toNat + (s.pc - info0.entry.toNat) = s.pc by omega, hpc0]
    have hinsNc : instrNotCall (P0.code[s.pc]'hpc0) = true := by
      rw [← hsl]
      unfold sliceHasNoCalls at hnc
      exact Array.all_eq_true.mp hnc (s.pc - info0.entry.toNat) (by rw [extractSlice_size]; omega)
    have hstepEq : AVM.step P s = AVM.step P0 s := by
      unfold AVM.step
      rw [hgetP, hget0]
      exact avm_dstep_irrel_nonCall hinsNc
    unfold AVM.run at hrun ⊢
    rw [hstepEq]
    cases hs : AVM.step P0 s with
    | trap => rw [hs] at hrun; cases hrun
    | done rs1 m1 => rw [hs] at hrun; exact hrun
    | next s1 =>
      rw [hs] at hrun
      obtain ⟨ins', hget', hwfIns'⟩ := wfRange_getElem _ _ _ hwfr hlo hhi
      have hwfIns : (P0.code[s.pc]'hpc0).wf P0.fns info0 = true := by
        have heq := Option.some.inj (hget0.symm.trans hget')
        rwa [heq]
      have hdstep : AVM.dstep P0 (P0.code[s.pc]'hpc0).sem s = .next s1 := by
        unfold AVM.step at hs; rwa [hget0] at hs
      have hprops :=
        avm_step_nonCall_in_range hcl0 hfn0 hlen hlo hhi hget0 hwfIns hinsNc hstk hdstep
      exact ih s1 hprops.1 hprops.2.1 hprops.2.2 hrun

/-- **Structural bytecode-equality transfer (`checkBnDivModSlice`):**
If a verified reference program `P0` has a leaf `bn_divmod` slice (`sliceHasNoCalls = true`, as in
`bignumFiOptMod` after `bignumFiPlan`), then ANY well-formed closed program `P` whose function
`idx` passes `checkBnDivModSlice P idx (extractSlice P0.code info0)` with matching `entry` and
`numSlots` satisfies `BnDivModAt P idx info`. -/
public theorem bnDivModAt_of_checkBnDivModSlice {P0 P : Prog} {idx0 idx : Nat}
    {info0 info : FnInfo} {nm : String}
    (h0 : BnDivModAt P0 idx0 info0)
    (hnc : sliceHasNoCalls (extractSlice P0.code info0) = true)
    (hwf : Prog.wf P = true) (hcl : P.closed = true)
    (hfind : P.findFn nm = some idx)
    (hchk : checkBnDivModSlice P idx (extractSlice P0.code info0) = true)
    (hinfo : P.fns[idx]? = some info)
    (hentry : info.entry = info0.entry) (hslots : info.numSlots = info0.numSlots) :
    BnDivModAt P idx info := by
  unfold checkBnDivModSlice at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨har, hrc⟩, hlenEq⟩, hseg⟩ := hchk
  obtain ⟨hleP, hgetP⟩ := checkCodeSegAt_sound hseg
  have hfn0_mem : info0 ∈ P0.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp h0.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, hbound0, _, _⟩ := prog_wf_fn_props h0.wf hfn0_mem
  have hcodeEq : ∀ k, k < info0.codeLen.toNat →
      P.code[info0.entry.toNat + k]? = P0.code[info0.entry.toNat + k]? := by
    intro k hk
    have hk' : k < (extractSlice P0.code info0).size := by rw [extractSlice_size]; exact hk
    have hleP' : info0.entry.toNat + (extractSlice P0.code info0).size ≤ P.code.size := by
      rw [← hentry]; exact hleP
    have h1 : P.code[info0.entry.toNat + k]'(by omega) = (extractSlice P0.code info0)[k]'hk' := by
      have := hgetP k hk'
      simp only [← hentry]
      exact this
    have hP : P.code[info0.entry.toNat + k]? = some (P.code[info0.entry.toNat + k]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    have hP0 : P0.code[info0.entry.toNat + k]? = some (P0.code[info0.entry.toNat + k]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    rw [hP, hP0, h1]
    simp [extractSlice, show info0.entry.toNat + k < P0.code.size by omega]
  refine ⟨hwf, hcl, ⟨nm, hfind⟩, hinfo, har, hrc, ?_⟩
  intro a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  obtain ⟨steps, qXs', rXs', m', hrun0, hql, hrl, hqv, hrv, hm'⟩ :=
    h0.hspec a na b nb q r aXs bXs qXs rXs R m hnaPos hnbPos hna hnb hnq hnr htop hm
  rw [hentry, hslots]
  have hrunP := avm_run_leaf_transfer h0.wf h0.closed hfn0_mem hnc hcodeEq steps _
    (Nat.le_refl _) (Nat.lt_add_of_pos_right hlenPos) rfl hrun0
  exact ⟨steps, qXs', rXs', m', hrunP, hql, hrl, hqv, hrv, hm'⟩


end LeanQbe.T.FastInterp
