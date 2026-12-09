/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64NatGcd
public import LeanQbe.T.FastInterp.NatGcdKernelLemmas

/-!
# Soundness & Refinement for `Pack64` `NatGcdKernel` (`LeanQbe.T.FastInterp.Pack64NatGcdLemmas`)

Proves `<= std3` (`0` sorry, `0` unsafe) end-to-end relocation-invariant closure transfer and
`Pack64` `stepPackNatGcd` separation-logic refinement (`NatGcdStepRefines` vs `bnNatGcdSpec`):
1. `bnNatGcdAt_of_checkBnNatGcdCanon`: transfers `BnNatGcdAt` from ANY verified reference program
   `P0` matching `checkBnNatGcdCanonWith P0 map0 = true` to ANY well-formed closed program `P`
   passing `checkBnNatGcdCanon P fnIdx = true` at arbitrary function indices and entry PCs.
2. `stepPackNatGcd_refines`: whenever `stepPackNatGcd` dispatches on a validated opcode `130`
   (`.natGcd`) word and `natGcdBankStep` succeeds, the resulting `BankOut` refines `VM.runSafeSlow`
   under `NatGcdStepRefines` (`<= std3`).

Kept separate from `Pack64VM` so `LeanQbePack64VM:shared` stays M1-clean with zero `LeanLCNF`
specification dependencies.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-! ## 1. Static Local-Target Check on `bnNatGcdCanonFns` -/

/-- True iff `ins` may fall through to `pc + 1`. -/
private def instrCanFt : Instr → Bool
  | .jmp _ | .ret _ | .trap => false
  | _ => true

/-- Check that any intra-function branch target in `ins` is `< codeLen`. -/
private def instrTgtLt (codeLen : Nat) : Instr → Bool
  | .jmp t | .jnz _ t | .jeq _ _ t | .jne _ _ t | .jult _ _ t | .juge _ _ t
  | .jeqI _ _ t | .jneI _ _ t | .jtst _ _ t | .jntst _ _ t
  | .jvgt _ _ t | .jvge _ _ t | .jsgt8 _ t | .jslt8 _ t | .incjlt _ _ t =>
    decide (t.toNat < codeLen)
  | _ => true

private theorem bnNatGcdCanon_tgts_lt :
    (bnNatGcdCanonFns.toList.all fun cf =>
      cf.code.toList.all (instrTgtLt cf.code.size)) = true := by
  simp only [bnNatGcdCanonFns, List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  rw [bnNatGcdCanon0_size, bnNatGcdCanon4_size, bnNatGcdCanon0_all, bnNatGcdCanon4_all]
  simp only [Bool.and_eq_true]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem bnNatGcdCanon_nonempty_closed :
    (bnNatGcdCanonFns.toList.all fun cf =>
      decide (0 < cf.code.size) &&
      !(instrCanFt (cf.code.getD (cf.code.size - 1) .trap))) = true := by
  simp only [bnNatGcdCanonFns, List.toList_toArray, List.all_cons, List.all_nil, Bool.and_true]
  rw [bnNatGcdCanon0_last, bnNatGcdCanon4_last, bnNatGcdCanon0_size, bnNatGcdCanon4_size]
  simp only [Bool.and_eq_true]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem canon_size_pos {k : Nat} (hk : k < 7) :
    0 < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size := by
  have hall := List.all_eq_true.mp bnNatGcdCanon_nonempty_closed
    (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk))
    (Array.mem_toList_iff.mpr (Array.getElem_mem _))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall.1

private theorem canon_ft_lt {k off : Nat} (hk : k < 7)
    (hoff : off < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size)
    (hft : instrCanFt
      ((bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[off]'hoff) = true) :
    off + 1 < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size := by
  have hall := List.all_eq_true.mp bnNatGcdCanon_nonempty_closed
    (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk))
    (Array.mem_toList_iff.mpr (Array.getElem_mem _))
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hall
  have hlt : off + 1 < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size ∨
      off = (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size - 1 := by
    omega
  rcases hlt with h | heq
  · exact h
  · exfalso
    have hgd := hall.2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at hgd
    simp only [Option.getD_some] at hgd
    have : (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[off]'hoff =
        (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[
          (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size - 1]'(
            by omega) := by
      congr 1
    rw [this, hgd] at hft
    cases hft

private theorem canon_call_lt7 {k i : Nat} (hk : k < 7)
    (hi : i < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size)
    {c : UInt32} {ab rb : Slot}
    (hins : (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[i]'hi =
      .call c ab rb) : c.toNat < 7 := by
  have hall := List.all_eq_true.mp bnNatGcdCanon_calls_closed
    (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk))
    (Array.mem_toList_iff.mpr (Array.getElem_mem _))
  have hiMem := List.all_eq_true.mp hall _
    (Array.mem_toList_iff.mpr (hins ▸ Array.getElem_mem hi))
  simpa using hiMem

private theorem canon_tgt_lt {k i : Nat} (hk : k < 7)
    (hi : i < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size) :
    instrTgtLt (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size
      ((bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[i]'hi) = true := by
  have hall := List.all_eq_true.mp bnNatGcdCanon_tgts_lt
    (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk))
    (Array.mem_toList_iff.mpr (Array.getElem_mem _))
  exact List.all_eq_true.mp hall _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

/-! ## 2. Relocation-Invariant 7-Function Closure Transfer -/

private def ClosurePcRel (P0 : Prog) (map0 : Array UInt32) (P : Prog) (map1 : Array UInt32)
    (pc0 pc1 : Nat) : Prop :=
  ∃ (k : Nat) (hk : k < 7) (hm0 : k < map0.size) (hm1 : k < map1.size)
    (hf0 : (map0[k]'hm0).toNat < P0.fns.size) (hf1 : (map1[k]'hm1).toNat < P.fns.size)
    (off : Nat),
    off < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size ∧
    pc0 = (P0.fns[(map0[k]'hm0).toNat]'hf0).entry.toNat + off ∧
    pc1 = (P.fns[(map1[k]'hm1).toNat]'hf1).entry.toNat + off

private def ClosureSavedRel (P0 : Prog) (map0 : Array UInt32) (P : Prog) (map1 : Array UInt32)
    (sv0 sv1 : AVM.SavedFrame) : Prop :=
  ClosurePcRel P0 map0 P map1 sv0.pc sv1.pc ∧
  sv0.frame = sv1.frame ∧ sv0.retBase = sv1.retBase ∧ sv0.retCount = sv1.retCount

private inductive ClosureStkRel (P0 : Prog) (map0 : Array UInt32) (P : Prog) (map1 : Array UInt32) :
    List AVM.SavedFrame → List AVM.SavedFrame → Prop where
  | nil : ClosureStkRel P0 map0 P map1 [] []
  | cons {a b as bs} :
    ClosureSavedRel P0 map0 P map1 a b →
    ClosureStkRel P0 map0 P map1 as bs →
    ClosureStkRel P0 map0 P map1 (a :: as) (b :: bs)

private def ClosureStateRel (P0 : Prog) (map0 : Array UInt32) (P : Prog) (map1 : Array UInt32)
    (s0 s1 : AVM.State) : Prop :=
  ClosurePcRel P0 map0 P map1 s0.pc s1.pc ∧
  s0.frame = s1.frame ∧ s0.mem = s1.mem ∧ s0.retCount = s1.retCount ∧
  ClosureStkRel P0 map0 P map1 s0.stk s1.stk

private theorem u32_add_toNat_of_lt {ua ub : UInt32} (hsum : ua.toNat + ub.toNat < 2 ^ 32) :
    (ua + ub).toNat = ua.toNat + ub.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt hsum]

private theorem prog_wf_code_lt32 {P : Prog} (hwf : Prog.wf P = true) :
    P.code.size < 2 ^ 32 := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1.1.1.2

private theorem prog_wf_fn_bound {P : Prog} {idx : Nat} (hwf : Prog.wf P = true)
    (hidx : idx < P.fns.size) :
    (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat ≤ P.code.size := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have h := hwf.2 idx hidx
  simp only [decide_eq_true_eq] at h
  exact h.1.1.2

private def isFallthroughDescr : Descr → Prop
  | .br _ _ | .call _ _ _ | .ret _ | .trap
  | .brc _ _ _ _ | .brcI _ _ _ _ | .brv _ _ _ _ | .incbr _ _ _ => False
  | _ => True

private theorem dstep_fallthrough_step (P0 P : Prog) (d : Descr)
    (hft : isFallthroughDescr d)
    (pc0 pc1 : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64)
    (stk0 stk1 : List AVM.SavedFrame) :
    (AVM.dstep P0 d ⟨pc0, f, rc, m, stk0⟩ = .trap ∧
      AVM.dstep P d ⟨pc1, f, rc, m, stk1⟩ = .trap) ∨
    (∃ f' m',
      AVM.dstep P0 d ⟨pc0, f, rc, m, stk0⟩ = .next ⟨pc0 + 1, f', rc, m', stk0⟩ ∧
      AVM.dstep P d ⟨pc1, f, rc, m, stk1⟩ = .next ⟨pc1 + 1, f', rc, m', stk1⟩) := by
  cases d <;> simp only [isFallthroughDescr] at hft
  all_goals
    first
    | contradiction
    | exact Or.inr ⟨_, _, rfl, rfl⟩
    | (simp only [AVM.dstep]; split
       · exact Or.inl ⟨rfl, rfl⟩
       · exact Or.inr ⟨_, _, rfl, rfl⟩)

private theorem u64_add_neg_eq_sub (x y : UInt64) : x + (0 - y) = x - y := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_sub]
  change (x.toNat + ((UInt64.size - y.toNat + 0) % UInt64.size)) % UInt64.size =
    (UInt64.size - y.toNat + x.toNat) % UInt64.size
  rw [Nat.add_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

private theorem dstep_relocCallInstrEquiv_eq (P : Prog) {actual expected : Instr}
    (heq : relocCallInstrEquiv actual expected = true) (s : AVM.State) :
    AVM.dstep P actual.sem s = AVM.dstep P expected.sem s := by
  unfold relocCallInstrEquiv at heq
  rw [Bool.or_eq_true, beq_iff_eq] at heq
  rcases heq with rfl | hmatch
  · rfl
  · split at hmatch
    · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
      rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmatch
      simp only [Instr.sem, AVM.dstep, u64_add_neg_eq_sub]
    · cases hmatch

private theorem avm_run_reloc_closure_transfer {P0 P : Prog} {map0 map1 : Array UInt32}
    (hwf0 : Prog.wf P0 = true)
    (hwf1 : Prog.wf P = true)
    (h0 : checkBnNatGcdCanonWith P0 map0 = true)
    (h1 : checkBnNatGcdCanonWith P map1 = true) :
    ∀ (steps : Nat) (s0 s1 : AVM.State) {rs : List UInt64} {m' : Mem 64},
      ClosureStateRel P0 map0 P map1 s0 s1 →
      AVM.run P0 steps s0 = .done rs m' →
      AVM.run P steps s1 = .done rs m' := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ h; cases h
  | succ n ih =>
    intro s0 s1 rs m' hrel hrun
    rcases hrel with ⟨⟨k, hk, hm0, hm1, hf0, hf1, off, hoff, hpc0, hpc1⟩, hfr, hmem, hrc, hstk⟩
    obtain ⟨hm0', hf0', hAr0, hRc0, hNs0, hLen0, hSeg0⟩ := checkBnNatGcdCanonWith_slot h0 hk
    obtain ⟨hm1', hf1', hAr1, hRc1, hNs1, hLen1, hSeg1⟩ := checkBnNatGcdCanonWith_slot h1 hk
    obtain ⟨hle0, hcode0⟩ := checkCodeSegRelocCallEquiv_sound hSeg0
    obtain ⟨hle1, hcode1⟩ := checkCodeSegRelocCallEquiv_sound hSeg1
    have hlt32_0 : P0.code.size < 2 ^ 32 := prog_wf_code_lt32 hwf0
    have hlt32_1 : P.code.size < 2 ^ 32 := prog_wf_code_lt32 hwf1
    have hbd0 : (P0.fns[(map0[k]'hm0).toNat]'hf0).entry.toNat +
        (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size ≤
        P0.code.size := by
      have := prog_wf_fn_bound hwf0 hf0; omega
    have hbd1 : (P.fns[(map1[k]'hm1).toNat]'hf1).entry.toNat +
        (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size ≤
        P.code.size := by
      have := prog_wf_fn_bound hwf1 hf1; omega
    have hget0 : P0.code[s0.pc]? =
        some (P0.code[(P0.fns[(map0[k]'hm0).toNat]'hf0).entry.toNat + off]'(by omega)) := by
      rw [hpc0, Array.getElem?_eq_getElem (by omega)]
    have hget1 : P.code[s1.pc]? =
        some (P.code[(P.fns[(map1[k]'hm1).toNat]'hf1).entry.toNat + off]'(by omega)) := by
      rw [hpc1, Array.getElem?_eq_getElem (by omega)]
    have heq0 := hcode0 off hoff
    have heq1 := hcode1 off hoff
    have htgtRel : ∀ (t : UInt32),
        t.toNat < (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code.size →
        ClosurePcRel P0 map0 P map1
          ((P0.fns[(map0[k]'hm0).toNat]'hf0).entry + t).toNat
          ((P.fns[(map1[k]'hm1).toNat]'hf1).entry + t).toNat := fun t ht =>
      ⟨k, hk, hm0, hm1, hf0, hf1, t.toNat, ht,
        u32_add_toNat_of_lt (by omega),
        u32_add_toNat_of_lt (by omega)⟩
    have htgtOk := canon_tgt_lt hk hoff
    have hftRel : instrCanFt
        ((bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[off]'hoff) = true →
        ClosurePcRel P0 map0 P map1 (s0.pc + 1) (s1.pc + 1) := fun hft =>
      ⟨k, hk, hm0, hm1, hf0, hf1, off + 1, canon_ft_lt hk hoff hft, by omega, by omega⟩
    unfold AVM.run at hrun ⊢
    unfold AVM.step at hrun ⊢
    rw [hget0] at hrun
    rw [hget1]
    dsimp only at hrun ⊢
    rw [dstep_relocCallInstrEquiv_eq P0 heq0] at hrun
    rw [dstep_relocCallInstrEquiv_eq P heq1]
    rcases s0 with ⟨pc0, f0, rc0, m0, stk0⟩
    rcases s1 with ⟨pc1, f1, rc1, m1, stk1⟩
    dsimp only at hfr hmem hrc hstk hpc0 hpc1 hftRel ⊢
    subst hfr; subst hmem; subst hrc
    generalize hins :
      (bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[off]'hoff =
        ins at hrun htgtOk hftRel ⊢
    cases ins with
    | call c ab rb =>
      have hc7 : c.toNat < 7 := canon_call_lt7 hk hoff hins
      obtain ⟨hm0c, hf0c, hAr0c, hRc0c, hNs0c, _, _⟩ := checkBnNatGcdCanonWith_slot h0 hc7
      obtain ⟨hm1c, hf1c, hAr1c, hRc1c, hNs1c, _, _⟩ := checkBnNatGcdCanonWith_slot h1 hc7
      have hgetC0 : map0.getD c.toNat c = map0[c.toNat]'hm0c := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm0c]; rfl
      have hgetC1 : map1.getD c.toNat c = map1[c.toNat]'hm1c := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hm1c]; rfl
      simp only [relocCallInstr, hgetC0, hgetC1, Instr.sem, AVM.dstep,
        Array.getElem?_eq_getElem hf0c, Array.getElem?_eq_getElem hf1c] at hrun ⊢
      have hArEq : (P0.fns[(map0[c.toNat]'hm0c).toNat]'hf0c).arity =
          (P.fns[(map1[c.toNat]'hm1c).toNat]'hf1c).arity := hAr0c.trans hAr1c.symm
      have hNsEq : (P0.fns[(map0[c.toNat]'hm0c).toNat]'hf0c).numSlots =
          (P.fns[(map1[c.toNat]'hm1c).toNat]'hf1c).numSlots := hNs0c.trans hNs1c.symm
      have hRcEq : (P0.fns[(map0[c.toNat]'hm0c).toNat]'hf0c).retCount =
          (P.fns[(map1[c.toNat]'hm1c).toNat]'hf1c).retCount := hRc0c.trans hRc1c.symm
      have hretRel : ClosurePcRel P0 map0 P map1 (pc0 + 1) (pc1 + 1) := hftRel rfl
      have hentRel : ClosurePcRel P0 map0 P map1
          (P0.fns[(map0[c.toNat]'hm0c).toNat]'hf0c).entry.toNat
          (P.fns[(map1[c.toNat]'hm1c).toNat]'hf1c).entry.toNat :=
        ⟨c.toNat, hc7, hm0c, hm1c, hf0c, hf1c, 0, canon_size_pos hc7, by omega, by omega⟩
      refine ih _ _ ?_ hrun
      exact ⟨hentRel, by dsimp only; rw [hNsEq, hArEq], rfl, by dsimp only; rw [hRcEq],
        ClosureStkRel.cons ⟨hretRel, rfl, rfl, rfl⟩ hstk⟩
    | ret rb =>
      simp only [relocCallInstr, relocInstr, Instr.sem, AVM.dstep] at hrun ⊢
      cases hstk with
      | nil => exact hrun
      | cons hhead htail =>
        rcases hhead with ⟨hpSv, hfSv, hrbSv, hrcSv⟩
        dsimp only at hrun ⊢
        rw [hfSv, hrbSv, hrcSv] at hrun
        refine ih _ _ ?_ hrun
        exact ⟨hpSv, rfl, rfl, rfl, htail⟩
    | jmp t =>
      simp only [instrTgtLt, decide_eq_true_eq] at htgtOk
      simp only [relocCallInstr, relocInstr, Instr.sem, AVM.dstep] at hrun ⊢
      refine ih _ _ ?_ hrun
      exact ⟨htgtRel t htgtOk, rfl, rfl, rfl, hstk⟩
    | jnz _ t | jeq _ _ t | jne _ _ t | jult _ _ t | juge _ _ t
    | jeqI _ _ t | jneI _ _ t | jtst _ _ t | jntst _ _ t
    | jsgt8 _ t | jslt8 _ t | incjlt _ _ t =>
      simp only [instrTgtLt, decide_eq_true_eq] at htgtOk
      simp only [relocCallInstr, relocInstr, Instr.sem, AVM.dstep] at hrun ⊢
      split at hrun <;> split <;> try contradiction
      · refine ih _ _ ?_ hrun; exact ⟨htgtRel t htgtOk, rfl, rfl, rfl, hstk⟩
      · refine ih _ _ ?_ hrun; exact ⟨hftRel rfl, rfl, rfl, rfl, hstk⟩
    | jvgt b i t | jvge b i t =>
      simp only [instrTgtLt, decide_eq_true_eq] at htgtOk
      simp only [relocCallInstr, relocInstr, Instr.sem, AVM.dstep] at hrun ⊢
      cases hmld : AVM.memLoad m0 1 false (AVM.frameGet f0 b + AVM.frameGet f0 i) 0xff with
      | none => simp only [hmld] at hrun; cases hrun
      | some v =>
        simp only [hmld] at hrun ⊢
        split at hrun <;> split <;> try contradiction
        · refine ih _ _ ?_ hrun; exact ⟨htgtRel t htgtOk, rfl, rfl, rfl, hstk⟩
        · refine ih _ _ ?_ hrun; exact ⟨hftRel rfl, rfl, rfl, rfl, hstk⟩
    | trap =>
      simp only [relocCallInstr, relocInstr, Instr.sem, AVM.dstep] at hrun
      cases hrun
    | _ =>
      simp only [relocCallInstr, relocInstr] at hrun ⊢
      rcases dstep_fallthrough_step P0 P
          ((bnNatGcdCanonFns[k]'(by rw [bnNatGcdCanonFns_size]; exact hk)).code[off]'hoff).sem
          (by rw [hins]; simp [Instr.sem, isFallthroughDescr])
          pc0 pc1 f0 rc0 m0 stk0 stk1 with ⟨ht0, _⟩ | ⟨f', m'', hn0, hn1⟩
      · rw [hins] at ht0; rw [ht0] at hrun; cases hrun
      · rw [hins] at hn0 hn1; rw [hn0] at hrun; rw [hn1]
        refine ih _ _ ?_ hrun
        exact ⟨hftRel rfl, rfl, rfl, rfl, hstk⟩

/-- **Relocation-invariant `bn_nat_gcd` transfer (`bnNatGcdAt_of_checkBnNatGcdCanon`):**
Transfers `BnNatGcdAt` from any verified reference program `P0` passing
`checkBnNatGcdCanonWith P0 map0 = true` to ANY well-formed closed program `P` passing
`checkBnNatGcdCanon P fnIdx = true` at arbitrary function indices and entry PCs (`<= std3`). -/
public theorem bnNatGcdAt_of_checkBnNatGcdCanon {P0 P : Prog} {idx0 fnIdx : Nat}
    {info0 : FnInfo} {map0 : Array UInt32} {nm : String}
    (h0 : BnNatGcdAt P0 idx0 info0)
    (hmap0 : checkBnNatGcdCanonWith P0 map0 = true)
    (hroot0 : map0[0]? = some (UInt32.ofNat idx0)) (hidx0Lt : idx0 < 65536)
    (hwf : Prog.wf P = true) (hcl : P.closed = true)
    (hfind : P.findFn nm = some fnIdx)
    (hchk : checkBnNatGcdCanon P fnIdx = true) :
    ∃ (hfn : fnIdx < P.fns.size), BnNatGcdAt P fnIdx (P.fns[fnIdx]'hfn) := by
  obtain ⟨hfn, map1, hfnLt, _, hroot1, hmap1, _, _⟩ := checkBnNatGcdCanon_sound hchk
  obtain ⟨hm0, hf0, hAr0, hRc0, hNs0, _, _⟩ :=
    checkBnNatGcdCanonWith_slot hmap0 (k := 0) (by decide)
  obtain ⟨hm1, hf1, hAr1, hRc1, hNs1, _, _⟩ :=
    checkBnNatGcdCanonWith_slot hmap1 (k := 0) (by decide)
  have hto0 : (map0[0]'hm0).toNat = idx0 := by
    rw [Array.getElem?_eq_getElem hm0] at hroot0
    have e := Option.some.inj hroot0
    rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hto1 : (map1[0]'hm1).toNat = fnIdx := by
    rw [Array.getElem?_eq_getElem hm1] at hroot1
    have e := Option.some.inj hroot1
    rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hinfo0Eq : P0.fns[(map0[0]'hm0).toNat]'hf0 = info0 := by
    have h := h0.hinfo
    rw [← hto0, Array.getElem?_eq_getElem hf0] at h
    exact Option.some.inj h
  have hfn1Eq : P.fns[(map1[0]'hm1).toNat]'hf1 = P.fns[fnIdx]'hfn := by
    simp only [hto1]
  have hnsEq : (P.fns[fnIdx]'hfn).numSlots = info0.numSlots := by
    rw [← hfn1Eq, ← hinfo0Eq]; exact hNs1.trans hNs0.symm
  refine ⟨hfn, hwf, hcl, ⟨nm, hfind⟩, Array.getElem?_eq_getElem hfn,
    by rw [← hfn1Eq]; exact hAr1, by rw [← hfn1Eq]; exact hRc1, ?_⟩
  intro rt a b st scr scrLimbs objs aVal bVal R m hwfRt hna hnb hok hm
  obtain ⟨steps, res, st', scrLimbs', objs', m', hrun0, hrest⟩ :=
    h0.hspec rt a b st scr scrLimbs objs aVal bVal R m hwfRt hna hnb hok hm
  have h0Pos : 0 < (bnNatGcdCanonFns[0]'(by rw [bnNatGcdCanonFns_size]; decide)).code.size :=
    canon_size_pos (k := 0) (by decide)
  have hpcRel : ClosurePcRel P0 map0 P map1 info0.entry.toNat (P.fns[fnIdx]'hfn).entry.toNat :=
    ⟨0, by decide, hm0, hm1, hf0, hf1, 0, h0Pos,
      by rw [hinfo0Eq]; omega, by rw [hfn1Eq]; omega⟩
  have hrun1 := avm_run_reloc_closure_transfer h0.wf hwf hmap0 hmap1 steps
    ⟨info0.entry.toNat,
      AVM.initFrame info0.numSlots.toNat [⟨rt⟩, ⟨a⟩, ⟨b⟩], 1, m, []⟩
    ⟨(P.fns[fnIdx]'hfn).entry.toNat,
      AVM.initFrame (P.fns[fnIdx]'hfn).numSlots.toNat [⟨rt⟩, ⟨a⟩, ⟨b⟩], 1, m, []⟩
    ⟨hpcRel, by dsimp only; rw [hnsEq], rfl, rfl, ClosureStkRel.nil⟩ hrun0
  exact ⟨steps, res, st', scrLimbs', objs', m', hrun1, hrest⟩

/-! ## 3. End-to-End `stepPackNatGcd` Refinement Theorem (`<= std3`) -/

/-- **End-to-End `Pack64` `NatGcdKernel` Refinement Theorem (`stepPackNatGcd_refines`):**
Whenever `pp` passes `checkPacked P pp = true`, `pb0 w hf = stdKernelOpcode` (`130`) points to a
validated `.natGcd` entry for `fnIdx` (verified via `bnNatGcdAt_of_checkBnNatGcdCanon` from a
verified reference `P0`), and `natGcdBankStep` succeeds with `some outBank`, `stepPackNatGcd`
returns `bankOutToByte outBank` refining `VM.runSafeSlow` under `NatGcdStepRefines` (`<= std3`). -/
public theorem stepPackNatGcd_refines (P0 P : Prog) (pp : PackedProg)
    {idx0 : Nat} {info0 : FnInfo} {map0 : Array UInt32} {nm : String}
    (h0 : BnNatGcdAt P0 idx0 info0)
    (hmap0 : checkBnNatGcdCanonWith P0 map0 = true)
    (hroot0 : map0[0]? = some (UInt32.ofNat idx0)) (hidx0Lt : idx0 < 65536)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = stdKernelOpcode)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .natGcd)
    (hfind : P.findFn nm = some (pp.stdKernels[kIdx]'hk).fnIdx.toNat)
    {n : Nat} {s0 : VM.State} {rt a b : UInt64} {aStk : List AVM.SavedFrame}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hrc : s0.retCount = 1)
    (hfr : ∀ (hfn : (pp.stdKernels[kIdx]'hk).fnIdx.toNat < P.fns.size),
      FrameRel (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots
        (AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat [rt, a, b])
        s0.hi)
    (hstkR : StackRel P 1 aStk s0.stk)
    (hpsr : PackStateRel P s0 ⟨pcByte >>> 3, hi, mem, bank⟩)
    (href : MemRefines s0.mem m)
    (hwfRt : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hok : natGcdOk aVal bVal scrLimbs.length st)
    (hmInv : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    {outBank : BankOut}
    (hbstep : natGcdBankStep hi mem bank
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some outBank) :
    stepPackNatGcd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp hstk =
      bankOutToByte outBank ∧
    match outBank with
    | .done rs mem' =>
      ∃ resVM memVM,
        (∀ (hsh : VM.SafeHalts P s0),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = ([resVM], memVM)) ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.done rs mem') (.done [resVM] memVM)
    | .next pc' hi' mem' bank' =>
      ∃ (mStep : Nat) (sFast sVM : VM.State),
        mStep < n ∧ VM.SafeHaltsIn P mStep sVM ∧
        PackStateRel P sFast ⟨pc', hi', mem', bank'⟩ ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.next sFast) (.next sVM) := by
  have hm := (checkPacked_sound hchk).1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  obtain ⟨hk', _, hfn', hword⟩ := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  have hkSame : (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat = kIdx := by
    subst hw; rw [← pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]; exact hkEq
  simp only [hkSame] at hfn' hword
  rw [hdesc] at hword
  obtain ⟨hwf, hcl, hpcEnt, hcanon⟩ := checkStdKernelWord_natGcd hword
  have hclP : P.closed = true := by rw [← progClosed_eq_closed P]; exact hcl
  obtain ⟨hfn, hbn⟩ :=
    bnNatGcdAt_of_checkBnNatGcdCanon h0 hmap0 hroot0 hidx0Lt hwf hclP hfind hcanon
  obtain ⟨_, _, _, _, _, _, hlive3, _⟩ := checkBnNatGcdCanon_sound hcanon
  have hpcS0 : s0.pc = (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toUSize := by
    have hpcEq : pcByte >>> 3 = s0.pc := by
      unfold PackStateRel at hpsr
      split at hpsr
      · exact hpsr.2.1
      · exact hpsr.1
    apply USize.toNat.inj
    rw [← hpcEq, hpcEnt, UInt32.toNat_toUSize]
  refine ⟨?_, ?_⟩
  · unfold stepPackNatGcd; dsimp only; rw [hbstep]
  · have href' := natGcdBankStep_refines hbn hn hs0_hi hs0_mem hpcS0 hrc (hfr hfn) hstkR hpsr
      (fun _ => hlive3) href hwfRt hna hnb hok hmInv hs.hhi hs.hmem hs.hbank hstk hbstep
    cases outBank <;> exact href'

/-! ## 4. Zero-Alloc CPS `natGcdBankStepCPS` & Unified `.natGcd` Dispatcher Wiring (`<= std3`) -/

/-- Zero-alloc CPS refinement for `natGcdBankStepCPS` (`<= std3`): whenever `natGcdBankStep`
succeeds on a validated canonical `bn_nat_gcd` entry, `natGcdBankStepCPS` invokes `kDone` or
`kNext` directly (zero `Option`/`BankOut` allocation) with full `NatGcdStepRefines` refinement. -/
public theorem natGcdBankStepCPS_refines {α : Type} (P0 P : Prog) (pp : PackedProg)
    {idx0 : Nat} {info0 : FnInfo} {map0 : Array UInt32} {nm : String}
    (h0 : BnNatGcdAt P0 idx0 info0)
    (hmap0 : checkBnNatGcdCanonWith P0 map0 = true)
    (hroot0 : map0[0]? = some (UInt32.ofNat idx0)) (hidx0Lt : idx0 < 65536)
    (hchk : checkPacked P pp = true) (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .natGcd)
    (hfind : P.findFn nm = some (pp.stdKernels[kIdx]'hk).fnIdx.toNat)
    {n : Nat} {s0 : VM.State} {rt a b : UInt64} {aStk : List AVM.SavedFrame}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hrc : s0.retCount = 1)
    (hfr : ∀ (hfn : (pp.stdKernels[kIdx]'hk).fnIdx.toNat < P.fns.size),
      FrameRel (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots
        (AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat [rt, a, b])
        s0.hi)
    (hstkR : StackRel P 1 aStk s0.stk)
    (hpsr : PackStateRel P s0 ⟨pcByte >>> 3, hi, mem, bank⟩)
    (href : MemRefines s0.mem m)
    (hwfRt : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hok : natGcdOk aVal bVal scrLimbs.length st)
    (hmInv : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    {outBank : BankOut}
    (hbstep : natGcdBankStep hi mem bank
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some outBank)
    (kFail : Unit → α)
    (kDone : (rs : List UInt64) → (mem' : ByteArray) →
      natGcdBankStep hi mem bank
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some (.done rs mem') →
      α)
    (kNext : (pc' : USize) → (hi' mem' : ByteArray) → (bank' : CallBank) →
      natGcdBankStep hi mem bank
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
        (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk =
          some (.next pc' hi' mem' bank') →
      α) :
    match outBank with
    | .done rs mem' =>
      (∃ h : natGcdBankStep hi mem bank
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some (.done rs mem'),
        natGcdBankStepCPS hi mem bank
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk kFail kDone kNext =
        kDone rs mem' h) ∧
      ∃ resVM memVM,
        (∀ (hsh : VM.SafeHalts P s0),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = ([resVM], memVM)) ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.done rs mem') (.done [resVM] memVM)
    | .next pc' hi' mem' bank' =>
      (∃ h : natGcdBankStep hi mem bank
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk =
            some (.next pc' hi' mem' bank'),
        natGcdBankStepCPS hi mem bank
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
          (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk kFail kDone kNext =
        kNext pc' hi' mem' bank' h) ∧
      ∃ (mStep : Nat) (sFast sVM : VM.State),
        mStep < n ∧ VM.SafeHaltsIn P mStep sVM ∧
        PackStateRel P sFast ⟨pc', hi', mem', bank'⟩ ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.next sFast) (.next sVM) := by
  have href := (stepPackNatGcd_refines P0 P pp h0 hmap0 hroot0 hidx0Lt hchk
    ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl w hw pcByte hi mem bank hp hf hOp
    hstk hk hkEq hdesc hfind hn hs0_hi hs0_mem hrc hfr hstkR hpsr href hwfRt hna hnb hok hmInv
    hbstep).2
  have hcps := natGcdBankStepCPS_eq hi mem bank
    (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
    (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
    (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk kFail kDone kNext
  cases outBank with
  | done rs mem' =>
    rw [← optBankOutDispatch_done kFail kDone kNext hbstep] at hcps
    exact ⟨⟨hbstep, hcps⟩, href⟩
  | next pc' hi' mem' bank' =>
    rw [← optBankOutDispatch_next kFail kDone kNext hbstep] at hcps
    exact ⟨⟨hbstep, hcps⟩, href⟩

/-- Separation-logic unified opcode `130` dispatcher wiring `.natGcd` (`subop = 5`) directly to
`stepPackNatGcd` (and `.float64` (`subop = 8`) directly to `stepPackFloat64`), delegating all
other 7 subops identically to `stepPackLimbStd`. -/
public def stepPackLimbStdWithNatGcd (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : @& ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount) :
    BankOut :=
  have hm := (checkPacked_sound hchk).1
  have hz : w.size < packWordsLimit := hw ▸ checkMeta_words_lt hm
  have hpcB := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  have hstd := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  let kIdxU := (pfn23 w pcByte hf hz).toUSize
  have hk : kIdxU.toNat < env.stdKernels.size := by
    have h1 : (pfn23 w pcByte hf hz).toNat < env.stdKernels.size := by
      subst henv; subst hw; rw [pfn23_off_eq hpcB hf hf' hz]; exact hstd.1
    simpa [kIdxU, UInt16.toNat_toUSize] using h1
  match (env.stdKernels.uget kIdxU hk).desc with
  | .natGcd => stepPackNatGcd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp hstk
  | .float64 op => stepPackFloat64 P pp hchk env henv w hw op pcByte hi mem bank hp hf hOp hstk
  | _ => stepPackLimbStd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp

/-- End-to-end separation-logic soundness of `stepPackLimbStdWithNatGcd` on validated `.natGcd`
entries (`<= std3`): executes `stepPackNatGcd` directly (never falling through to `coldFallback`
when guards succeed) and refines `VM.runSafeSlow` under `NatGcdStepRefines`. -/
public theorem stepPackLimbStdWithNatGcd_natGcd_refines (P0 P : Prog) (pp : PackedProg)
    {idx0 : Nat} {info0 : FnInfo} {map0 : Array UInt32} {nm : String}
    (h0 : BnNatGcdAt P0 idx0 info0)
    (hmap0 : checkBnNatGcdCanonWith P0 map0 = true)
    (hroot0 : map0[0]? = some (UInt32.ofNat idx0)) (hidx0Lt : idx0 < 65536)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .natGcd)
    (hfind : P.findFn nm = some (pp.stdKernels[kIdx]'hk).fnIdx.toNat)
    {n : Nat} {s0 : VM.State} {rt a b : UInt64} {aStk : List AVM.SavedFrame}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hrc : s0.retCount = 1)
    (hfr : ∀ (hfn : (pp.stdKernels[kIdx]'hk).fnIdx.toNat < P.fns.size),
      FrameRel (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots
        (AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat [rt, a, b])
        s0.hi)
    (hstkR : StackRel P 1 aStk s0.stk)
    (hpsr : PackStateRel P s0 ⟨pcByte >>> 3, hi, mem, bank⟩)
    (href : MemRefines s0.mem m)
    (hwfRt : BigNumRtWf rt.toBitVec st scr scrLimbs)
    (hna : natRep a.toBitVec aVal objs) (hnb : natRep b.toBitVec bVal objs)
    (hok : natGcdOk aVal bVal scrLimbs.length st)
    (hmInv : (bigNumRtInv rt.toBitVec st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    {outBank : BankOut}
    (hbstep : natGcdBankStep hi mem bank
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hmem
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some outBank) :
    stepPackLimbStdWithNatGcd P pp hchk env henv w hw pcByte hi mem bank hp hf hOp hstk =
      bankOutToByte outBank ∧
    match outBank with
    | .done rs mem' =>
      ∃ resVM memVM,
        (∀ (hsh : VM.SafeHalts P s0),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = ([resVM], memVM)) ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.done rs mem') (.done [resVM] memVM)
    | .next pc' hi' mem' bank' =>
      ∃ (mStep : Nat) (sFast sVM : VM.State),
        mStep < n ∧ VM.SafeHaltsIn P mStep sVM ∧
        PackStateRel P sFast ⟨pc', hi', mem', bank'⟩ ∧
        NatGcdStepRefines rt.toBitVec st scr scrLimbs objs aVal bVal R s0.mem.size
          (.next sFast) (.next sVM) := by
  have href := stepPackNatGcd_refines P0 P pp h0 hmap0 hroot0 hidx0Lt hchk env henv w hw pcByte
    hi mem bank hp hf hOp hstk hk hkEq hdesc hfind hn hs0_hi hs0_mem hrc hfr hstkR hpsr href
    hwfRt hna hnb hok hmInv hbstep
  refine ⟨?_, href.2⟩
  unfold stepPackLimbStdWithNatGcd
  have hdescE : (env.stdKernels[(pfn23 w pcByte hf
      (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toUSize.toNat]'(by
        subst henv; simpa [UInt16.toNat_toUSize, hkEq] using hk)).desc = .natGcd := by
    subst henv; simp only [UInt16.toNat_toUSize, hkEq]; exact hdesc
  simp only [Array.uget, hdescE]
  exact href.1

end LeanQbe.T.FastInterp
