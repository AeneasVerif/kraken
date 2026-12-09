/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Arithmetic & Bitwise Emission Soundness (`EmitLemmasArith`)

Proves `emitOp_arith_sound` covering `copy`, `add`, `sub`, `mul`, `neg`, `and`, `or`, `xor`,
and `not` across `.bool` and `.bits n` (`0 ≤ n ≤ 64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Word Helpers -/

private theorem xor_widthMask_eq_not_and {n : Nat} (hn : n ≤ 64) (va : BitVec n) :
    encVal (t := .bits n) va ^^^ widthMask n =
      (~~~ encVal (t := .bits n) va) &&& widthMask n := by
  rw [widthMask_eq_mask64 hn]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not]
  simp only [hi, decide_true, Bool.true_and]
  have hm : (FastInterp.mask64 n).toBitVec.getLsbD i = decide (i < n) := by
    change (FastInterp.mask64 n).toBitVec.toNat.testBit i = decide (i < n)
    rw [UInt64.toNat_toBitVec, mask64_toNat hn, Nat.testBit_two_pow_sub_one]
  rw [hm]
  by_cases hin : i < n
  · simp [hin]
  · have ha : (encVal (t := .bits n) va).toBitVec.getLsbD i = false := by
      change (encVal (t := .bits n) va).toBitVec.toNat.testBit i = false
      rw [UInt64.toNat_toBitVec, encVal_bits_toNat hn]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le va.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hin, ha]

private theorem reachIn_emitBinComm_mask {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t tr : Ty} (a b : Arg K t) (va vb : Val t) (vr : Val tr) (mask : UInt64)
    (mkRR : Slot → Slot → Slot → RB64.Instr) (mkRI : Slot → Slot → UInt64 → RB64.Instr)
    (fn : UInt64 → UInt64 → UInt64)
    (hstepRR : ∀ (st : AVM.State) (d sa sb : Slot),
      R.code[st.pc]? = some (mkRR d sa sb) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d
            (fn (AVM.frameGet st.frame sa) (AVM.frameGet st.frame sb)) })
    (hstepRI : ∀ (st : AVM.State) (d sa : Slot) (imm : UInt64),
      R.code[st.pc]? = some (mkRI d sa imm) →
      RB64.step R st = .next
        { st with
          pc := st.pc + 1
          frame := AVM.frameSet st.frame d (fn (AVM.frameGet st.frame sa) imm) })
    (hcomm : fn (encVal vb) (encVal va) = fn (encVal va) (encVal vb))
    (hf : fn (encVal va) (encVal vb) &&& mask = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitBinComm vs.length a b mkRR mkRI ++
        [.andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) mask]))
    (hrel : EnvRel vs s.frame)
    (hreq : vs.length + 1 ≤ info.privBase.toNat)
    (hpriv : info.privBase.toNat < info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs b = some vb) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitBinComm vs.length a b mkRR mkRI ++
          [Instr.andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) mask]).length s
        { s with
          pc := s.pc + (QbeToRB64.emitBinComm vs.length a b mkRR mkRI ++
            [Instr.andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) mask]).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.privBase.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases reachIn_emitBinComm_val h65 s vs a b va vb mkRR mkRI fn hstepRR hstepRI hcomm
      (codeSliceAt_append_left hcode) hrel hreq hpriv hlen ha hb with
    ⟨f1, hr1, hflen1, hpres1, hv1⟩
  rcases reachIn_append_unary_d h65 s vs (· &&& mask) hr1 hflen1 hpres1 hv1 hreq hpriv
      (codeSliceAt_append_right hcode) (fun _ hg => step_of_codeAt_andi hg) with
    ⟨f2, hr2, hflen2, hpres2, hv2⟩
  rw [hf] at hv2
  exact ⟨f2, hr2, hflen2, hreq, envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2,
    hpres2⟩

/-! ## Arithmetic Cases (`add`, `sub`, `mul`, `neg`) -/

private theorem emitOp_arith_addSub {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with | .add _ | .sub _ => True | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.privBase.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opRB64Supported_eq c ▸ hsup) xs r hceval
  cases c with
  | add t =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_add] at hreq
    cases t with
    | bool =>
      have hx1 : encVal va ^^^ encVal vb = encVal vr := by
        have h0 : (enc .bool va + enc .bool vb) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitBinComm h65 s vs a b va vb vr .xor .xori (· ^^^ ·)
        (fun _ _ _ _ hg => step_of_codeAt_xor hg) (fun _ _ _ _ hg => step_of_codeAt_xori hg)
        hx1 (by rw [UInt64.xor_comm, hx1]) hcode hrel hreq hpriv hlen ha hb
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (encVal va + encVal vb) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      let code : List RB64.Instr :=
        let d := UInt16.ofNat vs.length
        if n == 0 then [.movi d 0]
        else if n == 64 then QbeToRB64.emitBinComm vs.length a b .add .addi
        else if n == 32 then QbeToRB64.emitBinComm vs.length a b .addzw .addizw
        else QbeToRB64.emitBinComm vs.length a b .add .addi ++
          [RB64.Instr.andi d d (widthMask n)]
      change RB64.CodeSliceAt R.code s.pc code at hcode
      change ∃ frame', RB64.ReachIn R code.length s
        { s with pc := s.pc + code.length, frame := frame' } ∧ _
      dsimp only [code] at hcode ⊢
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hpriv hlen
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn64 : n = 64
        · subst hn64
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_64, u64_and_mask64] at hx
          exact reachIn_emitBinComm h65 s vs a b va vb vr .add .addi (· + ·)
            (fun _ _ _ _ hg => step_of_codeAt_add hg) (fun _ _ _ _ hg => step_of_codeAt_addi hg)
            hx (by rw [UInt64.add_comm, hx]) hcode hrel hreq hpriv hlen ha hb
        · have hne64 : (n == 64) = false := beq_false_of_ne hn64
          simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          by_cases hn32 : n = 32
          · subst hn32
            simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
            rw [widthMask_32] at hx
            exact reachIn_emitBinComm h65 s vs a b va vb vr .addzw .addizw
              (fun x y => (x + y) &&& RB64.mask32)
              (fun _ _ _ _ hg => step_of_codeAt_addzw hg)
              (fun _ _ _ _ hg => step_of_codeAt_addizw hg)
              hx (by rw [UInt64.add_comm, hx]) hcode hrel hreq hpriv hlen ha hb
          · have hne32 : (n == 32) = false := beq_false_of_ne hn32
            simp only [hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            exact reachIn_emitBinComm_mask h65 s vs a b va vb vr (widthMask n) .add .addi (· + ·)
              (fun _ _ _ _ hg => step_of_codeAt_add hg) (fun _ _ _ _ hg => step_of_codeAt_addi hg)
              (UInt64.add_comm _ _) hx hcode hrel hreq hpriv hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | sub t =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_sub] at hreq
    cases t with
    | bool =>
      have hx1 : encVal va ^^^ encVal vb = encVal vr := by
        have h0 : (enc .bool va - enc .bool vb) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitBinComm h65 s vs a b va vb vr .xor .xori (· ^^^ ·)
        (fun _ _ _ _ hg => step_of_codeAt_xor hg) (fun _ _ _ _ hg => step_of_codeAt_xori hg)
        hx1 (by rw [UInt64.xor_comm, hx1]) hcode hrel hreq hpriv hlen ha hb
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (encVal va - encVal vb) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      let code : List RB64.Instr :=
        let d := UInt16.ofNat vs.length
        if n == 0 then [.movi d 0]
        else if n == 64 then QbeToRB64.emitSubW vs.length a b false
        else if n == 32 then QbeToRB64.emitSubW vs.length a b true
        else QbeToRB64.emitSubW vs.length a b false ++ [RB64.Instr.andi d d (widthMask n)]
      change RB64.CodeSliceAt R.code s.pc code at hcode
      change ∃ frame', RB64.ReachIn R code.length s
        { s with pc := s.pc + code.length, frame := frame' } ∧ _
      dsimp only [code] at hcode ⊢
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hpriv hlen
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn64 : n = 64
        · subst hn64
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_64, u64_and_mask64] at hx
          rcases reachIn_emitSubW_val h65 s vs a b va vb false hcode hrel hreq hpriv hlen ha hb
            with ⟨f, hr, hflen, hpres, hv⟩
          rw [hx] at hv
          exact ⟨f, hr, hflen, hreq, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
            hpres⟩
        · have hne64 : (n == 64) = false := beq_false_of_ne hn64
          simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          by_cases hn32 : n = 32
          · subst hn32
            simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
            rw [widthMask_32] at hx
            rcases reachIn_emitSubW_val h65 s vs a b va vb true hcode hrel hreq hpriv hlen ha hb
              with ⟨f, hr, hflen, hpres, hv⟩
            rw [hx] at hv
            exact ⟨f, hr, hflen, hreq,
              envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv, hpres⟩
          · have hne32 : (n == 32) = false := beq_false_of_ne hn32
            simp only [hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            rcases reachIn_emitSubW_val h65 s vs a b va vb false (codeSliceAt_append_left hcode)
                hrel hreq hpriv hlen ha hb with ⟨f1, hr1, hflen1, hpres1, hv1⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at hv1
            rcases reachIn_append_unary_d h65 s vs (· &&& widthMask n) hr1 hflen1 hpres1 hv1
                hreq hpriv (codeSliceAt_append_right hcode) (fun _ hg => step_of_codeAt_andi hg)
              with ⟨f2, hr2, hflen2, hpres2, hv2⟩
            rw [hx] at hv2
            exact ⟨f2, hr2, hflen2, hreq,
              envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | _ => cases hc

private theorem emitOp_arith_mulNeg {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with | .mul _ | .neg _ => True | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.privBase.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opRB64Supported_eq c ▸ hsup) xs r hceval
  cases c with
  | mul t =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_mul] at hreq
    cases t with
    | bool =>
      have hx1 : encVal va &&& encVal vb = encVal vr := by
        have h0 : (enc .bool va * enc .bool vb) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> cases vb <;> decide
      exact reachIn_emitBinComm h65 s vs a b va vb vr .and .andi (· &&& ·)
        (fun _ _ _ _ hg => step_of_codeAt_and hg) (fun _ _ _ _ hg => step_of_codeAt_andi hg)
        hx1 (by rw [UInt64.and_comm, hx1]) hcode hrel (by omega) hpriv hlen ha hb
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (encVal va * encVal vb) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      let code : List RB64.Instr :=
        let d := UInt16.ofNat vs.length
        if n == 0 then [.movi d 0]
        else if n == 64 then QbeToRB64.emitBinNoImm vs.length a b .mul
        else if n == 32 then QbeToRB64.emitBinNoImm vs.length a b .mulzw
        else QbeToRB64.emitBinNoImm vs.length a b .mul ++ [RB64.Instr.andi d d (widthMask n)]
      change RB64.CodeSliceAt R.code s.pc code at hcode
      change ∃ frame', RB64.ReachIn R code.length s
        { s with pc := s.pc + code.length, frame := frame' } ∧ _
      dsimp only [code] at hcode ⊢
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel (by omega)
          hpriv hlen
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn64 : n = 64
        · subst hn64
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_64, u64_and_mask64] at hx
          exact reachIn_emitBinNoImm h65 s vs a b va vb vr .mul
            (fun st _ _ _ hg hga hgb => by
              have hs := step_of_codeAt_mul hg; rw [hga, hgb, hx] at hs; exact hs)
            hcode hrel hreq hpriv hlen ha hb
        · have hne64 : (n == 64) = false := beq_false_of_ne hn64
          simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          by_cases hn32 : n = 32
          · subst hn32
            simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
            rw [widthMask_32] at hx
            exact reachIn_emitBinNoImm h65 s vs a b va vb vr .mulzw
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_mulzw hg; rw [hga, hgb, hx] at hs; exact hs)
              hcode hrel hreq hpriv hlen ha hb
          · have hne32 : (n == 32) = false := beq_false_of_ne hn32
            simp only [hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            rcases reachIn_emitBinNoImm_val h65 s vs a b va vb .mul (encVal va * encVal vb)
                (fun st _ _ _ hg hga hgb => by
                  have hs := step_of_codeAt_mul hg; rw [hga, hgb] at hs; exact hs)
                (codeSliceAt_append_left hcode) hrel hreq hpriv hlen ha hb with
              ⟨f1, hr1, hflen1, hpres1, hv1⟩
            rcases reachIn_append_unary_d h65 s vs (· &&& widthMask n) hr1 hflen1 hpres1 hv1
                (by omega) hpriv (codeSliceAt_append_right hcode)
                (fun _ hg => step_of_codeAt_andi hg) with ⟨f2, hr2, hflen2, hpres2, hv2⟩
            rw [hx] at hv2
            exact ⟨f2, hr2, hflen2, by simp only [List.length_singleton]; omega,
              envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | neg t =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_neg] at hreq
    cases t with
    | bool =>
      have hval : encVal vr = encVal va := by
        have h0 : (0 - enc .bool va) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> decide
      exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hpriv hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (0 - encVal va) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      let code : List RB64.Instr :=
        let d := UInt16.ofNat vs.length
        if n == 0 then [.movi d 0]
        else QbeToRB64.emitUnary vs.length a .neg ++ QbeToRB64.emitMaskTo d n
      change RB64.CodeSliceAt R.code s.pc code at hcode
      change ∃ frame', RB64.ReachIn R code.length s
        { s with pc := s.pc + code.length, frame := frame' } ∧ _
      dsimp only [code] at hcode ⊢
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hpriv hlen
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        rcases reachIn_emitUnary_val h65 s vs a va .neg (0 - ·)
            (fun _ _ _ hg => step_of_codeAt_neg hg) (codeSliceAt_append_left hcode)
            hrel hreq hpriv hlen ha with ⟨f1, hr1, hflen1, hpres1, hv1⟩
        rcases reachIn_emitMaskTo h65 s vs hsup hr1 hflen1 hpres1 hv1 hreq hpriv
            (codeSliceAt_append_right hcode) with ⟨f2, hr2, hflen2, hpres2, hv2⟩
        rw [hx] at hv2
        exact ⟨f2, hr2, hflen2, hreq,
          envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | _ => cases hc

/-! ## Copy & Bitwise Cases (`copy`, `and`, `or`, `xor`, `not`) -/

private theorem emitOp_arith_bitwise {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with | .copy _ | .and _ | .or _ | .xor _ | .not _ => True | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.privBase.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold c args r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim c (opRB64Supported_eq c ▸ hsup) xs r hceval
  cases c with
  | copy t =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_copy] at hreq
    have hval : encVal vr = encVal va := by rw [encVal_eq_enc, encVal_eq_enc, hsim.1]
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hpriv hlen ha
  | and t =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_and] at hreq
    have hx : encVal va &&& encVal vb = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    cases t with
    | bool | bits _ =>
      exact reachIn_emitBinComm h65 s vs a b va vb vr .and .andi (· &&& ·)
        (fun _ _ _ _ hg => step_of_codeAt_and hg) (fun _ _ _ _ hg => step_of_codeAt_andi hg)
        hx (by rw [UInt64.and_comm, hx]) hcode hrel hreq hpriv hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | or t =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_or] at hreq
    have hx : encVal va ||| encVal vb = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    cases t with
    | bool | bits _ =>
      exact reachIn_emitBinComm h65 s vs a b va vb vr .or .ori (· ||| ·)
        (fun _ _ _ _ hg => step_of_codeAt_or hg) (fun _ _ _ _ hg => step_of_codeAt_ori hg)
        hx (by rw [UInt64.or_comm, hx]) hcode hrel hreq hpriv hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | xor t =>
    clear hc
    rcases args with ⟨a, b, ⟨⟩⟩; rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    rcases evalArgs_two hxs with ⟨ha, hb⟩
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_xor] at hreq
    have hx : encVal va ^^^ encVal vb = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    cases t with
    | bool | bits _ =>
      exact reachIn_emitBinComm h65 s vs a b va vb vr .xor .xori (· ^^^ ·)
        (fun _ _ _ _ hg => step_of_codeAt_xor hg) (fun _ _ _ _ hg => step_of_codeAt_xori hg)
        hx (by rw [UInt64.xor_comm, hx]) hcode hrel hreq hpriv hlen ha hb
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | not t =>
    clear hc
    rcases args with ⟨a, ⟨⟩⟩; rcases xs with ⟨va, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
    have ha := evalArgs_one hxs
    dsimp only [evalWord, encWordTup] at hsim
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
    simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    rw [opReqSlots_not] at hreq
    cases t with
    | bool =>
      have hx : encVal va ^^^ 1 = encVal vr := by
        have h0 : (~~~ enc .bool va) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
        rw [← encVal_eq_enc va, ← encVal_eq_enc vr] at h0
        rw [← h0]; cases va <;> decide
      exact reachIn_emitUnary h65 s vs a va vr (fun d sa => .xori d sa 1) (· ^^^ 1)
        (fun _ _ _ hg => step_of_codeAt_xori hg) hx hcode hrel hreq hpriv hlen ha
    | bits n =>
      simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
      have hx : (~~~ encVal va) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
      let code : List RB64.Instr :=
        let d := UInt16.ofNat vs.length
        if n == 0 then [.movi d 0]
        else if n == 64 then QbeToRB64.emitUnary vs.length a .not
        else QbeToRB64.emitUnary vs.length a (fun d sa => .xori d sa (widthMask n))
      change RB64.CodeSliceAt R.code s.pc code at hcode
      change ∃ frame', RB64.ReachIn R code.length s
        { s with pc := s.pc + code.length, frame := frame' } ∧ _
      dsimp only [code] at hcode ⊢
      by_cases hn0 : n = 0
      · subst hn0
        simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hpriv hlen
      · have hne0 : (n == 0) = false := beq_false_of_ne hn0
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn64 : n = 64
        · subst hn64
          simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_64, u64_and_mask64] at hx
          exact reachIn_emitUnary h65 s vs a va vr .not (~~~ ·)
            (fun _ _ _ hg => step_of_codeAt_not hg) hx hcode hrel hreq hpriv hlen ha
        · have hne64 : (n == 64) = false := beq_false_of_ne hn64
          simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rw [← xor_widthMask_eq_not_and hsup va] at hx
          exact reachIn_emitUnary h65 s vs a va vr (fun d sa => .xori d sa (widthMask n))
            (· ^^^ widthMask n) (fun _ _ _ hg => step_of_codeAt_xori hg)
            hx hcode hrel hreq hpriv hlen ha
    | float _ | pair _ _ => simp [Ty.wordSupported] at hsup
  | _ => cases hc

/-! ## Combined Arithmetic & Bitwise Dispatcher -/

theorem emitOp_arith_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (hpriv : info.privBase.toNat < info.numSlots.toNat) (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {as rs : List Ty} (c : OpCode as rs) (args : Tup (Arg K) as) (r : Tup Val rs)
    (hsup : opRB64Supported c = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c,
      args⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨c, args⟩ ≤ info.privBase.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨c, args⟩ = some r)
    (hc : match c with
      | .copy _ | .add _ | .sub _ | .mul _ | .neg _
      | .and _ | .or _ | .xor _ | .not _ => True
      | _ => False) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length info.privBase.toNat ⟨c, args⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + rs.length ≤ info.privBase.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  cases c with
  | add _ | sub _ =>
    exact emitOp_arith_addSub hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | mul _ | neg _ =>
    exact emitOp_arith_mulNeg hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | copy _ | and _ | or _ | xor _ | not _ =>
    exact emitOp_arith_bitwise hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | _ => cases hc

end LeanQbe.T.FastInterp.RB64
