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

Proves per-opcode emission soundness for `copy`, `declassify`, `add`, `sub`, `mul`, `neg`,
`and`, `or`, `xor`, and `not` across `.bool` and `.bits n` (`0 ≤ n ≤ 64`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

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
    (hreq : vs.length + 1 ≤ info.numSlots.toNat)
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
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [tr]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases reachIn_emitBinComm_val h65 s vs a b va vb mkRR mkRI fn hstepRR hstepRI hcomm
      (codeSliceAt_append_left hcode) hrel hreq hlen ha hb with
    ⟨f1, hr1, hflen1, hpres1, hv1⟩
  rcases reachIn_append_unary_d h65 s vs (· &&& mask) hr1 hflen1 hpres1 hv1 hreq
      (codeSliceAt_append_right hcode) (fun _ hg => step_of_codeAt_andi hg) with
    ⟨f2, hr2, hflen2, hpres2, hv2⟩
  rw [hf] at hv2
  exact ⟨f2, hr2, hflen2, hreq, envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2,
    hpres2⟩

/-! ## Per-Opcode Arithmetic & Bitwise Soundness -/

public section

theorem emitOp_copy_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.copy t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.copy t, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.copy t, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.copy t, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.copy t, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.copy t, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.copy t) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩
  have hsim := opSim (.copy t) (opRB64Supported_eq (.copy t) ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_copy] at hreq
  exact reachIn_emitMoveArg h65 s vs a va vr (by rw [encVal_eq_enc, encVal_eq_enc, hsim.1])
    hcode hrel hreq hlen (evalArgs_one hxs)

theorem emitOp_declassify_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.declassify t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.declassify t, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.declassify t, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.declassify t, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.declassify t, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.declassify t, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.declassify t) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩
  have hsim := opSim (.declassify t) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_declassify] at hreq
  exact reachIn_emitMoveArg h65 s vs a va vr (by rw [encVal_eq_enc, encVal_eq_enc, hsim.1])
    hcode hrel hreq hlen (evalArgs_one hxs)

theorem emitOp_add_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.add t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.add t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.add t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.add t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.add t, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.add t, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.add t) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.add t) (opRB64Supported_eq (.add t) ▸ hsup) (va, vb, ()) (vr, ()) hceval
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
      hx1 (by rw [UInt64.xor_comm, hx1]) hcode hrel hreq hlen ha hb
  | bits n =>
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    have hx : (encVal va + encVal vb) &&& widthMask n = encVal vr := by
      rw [widthMask_eq_mask64 hsup, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    let code : List RB64.Instr :=
      let d := UInt16.ofNat vs.length
      if n == 0 then [.movi d 0]
      else if n == 64 then QbeToRB64.emitBinComm vs.length a b .add mkAddI64
      else if n == 32 then QbeToRB64.emitBinComm vs.length a b .addzw .addizw
      else QbeToRB64.emitBinComm vs.length a b .add mkAddI64 ++
        [RB64.Instr.andi d d (widthMask n)]
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    by_cases hn0 : n = 0
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hn64 : n = 64
      · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        rw [widthMask_64, u64_and_mask64] at hx
        exact reachIn_emitBinComm h65 s vs a b va vb vr .add mkAddI64 (· + ·)
          (fun _ _ _ _ hg => step_of_codeAt_add hg)
          (fun _ _ _ _ hg => step_of_codeAt_mkAddI64 hg)
          hx (by rw [UInt64.add_comm, hx]) hcode hrel hreq hlen ha hb
      · simp only [beq_false_of_ne hn64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn32 : n = 32
        · subst hn32; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_32] at hx
          exact reachIn_emitBinComm h65 s vs a b va vb vr .addzw .addizw
            (fun x y => (x + y) &&& RB64.mask32)
            (fun _ _ _ _ hg => step_of_codeAt_addzw hg)
            (fun _ _ _ _ hg => step_of_codeAt_addizw hg)
            hx (by rw [UInt64.add_comm, hx]) hcode hrel hreq hlen ha hb
        · simp only [beq_false_of_ne hn32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          exact reachIn_emitBinComm_mask h65 s vs a b va vb vr (widthMask n) .add mkAddI64 (· + ·)
            (fun _ _ _ _ hg => step_of_codeAt_add hg)
            (fun _ _ _ _ hg => step_of_codeAt_mkAddI64 hg)
            (UInt64.add_comm _ _) hx hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_sub_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.sub t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.sub t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.sub t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.sub t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.sub t, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.sub t, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.sub t) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.sub t) (opRB64Supported_eq (.sub t) ▸ hsup) (va, vb, ()) (vr, ()) hceval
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
      hx1 (by rw [UInt64.xor_comm, hx1]) hcode hrel hreq hlen ha hb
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
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hn64 : n = 64
      · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        rw [widthMask_64, u64_and_mask64] at hx
        rcases reachIn_emitSubW_val h65 s vs a b va vb false hcode hrel hreq hlen ha hb
          with ⟨f, hr, hflen, hpres, hv⟩
        rw [hx] at hv
        exact ⟨f, hr, hflen, hreq, envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv,
          hpres⟩
      · simp only [beq_false_of_ne hn64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn32 : n = 32
        · subst hn32; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_32] at hx
          rcases reachIn_emitSubW_val h65 s vs a b va vb true hcode hrel hreq hlen ha hb
            with ⟨f, hr, hflen, hpres, hv⟩
          rw [hx] at hv
          exact ⟨f, hr, hflen, hreq,
            envRel_push1 hrel (by omega) (by omega) (by omega) hpres vr hv, hpres⟩
        · simp only [beq_false_of_ne hn32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rcases reachIn_emitSubW_val h65 s vs a b va vb false (codeSliceAt_append_left hcode)
              hrel hreq hlen ha hb with ⟨f1, hr1, hflen1, hpres1, hv1⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hv1
          rcases reachIn_append_unary_d h65 s vs (· &&& widthMask n) hr1 hflen1 hpres1 hv1
              hreq (codeSliceAt_append_right hcode) (fun _ hg => step_of_codeAt_andi hg)
            with ⟨f2, hr2, hflen2, hpres2, hv2⟩
          rw [hx] at hv2
          exact ⟨f2, hr2, hflen2, hreq,
            envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_mul_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.mul t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.mul t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.mul t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.mul t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.mul t, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.mul t, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.mul t) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.mul t) (opRB64Supported_eq (.mul t) ▸ hsup) (va, vb, ()) (vr, ()) hceval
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
      hx1 (by rw [UInt64.and_comm, hx1]) hcode hrel (by omega) hlen ha hb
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
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel (by omega) hlen
    · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hn64 : n = 64
      · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        rw [widthMask_64, u64_and_mask64] at hx
        exact reachIn_emitBinNoImm h65 s vs a b va vb vr .mul
          (fun _ _ _ _ hg hga hgb => by
            have hs := step_of_codeAt_mul hg; rw [hga, hgb, hx] at hs; exact hs)
          hcode hrel hreq hlen ha hb
      · simp only [beq_false_of_ne hn64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        by_cases hn32 : n = 32
        · subst hn32; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
          rw [widthMask_32] at hx
          exact reachIn_emitBinNoImm h65 s vs a b va vb vr .mulzw
            (fun _ _ _ _ hg hga hgb => by
              have hs := step_of_codeAt_mulzw hg; rw [hga, hgb, hx] at hs; exact hs)
            hcode hrel hreq hlen ha hb
        · simp only [beq_false_of_ne hn32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
          rcases reachIn_emitBinNoImm_val h65 s vs a b va vb .mul (encVal va * encVal vb)
              (fun _ _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_mul hg; rw [hga, hgb] at hs; exact hs)
              (codeSliceAt_append_left hcode) hrel hreq hlen ha hb with
            ⟨f1, hr1, hflen1, hpres1, hv1⟩
          rcases reachIn_append_unary_d h65 s vs (· &&& widthMask n) hr1 hflen1 hpres1 hv1
              (by omega) (codeSliceAt_append_right hcode)
              (fun _ hg => step_of_codeAt_andi hg) with ⟨f2, hr2, hflen2, hpres2, hv2⟩
          rw [hx] at hv2
          exact ⟨f2, hr2, hflen2, by omega,
            envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_neg_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.neg t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.neg t, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.neg t, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.neg t, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.neg t, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.neg t, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.neg t) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.neg t) (opRB64Supported_eq (.neg t) ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_neg] at hreq
  cases t with
  | bool =>
    have hval : encVal vr = encVal va := by
      have h0 : (0 - enc .bool va) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vr] at h0; rw [← h0]; cases va <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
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
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      rcases reachIn_emitUnary_val h65 s vs a va .neg (0 - ·)
          (fun _ _ _ hg => step_of_codeAt_neg hg) (codeSliceAt_append_left hcode)
          hrel hreq hlen ha with ⟨f1, hr1, hflen1, hpres1, hv1⟩
      rcases reachIn_emitMaskTo h65 s vs hsup hr1 hflen1 hpres1 hv1 hreq
          (codeSliceAt_append_right hcode) with ⟨f2, hr2, hflen2, hpres2, hv2⟩
      rw [hx] at hv2
      exact ⟨f2, hr2, hflen2, hreq,
        envRel_push1 hrel (by omega) (by omega) (by omega) hpres2 vr hv2, hpres2⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_and_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.and t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.and t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.and t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.and t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.and t, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.and t, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.and t) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.and t) (opRB64Supported_eq (.and t) ▸ hsup) (va, vb, ()) (vr, ()) hceval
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
      hx (by rw [UInt64.and_comm, hx]) hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_or_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.or t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.or t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.or t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.or t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.or t, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.or t, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.or t) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.or t) (opRB64Supported_eq (.or t) ▸ hsup) (va, vb, ()) (vr, ()) hceval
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
      hx (by rw [UInt64.or_comm, hx]) hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_xor_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.xor t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.xor t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.xor t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.xor t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.xor t, (a, b, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.xor t, (a, b, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.xor t) (a, b, ()) r heval with ⟨⟨va, vb, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; rcases evalArgs_two hxs with ⟨ha, hb⟩
  have hsim := opSim (.xor t) (opRB64Supported_eq (.xor t) ▸ hsup) (va, vb, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_xor] at hreq
  have hx : encVal va ^^^ encVal vb = encVal vr := by
    rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
  cases t with
  | bool | bits _ =>
    exact reachIn_emitBinComm h65 s vs a b va vb vr .xor mkXorI (· ^^^ ·)
      (fun _ _ _ _ hg => step_of_codeAt_xor hg) (fun _ _ _ _ hg => step_of_codeAt_mkXorI hg)
      hx (by rw [UInt64.xor_comm, hx]) hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_not_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.not t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.not t, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.not t, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.not t, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.not t, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.not t, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.not t) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.not t) (opRB64Supported_eq (.not t) ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_not] at hreq
  cases t with
  | bool =>
    have hx : encVal va ^^^ 1 = encVal vr := by
      have h0 : (~~~ enc .bool va) &&& FastInterp.mask64 1 = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vr] at h0; rw [← h0]; cases va <;> decide
    exact reachIn_emitUnary h65 s vs a va vr (fun d sa => .xori d sa 1) (· ^^^ 1)
      (fun _ _ _ hg => step_of_codeAt_xori hg) hx hcode hrel hreq hlen ha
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
    · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      by_cases hn64 : n = 64
      · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
        rw [widthMask_64, u64_and_mask64] at hx
        exact reachIn_emitUnary h65 s vs a va vr .not (~~~ ·)
          (fun _ _ _ hg => step_of_codeAt_not hg) hx hcode hrel hreq hlen ha
      · simp only [beq_false_of_ne hn64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        rw [← xor_widthMask_eq_not_and hsup va] at hx
        exact reachIn_emitUnary h65 s vs a va vr (fun d sa => .xori d sa (widthMask n))
          (· ^^^ widthMask n) (fun _ _ _ hg => step_of_codeAt_xori hg)
          hx hcode hrel hreq hlen ha
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

end

end LeanQbe.T.FastInterp.RB64
