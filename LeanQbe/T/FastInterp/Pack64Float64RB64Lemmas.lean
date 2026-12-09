/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64Float64
public import LeanQbe.T.FastInterp.Pack64Float64LegacyLemmas

/-!
# RB64 `Float64` Canonical Template Symbolic Proofs (`Pack64Float64RB64Lemmas`)

Proves `<= std3` (`0` sorry, `0` unsafe, `0` warnings) bit-exact `AVM.run` soundness for the
production RB64 pipeline canonical closures of pure-integer IEEE-754 `f64u_add` (`53`-op root,
`4`-fn closure) and `f64u_mul` (`111`-op root, `3`-fn closure) in `Pack64Float64RB64`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

local syntax "fstepR " ident num : tactic
local macro_rules
  | `(tactic| fstepR $hseg $i) =>
    `(tactic| (
      apply avm_returns_at $hseg $i (by simp [f64uMsb64CanonRB64, f64uRoundPackCanonRB64,
        f64uAddSlowCanonRB64, f64uAddCanon0RB64, f64uMulCanon0RB64])
      · simp only [f64uMsb64CanonRB64, f64uRoundPackCanonRB64, f64uAddSlowCanonRB64,
          f64uAddCanon0RB64, f64uMulCanon0RB64, array_getElem_mk, List.getElem_cons_zero,
          List.getElem_cons_succ, relocCallInstr, relocInstr, Instr.sem, AVM.dstep, AVM.frameGet,
          AVM.frameSet, u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9,
          u16_10, u8_1, u8_2, u8_3, u8_4, u8_8, u8_16, u8_23, u8_26, u8_32, u8_52, evalCmp_0,
          evalCmp_1, evalCmp_2, evalCmp_5, ite_prop01_bne0, ite_prop01_eq0, ite01_bne0, ite01_eq0,
          decide_eq_true_eq, f64_and_m64, f64_shl_mod64, f64_shr_mod64, List.getD_cons_zero,
          List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc, Nat.reduceAdd]
        rfl
    ))

local syntax "fbrR " ident num ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| fbrR $hseg $i $hb [ $hs,* ]) =>
    `(tactic| (
      apply avm_returns_at $hseg $i (by simp [f64uMsb64CanonRB64, f64uRoundPackCanonRB64,
        f64uAddSlowCanonRB64, f64uAddCanon0RB64, f64uMulCanon0RB64])
      · simp only [f64uMsb64CanonRB64, f64uRoundPackCanonRB64, f64uAddSlowCanonRB64,
          f64uAddCanon0RB64, f64uMulCanon0RB64, array_getElem_mk, List.getElem_cons_zero,
          List.getElem_cons_succ, relocCallInstr, relocInstr, Instr.sem, AVM.dstep, AVM.frameGet,
          AVM.frameSet, u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9,
          u16_10, u64_1_ne_0, u64_0_ne_0, u64_1_eq_0, u64_0_eq_0, ite_prop01_bne0, ite_prop01_eq0,
          ite01_bne0, ite01_eq0, decide_eq_true_eq, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc,
          Nat.reduceAdd, $hs,*]
        rfl
      try (rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat,
        UInt32.size]; rw [Nat.mod_eq_of_lt (by have _h := $hb; omega)])
    ))

local syntax "fretR " ident num : tactic
local macro_rules
  | `(tactic| fretR $hseg $i) =>
    `(tactic| (
      exact avm_returns_ret
        (by rw [$hseg $i (by simp [f64uMsb64CanonRB64, f64uRoundPackCanonRB64,
          f64uAddSlowCanonRB64, f64uAddCanon0RB64, f64uMulCanon0RB64])]; rfl)
        (by simp only [AVM.frameGet, u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7,
          u16_8, u16_9, u16_10, List.getD_cons_zero, List.getD_cons_succ])
    ))

/-! ## 1. Exact Symbolic Verification of RB64 `f64u_round_pack`, `f64u_add_slow`, `f64u_add`,
and `f64u_mul` -/

private theorem f64uMsb64CanonRB64_eq_legacy : f64uMsb64CanonRB64 = f64uMsb64Canon := rfl

private theorem f64uRoundPackRB64_tail_exact {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32}
    (hbd : e.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanonRB64 msbSlot).size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap ((f64uRoundPackCanonRB64 msbSlot)[i]'hi)))
    (exp sig v2 v3 v4 v5 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 26, [exp, sig, v2, v3, v4, v5], 1, m, stk⟩
      (if exp == 1 && sig < 36028797018963968 then
        let rem := sig &&& 7
        let mn := sig >>> 3
        if 5 ≤ rem || (rem == 4 && (mn &&& 1) != 0) then
          let m1 := mn + 1
          if m1 == 4503599627370496 then 4503599627370496 else m1
        else mn
      else if 2047 ≤ exp then
        9218868437227405312
      else
        let rem := sig &&& 7
        let mn := sig >>> 3
        if 5 ≤ rem || (rem == 4 && (mn &&& 1) != 0) then
          let m1 := mn + 1
          if 9007199254740992 ≤ m1 then
            let m2 := m1 >>> 1
            let exp2 := exp + 1
            if 2047 ≤ exp2 then 9218868437227405312
            else (exp2 <<< 52) ||| (m2 &&& 4503599627370495)
          else (exp <<< 52) ||| (m1 &&& 4503599627370495)
        else
          (exp <<< 52) ||| (mn &&& 4503599627370495)) m := by
  have h40 : ∀ (v2' v3' v4' v5' : UInt64),
      AvmReturns P ⟨e.toNat + 40, [exp, sig, v2', v3', v4', v5'], 1, m, stk⟩
        (if 2047 ≤ exp then 9218868437227405312
         else
           let rem := sig &&& 7
           let mn := sig >>> 3
           if 5 ≤ rem || (rem == 4 && (mn &&& 1) != 0) then
             let m1 := mn + 1
             if 9007199254740992 ≤ m1 then
               let m2 := m1 >>> 1
               let exp2 := exp + 1
               if 2047 ≤ exp2 then 9218868437227405312
               else (exp2 <<< 52) ||| (m2 &&& 4503599627370495)
             else (exp <<< 52) ||| (m1 &&& 4503599627370495)
           else (exp <<< 52) ||| (mn &&& 4503599627370495)) m := by
    intro v2' v3' v4' v5'
    fstepR hseg 40
    by_cases hinf : 2047 ≤ exp
    · simp only [hinf, ↓reduceIte]
      fbrR hseg 41 hbd [hinf]
      fstepR hseg 61; fretR hseg 62
    · simp only [hinf, ↓reduceIte]
      fbrR hseg 41 hbd [hinf]
      fstepR hseg 42; fstepR hseg 43; fstepR hseg 44
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h48 : ∀ (eP mP a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 48, [eP, mP, a2, a3, a4, a5], 1, m, stk⟩
            ((eP <<< 52) ||| (mP &&& 4503599627370495)) m := by
        intro eP mP a2 a3 a4 a5
        fstepR hseg 48; fstepR hseg 49; fstepR hseg 50; fretR hseg 51
      have h52 : ∀ (a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 52, [exp, mn, a2, a3, a4, a5], 1, m, stk⟩
            (let m1 := mn + 1
             if 9007199254740992 ≤ m1 then
               let m2 := m1 >>> 1
               let exp2 := exp + 1
               if 2047 ≤ exp2 then 9218868437227405312
               else (exp2 <<< 52) ||| (m2 &&& 4503599627370495)
             else (exp <<< 52) ||| (m1 &&& 4503599627370495)) m := by
        intro a2 a3 a4 a5; dsimp only
        fstepR hseg 52; fstepR hseg 53
        by_cases hov : 9007199254740992 ≤ mn + 1
        · simp only [hov, ↓reduceIte]
          fbrR hseg 54 hbd [hov]
          fstepR hseg 55; fstepR hseg 56; fstepR hseg 57
          by_cases hinf2 : 2047 ≤ exp + 1
          · simp only [hinf2, ↓reduceIte]
            fbrR hseg 58 hbd [hinf2]
            fstepR hseg 59; fretR hseg 60
          · simp only [hinf2, ↓reduceIte]
            fbrR hseg 58 hbd [hinf2]
            exact h48 _ _ _ _ _ _
        · simp only [hov, ↓reduceIte]
          fbrR hseg 54 hbd [hov]
          exact h48 _ _ _ _ _ _
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        fbrR hseg 45 hbd [rem, h5]
        exact h52 _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        fbrR hseg 45 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · fbrR hseg 46 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            fbrR hseg 47 hbd [mn, hodd]
            exact h52 _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            fbrR hseg 47 hbd [mn, hoddf]
            exact h48 _ _ _ _ _ _
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          fbrR hseg 46 hbd [rem, bne_of_beq_false h4f]
          exact h48 _ _ _ _ _ _
  by_cases he1 : (exp == 1) = true
  · fbrR hseg 26 hbd [bne_of_beq_true he1]
    fstepR hseg 27
    by_cases hslt : sig < 36028797018963968
    · simp only [he1, hslt, decide_true, Bool.and_true, ↓reduceIte]
      fbrR hseg 28 hbd [hslt]
      fstepR hseg 29; fstepR hseg 30; fstepR hseg 31
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h36 : ∀ (a1 a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 36, [mn, a1, a2, a3, a4, a5], 1, m, stk⟩
            (let m1 := mn + 1
             if m1 == 4503599627370496 then 4503599627370496 else m1) m := by
        intro a1 a2 a3 a4 a5; dsimp only
        fstepR hseg 36
        by_cases hcar : (mn + 1 == 4503599627370496) = true
        · simp only [hcar, ↓reduceIte]
          fbrR hseg 37 hbd [bne_of_beq_true hcar]
          fstepR hseg 38; fretR hseg 39
        · have hcarf : (mn + 1 == 4503599627370496) = false := Bool.eq_false_iff.mpr hcar
          simp only [hcarf, Bool.false_eq_true, ↓reduceIte]
          fbrR hseg 37 hbd [bne_of_beq_false hcarf]
          fretR hseg 35
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        fbrR hseg 32 hbd [rem, h5]
        exact h36 _ _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        fbrR hseg 32 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · fbrR hseg 33 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            fbrR hseg 34 hbd [mn, hodd]
            exact h36 _ _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            fbrR hseg 34 hbd [mn, hoddf]
            fretR hseg 35
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          fbrR hseg 33 hbd [rem, bne_of_beq_false h4f]
          fretR hseg 35
    · have hsltf : decide (sig < 36028797018963968) = false := decide_eq_false hslt
      simp only [he1, hsltf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      fbrR hseg 28 hbd [hslt]
      exact h40 _ _ _ _
  · have he1f : (exp == 1) = false := Bool.eq_false_iff.mpr he1
    simp only [he1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    fbrR hseg 26 hbd [bne_of_beq_false he1f]
    exact h40 _ _ _ _

private theorem f64uRoundPackRB64_avm_exact {P : Prog} {e eMsb : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32} {msbInfo : FnInfo}
    (hbd : e.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanonRB64 msbSlot).size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap ((f64uRoundPackCanonRB64 msbSlot)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD msbSlot.toNat msbSlot).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    (exp sig : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [exp, sig, 0, 0, 0, 0], 1, m, stk⟩ (f64uRoundPack exp sig) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uRoundPack
  by_cases hz : (sig == 0) = true
  · simp only [hz, ↓reduceIte]
    fbrR hseg 0 hbd [hz]
    fstepR hseg 63; fretR hseg 64
  · have hzf : (sig == 0) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    fbrR hseg 0 hbd [hzf]
    fstepR hseg 1
    by_cases hhi : 72057594037927936 ≤ sig
    · simp only [hhi, ↓reduceIte]
      fbrR hseg 2 hbd [hhi]
      apply avm_returns_call (hget := by rw [hseg 16 (by simp [f64uRoundPackCanonRB64])]; rfl)
        (hfn := hmsbFn)
      · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
        simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_5, List.getD_cons_zero,
          List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          List.take, List.replicate, List.cons_append, List.nil_append]
        exact f64uMsb64_avm_exact (f64uMsb64CanonRB64_eq_legacy ▸ hmsbSeg) sig m _
      · dsimp only [AVM.writeSlice]
        simp only [u16_2, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc, Nat.reduceAdd]
        generalize f64uMsb64 sig = msb
        fstepR hseg 17; fstepR hseg 18; fstepR hseg 19; fstepR hseg 20; fstepR hseg 21
        fstepR hseg 22; fstepR hseg 23; fstepR hseg 24; fstepR hseg 25
        exact f64uRoundPackRB64_tail_exact hbd hseg _ _ _ _ _ _ m stk
    · simp only [hhi, ↓reduceIte]
      fbrR hseg 2 hbd [hhi]
      fstepR hseg 3
      by_cases hlo : sig < 36028797018963968
      · fbrR hseg 4 hbd [hlo]
        fstepR hseg 5
        by_cases he2 : 2 ≤ exp
        · simp only [hlo, he2, decide_true, Bool.and_true, ↓reduceIte]
          fbrR hseg 6 hbd [he2]
          apply avm_returns_call (hget := by rw [hseg 7 (by simp [f64uRoundPackCanonRB64])]; rfl)
            (hfn := hmsbFn)
          · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
            simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_5, List.getD_cons_zero,
              List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
              List.take, List.replicate, List.cons_append, List.nil_append]
            exact f64uMsb64_avm_exact (f64uMsb64CanonRB64_eq_legacy ▸ hmsbSeg) sig m _
          · dsimp only [AVM.writeSlice]
            simp only [u16_2, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc, Nat.reduceAdd]
            generalize f64uMsb64 sig = msb
            fstepR hseg 8; fstepR hseg 9; fstepR hseg 10; fstepR hseg 11; fstepR hseg 12
            fstepR hseg 13; fstepR hseg 14
            fbrR hseg 15 hbd []
            exact f64uRoundPackRB64_tail_exact hbd hseg _ _ _ _ _ _ m stk
        · have he2f : decide (2 ≤ exp) = false := decide_eq_false he2
          simp only [hlo, he2f, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          fbrR hseg 6 hbd [he2]
          simpa only [hlo, decide_true, Bool.and_true] using
            f64uRoundPackRB64_tail_exact hbd hseg exp sig _ _ _ _ m stk
      · have hlof : decide (sig < 36028797018963968) = false := decide_eq_false hlo
        simp only [hlof, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        fbrR hseg 4 hbd [hlo]
        simpa only [hlof, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using
          f64uRoundPackRB64_tail_exact hbd hseg exp sig _ _ _ _ m stk

private theorem f64uAddSlowRB64_avm_exact {P : Prog} {e eRp eMsb : UInt32} {fnMap : Array UInt32}
    {rpInfo msbInfo : FnInfo}
    (hbd : e.toNat + 43 < 2 ^ 32) (hbdRp : eRp.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uAddSlowCanonRB64.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uAddSlowCanonRB64[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanonRB64 3).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanonRB64 3)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 3 3).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    (a b : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [a, b, 0, 0, 0, 0, 0, 0], 1, m, stk⟩ (f64uAddSlow a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uAddSlow
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]
    fbrR hseg 0 hbd [ha0]; fretR hseg 42
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    fbrR hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      fbrR hseg 1 hbd [hb0]; fretR hseg 41
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      fbrR hseg 1 hbd [hb0f]
      fstepR hseg 2; fstepR hseg 3; fstepR hseg 4
      generalize haa : (if a < b then b else a) = aa
      generalize hbb : (if a < b then a else b) = bb
      have hpair : (if a < b then (b, a) else (a, b)) = (aa, bb) := by
        split <;> simp [← haa, ← hbb, *]
      rw [hpair]; dsimp only
      fstepR hseg 5; fstepR hseg 6
      let ea := aa >>> 52
      by_cases hinf : 2047 ≤ ea
      · simp only [ea, hinf, ↓reduceIte]
        fbrR hseg 7 hbd [ea, hinf]; fretR hseg 40
      · simp only [ea, hinf, ↓reduceIte]
        fbrR hseg 7 hbd [ea, hinf]
        fstepR hseg 8; fstepR hseg 9; fstepR hseg 10; fstepR hseg 11; fstepR hseg 12
        fstepR hseg 13; fstepR hseg 14; fstepR hseg 15; fstepR hseg 16; fstepR hseg 17
        fstepR hseg 18; fstepR hseg 19
        generalize hma : (if (ea == 0) = true then (aa &&& 4503599627370495) <<< 3
          else ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) = ma
        generalize hdea : (if (ea == 0) = true then (1 : UInt64) else ea) = dea
        let mb := (bb &&& 4503599627370495) <<< 3
        let sh := dea - 1
        by_cases hsh57 : 57 ≤ sh
        · simp only [sh, hsh57, ↓reduceIte]
          fbrR hseg 20 hbd [sh, hsh57]; fretR hseg 39
        · simp only [sh, hsh57, ↓reduceIte]
          fbrR hseg 20 hbd [sh, hsh57]
          have h28 : ∀ (sb a2 a3 a6 a7 : UInt64),
              AvmReturns P ⟨e.toNat + 28,
                [sb, dea, a2, a3, if (ea == 0) = true then 1 else 0, ma, a6, a7], 1, m, stk⟩
                (let sum := ma + sb
                 if ea == 0 then
                   if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
                 else f64uRoundPack dea sum) m := by
            intro sb a2 a3 a6 a7; dsimp only
            fstepR hseg 28
            by_cases hea0 : (ea == 0) = true
            · simp only [hea0, ↓reduceIte]
              fbrR hseg 29 hbd [hea0]
              fstepR hseg 32
              by_cases hge55 : 36028797018963968 ≤ ma + sb
              · simp only [hge55, ↓reduceIte]
                fbrR hseg 33 hbd [hge55]
                fstepR hseg 36
                apply avm_returns_call (hget := by rw [hseg 37 (by decide)]; rfl) (hfn := hrpFn)
                · rw [hrpMeta.1, hrpMeta.2.1, hrpMeta.2.2.1, hrpMeta.2.2.2]
                  simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_2, u16_6, List.getD_cons_zero,
                    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                    Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
                  exact f64uRoundPackRB64_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg
                    1 (ma + sb) m _
                · dsimp only [AVM.writeSlice]
                  simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
                  fretR hseg 38
              · simp only [hge55, ↓reduceIte]
                fbrR hseg 33 hbd [hge55]
                fstepR hseg 34; fretR hseg 35
            · have hea0f : (ea == 0) = false := Bool.eq_false_iff.mpr hea0
              simp only [hea0f, Bool.false_eq_true, ↓reduceIte]
              fbrR hseg 29 hbd [hea0f]
              apply avm_returns_call (hget := by rw [hseg 30 (by decide)]; rfl) (hfn := hrpFn)
              · rw [hrpMeta.1, hrpMeta.2.1, hrpMeta.2.2.1, hrpMeta.2.2.2]
                simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_2, u16_6, List.getD_cons_zero,
                  List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                  Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
                exact f64uRoundPackRB64_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg
                  dea (ma + sb) m _
              · dsimp only [AVM.writeSlice]
                simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
                fretR hseg 31
          by_cases hsh0 : (sh == 0) = true
          · simp only [sh, hsh0, ↓reduceIte]
            fbrR hseg 21 hbd [sh, hsh0]
            exact h28 mb _ _ _ _
          · have hsh0f : (sh == 0) = false := Bool.eq_false_iff.mpr hsh0
            simp only [sh, hsh0f, Bool.false_eq_true, ↓reduceIte]
            fbrR hseg 21 hbd [sh, hsh0f]
            fstepR hseg 22; fstepR hseg 23; fstepR hseg 24; fstepR hseg 25
            fstepR hseg 26; fstepR hseg 27
            exact h28 _ _ _ _ _

private theorem f64uAddRB64_avm_exact {P : Prog} {e eSl eRp eMsb : UInt32} {fnMap : Array UInt32}
    {slInfo rpInfo msbInfo : FnInfo}
    (hbd : e.toNat + 53 < 2 ^ 32) (hbdSl : eSl.toNat + 43 < 2 ^ 32)
    (hbdRp : eRp.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uAddCanon0RB64.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uAddCanon0RB64[i]'hi)))
    (hslFn : P.fns[(fnMap.getD 1 1).toNat]? = some slInfo)
    (hslMeta : slInfo.entry = eSl ∧ slInfo.arity = 2 ∧ slInfo.retCount = 1 ∧ slInfo.numSlots = 8)
    (hslSeg : ∀ i (hi : i < f64uAddSlowCanonRB64.size),
      P.code[eSl.toNat + i]? = some (relocCallInstr eSl fnMap (f64uAddSlowCanonRB64[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanonRB64 3).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanonRB64 3)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 3 3).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    (a b r2 r3 r4 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [a, b, r2, r3, r4], 1, m, stk⟩ (f64uAdd a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uAdd
  fstepR hseg 0; fstepR hseg 1; fstepR hseg 2
  generalize haa : (if b ≤ a then a else b) = aa
  generalize hbb : (if b ≤ a then b else a) = bb
  have hpair : (if b ≤ a then (a, b) else (b, a)) = (aa, bb) := by
    split <;> simp [← haa, ← hbb, *]
  rw [hpair]; dsimp only
  fstepR hseg 3; fstepR hseg 4
  let ea := aa >>> 52
  let eb := bb >>> 52
  by_cases heb0 : (eb == 0) = true
  · simp only [eb, heb0, ↓reduceIte]
    fbrR hseg 5 hbd [eb, heb0]
    apply avm_returns_call (hget := by rw [hseg 51 (by decide)]; rfl) (hfn := hslFn)
    · rw [hslMeta.1, hslMeta.2.1, hslMeta.2.2.1, hslMeta.2.2.2]
      simp only [AVM.initFrame, AVM.readSlice, u16_2, u16_8, List.getD_cons_zero,
        List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
        List.take, List.replicate, List.cons_append, List.nil_append]
      exact f64uAddSlowRB64_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg
        hmsbFn hmsbMeta hmsbSeg aa bb m _
    · dsimp only [AVM.writeSlice]
      simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
      fretR hseg 52
  · have heb0f : (eb == 0) = false := Bool.eq_false_iff.mpr heb0
    simp only [eb, heb0f, Bool.false_eq_true, ↓reduceIte]
    fbrR hseg 5 hbd [eb, heb0f]
    fstepR hseg 6
    by_cases hinf : 2047 ≤ ea
    · simp only [ea, hinf, ↓reduceIte]
      fbrR hseg 7 hbd [ea, hinf]
      apply avm_returns_call (hget := by rw [hseg 49 (by decide)]; rfl) (hfn := hslFn)
      · rw [hslMeta.1, hslMeta.2.1, hslMeta.2.2.1, hslMeta.2.2.2]
        simp only [AVM.initFrame, AVM.readSlice, u16_2, u16_8, List.getD_cons_zero,
          List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          List.take, List.replicate, List.cons_append, List.nil_append]
        exact f64uAddSlowRB64_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg
          hmsbFn hmsbMeta hmsbSeg aa bb m _
      · dsimp only [AVM.writeSlice]
        simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
        fretR hseg 50
    · simp only [ea, hinf, ↓reduceIte]
      fbrR hseg 7 hbd [ea, hinf]
      fstepR hseg 8; fstepR hseg 9
      let sh := ea - eb
      by_cases hsh57 : 57 ≤ sh
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        fbrR hseg 10 hbd [sh, ea, eb, hsh57]; fretR hseg 48
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        fbrR hseg 10 hbd [sh, ea, eb, hsh57]
        fstepR hseg 11; fstepR hseg 12; fstepR hseg 13; fstepR hseg 14; fstepR hseg 15
        fstepR hseg 16; fstepR hseg 17; fstepR hseg 18; fstepR hseg 19; fstepR hseg 20
        fstepR hseg 21; fstepR hseg 22; fstepR hseg 23; fstepR hseg 24
        generalize hsum0 :
          (((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) +
          ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3 >>> sh) |||
            if ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3) &&&
              ((1 <<< sh) - 1) != 0) = true then 1 else 0) = sum0
        fstepR hseg 25; fstepR hseg 26; fstepR hseg 27; fstepR hseg 28; fstepR hseg 29
        fstepR hseg 30; fstepR hseg 31
        generalize hsum1 :
          (if 72057594037927936 ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1) else sum0) = sum1
        generalize hexp1 : (if 72057594037927936 ≤ sum0 then ea + 1 else ea) = exp1
        have hp2 : (if 72057594037927936 ≤ sum0 then ((sum0 >>> 1) ||| (sum0 &&& 1), ea + 1)
            else (sum0, ea)) = (sum1, exp1) := by
          split <;> simp [← hsum1, ← hexp1, *]
        rw [hp2]; dsimp only
        fstepR hseg 32; fstepR hseg 33; fstepR hseg 34; fstepR hseg 35; fstepR hseg 36
        fstepR hseg 37
        generalize hm1 : ((sum1 >>> 3) +
          (if (5 : UInt64) ≤ (sum1 &&& (7 : UInt64)) + ((sum1 >>> 3) &&& 1) then (1 : UInt64)
            else 0) : UInt64) = m1
        fstepR hseg 38; fstepR hseg 39; fstepR hseg 40; fstepR hseg 41; fstepR hseg 42
        fstepR hseg 43; fstepR hseg 44; fstepR hseg 45; fstepR hseg 46
        fretR hseg 47

private theorem f64uMulRB64_tail_exact {P : Prog} {e eRp eMsb : UInt32} {fnMap : Array UInt32}
    {rpInfo msbInfo : FnInfo}
    (hbd : e.toNat + 111 < 2 ^ 32) (hbdRp : eRp.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uMulCanon0RB64.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uMulCanon0RB64[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanonRB64 1).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanonRB64 1)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 1 1).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    (expBias mb ma v3 v4 v5 v6 v8 v9 v10 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 34, [expBias, mb, ma, v3, v4, v5, v6, 1, v8, v9, v10], 1, m, stk⟩
      (let aHi := ma >>> 26
       let aLo := ma &&& 67108863
       let bHi := mb >>> 26
       let bLo := mb &&& 67108863
       let p00 := aLo * bLo
       let p01 := aLo * bHi
       let p10 := aHi * bLo
       let p11 := aHi * bHi
       let mid := (p01 + p10) + (p00 >>> 26)
       let loSticky : UInt64 := if (p00 &&& 67108863) != 0 then 1 else 0
       let top := (p11 <<< 3) + (mid >>> 23)
       let loSticky := if (mid &&& 8388607) != 0 then 1 else loSticky
       let sig55 := top ||| loSticky
       let (expBias, sig55) :=
         if 72057594037927936 ≤ sig55 then (expBias + 1, (sig55 >>> 1) ||| (sig55 &&& 1))
         else (expBias, sig55)
       if expBias < 1024 then
         let sh := 1024 - expBias
         if 57 ≤ sh then 0
         else
           let lost := sig55 &&& ((1 <<< sh) - 1)
           let sticky : UInt64 := if lost != 0 then 1 else 0
           f64uRoundPack 1 ((sig55 >>> sh) ||| sticky)
       else
         let exp := expBias - 1023
         if 2047 ≤ exp then 9218868437227405312
         else
           let mn := sig55 >>> 3
           let inc : UInt64 := if 5 ≤ (sig55 &&& 7) + (mn &&& 1) then 1 else 0
           let mn := mn + inc
           let ov : UInt64 := if 9007199254740992 ≤ mn then 1 else 0
           let mn := mn >>> ov
           let exp := exp + ov
           if 2047 ≤ exp then 9218868437227405312
           else (exp <<< 52) ||| (mn &&& 4503599627370495)) m := by
  dsimp only
  fstepR hseg 34; fstepR hseg 35; fstepR hseg 36; fstepR hseg 37
  fstepR hseg 38; fstepR hseg 39; fstepR hseg 40; fstepR hseg 41
  fstepR hseg 42; fstepR hseg 43; fstepR hseg 44; fstepR hseg 45
  fstepR hseg 46; fstepR hseg 47; fstepR hseg 48; fstepR hseg 49
  fstepR hseg 50; fstepR hseg 51; fstepR hseg 52; fstepR hseg 53
  generalize hsig0 :
    (((((ma >>> 26) * (mb >>> 26)) <<< 3) +
      ((((ma &&& (67108863 : UInt64)) * (mb >>> 26) + (ma >>> 26) * (mb &&& (67108863 : UInt64))) +
        (((ma &&& (67108863 : UInt64)) * (mb &&& (67108863 : UInt64))) >>> 26)) >>> 23)) |||
    (if (((((ma &&& (67108863 : UInt64)) * (mb >>> 26) +
      (ma >>> 26) * (mb &&& (67108863 : UInt64))) +
        (((ma &&& (67108863 : UInt64)) * (mb &&& (67108863 : UInt64))) >>> 26)) &&& (8388607 :
          UInt64)) != 0) = true
     then (1 : UInt64)
     else if ((((ma &&& (67108863 : UInt64)) * (mb &&& (67108863 : UInt64))) &&& (67108863 :
       UInt64)) != 0) = true then 1 else 0) :
      UInt64) = sig0
  fstepR hseg 54; fstepR hseg 55; fstepR hseg 56; fstepR hseg 57; fstepR hseg 58
  fstepR hseg 59; fstepR hseg 60
  generalize heb2 : (if 72057594037927936 ≤ sig0 then expBias + 1 else expBias) = eb2
  generalize hsig1 :
    (if 72057594037927936 ≤ sig0 then (sig0 >>> 1) ||| (sig0 &&& 1) else sig0) = sig1
  have hp : (if 72057594037927936 ≤ sig0 then (expBias + 1, (sig0 >>> 1) ||| (sig0 &&& 1))
      else (expBias, sig0)) = (eb2, sig1) := by
    split <;> simp [← heb2, ← hsig1, *]
  rw [hp]; dsimp only
  fstepR hseg 61
  by_cases hsub : eb2 < 1024
  · simp only [hsub, ↓reduceIte]
    fbrR hseg 62 hbd [hsub]
    fstepR hseg 88; fstepR hseg 89; fstepR hseg 90
    let sh := 1024 - eb2
    by_cases hsh57 : 57 ≤ sh
    · simp only [sh, hsh57, ↓reduceIte]
      fbrR hseg 91 hbd [sh, hsh57]
      fstepR hseg 101; fretR hseg 102
    · simp only [sh, hsh57, ↓reduceIte]
      fbrR hseg 91 hbd [sh, hsh57]
      fstepR hseg 92; fstepR hseg 93; fstepR hseg 94; fstepR hseg 95
      fstepR hseg 96; fstepR hseg 97; fstepR hseg 98
      apply avm_returns_call (hget := by rw [hseg 99 (by decide)]; rfl) (hfn := hrpFn)
      · rw [hrpMeta.1, hrpMeta.2.1, hrpMeta.2.2.1, hrpMeta.2.2.2]
        simp only [AVM.initFrame, AVM.readSlice, u16_0, u16_2, u16_6, List.getD_cons_zero,
          List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          List.take, List.replicate, List.cons_append, List.nil_append]
        exact f64uRoundPackRB64_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg 1 _ m _
      · dsimp only [AVM.writeSlice]
        simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
        fretR hseg 100
  · simp only [hsub, ↓reduceIte]
    fbrR hseg 62 hbd [hsub]
    fstepR hseg 63; fstepR hseg 64
    let exp := eb2 - 1023
    by_cases hinf : 2047 ≤ exp
    · simp only [exp, hinf, ↓reduceIte]
      fbrR hseg 65 hbd [exp, hinf]
      fstepR hseg 86; fretR hseg 87
    · simp only [exp, hinf, ↓reduceIte]
      fbrR hseg 65 hbd [exp, hinf]
      fstepR hseg 66; fstepR hseg 67; fstepR hseg 68; fstepR hseg 69; fstepR hseg 70
      fstepR hseg 71
      generalize hmn1 : ((sig1 >>> 3) +
        (if (5 : UInt64) ≤ (sig1 &&& (7 : UInt64)) + ((sig1 >>> 3) &&& 1) then (1 : UInt64)
          else 0) : UInt64) = mn1
      fstepR hseg 72; fstepR hseg 73; fstepR hseg 74; fstepR hseg 75; fstepR hseg 76
      fstepR hseg 77; fstepR hseg 78; fstepR hseg 79; fstepR hseg 80
      fretR hseg 81

private theorem f64uMulRB64_avm_exact {P : Prog} {e eMsb eRp : UInt32} {fnMap : Array UInt32}
    {msbInfo rpInfo : FnInfo}
    (hbd : e.toNat + 111 < 2 ^ 32) (hbdRp : eRp.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uMulCanon0RB64.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uMulCanon0RB64[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 1 1).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanonRB64 1).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanonRB64 1)[i]'hi)))
    (a b r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [a, b, r2, r3, r4, r5, r6, r7, r8, r9, r10], 1, m, stk⟩
      (f64uMul a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uMul
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]
    fbrR hseg 0 hbd [ha0]; fstepR hseg 109; fretR hseg 110
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    fbrR hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      fbrR hseg 1 hbd [hb0]; fstepR hseg 107; fretR hseg 108
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      fbrR hseg 1 hbd [hb0f]
      fstepR hseg 2; fstepR hseg 3; fstepR hseg 4
      let ea := a >>> 52
      let eb := b >>> 52
      by_cases heaI : 2047 ≤ ea
      · simp only [ea, heaI, ↓reduceIte]
        fbrR hseg 5 hbd [ea, heaI]; fstepR hseg 105; fretR hseg 106
      · simp only [ea, heaI, ↓reduceIte]
        fbrR hseg 5 hbd [ea, heaI]
        fstepR hseg 6
        by_cases hebI : 2047 ≤ eb
        · simp only [eb, hebI, ↓reduceIte]
          fbrR hseg 7 hbd [eb, hebI]; fstepR hseg 103; fretR hseg 104
        · simp only [eb, hebI, ↓reduceIte]
          fbrR hseg 7 hbd [eb, hebI]
          fstepR hseg 8; fstepR hseg 9; fstepR hseg 10; fstepR hseg 11
          fstepR hseg 12; fstepR hseg 13; fstepR hseg 14; fstepR hseg 15
          fstepR hseg 16; fstepR hseg 17; fstepR hseg 18; fstepR hseg 19
          generalize hma0 : (if (ea == 0) = true then a &&& 4503599627370495
            else (a &&& 4503599627370495) ||| 4503599627370496) = ma0
          generalize hmb0 : (if (eb == 0) = true then b &&& 4503599627370495
            else (b &&& 4503599627370495) ||| 4503599627370496) = mb0
          generalize heb0 : ((if (ea == 0) = true then (1 : UInt64) else ea) +
            (if (eb == 0) = true then 1 else eb)) = eb0
          have h27 : ∀ (ma eb1 v3 v5 v6 v8 v9 v10 : UInt64),
              AvmReturns P ⟨e.toNat + 27,
                [eb1, mb0, ma, v3, if (eb == 0) = true then 1 else 0, v5, v6, 1, v8, v9, v10],
                1, m, stk⟩
                (match (if eb == 0 then
                    let sh := 52 - f64uMsb64 mb0
                    if eb1 ≤ sh then none else some (mb0 <<< sh, eb1 - sh)
                  else some (mb0, eb1)) with
                 | none => 0
                 | some (mb, expBias) =>
                   let aHi := ma >>> 26
                   let aLo := ma &&& 67108863
                   let bHi := mb >>> 26
                   let bLo := mb &&& 67108863
                   let p00 := aLo * bLo
                   let p01 := aLo * bHi
                   let p10 := aHi * bLo
                   let p11 := aHi * bHi
                   let mid := (p01 + p10) + (p00 >>> 26)
                   let loSticky : UInt64 := if (p00 &&& 67108863) != 0 then 1 else 0
                   let top := (p11 <<< 3) + (mid >>> 23)
                   let loSticky := if (mid &&& 8388607) != 0 then 1 else loSticky
                   let sig55 := top ||| loSticky
                   let (expBias, sig55) :=
                     if 72057594037927936 ≤ sig55 then
                       (expBias + 1, (sig55 >>> 1) ||| (sig55 &&& 1))
                     else (expBias, sig55)
                   if expBias < 1024 then
                     let sh := 1024 - expBias
                     if 57 ≤ sh then 0
                     else
                       let lost := sig55 &&& ((1 <<< sh) - 1)
                       let sticky : UInt64 := if lost != 0 then 1 else 0
                       f64uRoundPack 1 ((sig55 >>> sh) ||| sticky)
                   else
                     let exp := expBias - 1023
                     if 2047 ≤ exp then 9218868437227405312
                     else
                       let mn := sig55 >>> 3
                       let inc : UInt64 := if 5 ≤ (sig55 &&& 7) + (mn &&& 1) then 1 else 0
                       let mn := mn + inc
                       let ov : UInt64 := if 9007199254740992 ≤ mn then 1 else 0
                       let mn := mn >>> ov
                       let exp := exp + ov
                       if 2047 ≤ exp then 9218868437227405312
                       else (exp <<< 52) ||| (mn &&& 4503599627370495)) m := by
            intro ma eb1 v3 v5 v6 v8 v9 v10
            by_cases hebz : (eb == 0) = true
            · simp only [hebz, ↓reduceIte]
              fbrR hseg 27 hbd [hebz]
              apply avm_returns_call (hget := by rw [hseg 28 (by decide)]; rfl) (hfn := hmsbFn)
              · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
                simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_5, List.getD_cons_zero,
                  List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                  Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
                exact f64uMsb64_avm_exact (f64uMsb64CanonRB64_eq_legacy ▸ hmsbSeg) mb0 m _
              · dsimp only [AVM.writeSlice]
                simp only [u16_3, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc,
                  Nat.reduceAdd]
                generalize f64uMsb64 mb0 = msbB
                fstepR hseg 29; fstepR hseg 30; fstepR hseg 31
                by_cases huf : eb1 ≤ 52 - msbB
                · simp only [huf, ↓reduceIte]
                  fbrR hseg 32 hbd [huf]; fstepR hseg 84; fretR hseg 85
                · simp only [huf, ↓reduceIte]
                  fbrR hseg 32 hbd [huf]
                  fstepR hseg 33
                  exact f64uMulRB64_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta
                    hmsbSeg _ _ _ _ _ _ _ _ _ _ m stk
            · have hebzf : (eb == 0) = false := Bool.eq_false_iff.mpr hebz
              simp only [hebzf, Bool.false_eq_true, ↓reduceIte]
              fbrR hseg 27 hbd [hebzf]
              exact f64uMulRB64_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta
                hmsbSeg _ _ _ _ _ _ _ _ _ _ m stk
          by_cases heaz : (ea == 0) = true
          · simp only [ea, heaz, ↓reduceIte]
            fbrR hseg 20 hbd [ea, heaz]
            apply avm_returns_call (hget := by rw [hseg 21 (by decide)]; rfl) (hfn := hmsbFn)
            · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
              simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_2, u16_5, List.getD_cons_zero,
                List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
              exact f64uMsb64_avm_exact (f64uMsb64CanonRB64_eq_legacy ▸ hmsbSeg) ma0 m _
            · dsimp only [AVM.writeSlice]
              simp only [u16_3, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc,
                Nat.reduceAdd]
              generalize f64uMsb64 ma0 = msbA
              fstepR hseg 22; fstepR hseg 23; fstepR hseg 24
              by_cases huf : eb0 ≤ 52 - msbA
              · simp only [huf, ↓reduceIte]
                fbrR hseg 25 hbd [huf]; fstepR hseg 82; fretR hseg 83
              · simp only [huf, ↓reduceIte]
                fbrR hseg 25 hbd [huf]
                fstepR hseg 26
                exact h27 _ _ _ _ _ _ _ _
          · have heazf : (ea == 0) = false := Bool.eq_false_iff.mpr heaz
            simp only [ea, heazf, Bool.false_eq_true, ↓reduceIte]
            fbrR hseg 20 hbd [ea, heazf]
            exact h27 _ _ _ _ _ _ _ _

/-! ## 2. Relocation-Invariant Top-Level RB64 `AVM.run` Exactness -/

/-- **Relocation-invariant RB64 `Float64` `AVM.run` exactness on arbitrary call stack
(`checkFloat64CanonRB64_avm_returns_any`):**
For ANY well-formed program `P` passing `checkFloat64CanonRB64 P fnIdx op = true`, executing
`fnIdx` on any `numSlots`-length frame with `f0[0] = a`, `f0[1] = b` returns `op.eval a b`
(`<= std3`). -/
public theorem checkFloat64CanonRB64_avm_returns_any {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hwf : Prog.wf P = true) (hchk : checkFloat64CanonRB64 P fnIdx op = true)
    (a b : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    ∃ (hfn : fnIdx < P.fns.size),
      ∀ (f0 : List UInt64),
        f0.length = (P.fns[fnIdx]'hfn).numSlots.toNat →
        f0.getD 0 0 = a → f0.getD 1 0 = b →
        AvmReturns P ⟨(P.fns[fnIdx]'hfn).entry.toNat, f0, 1, m, stk⟩ (op.eval a b) m := by
  cases op with
  | add =>
    obtain ⟨hfn, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanonRB64_sound hchk
    obtain ⟨hm0, hf0, _, _, hNs0, hLen0, hSeg0⟩ :=
      checkF64uAddCanonWithRB64_slot hwith (k := 0) (by decide)
    obtain ⟨hm1, hf1, hAr1, hRc1, hNs1, hLen1, hSeg1⟩ :=
      checkF64uAddCanonWithRB64_slot hwith (k := 1) (by decide)
    obtain ⟨hm2, hf2, hAr2, hRc2, hNs2, hLen2, hSeg2⟩ :=
      checkF64uAddCanonWithRB64_slot hwith (k := 2) (by decide)
    obtain ⟨hm3, hf3, hAr3, hRc3, hNs3, _, hSeg3⟩ :=
      checkF64uAddCanonWithRB64_slot hwith (k := 3) (by decide)
    simp only [f64uAddCanonFnsRB64, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hNs0 hLen0 hSeg0 hAr1 hRc1 hNs1 hLen1 hSeg1
    simp only [f64uAddCanonFnsRB64, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hAr2 hRc2 hNs2 hLen2 hSeg2 hAr3 hRc3 hNs3 hSeg3
    obtain ⟨hle0, hc0⟩ := checkCodeSegRelocCall_sound hSeg0
    obtain ⟨hle1, hc1⟩ := checkCodeSegRelocCall_sound hSeg1
    obtain ⟨hle2, hc2⟩ := checkCodeSegRelocCall_sound hSeg2
    obtain ⟨hle3, hc3⟩ := checkCodeSegRelocCall_sound hSeg3
    have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
      rw [Array.getElem?_eq_getElem hm0] at h0
      have e := Option.some.inj h0
      rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 53 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd1 : (P.fns[(fnMap[1]'hm1).toNat]'hf1).entry.toNat + 43 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf1; rw [hLen1] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 65 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf2; rw [hLen2] at this; exact this
    have hgetFn : ∀ {k : Nat} (hk : k < fnMap.size) (hfk : (fnMap[k]'hk).toNat < P.fns.size),
        P.fns[(fnMap.getD k (UInt32.ofNat k)).toNat]? = some (P.fns[(fnMap[k]'hk).toNat]'hfk) := by
      intro k hk hfk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some,
        Array.getElem?_eq_getElem hfk]
    refine ⟨hfn, fun f0 hlen ha0 hb0 => ?_⟩
    have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hinfoEq, hNs0] at hlen
    rcases f0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons, u16_5] at hlen <;> try omega
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ha0 hb0
    subst x0; subst x1; rw [← hinfoEq]
    exact f64uAddRB64_avm_exact hbd0 hbd1 hbd2
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc0 i hi))
      (hgetFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc1 i hi))
      (hgetFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc2 i hi))
      (hgetFn hm3 hf3) ⟨rfl, hAr3, hRc3, hNs3⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc3 i hi))
      a b x2 x3 x4 m stk
  | mul =>
    obtain ⟨hfn, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanonRB64_sound hchk
    obtain ⟨hm0, hf0, _, _, hNs0, hLen0, hSeg0⟩ :=
      checkF64uMulCanonWithRB64_slot hwith (k := 0) (by decide)
    obtain ⟨hm1, hf1, hAr1, hRc1, hNs1, _, hSeg1⟩ :=
      checkF64uMulCanonWithRB64_slot hwith (k := 1) (by decide)
    obtain ⟨hm2, hf2, hAr2, hRc2, hNs2, hLen2, hSeg2⟩ :=
      checkF64uMulCanonWithRB64_slot hwith (k := 2) (by decide)
    simp only [f64uMulCanonFnsRB64, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hNs0 hLen0 hSeg0 hAr1 hRc1 hNs1 hSeg1
    simp only [f64uMulCanonFnsRB64, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hAr2 hRc2 hNs2 hLen2 hSeg2
    obtain ⟨hle0, hc0⟩ := checkCodeSegRelocCall_sound hSeg0
    obtain ⟨hle1, hc1⟩ := checkCodeSegRelocCall_sound hSeg1
    obtain ⟨hle2, hc2⟩ := checkCodeSegRelocCall_sound hSeg2
    have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
      rw [Array.getElem?_eq_getElem hm0] at h0
      have e := Option.some.inj h0
      rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 111 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 65 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf2; rw [hLen2] at this; exact this
    have hgetFn : ∀ {k : Nat} (hk : k < fnMap.size) (hfk : (fnMap[k]'hk).toNat < P.fns.size),
        P.fns[(fnMap.getD k (UInt32.ofNat k)).toNat]? = some (P.fns[(fnMap[k]'hk).toNat]'hfk) := by
      intro k hk hfk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some,
        Array.getElem?_eq_getElem hfk]
    refine ⟨hfn, fun f0 hlen ha0 hb0 => ?_⟩
    have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hinfoEq, hNs0] at hlen
    rcases f0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
      ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons,
        show (11 : UInt16).toNat = 11 from rfl] at hlen <;> try omega
    simp only [List.getD_cons_zero, List.getD_cons_succ] at ha0 hb0
    subst x0; subst x1; rw [← hinfoEq]
    exact f64uMulRB64_avm_exact hbd0 hbd2
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc0 i hi))
      (hgetFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc1 i hi))
      (hgetFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc2 i hi))
      a b x2 x3 x4 x5 x6 x7 x8 x9 x10 m stk

/-- **Relocation-invariant RB64 `Float64` `AVM.run` exactness (`checkFloat64CanonRB64_avm_exact`):**
Top-level specialization of `checkFloat64CanonRB64_avm_returns_any` (`stk = []`, `<= std3`). -/
public theorem checkFloat64CanonRB64_avm_exact {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hwf : Prog.wf P = true) (hchk : checkFloat64CanonRB64 P fnIdx op = true)
    (a b : UInt64) (m : Mem 64) :
    ∃ (hfn : fnIdx < P.fns.size) (k : Nat),
      0 < k ∧
      ∀ r, AVM.run P (k + r)
        ⟨(P.fns[fnIdx]'hfn).entry.toNat,
          AVM.initFrame (P.fns[fnIdx]'hfn).numSlots.toNat [a, b], 1, m, []⟩ =
        .done [op.eval a b] m := by
  obtain ⟨hfn, hany⟩ := checkFloat64CanonRB64_avm_returns_any hwf hchk a b m []
  have hge2 : 2 ≤ (P.fns[fnIdx]'hfn).numSlots.toNat := by
    have hcanon : checkFloat64Canon P fnIdx op = true := by
      cases op <;> simp only [checkFloat64Canon, checkF64uAddCanon, checkF64uMulCanon,
        Bool.or_eq_true] <;> exact Or.inr hchk
    obtain ⟨_, _, _, _, _, hge, _, _, _⟩ := checkFloat64Canon_meta hcanon
    exact hge
  have hret := hany (AVM.initFrame (P.fns[fnIdx]'hfn).numSlots.toNat [a, b])
    (by unfold AVM.initFrame; simp; omega)
    (by
      unfold AVM.initFrame
      cases hns : (P.fns[fnIdx]'hfn).numSlots.toNat with
      | zero => omega
      | succ m' => cases m' with | zero => omega | succ _ => simp)
    (by
      unfold AVM.initFrame
      cases hns : (P.fns[fnIdx]'hfn).numSlots.toNat with
      | zero => omega
      | succ m' => cases m' with | zero => omega | succ _ => simp)
  obtain ⟨k, hkPos, hkRun⟩ := hret
  exact ⟨hfn, k, hkPos, hkRun⟩

end LeanQbe.T.FastInterp
