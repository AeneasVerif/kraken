/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64Float64
public import LeanQbe.T.FastInterp.Pack64Float64CommonLemmas

/-!
# Legacy `Float64` Canonical Template Symbolic Proofs (`Pack64Float64LegacyLemmas`)

Shared `AvmReaches` / `AvmReturns` combinators and legacy FI canonical-template symbolic
execution proofs for `f64u_msb64`, `f64u_round_pack`, `f64u_add_slow`, `f64u_add`, and
`f64u_mul`, factored out of `Pack64Float64Lemmas.lean` so both legacy and RB64 template
validators compose cleanly below the 2,500-LOC module cap (`<= std3`, 0 VM edits).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Exact Symbolic Verification of `f64u_round_pack`, `f64u_add_slow`, `f64u_add`,
and `f64u_mul` -/

private theorem f64uRoundPack_tail_exact {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32}
    (hbd : e.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanon msbSlot).size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap ((f64uRoundPackCanon msbSlot)[i]'hi)))
    (exp sig v2 v3 v4 v5 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 27, [exp, sig, v2, v3, v4, v5], 1, m, stk⟩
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
  have h41 : ∀ (v2' v3' v4' v5' : UInt64),
      AvmReturns P ⟨e.toNat + 41, [exp, sig, v2', v3', v4', v5'], 1, m, stk⟩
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
    f64_step hseg 41
    by_cases hinf : 2047 ≤ exp
    · simp only [hinf, ↓reduceIte]
      f64_br hseg 42 hbd [hinf]
      f64_step hseg 62; f64_ret hseg 63
    · simp only [hinf, ↓reduceIte]
      f64_br hseg 42 hbd [hinf]
      f64_step hseg 43 44 45
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h49 : ∀ (eP mP a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 49, [eP, mP, a2, a3, a4, a5], 1, m, stk⟩
            ((eP <<< 52) ||| (mP &&& 4503599627370495)) m := by
        intro eP mP a2 a3 a4 a5
        f64_step hseg 49 50 51; f64_ret hseg 52
      have h53 : ∀ (a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 53, [exp, mn, a2, a3, a4, a5], 1, m, stk⟩
            (let m1 := mn + 1
             if 9007199254740992 ≤ m1 then
               let m2 := m1 >>> 1
               let exp2 := exp + 1
               if 2047 ≤ exp2 then 9218868437227405312
               else (exp2 <<< 52) ||| (m2 &&& 4503599627370495)
             else (exp <<< 52) ||| (m1 &&& 4503599627370495)) m := by
        intro a2 a3 a4 a5; dsimp only
        f64_step hseg 53 54
        by_cases hov : 9007199254740992 ≤ mn + 1
        · simp only [hov, ↓reduceIte]
          f64_br hseg 55 hbd [hov]
          f64_step hseg 56 57 58
          by_cases hinf2 : 2047 ≤ exp + 1
          · simp only [hinf2, ↓reduceIte]
            f64_br hseg 59 hbd [hinf2]
            f64_step hseg 60; f64_ret hseg 61
          · simp only [hinf2, ↓reduceIte]
            f64_br hseg 59 hbd [hinf2]
            exact h49 _ _ _ _ _ _
        · simp only [hov, ↓reduceIte]
          f64_br hseg 55 hbd [hov]
          exact h49 _ _ _ _ _ _
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        f64_br hseg 46 hbd [rem, h5]
        exact h53 _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        f64_br hseg 46 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · f64_br hseg 47 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            f64_br hseg 48 hbd [mn, hodd]
            exact h53 _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            f64_br hseg 48 hbd [mn, hoddf]
            exact h49 _ _ _ _ _ _
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          f64_br hseg 47 hbd [rem, bne_of_beq_false h4f]
          exact h49 _ _ _ _ _ _
  by_cases he1 : (exp == 1) = true
  · f64_br hseg 27 hbd [bne_of_beq_true he1]
    f64_step hseg 28
    by_cases hslt : sig < 36028797018963968
    · simp only [he1, hslt, decide_true, Bool.and_true, ↓reduceIte]
      f64_br hseg 29 hbd [hslt]
      f64_step hseg 30 31 32
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h37 : ∀ (a1 a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 37, [mn, a1, a2, a3, a4, a5], 1, m, stk⟩
            (let m1 := mn + 1
             if m1 == 4503599627370496 then 4503599627370496 else m1) m := by
        intro a1 a2 a3 a4 a5; dsimp only
        f64_step hseg 37
        by_cases hcar : (mn + 1 == 4503599627370496) = true
        · simp only [hcar, ↓reduceIte]
          f64_br hseg 38 hbd [bne_of_beq_true hcar]
          f64_step hseg 39; f64_ret hseg 40
        · have hcarf : (mn + 1 == 4503599627370496) = false := Bool.eq_false_iff.mpr hcar
          simp only [hcarf, Bool.false_eq_true, ↓reduceIte]
          f64_br hseg 38 hbd [bne_of_beq_false hcarf]
          f64_ret hseg 36
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        f64_br hseg 33 hbd [rem, h5]
        exact h37 _ _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        f64_br hseg 33 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · f64_br hseg 34 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            f64_br hseg 35 hbd [mn, hodd]
            exact h37 _ _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            f64_br hseg 35 hbd [mn, hoddf]
            f64_ret hseg 36
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          f64_br hseg 34 hbd [rem, bne_of_beq_false h4f]
          f64_ret hseg 36
    · have hsltf : decide (sig < 36028797018963968) = false := decide_eq_false hslt
      simp only [he1, hsltf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      f64_br hseg 29 hbd [hslt]
      exact h41 _ _ _ _
  · have he1f : (exp == 1) = false := Bool.eq_false_iff.mpr he1
    simp only [he1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 27 hbd [bne_of_beq_false he1f]
    exact h41 _ _ _ _

private theorem f64uRoundPack_avm_exact {P : Prog} {e eMsb : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32} {msbInfo : FnInfo}
    (hbd : e.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanon msbSlot).size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap ((f64uRoundPackCanon msbSlot)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD msbSlot.toNat msbSlot).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64Canon.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64Canon[i]'hi)))
    (exp sig : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [exp, sig, 0, 0, 0, 0], 1, m, stk⟩ (f64uRoundPack exp sig) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uRoundPack
  by_cases hz : (sig == 0) = true
  · simp only [hz, ↓reduceIte]
    f64_br hseg 0 hbd [hz]
    f64_step hseg 64; f64_ret hseg 65
  · have hzf : (sig == 0) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 0 hbd [hzf]
    f64_step hseg 1
    by_cases hhi : 72057594037927936 ≤ sig
    · simp only [hhi, ↓reduceIte]
      f64_br hseg 2 hbd [hhi]
      refine avm_call_msb64 hseg 16 (by f64_lt_size) rfl hmsbFn hmsbMeta hmsbSeg ?_
      simp only [u16_1, u16_2, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero,
        List.set_cons_succ]
      generalize f64uMsb64 sig = msb
      f64_step hseg 17 18 19 20 21 22 23 24 25 26
      exact f64uRoundPack_tail_exact hbd hseg _ _ _ _ _ _ m stk
    · simp only [hhi, ↓reduceIte]
      f64_br hseg 2 hbd [hhi]
      f64_step hseg 3
      by_cases hlo : sig < 36028797018963968
      · f64_br hseg 4 hbd [hlo]
        f64_step hseg 5
        by_cases he2 : 2 ≤ exp
        · simp only [hlo, he2, decide_true, Bool.and_true, ↓reduceIte]
          f64_br hseg 6 hbd [he2]
          refine avm_call_msb64 hseg 7 (by f64_lt_size) rfl hmsbFn hmsbMeta hmsbSeg ?_
          simp only [u16_1, u16_2, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero,
            List.set_cons_succ]
          generalize f64uMsb64 sig = msb
          f64_step hseg 8 9 10 11 12 13 14
          f64_br hseg 15 hbd []
          exact f64uRoundPack_tail_exact hbd hseg _ _ _ _ _ _ m stk
        · have he2f : decide (2 ≤ exp) = false := decide_eq_false he2
          simp only [hlo, he2f, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          f64_br hseg 6 hbd [he2]
          simpa only [hlo, decide_true, Bool.and_true] using
            f64uRoundPack_tail_exact hbd hseg exp sig _ _ _ _ m stk
      · have hlof : decide (sig < 36028797018963968) = false := decide_eq_false hlo
        simp only [hlof, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        f64_br hseg 4 hbd [hlo]
        simpa only [hlof, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using
          f64uRoundPack_tail_exact hbd hseg exp sig _ _ _ _ m stk

private theorem f64uAddSlow_avm_exact {P : Prog} {e eRp eMsb : UInt32} {fnMap : Array UInt32}
    {rpInfo msbInfo : FnInfo}
    (hbd : e.toNat + 44 < 2 ^ 32) (hbdRp : eRp.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uAddSlowCanon.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uAddSlowCanon[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanon 3).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanon 3)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 3 3).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64Canon.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64Canon[i]'hi)))
    (a b : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [a, b, 0, 0, 0, 0, 0, 0], 1, m, stk⟩ (f64uAddSlow a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uAddSlow
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]
    f64_br hseg 0 hbd [ha0]; f64_ret hseg 43
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      f64_br hseg 1 hbd [hb0]; f64_ret hseg 42
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      f64_br hseg 1 hbd [hb0f]
      f64_step hseg 2 3 4
      generalize haa : (if a < b then b else a) = aa
      generalize hbb : (if a < b then a else b) = bb
      have hpair : (if a < b then (b, a) else (a, b)) = (aa, bb) := by
        split <;> simp [← haa, ← hbb, *]
      rw [hpair]; dsimp only
      f64_step hseg 5 6
      let ea := aa >>> 52
      by_cases hinf : 2047 ≤ ea
      · simp only [ea, hinf, ↓reduceIte]
        f64_br hseg 7 hbd [ea, hinf]; f64_ret hseg 41
      · simp only [ea, hinf, ↓reduceIte]
        f64_br hseg 7 hbd [ea, hinf]
        f64_step hseg 8 9 10 11 12 13 14 15 16 17 18 19
        generalize hma : (if (ea == 0) = true then (aa &&& 4503599627370495) <<< 3
          else ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) = ma
        generalize hdea : (if (ea == 0) = true then (1 : UInt64) else ea) = dea
        let mb := (bb &&& 4503599627370495) <<< 3
        let sh := dea - 1
        by_cases hsh57 : 57 ≤ sh
        · simp only [sh, hsh57, ↓reduceIte]
          f64_br hseg 20 hbd [sh, hsh57]; f64_ret hseg 40
        · simp only [sh, hsh57, ↓reduceIte]
          f64_br hseg 20 hbd [sh, hsh57]
          have h29 : ∀ (sb a2 a3 a6 a7 : UInt64),
              AvmReturns P ⟨e.toNat + 29,
                [sb, dea, a2, a3, if (ea == 0) = true then 1 else 0, ma, a6, a7], 1, m, stk⟩
                (let sum := ma + sb
                 if ea == 0 then
                   if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
                 else f64uRoundPack dea sum) m := by
            intro sb a2 a3 a6 a7; dsimp only
            f64_step hseg 29
            by_cases hea0 : (ea == 0) = true
            · simp only [hea0, ↓reduceIte]
              f64_br hseg 30 hbd [hea0]
              f64_step hseg 33
              by_cases hge55 : 36028797018963968 ≤ ma + sb
              · simp only [hge55, ↓reduceIte]
                f64_br hseg 34 hbd [hge55]
                f64_step hseg 37
                refine avm_call2_6_ret hseg 38 (by f64_lt_size) rfl (by f64_lt_size) rfl
                  hrpFn hrpMeta ?_
                simp only [u16_1, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
                exact f64uRoundPack_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg
                  1 (ma + sb) m _
              · simp only [hge55, ↓reduceIte]
                f64_br hseg 34 hbd [hge55]
                f64_step hseg 35; f64_ret hseg 36
            · have hea0f : (ea == 0) = false := Bool.eq_false_iff.mpr hea0
              simp only [hea0f, Bool.false_eq_true, ↓reduceIte]
              f64_br hseg 30 hbd [hea0f]
              refine avm_call2_6_ret hseg 31 (by f64_lt_size) rfl (by f64_lt_size) rfl
                hrpFn hrpMeta ?_
              simp only [u16_1, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
              exact f64uRoundPack_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg
                dea (ma + sb) m _
          by_cases hsh0 : (sh == 0) = true
          · simp only [sh, hsh0, ↓reduceIte]
            f64_br hseg 21 hbd [sh, hsh0]
            exact h29 mb _ _ _ _
          · have hsh0f : (sh == 0) = false := Bool.eq_false_iff.mpr hsh0
            simp only [sh, hsh0f, Bool.false_eq_true, ↓reduceIte]
            f64_br hseg 21 hbd [sh, hsh0f]
            f64_step hseg 22 23 24 25 26 27 28
            exact h29 _ _ _ _ _

private theorem f64uAdd_avm_exact {P : Prog} {e eSl eRp eMsb : UInt32} {fnMap : Array UInt32}
    {slInfo rpInfo msbInfo : FnInfo}
    (hbd : e.toNat + 56 < 2 ^ 32) (hbdSl : eSl.toNat + 44 < 2 ^ 32)
    (hbdRp : eRp.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uAddCanon0.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uAddCanon0[i]'hi)))
    (hslFn : P.fns[(fnMap.getD 1 1).toNat]? = some slInfo)
    (hslMeta : slInfo.entry = eSl ∧ slInfo.arity = 2 ∧ slInfo.retCount = 1 ∧ slInfo.numSlots = 8)
    (hslSeg : ∀ i (hi : i < f64uAddSlowCanon.size),
      P.code[eSl.toNat + i]? = some (relocCallInstr eSl fnMap (f64uAddSlowCanon[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanon 3).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanon 3)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 3 3).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64Canon.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64Canon[i]'hi)))
    (a b r2 r3 r4 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [a, b, r2, r3, r4], 1, m, stk⟩ (f64uAdd a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uAdd
  f64_step hseg 0 1 2
  generalize haa : (if b ≤ a then a else b) = aa
  generalize hbb : (if b ≤ a then b else a) = bb
  have hpair : (if b ≤ a then (a, b) else (b, a)) = (aa, bb) := by
    split <;> simp [← haa, ← hbb, *]
  rw [hpair]; dsimp only
  f64_step hseg 3 4
  let ea := aa >>> 52
  let eb := bb >>> 52
  by_cases heb0 : (eb == 0) = true
  · simp only [eb, heb0, ↓reduceIte]
    f64_br hseg 5 hbd [eb, heb0]
    refine avm_call2_8_ret hseg 54 (by f64_lt_size) rfl (by f64_lt_size) rfl hslFn hslMeta ?_
    simp only [u16_2, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    exact f64uAddSlow_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta hmsbSeg
      aa bb m _
  · have heb0f : (eb == 0) = false := Bool.eq_false_iff.mpr heb0
    simp only [eb, heb0f, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 5 hbd [eb, heb0f]
    f64_step hseg 6
    by_cases hinf : 2047 ≤ ea
    · simp only [ea, hinf, ↓reduceIte]
      f64_br hseg 7 hbd [ea, hinf]
      refine avm_call2_8_ret hseg 52 (by f64_lt_size) rfl (by f64_lt_size) rfl hslFn hslMeta ?_
      simp only [u16_2, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
      exact f64uAddSlow_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta hmsbSeg
        aa bb m _
    · simp only [ea, hinf, ↓reduceIte]
      f64_br hseg 7 hbd [ea, hinf]
      f64_step hseg 8 9
      let sh := ea - eb
      by_cases hsh57 : 57 ≤ sh
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        f64_br hseg 10 hbd [sh, ea, eb, hsh57]; f64_ret hseg 51
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        f64_br hseg 10 hbd [sh, ea, eb, hsh57]
        f64_step hseg 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25
        generalize hsum0 :
          (((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) +
          ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3 >>> sh) |||
            if ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3) &&&
              ((1 <<< sh) - 1) != 0) = true then 1 else 0) = sum0
        f64_step hseg 26 27 28 29 30 31 32
        generalize hsum1 :
          (if 72057594037927936 ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1) else sum0) = sum1
        generalize hexp1 : (if 72057594037927936 ≤ sum0 then ea + 1 else ea) = exp1
        have hp2 : (if 72057594037927936 ≤ sum0 then ((sum0 >>> 1) ||| (sum0 &&& 1), ea + 1)
            else (sum0, ea)) = (sum1, exp1) := by
          split <;> simp [← hsum1, ← hexp1, *]
        rw [hp2]; dsimp only
        f64_step hseg 33 34 35 36 37 38 39
        generalize hm1 : ((sum1 >>> 3) +
          (if (5 : UInt64) ≤ (sum1 &&& (7 : UInt64)) + ((sum1 >>> 3) &&& 1) then (1 : UInt64)
            else 0) : UInt64) = m1
        f64_step hseg 40 41 42 43 44 45 46 47 48 49
        f64_ret hseg 50

private theorem f64uMul_tail_exact {P : Prog} {e eRp eMsb : UInt32} {fnMap : Array UInt32}
    {rpInfo msbInfo : FnInfo}
    (hbd : e.toNat + 115 < 2 ^ 32) (hbdRp : eRp.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uMulCanon0.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uMulCanon0[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanon 1).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanon 1)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 1 1).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64Canon.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64Canon[i]'hi)))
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
  f64_step hseg 34 35 36 37 38 39 40 41 42 43
  f64_step hseg 44 45 46 47 48 49 50 51 52 53 54
  dsimp only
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
  f64_step hseg 55 56 57 58 59 60 61
  generalize heb2 : (if 72057594037927936 ≤ sig0 then expBias + 1 else expBias) = eb2
  generalize hsig1 :
    (if 72057594037927936 ≤ sig0 then (sig0 >>> 1) ||| (sig0 &&& 1) else sig0) = sig1
  have hp : (if 72057594037927936 ≤ sig0 then (expBias + 1, (sig0 >>> 1) ||| (sig0 &&& 1))
      else (expBias, sig0)) = (eb2, sig1) := by
    split <;> simp [← heb2, ← hsig1, *]
  rw [hp]; dsimp only
  f64_step hseg 62
  by_cases hsub : eb2 < 1024
  · simp only [hsub, ↓reduceIte]
    f64_br hseg 63 hbd [hsub]
    f64_step hseg 91 92 93
    let sh := 1024 - eb2
    by_cases hsh57 : 57 ≤ sh
    · simp only [sh, hsh57, ↓reduceIte]
      f64_br hseg 94 hbd [sh, hsh57]
      f64_step hseg 105; f64_ret hseg 106
    · simp only [sh, hsh57, ↓reduceIte]
      f64_br hseg 94 hbd [sh, hsh57]
      f64_step hseg 95 96 97 98 99 100 101 102
      refine avm_call2_6_ret hseg 103 (by f64_lt_size) rfl (by f64_lt_size) rfl hrpFn hrpMeta ?_
      simp only [u16_0, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
      exact f64uRoundPack_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg 1 _ m _
  · simp only [hsub, ↓reduceIte]
    f64_br hseg 63 hbd [hsub]
    f64_step hseg 64 65
    let exp := eb2 - 1023
    by_cases hinf : 2047 ≤ exp
    · simp only [exp, hinf, ↓reduceIte]
      f64_br hseg 66 hbd [exp, hinf]
      f64_step hseg 89; f64_ret hseg 90
    · simp only [exp, hinf, ↓reduceIte]
      f64_br hseg 66 hbd [exp, hinf]
      f64_step hseg 67 68 69 70 71 72 73
      generalize hmn1 : ((sig1 >>> 3) +
        (if (5 : UInt64) ≤ (sig1 &&& (7 : UInt64)) + ((sig1 >>> 3) &&& 1) then (1 : UInt64)
          else 0) : UInt64) = mn1
      f64_step hseg 74 75 76 77 78 79 80 81 82 83
      f64_ret hseg 84

private theorem f64uMul_avm_exact {P : Prog} {e eMsb eRp : UInt32} {fnMap : Array UInt32}
    {msbInfo rpInfo : FnInfo}
    (hbd : e.toNat + 115 < 2 ^ 32) (hbdRp : eRp.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uMulCanon0.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uMulCanon0[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 1 1).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64Canon.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64Canon[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpSeg : ∀ i (hi : i < (f64uRoundPackCanon 1).size),
      P.code[eRp.toNat + i]? = some (relocCallInstr eRp fnMap ((f64uRoundPackCanon 1)[i]'hi)))
    (a b r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [a, b, r2, r3, r4, r5, r6, r7, r8, r9, r10], 1, m, stk⟩
      (f64uMul a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uMul
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]
    f64_br hseg 0 hbd [ha0]; f64_step hseg 113; f64_ret hseg 114
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      f64_br hseg 1 hbd [hb0]; f64_step hseg 111; f64_ret hseg 112
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      f64_br hseg 1 hbd [hb0f]
      f64_step hseg 2 3 4
      let ea := a >>> 52
      let eb := b >>> 52
      by_cases heaI : 2047 ≤ ea
      · simp only [ea, heaI, ↓reduceIte]
        f64_br hseg 5 hbd [ea, heaI]; f64_step hseg 109; f64_ret hseg 110
      · simp only [ea, heaI, ↓reduceIte]
        f64_br hseg 5 hbd [ea, heaI]
        f64_step hseg 6
        by_cases hebI : 2047 ≤ eb
        · simp only [eb, hebI, ↓reduceIte]
          f64_br hseg 7 hbd [eb, hebI]; f64_step hseg 107; f64_ret hseg 108
        · simp only [eb, hebI, ↓reduceIte]
          f64_br hseg 7 hbd [eb, hebI]
          f64_step hseg 8 9 10 11 12 13 14 15 16 17 18 19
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
            · simp -zeta only [hebz, ↓reduceIte]
              f64_br hseg 27 hbd [hebz]
              refine avm_call_msb64 hseg 28 (by f64_lt_size) rfl hmsbFn hmsbMeta hmsbSeg ?_
              simp only [u16_1, u16_3, List.getD_cons_zero, List.getD_cons_succ,
                List.set_cons_zero, List.set_cons_succ]
              generalize f64uMsb64 mb0 = msbB
              f64_step hseg 29 30 31
              by_cases huf : eb1 ≤ 52 - msbB
              · simp only [huf, ↓reduceIte]
                f64_br hseg 32 hbd [huf]; f64_step hseg 87; f64_ret hseg 88
              · simp only [huf, ↓reduceIte]
                f64_br hseg 32 hbd [huf]
                f64_step hseg 33
                exact f64uMul_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta
                  hmsbSeg _ _ _ _ _ _ _ _ _ _ m stk
            · have hebzf : (eb == 0) = false := Bool.eq_false_iff.mpr hebz
              simp -zeta only [hebzf, Bool.false_eq_true, ↓reduceIte]
              f64_br hseg 27 hbd [hebzf]
              exact f64uMul_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta
                hmsbSeg _ _ _ _ _ _ _ _ _ _ m stk
          by_cases heaz : (ea == 0) = true
          · simp only [ea, heaz, ↓reduceIte]
            f64_br hseg 20 hbd [ea, heaz]
            refine avm_call_msb64 hseg 21 (by f64_lt_size) rfl hmsbFn hmsbMeta hmsbSeg ?_
            simp only [u16_2, u16_3, List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero,
              List.set_cons_succ]
            generalize f64uMsb64 ma0 = msbA
            f64_step hseg 22 23 24
            by_cases huf : eb0 ≤ 52 - msbA
            · simp only [huf, ↓reduceIte]
              f64_br hseg 25 hbd [huf]; f64_step hseg 85; f64_ret hseg 86
            · simp only [huf, ↓reduceIte]
              f64_br hseg 25 hbd [huf]
              f64_step hseg 26
              exact h27 _ _ _ _ _ _ _ _
          · have heazf : (ea == 0) = false := Bool.eq_false_iff.mpr heaz
            simp only [ea, heazf, Bool.false_eq_true, ↓reduceIte]
            f64_br hseg 20 hbd [ea, heazf]
            exact h27 _ _ _ _ _ _ _ _

/-! ## 2. Relocation-Invariant Top-Level `AVM.run` Exactness -/

/-- **Relocation-invariant `Float64` `AVM.run` exactness on arbitrary call stack
(`checkFloat64Canon_avm_returns`):**
For ANY well-formed program `P` passing `checkFloat64Canon P fnIdx op = true`, executing `fnIdx`
on `[a, b]` with any `m` and call stack `stk` returns `op.eval a b` in `k > 0` steps (`<= std3`). -/
public theorem checkFloat64CanonLegacy_avm_returns_any {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hwf : Prog.wf P = true) (hchk : checkFloat64CanonLegacy P fnIdx op = true)
    (a b : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    ∃ (hfn : fnIdx < P.fns.size),
      ∀ (f0 : List UInt64),
        f0.length = (P.fns[fnIdx]'hfn).numSlots.toNat →
        f0.getD 0 0 = a → f0.getD 1 0 = b →
        AvmReturns P ⟨(P.fns[fnIdx]'hfn).entry.toNat, f0, 1, m, stk⟩ (op.eval a b) m := by
  cases op with
  | add =>
    obtain ⟨hfn, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanonLegacy_sound hchk
    obtain ⟨hm0, hf0, _, _, hNs0, hLen0, hSeg0⟩ :=
      checkF64uAddCanonWith_slot hwith (k := 0) (by decide)
    obtain ⟨hm1, hf1, hAr1, hRc1, hNs1, hLen1, hSeg1⟩ :=
      checkF64uAddCanonWith_slot hwith (k := 1) (by decide)
    obtain ⟨hm2, hf2, hAr2, hRc2, hNs2, hLen2, hSeg2⟩ :=
      checkF64uAddCanonWith_slot hwith (k := 2) (by decide)
    obtain ⟨hm3, hf3, hAr3, hRc3, hNs3, _, hSeg3⟩ :=
      checkF64uAddCanonWith_slot hwith (k := 3) (by decide)
    simp only [f64uAddCanonFns, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hNs0 hLen0 hSeg0 hAr1 hRc1 hNs1 hLen1 hSeg1
    simp only [f64uAddCanonFns, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hAr2 hRc2 hNs2 hLen2 hSeg2 hAr3 hRc3 hNs3 hSeg3
    obtain ⟨hle0, hc0⟩ := checkCodeSegRelocCall_sound hSeg0
    obtain ⟨hle1, hc1⟩ := checkCodeSegRelocCall_sound hSeg1
    obtain ⟨hle2, hc2⟩ := checkCodeSegRelocCall_sound hSeg2
    obtain ⟨hle3, hc3⟩ := checkCodeSegRelocCall_sound hSeg3
    have hto0 := fnMap_head_toNat hm0 h65 h0
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 56 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd1 : (P.fns[(fnMap[1]'hm1).toNat]'hf1).entry.toNat + 44 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf1; rw [hLen1] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 66 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf2; rw [hLen2] at this; exact this
    refine ⟨hfn, fun f0 hlen ha0 hb0 => ?_⟩
    have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hinfoEq, hNs0] at hlen
    obtain ⟨x2, x3, x4, rfl⟩ := list_len5_eq f0 (hlen.trans u16_5) ha0 hb0
    rw [← hinfoEq]
    exact f64uAdd_avm_exact hbd0 hbd1 hbd2
      (seg_code_reloc_some hle0 hc0)
      (fnMap_getFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩ (seg_code_reloc_some hle1 hc1)
      (fnMap_getFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩ (seg_code_reloc_some hle2 hc2)
      (fnMap_getFn hm3 hf3) ⟨rfl, hAr3, hRc3, hNs3⟩ (seg_code_reloc_some hle3 hc3)
      a b x2 x3 x4 m stk
  | mul =>
    obtain ⟨hfn, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanonLegacy_sound hchk
    obtain ⟨hm0, hf0, _, _, hNs0, hLen0, hSeg0⟩ :=
      checkF64uMulCanonWith_slot hwith (k := 0) (by decide)
    obtain ⟨hm1, hf1, hAr1, hRc1, hNs1, _, hSeg1⟩ :=
      checkF64uMulCanonWith_slot hwith (k := 1) (by decide)
    obtain ⟨hm2, hf2, hAr2, hRc2, hNs2, hLen2, hSeg2⟩ :=
      checkF64uMulCanonWith_slot hwith (k := 2) (by decide)
    simp only [f64uMulCanonFns, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hNs0 hLen0 hSeg0 hAr1 hRc1 hNs1 hSeg1
    simp only [f64uMulCanonFns, array_getElem_mk, List.getElem_cons_zero,
      List.getElem_cons_succ] at hAr2 hRc2 hNs2 hLen2 hSeg2
    obtain ⟨hle0, hc0⟩ := checkCodeSegRelocCall_sound hSeg0
    obtain ⟨hle1, hc1⟩ := checkCodeSegRelocCall_sound hSeg1
    obtain ⟨hle2, hc2⟩ := checkCodeSegRelocCall_sound hSeg2
    have hto0 := fnMap_head_toNat hm0 h65 h0
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 115 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 66 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf2; rw [hLen2] at this; exact this
    refine ⟨hfn, fun f0 hlen ha0 hb0 => ?_⟩
    have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hinfoEq, hNs0] at hlen
    obtain ⟨x2, x3, x4, x5, x6, x7, x8, x9, x10, rfl⟩ :=
      list_len11_eq f0 (hlen.trans (show (11 : UInt16).toNat = 11 from rfl)) ha0 hb0
    rw [← hinfoEq]
    exact f64uMul_avm_exact hbd0 hbd2
      (seg_code_reloc_some hle0 hc0)
      (fnMap_getFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩ (seg_code_reloc_some hle1 hc1)
      (fnMap_getFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩ (seg_code_reloc_some hle2 hc2)
      a b x2 x3 x4 x5 x6 x7 x8 x9 x10 m stk


end LeanQbe.T.FastInterp
