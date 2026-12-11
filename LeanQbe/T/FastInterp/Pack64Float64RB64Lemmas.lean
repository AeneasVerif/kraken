/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64Float64
public import LeanQbe.T.FastInterp.Pack64Float64CommonLemmas

/-!
# RB64 `Float64` Canonical Template Symbolic Proofs (`Pack64Float64RB64Lemmas`)

Proves `<= std3` (`0` sorry, `0` unsafe, `0` warnings) bit-exact `AVM.run` soundness for the
production RB64 pipeline canonical closures of pure-integer IEEE-754 `f64u_add` (`53`-op root,
`4`-fn closure) and `f64u_mul` (`111`-op root, `3`-fn closure) in `Pack64Float64RB64`,
delegating shared base-PC-parameterized blocks to `Pack64Float64CommonLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Exact Symbolic Verification of RB64 `f64u_round_pack`, `f64u_add_slow`, `f64u_add`,
and `f64u_mul` -/

private theorem f64uRoundPackRB64_avm_exact {P : Prog} {e eMsb : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32} {msbInfo : FnInfo}
    (hbd : e.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanonRB64 msbSlot).size),
      P.code[e.toNat + i]? =
        some (relocCallInstr e fnMap ((f64uRoundPackCanonRB64 msbSlot)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD msbSlot.toNat msbSlot).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    (exp sig : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [exp, sig, 0, 0, 0, 0], 1, m, stk⟩ (f64uRoundPack exp sig) m := by
  refine f64uRoundPack_head_common (tZ := 63) (tTail := 26) (by omega)
    (seg_take_reloc_some hseg rfl) hmsbFn hmsbMeta hmsbSeg ?_ (fun msb => ?_)
    (fun exp' sig' v2 v3 v4 v5 => ?_)
  · rw [u32_add_ofNat e 63 (by omega)]; f64_step hseg 63; f64_ret hseg 64
  · f64_step hseg 17 18 19 20 21 22 23 24 25
    exact f64uRoundPack_tail_rb64 hbd hseg _ _ _ _ _ _ m stk
  · rw [u32_add_ofNat e 26 (by omega)]
    exact f64uRoundPack_tail_rb64 hbd hseg exp' sig' v2 v3 v4 v5 m stk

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
  have hTail28 := f64uAddSlow_tail_common (m := m) hbd (fun i hi _ => hseg i hi) hrpFn hrpMeta
    (fun exp sig stk' =>
      f64uRoundPackRB64_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg exp sig m stk')
  refine f64uAddSlow_head_common (t0 := 42) (t1 := 41) (t7 := 40) (t20 := 39) (t21 := 28)
    (by omega) (seg_take_reloc_some hseg rfl) ?_ ?_ (fun aa bb => ?_)
    (fun aa ea dea ma mb => ?_) (fun ea dea ma sb a2 a3 a6 a7 => ?_)
    (fun aa ea dea ma mb _ => ?_)
  · rw [u32_add_ofNat e 42 (by omega)]; f64_ret hseg 42
  · rw [u32_add_ofNat e 41 (by omega)]; f64_ret hseg 41
  · rw [u32_add_ofNat e 40 (by omega)]; f64_ret hseg 40
  · rw [u32_add_ofNat e 39 (by omega)]; f64_ret hseg 39
  · rw [u32_add_ofNat e 28 (by omega)]; exact hTail28 ea dea ma sb a2 a3 a6 a7 stk
  · f64_step hseg 22 23 24 25 26 27
    exact hTail28 ea dea ma _ _ _ _ _ stk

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
  refine f64uAdd_head_common (t5 := 51) (t7 := 49) (t10 := 48) (by omega)
    (seg_take_reloc_some hseg rfl)
    (fun aa bb v0 v1 v4 => ?_) (fun aa bb v0 v1 v4 => ?_) (fun aa bb v0 v1 v4 => ?_)
    (fun aa bb => ?_)
  · rw [u32_add_ofNat e 51 (by omega)]
    refine avm_call2_8_ret hseg 51 (by f64_lt_size) rfl (by f64_lt_size) rfl hslFn hslMeta ?_
    simp only [u16_2, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    exact f64uAddSlowRB64_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg
      hmsbFn hmsbMeta hmsbSeg aa bb m _
  · rw [u32_add_ofNat e 49 (by omega)]
    refine avm_call2_8_ret hseg 49 (by f64_lt_size) rfl (by f64_lt_size) rfl hslFn hslMeta ?_
    simp only [u16_2, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    exact f64uAddSlowRB64_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg
      hmsbFn hmsbMeta hmsbSeg aa bb m _
  · rw [u32_add_ofNat e 48 (by omega)]; f64_ret hseg 48
  · dsimp only
    f64_step hseg 21 22 23 24
    generalize hsum0 :
      (((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) +
      ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3 >>> ((aa >>> 52) - (bb >>> 52))) |||
        if ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3) &&&
          (((1 : UInt64) <<< ((aa >>> 52) - (bb >>> 52))) - 1) != 0) = true then 1 else 0) = sum0
    f64_step hseg 25 26 27 28 29 30 31
    generalize hsum1 :
      (if 72057594037927936 ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1) else sum0) = sum1
    generalize hexp1 : (if 72057594037927936 ≤ sum0 then (aa >>> 52) + 1 else aa >>> 52) = exp1
    have hp2 : (if 72057594037927936 ≤ sum0 then ((sum0 >>> 1) ||| (sum0 &&& 1), (aa >>> 52) + 1)
        else (sum0, aa >>> 52)) = (sum1, exp1) := by
      split <;> simp [← hsum1, ← hexp1, *]
    rw [hp2]; dsimp only
    f64_step hseg 32 33 34 35 36 37
    generalize hm1 : ((sum1 >>> 3) +
      (if (5 : UInt64) ≤ (sum1 &&& (7 : UInt64)) + ((sum1 >>> 3) &&& 1) then (1 : UInt64)
        else 0) : UInt64) = m1
    f64_step hseg 38 39 40 41 42 43 44 45 46
    f64_ret hseg 47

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
  f64_step hseg 34 35 36 37 38 39 40 41 42 43
  f64_step hseg 44 45 46 47 48 49 50 51 52 53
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
  f64_step hseg 54 55 56 57 58 59 60
  generalize heb2 : (if 72057594037927936 ≤ sig0 then expBias + 1 else expBias) = eb2
  generalize hsig1 :
    (if 72057594037927936 ≤ sig0 then (sig0 >>> 1) ||| (sig0 &&& 1) else sig0) = sig1
  have hp : (if 72057594037927936 ≤ sig0 then (expBias + 1, (sig0 >>> 1) ||| (sig0 &&& 1))
      else (expBias, sig0)) = (eb2, sig1) := by
    split <;> simp [← heb2, ← hsig1, *]
  rw [hp]; dsimp only
  f64_step hseg 61
  by_cases hsub : eb2 < 1024
  · simp only [hsub, ↓reduceIte]
    f64_br hseg 62 hbd [hsub]
    f64_step hseg 88 89 90
    let sh := 1024 - eb2
    by_cases hsh57 : 57 ≤ sh
    · simp only [sh, hsh57, ↓reduceIte]
      f64_br hseg 91 hbd [sh, hsh57]
      f64_step hseg 101; f64_ret hseg 102
    · simp only [sh, hsh57, ↓reduceIte]
      f64_br hseg 91 hbd [sh, hsh57]
      f64_step hseg 92 93 94 95 96 97 98
      refine avm_call2_6_ret hseg 99 (by f64_lt_size) rfl (by f64_lt_size) rfl hrpFn hrpMeta ?_
      simp only [u16_0, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
      exact f64uRoundPackRB64_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg 1 _ m _
  · simp only [hsub, ↓reduceIte]
    f64_br hseg 62 hbd [hsub]
    f64_step hseg 63 64
    let exp := eb2 - 1023
    by_cases hinf : 2047 ≤ exp
    · simp only [exp, hinf, ↓reduceIte]
      f64_br hseg 65 hbd [exp, hinf]
      f64_step hseg 86; f64_ret hseg 87
    · simp only [exp, hinf, ↓reduceIte]
      f64_br hseg 65 hbd [exp, hinf]
      f64_step hseg 66 67 68 69 70 71
      generalize hmn1 : ((sig1 >>> 3) +
        (if (5 : UInt64) ≤ (sig1 &&& (7 : UInt64)) + ((sig1 >>> 3) &&& 1) then (1 : UInt64)
          else 0) : UInt64) = mn1
      f64_step hseg 72 73 74 75 76 77 78 79 80
      f64_ret hseg 81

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
  refine f64uMul_head_common (t0 := 109) (t1 := 107) (t5 := 105) (t7 := 103) (t25 := 82) (t32 := 84)
    (by omega) (seg_take_reloc_some hseg rfl) hmsbFn hmsbMeta hmsbSeg
    (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_)
    (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_)
    (fun expBias mb ma v3 v4 v5 v6 v8 v9 v10 =>
      f64uMulRB64_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta hmsbSeg
        expBias mb ma v3 v4 v5 v6 v8 v9 v10 m stk)
  · rw [u32_add_ofNat e 109 (by omega)]
    exact avm_movI10_ret hseg 109 (by f64_lt_size) rfl rfl (by decide) hf
  · rw [u32_add_ofNat e 107 (by omega)]
    exact avm_movI10_ret hseg 107 (by f64_lt_size) rfl rfl (by decide) hf
  · rw [u32_add_ofNat e 105 (by omega)]
    exact avm_movI10_ret hseg 105 (by f64_lt_size) rfl rfl (by decide) hf
  · rw [u32_add_ofNat e 103 (by omega)]
    exact avm_movI10_ret hseg 103 (by f64_lt_size) rfl rfl (by decide) hf
  · rw [u32_add_ofNat e 82 (by omega)]
    exact avm_movI10_ret hseg 82 (by f64_lt_size) rfl rfl (by decide) hf
  · rw [u32_add_ofNat e 84 (by omega)]
    exact avm_movI10_ret hseg 84 (by f64_lt_size) rfl rfl (by decide) hf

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
    have hto0 := fnMap_head_toNat hm0 h65 h0
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 53 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd1 : (P.fns[(fnMap[1]'hm1).toNat]'hf1).entry.toNat + 43 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf1; rw [hLen1] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 65 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf2; rw [hLen2] at this; exact this
    refine ⟨hfn, fun f0 hlen ha0 hb0 => ?_⟩
    have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hinfoEq, hNs0] at hlen
    obtain ⟨x2, x3, x4, rfl⟩ := list_len5_eq f0 (hlen.trans u16_5) ha0 hb0
    rw [← hinfoEq]
    exact f64uAddRB64_avm_exact hbd0 hbd1 hbd2
      (seg_code_reloc_some hle0 hc0)
      (fnMap_getFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩ (seg_code_reloc_some hle1 hc1)
      (fnMap_getFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩ (seg_code_reloc_some hle2 hc2)
      (fnMap_getFn hm3 hf3) ⟨rfl, hAr3, hRc3, hNs3⟩ (seg_code_reloc_some hle3 hc3)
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
    have hto0 := fnMap_head_toNat hm0 h65 h0
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 111 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 65 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf2; rw [hLen2] at this; exact this
    refine ⟨hfn, fun f0 hlen ha0 hb0 => ?_⟩
    have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hinfoEq, hNs0] at hlen
    obtain ⟨x2, x3, x4, x5, x6, x7, x8, x9, x10, rfl⟩ :=
      list_len11_eq f0 (hlen.trans (show (11 : UInt16).toNat = 11 from rfl)) ha0 hb0
    rw [← hinfoEq]
    exact f64uMulRB64_avm_exact hbd0 hbd2
      (seg_code_reloc_some hle0 hc0)
      (fnMap_getFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩ (seg_code_reloc_some hle1 hc1)
      (fnMap_getFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩ (seg_code_reloc_some hle2 hc2)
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
      cases op <;> exact (Bool.or_eq_true _ _).mpr (Or.inr hchk)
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
