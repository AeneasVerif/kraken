/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.Pack64Float64
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.Pack64LimbLemmas

import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FastInterp.MemLemmas

/-!
# Soundness & Refinement for `Pack64Float64` (`LeanQbe.T.FastInterp.Pack64Float64Lemmas`)

Proves `<= std3` (`0` sorry, `0` unsafe,
  `0` warnings) bit-exact end-to-end soundness of pure-integer
IEEE-754 `f64u_add` & `f64u_mul` (`subop = 8`) directly on any relocated `P` passing
`checkF64uAddCanon` or `checkF64uMulCanon`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Pure `UInt64` & `AVM.run` Stepping Lemmas -/

private theorem f64_and_m64 (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])

private theorem evalCmp_0 (a b : UInt64) :
    evalCmp 0 0 a b = if (a == b) then 1 else 0 := rfl

private theorem evalCmp_1 (a b : UInt64) :
    evalCmp 1 0 a b = if (a != b) then 1 else 0 := rfl

private theorem evalCmp_2 (a b : UInt64) :
    evalCmp 2 0 a b = if (a < b) then 1 else 0 := by
  unfold evalCmp evalCmpBool; simp

private theorem evalCmp_5 (a b : UInt64) :
    evalCmp 5 0 a b = if (b ≤ a) then 1 else 0 := by
  unfold evalCmp evalCmpBool; simp

private theorem ite01_bne0 (p : Bool) : ((if p then (1 : UInt64) else 0) != 0) = p := by
  cases p <;> decide

private theorem ite01_eq0 (p : Bool) : ((if p then (1 : UInt64) else 0) == 0) = !p := by
  cases p <;> decide

private theorem ite_prop01_bne0 (P : Prop) [Decidable P] :
    ((if P then (1 : UInt64) else 0) != 0) = decide P := by
  by_cases h : P <;> simp [h] <;> decide

private theorem ite_prop01_eq0 (P : Prop) [Decidable P] :
    ((if P then (1 : UInt64) else 0) == 0) = !(decide P) := by
  by_cases h : P <;> simp [h] <;> decide

private theorem f64_shl_mod64 (a b : UInt64) : a <<< (b % (64 : UInt8).toUInt64) = a <<< b := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_mod]
  have h64 : ((64 : UInt8).toUInt64).toNat = 64 := by decide
  rw [h64]; simp

private theorem f64_shr_mod64 (a b : UInt64) : a >>> (b % (64 : UInt8).toUInt64) = a >>> b := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_mod]
  have h64 : ((64 : UInt8).toUInt64).toNat = 64 := by decide
  rw [h64]; simp

private theorem u32_add_toNat_lt {e t : UInt32} (h : e.toNat + t.toNat < 2 ^ 32) :
    (e + t).toNat = e.toNat + t.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem prog_wf_code_lt32 {P : Prog} (hwf : Prog.wf P = true) :
    P.code.size < 2 ^ 32 := by
  unfold Prog.wf at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.2

private inductive AvmReaches (P : Prog) : AVM.State → AVM.State → Prop where
  | one {s s' : AVM.State} : AVM.step P s = .next s' → AvmReaches P s s'
  | trans {s0 s1 s2 : AVM.State} : AvmReaches P s0 s1 → AvmReaches P s1 s2 → AvmReaches P s0 s2

private theorem AvmReaches.toRun {P : Prog} {s s' : AVM.State} (h : AvmReaches P s s') :
    ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) s = AVM.run P r s' := by
  induction h with
  | one hs => exact ⟨1, by omega, fun r => by rw [Nat.add_comm]; dsimp only [AVM.run]; rw [hs]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨k1, hk1, hr1⟩ := ih1
    obtain ⟨k2, hk2, hr2⟩ := ih2
    exact ⟨k1 + k2, by omega, fun r => by rw [Nat.add_assoc, hr1, hr2]⟩

private def AvmReturns (P : Prog) (s : AVM.State) (v : UInt64) (m : Mem 64) : Prop :=
  match s.stk with
  | [] => ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) s = .done [v] m
  | sv :: rest =>
    AvmReaches P s ⟨sv.pc, AVM.writeSlice sv.frame sv.retBase.toNat [v], sv.retCount, m, rest⟩

private theorem AvmReaches.toReturns {P : Prog} {s0 s1 : AVM.State} {v : UInt64} {m : Mem 64}
    (h1 : AvmReaches P s0 s1) (hstk : s0.stk = s1.stk) (h2 : AvmReturns P s1 v m) :
    AvmReturns P s0 v m := by
  unfold AvmReturns at h2 ⊢
  rw [hstk]
  cases hst : s1.stk with
  | nil =>
    rw [hst] at h2
    obtain ⟨k1, hk1, hr1⟩ := h1.toRun
    obtain ⟨k2, hk2, hr2⟩ := h2
    exact ⟨k1 + k2, by omega, fun r => by rw [Nat.add_assoc, hr1, hr2]⟩
  | cons sv rest =>
    rw [hst] at h2
    exact h1.trans h2

private theorem avm_reaches_one {P : Prog} {s s' : AVM.State}
    (h : AVM.step P s = .next s') : AvmReaches P s s' :=
  .one h

private theorem avm_returns_step {P : Prog} {s0 s1 : AVM.State} {v : UInt64} {m : Mem 64}
    (hstep : AVM.step P s0 = .next s1) (hstk : s0.stk = s1.stk)
    (hrest : AvmReturns P s1 v m) : AvmReturns P s0 v m :=
  (avm_reaches_one hstep).toReturns hstk hrest

private theorem avm_returns_ret {P : Prog} {pc : Nat} {f : List UInt64} {m : Mem 64}
    {stk : List AVM.SavedFrame} {rb : Slot} {v : UInt64}
    (hget : P.code[pc]? = some (.ret rb)) (hv : AVM.frameGet f rb = v) :
    AvmReturns P ⟨pc, f, 1, m, stk⟩ v m := by
  subst hv
  unfold AvmReturns
  cases stk with
  | nil =>
    refine ⟨1, by omega, fun r => ?_⟩
    rw [Nat.add_comm]; dsimp only [AVM.run]; unfold AVM.step; rw [hget]
    simp [Instr.sem, AVM.dstep, AVM.readSlice, AVM.frameGet]
  | cons sv rest =>
    refine .one ?_
    unfold AVM.step; rw [hget]
    simp [Instr.sem, AVM.dstep, AVM.readSlice, AVM.frameGet, List.getD_eq_getElem?_getD]

private theorem avm_returns_call {P : Prog} {pc : Nat} {f : List UInt64} {m : Mem 64}
    {stk : List AVM.SavedFrame} {c : UInt32} {ab rb : Slot} {callee : FnInfo}
    {vOut res : UInt64}
    (hget : P.code[pc]? = some (.call c ab rb))
    (hfn : P.fns[c.toNat]? = some callee)
    (hcall : AvmReturns P
      ⟨callee.entry.toNat,
        AVM.initFrame callee.numSlots.toNat (AVM.readSlice f ab.toNat callee.arity.toNat),
        callee.retCount.toNat, m, ⟨pc + 1, f, 1, rb⟩ :: stk⟩ vOut m)
    (hcont : AvmReturns P
      ⟨pc + 1, AVM.writeSlice f rb.toNat [vOut], 1, m, stk⟩ res m) :
    AvmReturns P ⟨pc, f, 1, m, stk⟩ res m := by
  have h1 : AvmReaches P ⟨pc, f, 1, m, stk⟩
      ⟨callee.entry.toNat,
        AVM.initFrame callee.numSlots.toNat (AVM.readSlice f ab.toNat callee.arity.toNat),
        callee.retCount.toNat, m, ⟨pc + 1, f, 1, rb⟩ :: stk⟩ := by
    apply avm_reaches_one
    unfold AVM.step; rw [hget]
    simp [Instr.sem, AVM.dstep, hfn]
  exact (h1.trans hcall).toReturns rfl hcont

private theorem avm_returns_at {P : Prog} {e : UInt32} {fnMap : Array UInt32} {seg : Array Instr}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) {f : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame}
    {v : UInt64} {pc' : Nat} {f' : List UInt64}
    (hd : AVM.dstep P (relocCallInstr e fnMap (seg[i]'hi)).sem ⟨e.toNat + i, f, 1, m, stk⟩ =
      .next ⟨pc', f', 1, m, stk⟩)
    (hrest : AvmReturns P ⟨pc', f', 1, m, stk⟩ v m) :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ v m :=
  avm_returns_step (s1 := ⟨pc', f', 1, m, stk⟩)
    (by unfold AVM.step; rw [hseg i hi]; exact hd) rfl hrest

private theorem u16_0 : (0 : Slot).toNat = 0 := rfl
private theorem u16_1 : (1 : Slot).toNat = 1 := rfl
private theorem u16_2 : (2 : Slot).toNat = 2 := rfl
private theorem u16_3 : (3 : Slot).toNat = 3 := rfl
private theorem u16_4 : (4 : Slot).toNat = 4 := rfl
private theorem u16_5 : (5 : Slot).toNat = 5 := rfl
private theorem u16_6 : (6 : Slot).toNat = 6 := rfl
private theorem u16_7 : (7 : Slot).toNat = 7 := rfl
private theorem u16_8 : (8 : Slot).toNat = 8 := rfl
private theorem u16_9 : (9 : Slot).toNat = 9 := rfl
private theorem u16_10 : (10 : Slot).toNat = 10 := rfl

private theorem u8_1 : (1 : UInt8).toUInt64 = 1 := rfl
private theorem u8_2 : (2 : UInt8).toUInt64 = 2 := rfl
private theorem u8_3 : (3 : UInt8).toUInt64 = 3 := rfl
private theorem u8_4 : (4 : UInt8).toUInt64 = 4 := rfl
private theorem u8_8 : (8 : UInt8).toUInt64 = 8 := rfl
private theorem u8_16 : (16 : UInt8).toUInt64 = 16 := rfl
private theorem u8_23 : (23 : UInt8).toUInt64 = 23 := rfl
private theorem u8_26 : (26 : UInt8).toUInt64 = 26 := rfl
private theorem u8_32 : (32 : UInt8).toUInt64 = 32 := rfl
private theorem u8_52 : (52 : UInt8).toUInt64 = 52 := rfl

private theorem array_getElem_mk {α : Type} (l : List α) (i : Nat) (h : i < (Array.mk l).size) :
    (Array.mk l)[i]'h = l[i]'h := rfl

local syntax "fstep " ident num : tactic
local macro_rules
  | `(tactic| fstep $hseg $i) =>
    `(tactic| (
      apply avm_returns_at $hseg $i (by simp [f64uMsb64Canon, f64uRoundPackCanon,
        f64uAddSlowCanon, f64uAddCanon0, f64uMulCanon0])
      · simp only [f64uMsb64Canon, f64uRoundPackCanon, f64uAddSlowCanon, f64uAddCanon0,
          f64uMulCanon0, array_getElem_mk, List.getElem_cons_zero, List.getElem_cons_succ,
          relocCallInstr, relocInstr, Instr.sem, AVM.dstep, AVM.frameGet, AVM.frameSet,
          u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9, u16_10,
          u8_1, u8_2, u8_3, u8_4, u8_8, u8_16, u8_23, u8_26, u8_32, u8_52,
          evalCmp_0, evalCmp_1, evalCmp_2, evalCmp_5, ite_prop01_bne0, ite_prop01_eq0,
          ite01_bne0, ite01_eq0, decide_eq_true_eq, f64_and_m64, f64_shl_mod64, f64_shr_mod64,
          List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ,
          Nat.add_assoc, Nat.reduceAdd]
        rfl
    ))

private theorem u64_1_ne_0 : ((1 : UInt64) != 0) = true := rfl
private theorem u64_0_ne_0 : ((0 : UInt64) != 0) = false := rfl
private theorem u64_1_eq_0 : ((1 : UInt64) == 0) = false := rfl
private theorem u64_0_eq_0 : ((0 : UInt64) == 0) = true := rfl
private theorem bne_of_beq_true {a b : UInt64} (h : (a == b) = true) : (a != b) = false := by
  simp [bne, h]
private theorem bne_of_beq_false {a b : UInt64} (h : (a == b) = false) : (a != b) = true := by
  simp [bne, h]

private theorem u32_add_ofNat (e : UInt32) (n : Nat) (h : e.toNat + n < 2 ^ 32) :
    (e + OfNat.ofNat n).toNat = e.toNat + n := by
  have hn : (OfNat.ofNat n : UInt32).toNat = n := by
    change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_add, hn, Nat.mod_eq_of_lt h]

local syntax "fbr " ident num ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| fbr $hseg $i $hb [ $hs,* ]) =>
    `(tactic| (
      apply avm_returns_at $hseg $i (by simp [f64uMsb64Canon, f64uRoundPackCanon,
        f64uAddSlowCanon, f64uAddCanon0, f64uMulCanon0])
      · simp only [f64uMsb64Canon, f64uRoundPackCanon, f64uAddSlowCanon, f64uAddCanon0,
          f64uMulCanon0, array_getElem_mk, List.getElem_cons_zero, List.getElem_cons_succ,
          relocCallInstr, relocInstr, Instr.sem, AVM.dstep, AVM.frameGet, AVM.frameSet,
          u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9, u16_10,
          u64_1_ne_0, u64_0_ne_0, u64_1_eq_0, u64_0_eq_0,
          ite_prop01_bne0, ite_prop01_eq0, ite01_bne0, ite01_eq0, decide_eq_true_eq,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc, Nat.reduceAdd, $hs,*]
        rfl
      try (rw [UInt32.toNat_add]; simp only [UInt32.reduceToNat,
        UInt32.size]; rw [Nat.mod_eq_of_lt (by have _h := $hb; omega)])
    ))

local syntax "fret " ident num : tactic
local macro_rules
  | `(tactic| fret $hseg $i) =>
    `(tactic| (
      exact avm_returns_ret
        (by rw [$hseg $i (by simp [f64uMsb64Canon, f64uRoundPackCanon,
          f64uAddSlowCanon, f64uAddCanon0, f64uMulCanon0])]; rfl)
        (by simp only [AVM.frameGet, u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7,
          u16_8, u16_9, u16_10, List.getD_cons_zero, List.getD_cons_succ])
    ))

/-! ## 2. Exact Symbolic Verification of `f64u_msb64`, `f64u_round_pack`, `f64u_add_slow`,
`f64u_add`, and `f64u_mul` -/

private theorem f64uMsb64_avm_exact {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    (hseg : ∀ i (hi : i < f64uMsb64Canon.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uMsb64Canon[i]'hi)))
    (x : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [x, 0, 0, 0, 0], 1, m, stk⟩ (f64uMsb64 x) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  fstep hseg 0; fstep hseg 1; fstep hseg 2; fstep hseg 3; fstep hseg 4; fstep hseg 5
  generalize hx1 : (if 4294967296 ≤ x then x >>> 32 else x) = x1
  generalize hr1 : (if 4294967296 ≤ x then (32 : UInt64) else 0) = r1
  fstep hseg 6; fstep hseg 7; fstep hseg 8; fstep hseg 9; fstep hseg 10
  generalize hx2 : (if 65536 ≤ x1 then x1 >>> 16 else x1) = x2
  generalize hr2 : (if 65536 ≤ x1 then r1 + 16 else r1) = r2
  fstep hseg 11; fstep hseg 12; fstep hseg 13; fstep hseg 14; fstep hseg 15
  generalize hx3 : (if 256 ≤ x2 then x2 >>> 8 else x2) = x3
  generalize hr3 : (if 256 ≤ x2 then r2 + 8 else r2) = r3
  fstep hseg 16; fstep hseg 17; fstep hseg 18; fstep hseg 19; fstep hseg 20
  generalize hx4 : (if 16 ≤ x3 then x3 >>> 4 else x3) = x4
  generalize hr4 : (if 16 ≤ x3 then r3 + 4 else r3) = r4
  fstep hseg 21; fstep hseg 22; fstep hseg 23; fstep hseg 24; fstep hseg 25
  generalize hx5 : (if 4 ≤ x4 then x4 >>> 2 else x4) = x5
  generalize hr5 : (if 4 ≤ x4 then r4 + 2 else r4) = r5
  fstep hseg 26; fstep hseg 27; fstep hseg 28
  exact avm_returns_ret (by rw [hseg 29 (by decide)]; rfl) (by
    simp [AVM.frameGet, f64uMsb64, ← hx1, ← hr1, ← hx2, ← hr2, ← hx3, ← hr3, ← hx4, ← hr4,
      ← hx5, ← hr5])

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
    fstep hseg 41
    by_cases hinf : 2047 ≤ exp
    · simp only [hinf, ↓reduceIte]
      fbr hseg 42 hbd [hinf]
      fstep hseg 62; fret hseg 63
    · simp only [hinf, ↓reduceIte]
      fbr hseg 42 hbd [hinf]
      fstep hseg 43; fstep hseg 44; fstep hseg 45
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h49 : ∀ (eP mP a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 49, [eP, mP, a2, a3, a4, a5], 1, m, stk⟩
            ((eP <<< 52) ||| (mP &&& 4503599627370495)) m := by
        intro eP mP a2 a3 a4 a5
        fstep hseg 49; fstep hseg 50; fstep hseg 51; fret hseg 52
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
        fstep hseg 53; fstep hseg 54
        by_cases hov : 9007199254740992 ≤ mn + 1
        · simp only [hov, ↓reduceIte]
          fbr hseg 55 hbd [hov]
          fstep hseg 56; fstep hseg 57; fstep hseg 58
          by_cases hinf2 : 2047 ≤ exp + 1
          · simp only [hinf2, ↓reduceIte]
            fbr hseg 59 hbd [hinf2]
            fstep hseg 60; fret hseg 61
          · simp only [hinf2, ↓reduceIte]
            fbr hseg 59 hbd [hinf2]
            exact h49 _ _ _ _ _ _
        · simp only [hov, ↓reduceIte]
          fbr hseg 55 hbd [hov]
          exact h49 _ _ _ _ _ _
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        fbr hseg 46 hbd [rem, h5]
        exact h53 _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        fbr hseg 46 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · fbr hseg 47 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            fbr hseg 48 hbd [mn, hodd]
            exact h53 _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            fbr hseg 48 hbd [mn, hoddf]
            exact h49 _ _ _ _ _ _
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          fbr hseg 47 hbd [rem, bne_of_beq_false h4f]
          exact h49 _ _ _ _ _ _
  by_cases he1 : (exp == 1) = true
  · fbr hseg 27 hbd [bne_of_beq_true he1]
    fstep hseg 28
    by_cases hslt : sig < 36028797018963968
    · simp only [he1, hslt, decide_true, Bool.and_true, ↓reduceIte]
      fbr hseg 29 hbd [hslt]
      fstep hseg 30; fstep hseg 31; fstep hseg 32
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h37 : ∀ (a1 a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 37, [mn, a1, a2, a3, a4, a5], 1, m, stk⟩
            (let m1 := mn + 1
             if m1 == 4503599627370496 then 4503599627370496 else m1) m := by
        intro a1 a2 a3 a4 a5; dsimp only
        fstep hseg 37
        by_cases hcar : (mn + 1 == 4503599627370496) = true
        · simp only [hcar, ↓reduceIte]
          fbr hseg 38 hbd [bne_of_beq_true hcar]
          fstep hseg 39; fret hseg 40
        · have hcarf : (mn + 1 == 4503599627370496) = false := Bool.eq_false_iff.mpr hcar
          simp only [hcarf, Bool.false_eq_true, ↓reduceIte]
          fbr hseg 38 hbd [bne_of_beq_false hcarf]
          fret hseg 36
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        fbr hseg 33 hbd [rem, h5]
        exact h37 _ _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        fbr hseg 33 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · fbr hseg 34 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            fbr hseg 35 hbd [mn, hodd]
            exact h37 _ _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            fbr hseg 35 hbd [mn, hoddf]
            fret hseg 36
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          fbr hseg 34 hbd [rem, bne_of_beq_false h4f]
          fret hseg 36
    · have hsltf : decide (sig < 36028797018963968) = false := decide_eq_false hslt
      simp only [he1, hsltf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      fbr hseg 29 hbd [hslt]
      exact h41 _ _ _ _
  · have he1f : (exp == 1) = false := Bool.eq_false_iff.mpr he1
    simp only [he1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    fbr hseg 27 hbd [bne_of_beq_false he1f]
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
    fbr hseg 0 hbd [hz]
    fstep hseg 64; fret hseg 65
  · have hzf : (sig == 0) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    fbr hseg 0 hbd [hzf]
    fstep hseg 1
    by_cases hhi : 72057594037927936 ≤ sig
    · simp only [hhi, ↓reduceIte]
      fbr hseg 2 hbd [hhi]
      apply avm_returns_call (hget := by rw [hseg 16 (by simp [f64uRoundPackCanon])]; rfl)
        (hfn := hmsbFn)
      · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
        simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_5, List.getD_cons_zero,
          List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          List.take, List.replicate, List.cons_append, List.nil_append]
        exact f64uMsb64_avm_exact hmsbSeg sig m _
      · dsimp only [AVM.writeSlice]
        simp only [u16_2, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc, Nat.reduceAdd]
        generalize f64uMsb64 sig = msb
        fstep hseg 17; fstep hseg 18; fstep hseg 19; fstep hseg 20; fstep hseg 21
        fstep hseg 22; fstep hseg 23; fstep hseg 24; fstep hseg 25; fstep hseg 26
        exact f64uRoundPack_tail_exact hbd hseg _ _ _ _ _ _ m stk
    · simp only [hhi, ↓reduceIte]
      fbr hseg 2 hbd [hhi]
      fstep hseg 3
      by_cases hlo : sig < 36028797018963968
      · fbr hseg 4 hbd [hlo]
        fstep hseg 5
        by_cases he2 : 2 ≤ exp
        · simp only [hlo, he2, decide_true, Bool.and_true, ↓reduceIte]
          fbr hseg 6 hbd [he2]
          apply avm_returns_call (hget := by rw [hseg 7 (by simp [f64uRoundPackCanon])]; rfl)
            (hfn := hmsbFn)
          · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
            simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_5, List.getD_cons_zero,
              List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
              List.take, List.replicate, List.cons_append, List.nil_append]
            exact f64uMsb64_avm_exact hmsbSeg sig m _
          · dsimp only [AVM.writeSlice]
            simp only [u16_2, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc, Nat.reduceAdd]
            generalize f64uMsb64 sig = msb
            fstep hseg 8; fstep hseg 9; fstep hseg 10; fstep hseg 11; fstep hseg 12
            fstep hseg 13; fstep hseg 14
            fbr hseg 15 hbd []
            exact f64uRoundPack_tail_exact hbd hseg _ _ _ _ _ _ m stk
        · have he2f : decide (2 ≤ exp) = false := decide_eq_false he2
          simp only [hlo, he2f, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          fbr hseg 6 hbd [he2]
          simpa only [hlo, decide_true, Bool.and_true] using
            f64uRoundPack_tail_exact hbd hseg exp sig _ _ _ _ m stk
      · have hlof : decide (sig < 36028797018963968) = false := decide_eq_false hlo
        simp only [hlof, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        fbr hseg 4 hbd [hlo]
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
    fbr hseg 0 hbd [ha0]; fret hseg 43
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    fbr hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      fbr hseg 1 hbd [hb0]; fret hseg 42
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      fbr hseg 1 hbd [hb0f]
      fstep hseg 2; fstep hseg 3; fstep hseg 4
      generalize haa : (if a < b then b else a) = aa
      generalize hbb : (if a < b then a else b) = bb
      have hpair : (if a < b then (b, a) else (a, b)) = (aa, bb) := by
        split <;> simp [← haa, ← hbb, *]
      rw [hpair]; dsimp only
      fstep hseg 5; fstep hseg 6
      let ea := aa >>> 52
      by_cases hinf : 2047 ≤ ea
      · simp only [ea, hinf, ↓reduceIte]
        fbr hseg 7 hbd [ea, hinf]; fret hseg 41
      · simp only [ea, hinf, ↓reduceIte]
        fbr hseg 7 hbd [ea, hinf]
        fstep hseg 8; fstep hseg 9; fstep hseg 10; fstep hseg 11; fstep hseg 12; fstep hseg 13
        fstep hseg 14; fstep hseg 15; fstep hseg 16; fstep hseg 17; fstep hseg 18; fstep hseg 19
        generalize hma : (if (ea == 0) = true then (aa &&& 4503599627370495) <<< 3
          else ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) = ma
        generalize hdea : (if (ea == 0) = true then (1 : UInt64) else ea) = dea
        let mb := (bb &&& 4503599627370495) <<< 3
        let sh := dea - 1
        by_cases hsh57 : 57 ≤ sh
        · simp only [sh, hsh57, ↓reduceIte]
          fbr hseg 20 hbd [sh, hsh57]; fret hseg 40
        · simp only [sh, hsh57, ↓reduceIte]
          fbr hseg 20 hbd [sh, hsh57]
          have h29 : ∀ (sb a2 a3 a6 a7 : UInt64),
              AvmReturns P ⟨e.toNat + 29,
                [sb, dea, a2, a3, if (ea == 0) = true then 1 else 0, ma, a6, a7], 1, m, stk⟩
                (let sum := ma + sb
                 if ea == 0 then
                   if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
                 else f64uRoundPack dea sum) m := by
            intro sb a2 a3 a6 a7; dsimp only
            fstep hseg 29
            by_cases hea0 : (ea == 0) = true
            · simp only [hea0, ↓reduceIte]
              fbr hseg 30 hbd [hea0]
              fstep hseg 33
              by_cases hge55 : 36028797018963968 ≤ ma + sb
              · simp only [hge55, ↓reduceIte]
                fbr hseg 34 hbd [hge55]
                fstep hseg 37
                apply avm_returns_call (hget := by rw [hseg 38 (by decide)]; rfl) (hfn := hrpFn)
                · rw [hrpMeta.1, hrpMeta.2.1, hrpMeta.2.2.1, hrpMeta.2.2.2]
                  simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_2, u16_6, List.getD_cons_zero,
                    List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                    Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
                  exact f64uRoundPack_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg 1 (ma + sb) m _
                · dsimp only [AVM.writeSlice]
                  simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
                  fret hseg 39
              · simp only [hge55, ↓reduceIte]
                fbr hseg 34 hbd [hge55]
                fstep hseg 35; fret hseg 36
            · have hea0f : (ea == 0) = false := Bool.eq_false_iff.mpr hea0
              simp only [hea0f, Bool.false_eq_true, ↓reduceIte]
              fbr hseg 30 hbd [hea0f]
              apply avm_returns_call (hget := by rw [hseg 31 (by decide)]; rfl) (hfn := hrpFn)
              · rw [hrpMeta.1, hrpMeta.2.1, hrpMeta.2.2.1, hrpMeta.2.2.2]
                simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_2, u16_6, List.getD_cons_zero,
                  List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                  Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
                exact f64uRoundPack_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg dea (ma + sb) m _
              · dsimp only [AVM.writeSlice]
                simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
                fret hseg 32
          by_cases hsh0 : (sh == 0) = true
          · simp only [sh, hsh0, ↓reduceIte]
            fbr hseg 21 hbd [sh, hsh0]
            exact h29 mb _ _ _ _
          · have hsh0f : (sh == 0) = false := Bool.eq_false_iff.mpr hsh0
            simp only [sh, hsh0f, Bool.false_eq_true, ↓reduceIte]
            fbr hseg 21 hbd [sh, hsh0f]
            fstep hseg 22; fstep hseg 23; fstep hseg 24; fstep hseg 25
            fstep hseg 26; fstep hseg 27; fstep hseg 28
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
  fstep hseg 0; fstep hseg 1; fstep hseg 2
  generalize haa : (if b ≤ a then a else b) = aa
  generalize hbb : (if b ≤ a then b else a) = bb
  have hpair : (if b ≤ a then (a, b) else (b, a)) = (aa, bb) := by
    split <;> simp [← haa, ← hbb, *]
  rw [hpair]; dsimp only
  fstep hseg 3; fstep hseg 4
  let ea := aa >>> 52
  let eb := bb >>> 52
  by_cases heb0 : (eb == 0) = true
  · simp only [eb, heb0, ↓reduceIte]
    fbr hseg 5 hbd [eb, heb0]
    apply avm_returns_call (hget := by rw [hseg 54 (by decide)]; rfl) (hfn := hslFn)
    · rw [hslMeta.1, hslMeta.2.1, hslMeta.2.2.1, hslMeta.2.2.2]
      simp only [AVM.initFrame, AVM.readSlice, u16_2, u16_8, List.getD_cons_zero,
        List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
        List.take, List.replicate, List.cons_append, List.nil_append]
      exact f64uAddSlow_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta hmsbSeg
        aa bb m _
    · dsimp only [AVM.writeSlice]
      simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
      fret hseg 55
  · have heb0f : (eb == 0) = false := Bool.eq_false_iff.mpr heb0
    simp only [eb, heb0f, Bool.false_eq_true, ↓reduceIte]
    fbr hseg 5 hbd [eb, heb0f]
    fstep hseg 6
    by_cases hinf : 2047 ≤ ea
    · simp only [ea, hinf, ↓reduceIte]
      fbr hseg 7 hbd [ea, hinf]
      apply avm_returns_call (hget := by rw [hseg 52 (by decide)]; rfl) (hfn := hslFn)
      · rw [hslMeta.1, hslMeta.2.1, hslMeta.2.2.1, hslMeta.2.2.2]
        simp only [AVM.initFrame, AVM.readSlice, u16_2, u16_8, List.getD_cons_zero,
          List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          List.take, List.replicate, List.cons_append, List.nil_append]
        exact f64uAddSlow_avm_exact hbdSl hbdRp hslSeg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta hmsbSeg
          aa bb m _
      · dsimp only [AVM.writeSlice]
        simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
        fret hseg 53
    · simp only [ea, hinf, ↓reduceIte]
      fbr hseg 7 hbd [ea, hinf]
      fstep hseg 8; fstep hseg 9
      let sh := ea - eb
      by_cases hsh57 : 57 ≤ sh
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        fbr hseg 10 hbd [sh, ea, eb, hsh57]; fret hseg 51
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        fbr hseg 10 hbd [sh, ea, eb, hsh57]
        fstep hseg 11; fstep hseg 12; fstep hseg 13; fstep hseg 14; fstep hseg 15; fstep hseg 16
        fstep hseg 17; fstep hseg 18; fstep hseg 19; fstep hseg 20; fstep hseg 21; fstep hseg 22
        fstep hseg 23; fstep hseg 24; fstep hseg 25
        generalize hsum0 :
          (((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) +
          ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3 >>> sh) |||
            if ((((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3) &&&
              ((1 <<< sh) - 1) != 0) = true then 1 else 0) = sum0
        fstep hseg 26; fstep hseg 27; fstep hseg 28; fstep hseg 29; fstep hseg 30
        fstep hseg 31; fstep hseg 32
        generalize hsum1 :
          (if 72057594037927936 ≤ sum0 then (sum0 >>> 1) ||| (sum0 &&& 1) else sum0) = sum1
        generalize hexp1 : (if 72057594037927936 ≤ sum0 then ea + 1 else ea) = exp1
        have hp2 : (if 72057594037927936 ≤ sum0 then ((sum0 >>> 1) ||| (sum0 &&& 1), ea + 1)
            else (sum0, ea)) = (sum1, exp1) := by
          split <;> simp [← hsum1, ← hexp1, *]
        rw [hp2]; dsimp only
        fstep hseg 33; fstep hseg 34; fstep hseg 35; fstep hseg 36; fstep hseg 37
        fstep hseg 38; fstep hseg 39
        generalize hm1 : ((sum1 >>> 3) +
          (if (5 : UInt64) ≤ (sum1 &&& (7 : UInt64)) + ((sum1 >>> 3) &&& 1) then (1 : UInt64)
            else 0) : UInt64) = m1
        fstep hseg 40; fstep hseg 41; fstep hseg 42; fstep hseg 43; fstep hseg 44
        fstep hseg 45; fstep hseg 46; fstep hseg 47; fstep hseg 48; fstep hseg 49
        fret hseg 50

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
  dsimp only
  fstep hseg 34; fstep hseg 35; fstep hseg 36; fstep hseg 37
  fstep hseg 38; fstep hseg 39; fstep hseg 40; fstep hseg 41
  fstep hseg 42; fstep hseg 43; fstep hseg 44; fstep hseg 45
  fstep hseg 46; fstep hseg 47; fstep hseg 48; fstep hseg 49
  fstep hseg 50; fstep hseg 51; fstep hseg 52; fstep hseg 53; fstep hseg 54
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
  fstep hseg 55; fstep hseg 56; fstep hseg 57; fstep hseg 58; fstep hseg 59
  fstep hseg 60; fstep hseg 61
  generalize heb2 : (if 72057594037927936 ≤ sig0 then expBias + 1 else expBias) = eb2
  generalize hsig1 :
    (if 72057594037927936 ≤ sig0 then (sig0 >>> 1) ||| (sig0 &&& 1) else sig0) = sig1
  have hp : (if 72057594037927936 ≤ sig0 then (expBias + 1, (sig0 >>> 1) ||| (sig0 &&& 1))
      else (expBias, sig0)) = (eb2, sig1) := by
    split <;> simp [← heb2, ← hsig1, *]
  rw [hp]; dsimp only
  fstep hseg 62
  by_cases hsub : eb2 < 1024
  · simp only [hsub, ↓reduceIte]
    fbr hseg 63 hbd [hsub]
    fstep hseg 91; fstep hseg 92; fstep hseg 93
    let sh := 1024 - eb2
    by_cases hsh57 : 57 ≤ sh
    · simp only [sh, hsh57, ↓reduceIte]
      fbr hseg 94 hbd [sh, hsh57]
      fstep hseg 105; fret hseg 106
    · simp only [sh, hsh57, ↓reduceIte]
      fbr hseg 94 hbd [sh, hsh57]
      fstep hseg 95; fstep hseg 96; fstep hseg 97; fstep hseg 98
      fstep hseg 99; fstep hseg 100; fstep hseg 101; fstep hseg 102
      apply avm_returns_call (hget := by rw [hseg 103 (by decide)]; rfl) (hfn := hrpFn)
      · rw [hrpMeta.1, hrpMeta.2.1, hrpMeta.2.2.1, hrpMeta.2.2.2]
        simp only [AVM.initFrame, AVM.readSlice, u16_0, u16_2, u16_6, List.getD_cons_zero,
          List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
          List.take, List.replicate, List.cons_append, List.nil_append]
        exact f64uRoundPack_avm_exact hbdRp hrpSeg hmsbFn hmsbMeta hmsbSeg 1 _ m _
      · dsimp only [AVM.writeSlice]
        simp only [u16_0, List.set_cons_zero, Nat.add_assoc, Nat.reduceAdd]
        fret hseg 104
  · simp only [hsub, ↓reduceIte]
    fbr hseg 63 hbd [hsub]
    fstep hseg 64; fstep hseg 65
    let exp := eb2 - 1023
    by_cases hinf : 2047 ≤ exp
    · simp only [exp, hinf, ↓reduceIte]
      fbr hseg 66 hbd [exp, hinf]
      fstep hseg 89; fret hseg 90
    · simp only [exp, hinf, ↓reduceIte]
      fbr hseg 66 hbd [exp, hinf]
      fstep hseg 67; fstep hseg 68; fstep hseg 69; fstep hseg 70; fstep hseg 71
      fstep hseg 72; fstep hseg 73
      generalize hmn1 : ((sig1 >>> 3) +
        (if (5 : UInt64) ≤ (sig1 &&& (7 : UInt64)) + ((sig1 >>> 3) &&& 1) then (1 : UInt64)
          else 0) : UInt64) = mn1
      fstep hseg 74; fstep hseg 75; fstep hseg 76; fstep hseg 77; fstep hseg 78
      fstep hseg 79; fstep hseg 80; fstep hseg 81; fstep hseg 82; fstep hseg 83
      fret hseg 84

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
    fbr hseg 0 hbd [ha0]; fstep hseg 113; fret hseg 114
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    fbr hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      fbr hseg 1 hbd [hb0]; fstep hseg 111; fret hseg 112
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      fbr hseg 1 hbd [hb0f]
      fstep hseg 2; fstep hseg 3; fstep hseg 4
      let ea := a >>> 52
      let eb := b >>> 52
      by_cases heaI : 2047 ≤ ea
      · simp only [ea, heaI, ↓reduceIte]
        fbr hseg 5 hbd [ea, heaI]; fstep hseg 109; fret hseg 110
      · simp only [ea, heaI, ↓reduceIte]
        fbr hseg 5 hbd [ea, heaI]
        fstep hseg 6
        by_cases hebI : 2047 ≤ eb
        · simp only [eb, hebI, ↓reduceIte]
          fbr hseg 7 hbd [eb, hebI]; fstep hseg 107; fret hseg 108
        · simp only [eb, hebI, ↓reduceIte]
          fbr hseg 7 hbd [eb, hebI]
          fstep hseg 8; fstep hseg 9; fstep hseg 10; fstep hseg 11
          fstep hseg 12; fstep hseg 13; fstep hseg 14; fstep hseg 15
          fstep hseg 16; fstep hseg 17; fstep hseg 18; fstep hseg 19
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
              fbr hseg 27 hbd [hebz]
              apply avm_returns_call (hget := by rw [hseg 28 (by decide)]; rfl) (hfn := hmsbFn)
              · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
                simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_5, List.getD_cons_zero,
                  List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                  Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
                exact f64uMsb64_avm_exact hmsbSeg mb0 m _
              · dsimp only [AVM.writeSlice]
                simp only [u16_3, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc,
                  Nat.reduceAdd]
                generalize f64uMsb64 mb0 = msbB
                fstep hseg 29; fstep hseg 30; fstep hseg 31
                by_cases huf : eb1 ≤ 52 - msbB
                · simp only [huf, ↓reduceIte]
                  fbr hseg 32 hbd [huf]; fstep hseg 87; fret hseg 88
                · simp only [huf, ↓reduceIte]
                  fbr hseg 32 hbd [huf]
                  fstep hseg 33
                  exact f64uMul_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta
                    hmsbSeg _ _ _ _ _ _ _ _ _ _ m stk
            · have hebzf : (eb == 0) = false := Bool.eq_false_iff.mpr hebz
              simp only [hebzf, Bool.false_eq_true, ↓reduceIte]
              fbr hseg 27 hbd [hebzf]
              exact f64uMul_tail_exact hbd hbdRp hseg hrpFn hrpMeta hrpSeg hmsbFn hmsbMeta
                hmsbSeg _ _ _ _ _ _ _ _ _ _ m stk
          by_cases heaz : (ea == 0) = true
          · simp only [ea, heaz, ↓reduceIte]
            fbr hseg 20 hbd [ea, heaz]
            apply avm_returns_call (hget := by rw [hseg 21 (by decide)]; rfl) (hfn := hmsbFn)
            · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
              simp only [AVM.initFrame, AVM.readSlice, u16_1, u16_2, u16_5, List.getD_cons_zero,
                List.getD_cons_succ, List.length_cons, List.length_nil, Nat.reduceAdd,
                Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
              exact f64uMsb64_avm_exact hmsbSeg ma0 m _
            · dsimp only [AVM.writeSlice]
              simp only [u16_3, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc,
                Nat.reduceAdd]
              generalize f64uMsb64 ma0 = msbA
              fstep hseg 22; fstep hseg 23; fstep hseg 24
              by_cases huf : eb0 ≤ 52 - msbA
              · simp only [huf, ↓reduceIte]
                fbr hseg 25 hbd [huf]; fstep hseg 85; fret hseg 86
              · simp only [huf, ↓reduceIte]
                fbr hseg 25 hbd [huf]
                fstep hseg 26
                exact h27 _ _ _ _ _ _ _ _
          · have heazf : (ea == 0) = false := Bool.eq_false_iff.mpr heaz
            simp only [ea, heazf, Bool.false_eq_true, ↓reduceIte]
            fbr hseg 20 hbd [ea, heazf]
            exact h27 _ _ _ _ _ _ _ _

/-! ## 3. Relocation-Invariant Top-Level `AVM.run` Exactness -/

private theorem prog_wf_fn_end_lt32 {P : Prog} {idx : Nat} (hwf : Prog.wf P = true)
    (hidx : idx < P.fns.size) :
    (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat < 2 ^ 32 := by
  have hlt := prog_wf_code_lt32 hwf
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have h := hwf.2 idx hidx
  simp only [decide_eq_true_eq] at h
  have := h.1.1.2
  omega

/-- **Relocation-invariant `Float64` `AVM.run` exactness on arbitrary call stack
(`checkFloat64Canon_avm_returns`):**
For ANY well-formed program `P` passing `checkFloat64Canon P fnIdx op = true`, executing `fnIdx`
on `[a, b]` with any `m` and call stack `stk` returns `op.eval a b` in `k > 0` steps (`<= std3`). -/
private theorem checkFloat64Canon_avm_returns_any {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hwf : Prog.wf P = true) (hchk : checkFloat64Canon P fnIdx op = true)
    (a b : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    ∃ (hfn : fnIdx < P.fns.size),
      ∀ (f0 : List UInt64),
        f0.length = (P.fns[fnIdx]'hfn).numSlots.toNat →
        f0.getD 0 0 = a → f0.getD 1 0 = b →
        AvmReturns P ⟨(P.fns[fnIdx]'hfn).entry.toNat, f0, 1, m, stk⟩ (op.eval a b) m := by
  cases op with
  | add =>
    obtain ⟨hfn, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanon_sound hchk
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
    have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
      rw [Array.getElem?_eq_getElem hm0] at h0
      have e := Option.some.inj h0
      rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 56 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd1 : (P.fns[(fnMap[1]'hm1).toNat]'hf1).entry.toNat + 44 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf1; rw [hLen1] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 66 < 2 ^ 32 := by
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
    exact f64uAdd_avm_exact hbd0 hbd1 hbd2
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc0 i hi))
      (hgetFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc1 i hi))
      (hgetFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc2 i hi))
      (hgetFn hm3 hf3) ⟨rfl, hAr3, hRc3, hNs3⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc3 i hi))
      a b x2 x3 x4 m stk
  | mul =>
    obtain ⟨hfn, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanon_sound hchk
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
    have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
      rw [Array.getElem?_eq_getElem hm0] at h0
      have e := Option.some.inj h0
      rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hbd0 : (P.fns[(fnMap[0]'hm0).toNat]'hf0).entry.toNat + 115 < 2 ^ 32 := by
      have := prog_wf_fn_end_lt32 hwf hf0; rw [hLen0] at this; exact this
    have hbd2 : (P.fns[(fnMap[2]'hm2).toNat]'hf2).entry.toNat + 66 < 2 ^ 32 := by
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
    exact f64uMul_avm_exact hbd0 hbd2
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc0 i hi))
      (hgetFn hm1 hf1) ⟨rfl, hAr1, hRc1, hNs1⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc1 i hi))
      (hgetFn hm2 hf2) ⟨rfl, hAr2, hRc2, hNs2⟩
      (fun i hi => by rw [Array.getElem?_eq_getElem (by omega)]; exact congrArg some (hc2 i hi))
      a b x2 x3 x4 x5 x6 x7 x8 x9 x10 m stk

private theorem checkFloat64Canon_avm_returns {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hwf : Prog.wf P = true) (hchk : checkFloat64Canon P fnIdx op = true)
    (a b : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    ∃ (hfn : fnIdx < P.fns.size),
      AvmReturns P ⟨(P.fns[fnIdx]'hfn).entry.toNat,
        AVM.initFrame (P.fns[fnIdx]'hfn).numSlots.toNat [a, b], 1, m, stk⟩ (op.eval a b) m := by
  obtain ⟨hfn, hany⟩ := checkFloat64Canon_avm_returns_any hwf hchk a b m stk
  have hge2 : 2 ≤ (P.fns[fnIdx]'hfn).numSlots.toNat := by
    cases op with
    | add =>
      obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanon_sound hchk
      obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ := checkF64uAddCanonWith_slot hwith (k := 0) (by decide)
      simp only [f64uAddCanonFns, array_getElem_mk, List.getElem_cons_zero] at hNs0
      have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
        rw [Array.getElem?_eq_getElem hm0] at h0
        have e := Option.some.inj h0
        rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
      rw [← hinfoEq, hNs0]; decide
    | mul =>
      obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanon_sound hchk
      obtain ⟨hm0, hf0, _, _, hNs0, _, _⟩ := checkF64uMulCanonWith_slot hwith (k := 0) (by decide)
      simp only [f64uMulCanonFns, array_getElem_mk, List.getElem_cons_zero] at hNs0
      have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
        rw [Array.getElem?_eq_getElem hm0] at h0
        have e := Option.some.inj h0
        rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hinfoEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
      rw [← hinfoEq, hNs0]; decide
  refine ⟨hfn, hany _ ?_ ?_ ?_⟩
  · unfold AVM.initFrame; simp; omega
  · unfold AVM.initFrame
    cases hns : (P.fns[fnIdx]'hfn).numSlots.toNat with
    | zero => omega
    | succ m' => cases m' with | zero => omega | succ _ => simp
  · unfold AVM.initFrame
    cases hns : (P.fns[fnIdx]'hfn).numSlots.toNat with
    | zero => omega
    | succ m' => cases m' with | zero => omega | succ _ => simp

/-- **Relocation-invariant `Float64` `AVM.run` exactness (`checkFloat64Canon_avm_exact`):**
Top-level specialization of `checkFloat64Canon_avm_returns` (`stk = []`, `<= std3`). -/
public theorem checkFloat64Canon_avm_exact {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hwf : Prog.wf P = true) (hchk : checkFloat64Canon P fnIdx op = true)
    (a b : UInt64) (m : Mem 64) :
    ∃ (hfn : fnIdx < P.fns.size) (k : Nat),
      0 < k ∧
      ∀ r, AVM.run P (k + r)
        ⟨(P.fns[fnIdx]'hfn).entry.toNat,
          AVM.initFrame (P.fns[fnIdx]'hfn).numSlots.toNat [a, b], 1, m, []⟩ =
        .done [op.eval a b] m := by
  obtain ⟨hfn, k, hkPos, hkRun⟩ := checkFloat64Canon_avm_returns hwf hchk a b m []
  exact ⟨hfn, k, hkPos, hkRun⟩

/-! ## 5. Pure-Memory Lock-Step Bridge & `stepPackFloat64_refines` (`<= std3`) -/

private def f64EmptyMem : Mem 64 := Std.ExtHashMap.emptyWithCapacity 0

private theorem memRefines_f64Empty (mem : ByteArray) : MemRefines mem f64EmptyMem := by
  intro p b h; simp [f64EmptyMem] at h

private theorem f64Empty_memStore_none {bytes : Nat} (hpos : 0 < bytes) (addr val : UInt64) :
    AVM.memStore f64EmptyMem bytes addr val = none := by
  unfold AVM.memStore
  cases h : f64EmptyMem.loadInt addr.toBitVec bytes with
  | none => rfl
  | some z =>
    exfalso
    rw [mem_loadInt_def, Option.map_eq_some_iff] at h
    obtain ⟨bs, hb2, _⟩ := h
    rw [mem_loadBytes_def] at hb2
    have h0 : bytes = (bytes - 1) + 1 := by omega
    rw [h0] at hb2
    have hmem : 0 ∈ List.range ((bytes - 1) + 1) := List.mem_range.mpr (by omega)
    cases hrg : List.range ((bytes - 1) + 1) with
    | nil => rw [hrg] at hmem; cases hmem
    | cons i0 tl =>
      rw [hrg] at hb2
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hb2
      obtain ⟨b, hbGet, _⟩ := hb2
      simp [f64EmptyMem] at hbGet

private theorem avm_dstep_empty_mem_pres {P : Prog} {d : Descr} {a a1 : AVM.State}
    (hempty : a.mem = f64EmptyMem)
    (hposSt : (∀ b v p, d = .st b v p → 0 < b) ∧
              (∀ b sc v p i disp, d = .stx b sc v p i disp → 0 < b) ∧
              (∀ b v p disp, d = .std b v p disp → 0 < b))
    (hd : AVM.dstep P d a = .next a1) :
    a1.mem = f64EmptyMem := by
  cases d with
  | const _ _ | un _ _ _ | bin _ _ _ _ | binI _ _ _ _ | tern _ _ _ _ _
  | bin2 _ _ _ _ _ | tern2 _ _ _ _ _ _ | brc _ _ _ _ | brcI _ _ _ _ | incbr _ _ _ =>
    dsimp only [AVM.dstep] at hd; injection hd with hEq; rw [← hEq]; exact hempty
  | br cond _ =>
    cases cond <;> (dsimp only [AVM.dstep] at hd; injection hd with hEq; rw [← hEq]; exact hempty)
  | trap => dsimp only [AVM.dstep] at hd; cases hd
  | binTrap _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; split at hd; · cases hd
    · injection hd with hEq; rw [← hEq]; exact hempty
  | ld _ _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; split at hd; · cases hd
    · injection hd with hEq; rw [← hEq]; exact hempty
  | ldx _ _ _ _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; split at hd; · cases hd
    · injection hd with hEq; rw [← hEq]; exact hempty
  | ldd _ _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; split at hd; · cases hd
    · injection hd with hEq; rw [← hEq]; exact hempty
  | brv _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; split at hd; · cases hd
    · injection hd with hEq; rw [← hEq]; exact hempty
  | st bytes _ _ =>
    dsimp only [AVM.dstep] at hd
    rw [hempty, f64Empty_memStore_none (hposSt.1 bytes _ _ rfl)] at hd; cases hd
  | stx bytes _ _ _ _ _ =>
    dsimp only [AVM.dstep] at hd
    rw [hempty, f64Empty_memStore_none (hposSt.2.1 bytes _ _ _ _ _ rfl)] at hd; cases hd
  | std bytes _ _ _ =>
    dsimp only [AVM.dstep] at hd
    rw [hempty, f64Empty_memStore_none (hposSt.2.2 bytes _ _ _ rfl)] at hd; cases hd
  | call _ _ _ =>
    dsimp only [AVM.dstep] at hd; split at hd; · cases hd
    · injection hd with hEq; rw [← hEq]; exact hempty
  | ret _ =>
    dsimp only [AVM.dstep] at hd
    cases hst : a.stk with
    | nil => rw [hst] at hd; cases hd
    | cons _ _ => rw [hst] at hd; injection hd with hEq; rw [← hEq]; exact hempty

private theorem instr_sem_posSt (ins : Instr) :
    (∀ b v p, ins.sem = .st b v p → 0 < b) ∧
    (∀ b sc v p i disp, ins.sem = .stx b sc v p i disp → 0 < b) ∧
    (∀ b v p disp, ins.sem = .std b v p disp → 0 < b) := by
  cases ins <;> simp [Instr.sem] <;> omega

private theorem avm_step_empty_mem_pres {P : Prog} {a a1 : AVM.State}
    (hempty : a.mem = f64EmptyMem) (hst : AVM.step P a = .next a1) :
    a1.mem = f64EmptyMem := by
  unfold AVM.step at hst
  cases hget : P.code[a.pc]? with
  | none => rw [hget] at hst; cases hst
  | some ins => rw [hget] at hst; exact avm_dstep_empty_mem_pres hempty (instr_sem_posSt ins) hst

private theorem vm_stepAux_pure_mem {P : Prog} {a : AVM.State} {c : VM.State}
    (hempty : a.mem = f64EmptyMem)
    (ins : Instr) (hcode : P.code[a.pc]? = some ins) (hnt : AVM.step P a ≠ .trap)
    (hmem : c.mem.size < USize.size) (hhi : c.hi.size < USize.size)
    (hins : VM.InstrSafe P c ins) :
    match (VM.stepSafeAux P P.fns rfl c.pc c.hi c.mem ⟨c.stk, [], c.retCount, 0⟩ hmem hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut with
    | .done _ mem' => mem' = c.mem
    | .next c' => c'.mem = c.mem := by
  cases ins with
  | st1 v a0 =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | st2 v a0 =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | st4 v a0 =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | st8 v a0 =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | st8d v b disp =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | st4x v b i disp =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | st1x v b i disp =>
    exfalso; apply hnt
    unfold AVM.step; rw [hcode]; dsimp only [Instr.sem, AVM.dstep]
    rw [hempty, f64Empty_memStore_none (by decide)]
  | call fnIdx ab rb =>
    unfold VM.stepSafeAux; dsimp only; rw [VM.execCall_nil_toStepOut]
  | ret rb =>
    rcases c with ⟨pc, hi, mem, stk, rc⟩
    unfold VM.stepSafeAux VM.execRet VM.LoopOut.toStepOut; dsimp only
    cases stk with
    | nil => rfl
    | cons _ _ => rfl
  | trap => exact False.elim hins
  | umulw _ _ _ _ n _ =>
    unfold VM.stepSafeAux; dsimp only
    by_cases h64 : (n == 64) = true
    · simp only [h64, ↓reduceIte]
    · simp only [h64, Bool.false_eq_true, ↓reduceIte]
      by_cases h32 : n ≤ 32
      · simp only [h32, ↓reduceIte]
      · simp only [h32, ↓reduceIte]
  | _ =>
    dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut]; try rfl

private theorem vm_step_pure_mem {P : Prog} {a : AVM.State} {c : VM.State}
    (hrel : StateRel P a c) (hempty : a.mem = f64EmptyMem) (hnt : AVM.step P a ≠ .trap)
    (hs : VM.SafeStep P c) :
    match VM.stepSafe P c hs with
    | .done _ mem' => mem' = c.mem
    | .next c' => c'.mem = c.mem := by
  have hcode : P.code[a.pc]? = some (P.code.uget c.pc hs.hpc) := by
    rw [hrel.2.1, Array.getElem?_eq_getElem hs.hpc]; rfl
  exact vm_stepAux_pure_mem hempty (P.code.uget c.pc hs.hpc) hcode hnt hs.hmem hs.hhi hs.hins

private theorem vm_runSafeSlow_irrel (P : Prog) (s : VM.State)
    (h1 h2 : VM.SafeHalts P s) :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount h1 =
      VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount h2 := by
  have heq : h1 = h2 := Subsingleton.elim h1 h2; rw [heq]

private theorem vm_runSafeSlow_step (P : Prog) (s s' : VM.State) (hs : VM.SafeStep P s)
    (hstep : VM.stepSafe P s hs = .next s') (h1 : VM.SafeHalts P s) (h2 : VM.SafeHalts P s') :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount h1 =
      VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount h2 := by
  conv => lhs; unfold VM.runSafeSlow
  have hst : VM.stepSafe P ⟨s.pc, s.hi, s.mem, s.stk, s.retCount⟩ h1.safeStep = .next s' := hstep
  split
  · rename_i rs mem' heq; cases heq.symm.trans hst
  · rename_i pc1 hi1 mem1 stk1 rc1 heq
    have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next s' := heq.symm.trans hst
    injection heq' with hsEq; subst hsEq
    exact vm_runSafeSlow_irrel P _ _ h2

private theorem vm_pure_done_of_avm {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (k : Nat) (a : AVM.State) (c : VM.State) (rs : List UInt64),
      StateRel P a c → a.mem = f64EmptyMem →
      AVM.run P k a = .done rs f64EmptyMem →
      ∀ (hsh : VM.SafeHalts P c),
        VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount hsh = (rs, c.mem) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k' ih =>
    intro a c rs hrel hempty hrun hsh
    unfold AVM.run at hrun
    cases hst : AVM.step P a with
    | trap => rw [hst] at hrun; cases hrun
    | done rsA mA =>
      rw [hst] at hrun; injection hrun with hrs hmA; subst rsA; subst mA
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hst])
      have hmem := vm_step_pure_mem hrel hempty (by simp [hst]) hs
      rw [hst] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => rw [hvm] at hmatch; exact False.elim hmatch
      | done rs' mem' =>
        rw [hvm] at hmatch hmem
        conv => lhs; unfold VM.runSafeSlow
        have hst' : VM.stepSafe P ⟨c.pc, c.hi, c.mem, c.stk, c.retCount⟩ hsh.safeStep =
            .done rs' mem' := hvm
        split
        · rename_i rs1 mem1 heq
          cases heq.symm.trans hst'
          exact Prod.ext hmatch.1 hmem
        · rename_i _ _ _ _ _ heq; cases heq.symm.trans hst'
    | next a1 =>
      rw [hst] at hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hst])
      have hmem := vm_step_pure_mem hrel hempty (by simp [hst]) hs
      rw [hst] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
      | next c1 =>
        rw [hvm] at hmatch hmem
        have ha1Mem := avm_step_empty_mem_pres hempty hst
        obtain ⟨n0, hn0⟩ := hsh
        have hsh1 : VM.SafeHalts P c1 := by
          cases hn0 with
          | zero _ hd => obtain ⟨_, _, hdone⟩ := hd; cases hdone.symm.trans hvm
          | succ _ hnext => exact ⟨_, hnext c1 hvm⟩
        rw [vm_runSafeSlow_step P c c1 hs hvm ⟨n0, hn0⟩ hsh1, ih a1 c1 rs hmatch ha1Mem hrun hsh1,
          hmem]

private theorem vm_pure_reaches_of_avm {P : Prog} (hwf : Prog.wf P = true)
    {a a' : AVM.State} (hreach : AvmReaches P a a') :
    ∀ {c : VM.State} {n : Nat},
      StateRel P a c → a.mem = f64EmptyMem → VM.SafeHaltsIn P n c →
      ∃ mStep c', mStep < n ∧ VM.SafeHaltsIn P mStep c' ∧ StateRel P a' c' ∧
        c'.mem = c.mem ∧ a'.mem = f64EmptyMem ∧
        (∀ (h1 : VM.SafeHalts P c) (h2 : VM.SafeHalts P c'),
          VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount h1 =
            VM.runSafeSlow P c'.pc c'.hi c'.mem c'.stk c'.retCount h2) := by
  induction hreach with
  | one hst =>
    intro c n hrel hempty hn
    obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hst])
    have hmem := vm_step_pure_mem hrel hempty (by simp [hst]) hs
    rw [hst] at hmatch
    cases hvm : VM.stepSafe P c hs with
    | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
    | next c1 =>
      rw [hvm] at hmatch hmem
      have ha1Mem := avm_step_empty_mem_pres hempty hst
      cases hn with
      | zero _ hd => obtain ⟨_, _, hdone⟩ := hd; cases hdone.symm.trans hvm
      | succ _ hnext =>
        exact ⟨_, c1, Nat.lt_succ_self _, hnext c1 hvm, hmatch, hmem, ha1Mem,
          fun h1 h2 => vm_runSafeSlow_step P c c1 hs hvm h1 h2⟩
  | trans _ _ ih1 ih2 =>
    intro c n hrel hempty hn
    obtain ⟨m1, c1, hm1Lt, hn1, hrel1, hmem1, ha1Mem, hrun1⟩ := ih1 hrel hempty hn
    obtain ⟨m2, c2, hm2Lt, hn2, hrel2, hmem2, ha2Mem, hrun2⟩ := ih2 hrel1 ha1Mem hn1
    exact ⟨m2, c2, Nat.lt_trans hm2Lt hm1Lt, hn2, hrel2, hmem2.trans hmem1, ha2Mem,
      fun h1 h2 => (hrun1 h1 ⟨m1, hn1⟩).trans (hrun2 ⟨m1, hn1⟩ h2)⟩

private theorem readSlice1_eq {hi : ByteArray} (h16 : 16 ≤ hi.size) (hhi : hi.size < USize.size)
    (v : UInt64) :
    let hi1 := Frame.set hi 0 v (float64_slot_lt2_ok h16 0 (by decide)) hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size ..
    have hres : Frame.SliceOk hi1 0 1 := ⟨by decide, fun i hilt => by
      have hi0 : i = 0 := by
        have h1 : (1 : UInt16).toNat = 1 := rfl
        rw [h1] at hilt; omega
      subst hi0; rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega⟩
    Frame.readSlice hi1 0 1 hres (hsz1 ▸ hhi) = [v] := by
  intro hi1 hsz1 hres
  unfold Frame.readSlice
  conv => lhs; unfold Frame.readSliceAux
  simp only [show ((1 : UInt16) == 0) = false by decide, Bool.false_eq_true, ↓reduceDIte]
  conv => lhs; arg 2; unfold Frame.readSliceAux
  simp only [show (((1 : UInt16) - 1) == 0) = true by decide, ↓reduceDIte]
  congr 1
  exact Frame.get_set_same hi 0 v _ hhi

private theorem f64_fn_props {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hcanon : checkFloat64Canon P fnIdx op = true) (hfn : fnIdx < P.fns.size) :
    (P.fns[fnIdx]'hfn).retCount = 1 ∧ 0 < (P.fns[fnIdx]'hfn).codeLen.toNat ∧
    2 ≤ (P.fns[fnIdx]'hfn).numSlots.toNat ∧ (P.fns[fnIdx]'hfn).numSlots.toNat ≤ 11 := by
  cases op with
  | add =>
    obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uAddCanon_sound hcanon
    obtain ⟨hm0, hf0, _, hRc0, hNs0, hLen0, _⟩ :=
      checkF64uAddCanonWith_slot hwith (k := 0) (by decide)
    simp only [f64uAddCanonFns, array_getElem_mk, List.getElem_cons_zero] at hRc0 hNs0 hLen0
    have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
      rw [Array.getElem?_eq_getElem hm0] at h0
      have e := Option.some.inj h0
      rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hEq]; exact ⟨hRc0, by rw [hLen0]; decide, by rw [hNs0]; decide, by rw [hNs0]; decide⟩
  | mul =>
    obtain ⟨_, fnMap, h65, _, h0, hwith, _, _⟩ := checkF64uMulCanon_sound hcanon
    obtain ⟨hm0, hf0, _, hRc0, hNs0, hLen0, _⟩ :=
      checkF64uMulCanonWith_slot hwith (k := 0) (by decide)
    simp only [f64uMulCanonFns, array_getElem_mk, List.getElem_cons_zero] at hRc0 hNs0 hLen0
    have hto0 : (fnMap[0]'hm0).toNat = fnIdx := by
      rw [Array.getElem?_eq_getElem hm0] at h0
      have e := Option.some.inj h0
      rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hEq : P.fns[(fnMap[0]'hm0).toNat]'hf0 = P.fns[fnIdx]'hfn := by simp only [hto0]
    rw [← hEq]; exact ⟨hRc0, by rw [hLen0]; decide, by rw [hNs0]; decide, by rw [hNs0]; decide⟩

private theorem f64_live_args_ok {P : Prog} {fnIdx : Nat} {op : Float64Op}
    (hcanon : checkFloat64Canon P fnIdx op = true) (hfn : fnIdx < P.fns.size)
    (hgate : ProgLiveGate P) :
    (fnLiveRow P fnIdx 0).getD 0 false = true ∧ (fnLiveRow P fnIdx 0).getD 1 false = true := by
  have hprops := f64_fn_props hcanon hfn
  have hl : checkEntryArgsLive P fnIdx 2 = true := by
    cases op with
    | add => obtain ⟨_, _, _, _, _, _, hl, _⟩ := checkF64uAddCanon_sound hcanon; exact hl
    | mul => obtain ⟨_, _, _, _, _, _, hl, _⟩ := checkF64uMulCanon_sound hcanon; exact hl
  unfold checkEntryArgsLive at hl; rw [Array.getElem?_eq_getElem hfn] at hl
  dsimp only at hl; simp only [Bool.and_eq_true] at hl
  have hpos : 0 < (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
      (extractSlice P.code (P.fns[fnIdx]'hfn))).size := by
    have hszR := hgate.row_sz hfn hprops.2.1
    unfold fnLiveRow fnLiveTable at hszR
    rw [Array.getElem?_eq_getElem hfn] at hszR; dsimp only at hszR
    cases hbits : (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
        (extractSlice P.code (P.fns[fnIdx]'hfn))).size with
    | zero =>
      have hgetD : ((computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
          (extractSlice P.code (P.fns[fnIdx]'hfn))).map
          (bitsToRow (P.fns[fnIdx]'hfn).numSlots.toNat)).getD 0 #[] = #[] := by
        simp [Array.getD, hbits]
      rw [hgetD] at hszR; simp at hszR; omega
    | succ _ => exact Nat.succ_pos _
  have hget : ∀ u, u < 2 → (fnLiveRow P fnIdx 0).getD u false = true := by
    intro u hu
    have hall := (rangeAll_iff 0 2 _).mp hl.2 u (Nat.zero_le _) (by omega)
    unfold fnLiveRow fnLiveTable; rw [Array.getElem?_eq_getElem hfn]; dsimp only
    have hrow : ((computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
        (extractSlice P.code (P.fns[fnIdx]'hfn))).map
        (bitsToRow (P.fns[fnIdx]'hfn).numSlots.toNat)).getD 0 #[] =
        bitsToRow (P.fns[fnIdx]'hfn).numSlots.toNat
          ((computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
            (extractSlice P.code (P.fns[fnIdx]'hfn)))[0]'hpos) := by simp [Array.getD, hpos]
    rw [hrow]; unfold bitsToRow
    rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega),
      Option.getD_some, Array.getElem_ofFn]
    have h0' : (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
        (extractSlice P.code (P.fns[fnIdx]'hfn))).getD 0 #[] =
        (computeLiveHintsBits P.fns (P.fns[fnIdx]'hfn)
          (extractSlice P.code (P.fns[fnIdx]'hfn)))[0]'hpos := by simp [Array.getD, hpos]
    rwa [h0'] at hall
  exact ⟨hget 0 (by decide), hget 1 (by decide)⟩

/-- **End-to-End `Pack64` `Float64` Refinement Theorem (`stepPackFloat64_refines`):**
Whenever `pp` passes `checkPacked P pp = true`, opcode `130` (`stdKernelOpcode`) points to a
validated `.float64 op` entry (`f64u_add` / `f64u_mul`), and `float64BankStep` succeeds with
`some outBank`, `stepPackFloat64` returns `bankOutToByte outBank` with bit-exact `VM.runSafeSlow`
equivalence (`<= std3`). -/
public theorem stepPackFloat64_refines (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    (op : Float64Op) (pcByte : USize) (hi mem : ByteArray) (bank : CallBank)
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size)
    (hOp : pb0 w hf = stdKernelOpcode)
    (hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .float64 op)
    {n : Nat} {s0 : VM.State} {a b : UInt64} {aStk : List AVM.SavedFrame}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_mem : s0.mem.size < USize.size)
    (hrc : s0.retCount = 1)
    (hfr : ∀ (hfn : (pp.stdKernels[kIdx]'hk).fnIdx.toNat < P.fns.size),
      FrameRel (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots
        (AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat [a, b])
        s0.hi)
    (hstkR : StackRel P 1 aStk s0.stk)
    (hpsr : PackStateRel P s0 ⟨pcByte >>> 3, hi, mem, bank⟩)
    {outBank : BankOut}
    (hbstep : float64BankStep op hi mem bank
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some outBank) :
    stepPackFloat64 P pp hchk env henv w hw op pcByte hi mem bank hp hf hOp hstk =
      bankOutToByte outBank ∧
    match outBank with
    | .done rs mem' =>
      rs = [op.eval a b] ∧ mem' = mem ∧
      ∀ (hsh : VM.SafeHalts P s0),
        VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = ([op.eval a b], s0.mem)
    | .next pc' hi' mem' bank' =>
      mem' = mem ∧
      ∃ (mStep : Nat) (sVM : VM.State),
        mStep < n ∧ VM.SafeHaltsIn P mStep sVM ∧
        sVM.pc = pc' ∧ sVM.mem = s0.mem ∧ sVM.retCount = bank'.retCount ∧
        (∀ (h1 : VM.SafeHalts P s0) (h2 : VM.SafeHalts P sVM),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount h1 =
            VM.runSafeSlow P sVM.pc sVM.hi sVM.mem sVM.stk sVM.retCount h2) ∧
        (∃ (fn : FnInfo) (aFr : List UInt64) (aRest : List AVM.SavedFrame),
          fn ∈ P.fns.toList ∧ FrameRel fn.numSlots aFr sVM.hi ∧
          StackRel P sVM.retCount.toNat aRest sVM.stk) ∧
        hi'.size < USize.size := by
  have hm := (checkPacked_sound hchk).1
  have hpcB : pcByte = (pcByte >>> 3) * 8 := packHaltsByte_pcByte hm hp
  have hs := packHaltsByte_bankSafe hm hp
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  obtain ⟨_, _, _, hword⟩ := checkPacked_stdKernel_sound hchk hs.hpc hOp'
  have hkSame : (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat = kIdx := by
    subst hw; rw [← pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]; exact hkEq
  simp only [hkSame] at hword; rw [hdesc] at hword
  obtain ⟨hwf, hcl, hpcEnt, hcanon⟩ := checkStdKernelWord_float64 hword
  have hclP : P.closed = true := by rw [← progClosed_eq_closed P]; exact hcl
  obtain ⟨hfn, hretA⟩ := checkFloat64Canon_avm_returns hwf hcanon a b f64EmptyMem aStk
  have hpcEq : pcByte >>> 3 = s0.pc := by
    unfold PackStateRel at hpsr
    split at hpsr
    · exact hpsr.2.1
    · exact hpsr.1
  have hpcS0 : s0.pc.toNat = (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat := by
    rw [← hpcEq, hpcEnt]
  have hfnMem : P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn ∈ P.fns.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hfn)
  have hfnProps := f64_fn_props hcanon hfn
  have hStateRel : StateRel P
      ⟨(P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat,
        AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat [a, b],
        1, f64EmptyMem, aStk⟩ s0 :=
    ⟨hclP, hpcS0.symm, hs0_mem, memRefines_f64Empty s0.mem, by rw [hrc]; rfl,
      ⟨P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn, hfnMem, hfr hfn, Nat.le_refl _,
        by dsimp only; have := hfnProps.2.1; omega, by rw [hfnProps.1]; rfl⟩, hstkR⟩
  have habEq : ∀ (h16 : 16 ≤ hi.size),
      Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hs.hhi = a ∧
      Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hs.hhi = b := by
    intro h16
    have hfrS0 := hfr hfn
    have h0Lt : (0 : Slot).toNat <
        (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat := by
      have := hfnProps.2.2.1; change 0 < _; omega
    have h1Lt : (1 : Slot).toNat <
        (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat := by
      have := hfnProps.2.2.1; change 1 < _; omega
    have hS0a : Frame.get s0.hi 0 (hfrS0.slotOk h0Lt) hfrS0.hi_lt_usize = a := by
      have h := hfrS0.get h0Lt (hfrS0.slotOk h0Lt) hfrS0.hi_lt_usize
      have hns2 : 2 ≤ (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat :=
        hfnProps.2.2.1
      have hget0 : (AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat
          [a, b]).getD 0 0 = a := by
        unfold AVM.initFrame
        cases hns : (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat with
        | zero => omega
        | succ m => cases m with | zero => omega | succ m' => simp
      exact h.trans (by simpa [AVM.frameGet, show (0 : Slot).toNat = 0 from rfl] using hget0)
    have hS0b : Frame.get s0.hi 1 (hfrS0.slotOk h1Lt) hfrS0.hi_lt_usize = b := by
      have h := hfrS0.get h1Lt (hfrS0.slotOk h1Lt) hfrS0.hi_lt_usize
      have hns2 : 2 ≤ (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat :=
        hfnProps.2.2.1
      have hget1 : (AVM.initFrame (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat
          [a, b]).getD 1 0 = b := by
        unfold AVM.initFrame
        cases hns : (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).numSlots.toNat with
        | zero => omega
        | succ m => cases m with | zero => omega | succ m' => simp
      exact h.trans (by simpa [AVM.frameGet, show (1 : Slot).toNat = 1 from rfl] using hget1)
    unfold PackStateRel at hpsr
    split at hpsr
    · have hu : checkFnEntryUnique P (pp.stdKernels[kIdx]'hk).fnIdx.toNat
          (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat = true := by
        cases op with
        | add => obtain ⟨_, _, _, _, _, _, _, hu⟩ := checkF64uAddCanon_sound hcanon; exact hu
        | mul => obtain ⟨_, _, _, _, _, _, _, hu⟩ := checkF64uMulCanon_sound hcanon; exact hu
      rcases hpsr.2 with ⟨_, _, _, _, _, idx, hidx, hgeI, hltI, _, hag⟩
      have hidxEq : idx = (pp.stdKernels[kIdx]'hk).fnIdx.toNat :=
        checkFnEntryUnique_eq hu hidx (by rw [← hpcS0]; exact hgeI) (by rw [← hpcS0]; exact hltI)
      subst idx
      have hoff0 : s0.pc.toNat - (P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn).entry.toNat =
        0 := by omega
      rw [hoff0] at hag
      have hrow0 := f64_live_args_ok hcanon hfn hpsr.1
      have hrow0' : (fnLiveRow P (pp.stdKernels[kIdx]'hk).fnIdx.toNat 0).getD (0 : Slot).toNat false
        = true :=
        hrow0.1
      have hrow1' : (fnLiveRow P (pp.stdKernels[kIdx]'hk).fnIdx.toNat 0).getD (1 : Slot).toNat false
        = true :=
        hrow0.2
      have hGet := hag.2.2.2.2.2
      have hhiC : hi.size < USize.size := hs.hhi
      have hhiS0 : s0.hi.size < USize.size := hfrS0.hi_lt_usize
      have hEq0 : Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hhiC =
          Frame.get s0.hi 0 (hfrS0.slotOk h0Lt) hhiS0 :=
        hGet 0 h0Lt hrow0' (hfrS0.slotOk h0Lt) (float64_slot_lt2_ok h16 0 (by decide)) hhiS0 hhiC
      have hEq1 : Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hhiC =
          Frame.get s0.hi 1 (hfrS0.slotOk h1Lt) hhiS0 :=
        hGet 1 h1Lt hrow1' (hfrS0.slotOk h1Lt) (float64_slot_lt2_ok h16 1 (by decide)) hhiS0 hhiC
      exact ⟨hEq0.trans hS0a, hEq1.trans hS0b⟩
    · have hbp : Frame.BytePrefix s0.hi hi := hpsr.2.1
      constructor
      · exact (Frame.BytePrefix.get_eq hbp (hfrS0.slotOk h0Lt)
          (float64_slot_lt2_ok h16 0 (by decide)) hfrS0.hi_lt_usize hs.hhi).trans hS0a
      · exact (Frame.BytePrefix.get_eq hbp (hfrS0.slotOk h1Lt)
          (float64_slot_lt2_ok h16 1 (by decide)) hfrS0.hi_lt_usize hs.hhi).trans hS0b
  refine ⟨by unfold stepPackFloat64; dsimp only; rw [hbstep], ?_⟩
  unfold float64BankStep at hbstep
  split at hbstep; rotate_left; cases hbstep; rename_i h16
  split at hbstep; rotate_left; cases hbstep; rename_i hrcB
  obtain ⟨haEq, hbEq⟩ := habEq h16
  simp only [haEq, hbEq, Option.some.injEq] at hbstep
  have hstkNilIff : bank.toStack = [] ↔ s0.stk = [] := by
    unfold PackStateRel at hpsr
    split at hpsr
    · rcases hpsr.2 with ⟨_, _, _, _, hstkL, _⟩
      cases h1 : s0.stk <;> cases h2 : bank.toStack <;> rw [h1, h2] at hstkL <;>
        first | (simp; done) | (exfalso; cases hstkL)
    · have hstkP := hpsr.2.2.2.1
      cases h1 : s0.stk <;> cases h2 : bank.toStack <;> rw [h1, h2] at hstkP <;>
        first | (simp; done) | (exfalso; cases hstkP)
  let hi1 := Frame.set hi 0 (op.eval a b) (float64_slot_lt2_ok h16 0 (by decide)) hs.hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hs.hhi
  have hres1 : Frame.SliceOk hi1 0 bank.retCount := ⟨by rw [hrcB]; decide, fun i hilt => by
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi0 : i = 0 := by rw [hrcB, h1] at hilt; omega
    subst hi0; rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega⟩
  cases hbstk : bank.toStack with
  | nil =>
    have hs0Nil : s0.stk = [] := hstkNilIff.mp hbstk
    have haStkNil : aStk = [] := by
      cases aStk with | nil => rfl | cons _ _ => rw [hs0Nil] at hstkR; exact False.elim hstkR
    have hexRet := CallBank.execRet_nil hi1 mem bank 0 hhi1 hs.hbank hres1 hstk hbstk
    rw [hexRet] at hbstep; subst outBank
    dsimp only
    have hread : Frame.readSlice hi1 0 bank.retCount hres1 hhi1 = [op.eval a b] := by
      have hr := readSlice1_eq h16 hs.hhi (op.eval a b)
      simpa [hrcB] using hr
    refine ⟨hread, rfl, fun hsh => ?_⟩
    subst haStkNil
    obtain ⟨k, _, hkRun⟩ := hretA
    exact vm_pure_done_of_avm hwf k _ s0 [op.eval a b] hStateRel rfl (hkRun 0) hsh
  | cons svB restB =>
    obtain ⟨bank', hexRet, _, _, hrc', _⟩ :=
      CallBank.execRet_cons hi1 mem bank 0 hhi1 hs.hbank hres1 hstk hbstk
    rw [hexRet] at hbstep; subst outBank
    dsimp only
    rcases s0 with ⟨s0_pc, s0_hi, s0_mem, s0_stk, s0_rc⟩
    cases hs0Stk : s0_stk with
    | nil => exact absurd (hstkNilIff.mpr hs0Stk) (by rw [hbstk]; simp)
    | cons svC restC =>
      cases haStkC : aStk with
      | nil => rw [hs0Stk, haStkC] at hstkR; exact False.elim hstkR
      | cons svA restA =>
        subst haStkC
        obtain ⟨mStep, sVM, hmLt, hnVM, hrelVM, hmemVM, _, hrunEq⟩ :=
          vm_pure_reaches_of_avm hwf hretA hStateRel rfl hn
        have hsvEq : svC.pc = svB.pc ∧ svC.retCount = svB.retCount := by
          unfold PackStateRel at hpsr
          split at hpsr
          · rcases hpsr.2 with ⟨_, _, _, _, hstkL, _⟩
            rw [hs0Stk, hbstk] at hstkL
            cases hstkL with
            | cons _ _ _ _ hpcL _ _ hrcL => exact ⟨hpcL, hrcL⟩
          · have hstEq := hpsr.2.2.2.1; rw [hs0Stk, hbstk] at hstEq
            cases hstEq with
            | cons hpcP _ _ hrcP _ => exact ⟨hpcP, hrcP⟩
        rw [hs0Stk] at hstkR
        have hpcVM : sVM.pc = svB.pc := by
          apply USize.toNat.inj
          rw [← hrelVM.2.1, ← hstkR.1, hsvEq.1]
        have hrcVM : sVM.retCount = bank'.retCount := by
          apply UInt16.toNat.inj
          rw [← hrelVM.2.2.2.2.1, ← hstkR.2.1, hsvEq.2, hrc']
        rcases hrelVM.2.2.2.2.2.1 with ⟨fnC, hfnC, hfrC, _⟩
        have hsB : svB.hi.size < USize.size := by rw [hbstk] at hstk; exact hstk.1
        have hstkVM : StackRel P sVM.retCount.toNat restA sVM.stk := by
          rw [← hrelVM.2.2.2.2.1]; exact hrelVM.2.2.2.2.2.2
        have hrunEq' : ∀ (h1 : VM.SafeHalts P ⟨s0_pc, s0_hi, s0_mem, svC :: restC, s0_rc⟩)
            (h2 : VM.SafeHalts P sVM),
            VM.runSafeSlow P s0_pc s0_hi s0_mem (svC :: restC) s0_rc h1 =
              VM.runSafeSlow P sVM.pc sVM.hi sVM.mem sVM.stk sVM.retCount h2 := by
          intro h1 h2; subst hs0Stk; exact hrunEq h1 h2
        exact ⟨rfl, mStep, sVM, hmLt, hnVM, hpcVM, hmemVM, hrcVM, hrunEq',
          ⟨fnC, AVM.writeSlice svA.frame svA.retBase.toNat [op.eval a b], restA,
            hfnC, hfrC, hstkVM⟩, by rw [Frame.copySlice_size]; exact hsB⟩

/-! ## 6. Unconditional Bit-Exact `PackStepSpec` & Zero-Check `float64_hstk` (`<= std3`) -/

private def f64PadFrame (b : ByteArray) (minSz : Nat) : ByteArray :=
  ⟨b.data ++ Array.replicate (minSz - b.size) 0⟩

private theorem f64PadFrame_size (b : ByteArray) (minSz : Nat) :
    (f64PadFrame b minSz).size = b.size + (minSz - b.size) := by
  change (b.data ++ Array.replicate (minSz - b.size) 0).size = b.size + (minSz - b.size)
  rw [Array.size_append, Array.size_replicate]; rfl

private theorem f64PadFrame_bytePrefix {b : ByteArray} {minSz : Nat}
    (hlt : b.size + (minSz - b.size) < USize.size) :
    Frame.BytePrefix b (f64PadFrame b minSz) := by
  refine ⟨by rw [f64PadFrame_size]; omega, by rw [f64PadFrame_size]; exact hlt, fun i hi _ => ?_⟩
  exact (Array.getElem_append_left hi).symm

private theorem frame_copySlice_one {src dst : ByteArray} {rb db : Slot}
    (hsrc : Frame.SliceOk src rb 1) (hdst : Frame.SliceOk dst db 1)
    (hsrcSz : src.size < USize.size) (hdstSz : dst.size < USize.size) :
    Frame.copySlice src rb dst db 1 hsrc hdst hsrcSz hdstSz =
      Frame.set dst db
        (Frame.get src rb (by unfold Frame.SlotOk; have := hsrc.2 0 (by decide); simpa using this)
          hsrcSz)
        (by unfold Frame.SlotOk; have := hdst.2 0 (by decide); simpa using this) hdstSz := by
  unfold Frame.copySlice
  conv =>
    lhs
    unfold Frame.copySliceAux
    simp only [show ((1 : UInt16) == 0) = false by decide, Bool.false_eq_true, ↓reduceDIte,
      show rb + 0 = rb by simp, show db + 0 = db by simp]
    unfold Frame.copySliceAux
    simp only [show ((1 : UInt16) - 1 == 0) = true by decide, ↓reduceDIte]

private theorem instrSafe_nonCallRet_congr {P : Prog} (s1 s2 : VM.State) (ins : Instr)
    (hcr : isCallOrRet ins = false) (hpc : s1.pc = s2.pc) (hhi : s1.hi = s2.hi)
    (hmem : s1.mem = s2.mem) (h : VM.InstrSafe P s1 ins) : VM.InstrSafe P s2 ins := by
  rcases s1 with ⟨pc1, hi1, mem1, stk1, rc1⟩
  rcases s2 with ⟨pc2, hi2, mem2, stk2, rc2⟩
  dsimp only at hpc hhi hmem; subst hpc; subst hhi; subst hmem
  cases ins <;> first | exact h | simp [isCallOrRet] at hcr

private def PurePrefixRel (baseStk : List VM.SavedFrame) (c cPad : VM.State) : Prop :=
  c.pc = cPad.pc ∧ Frame.BytePrefix c.hi cPad.hi ∧ c.mem = cPad.mem ∧
  c.retCount = cPad.retCount ∧
  ∃ localStk, c.stk = localStk ++ baseStk ∧ BankStackPrefix localStk cPad.stk

private theorem vm_pure_prefix_step {P : Prog} {baseStk : List VM.SavedFrame}
    {c cPad : VM.State} (hrel : PurePrefixRel baseStk c cPad)
    (hsC : VM.SafeStep P c) (hsP : VM.SafeStep P cPad)
    (hnotTopRet : ∀ rb, P.code.uget c.pc hsC.hpc = .ret rb → cPad.stk ≠ []) :
    match VM.stepSafe P c hsC, VM.stepSafe P cPad hsP with
    | .next c', .next cPad' => PurePrefixRel baseStk c' cPad'
    | _, _ => False := by
  rcases c with ⟨pc, hiC, mem, stkC, rc⟩
  rcases cPad with ⟨pcP, hiP, memP, stkP, rcP⟩
  rcases hrel with ⟨hpcEq, hbp, hmemEq, hrcEq, localStk, hstkEq, hstkPre⟩
  dsimp only at hpcEq hbp hmemEq hrcEq hstkEq hstkPre
  subst hpcEq; subst hmemEq; subst hrcEq
  unfold VM.stepSafe
  have hAux : ∀ (ins : Instr) (hEq : P.code.uget pc hsC.hpc = ins),
      match (VM.stepSafeAux P P.fns rfl pc hiC mem ⟨stkC, [], rc, 0⟩ hsC.hmem hsC.hhi
          (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins
          (hEq ▸ hsC.hins)).toStepOut,
        (VM.stepSafeAux P P.fns rfl pc hiP mem ⟨stkP, [], rc, 0⟩ hsP.hmem hsP.hhi
          (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins
          (hEq ▸ hsP.hins)).toStepOut with
      | .next c', .next cPad' => PurePrefixRel baseStk c' cPad'
      | _, _ => False := by
    intro ins hEq
    have hinsC : VM.InstrSafe P ⟨pc, hiC, mem, stkC, rc⟩ ins := hEq ▸ hsC.hins
    have hinsP : VM.InstrSafe P ⟨pc, hiP, mem, stkP, rc⟩ ins := hEq ▸ hsP.hins
    by_cases hcr : isCallOrRet ins = false
    · have h1 : VM.InstrSafe P ⟨pc, hiC, mem, [], 0⟩ ins :=
        instrSafe_nonCallRet_congr ⟨pc, hiC, mem, stkC, rc⟩ ⟨pc, hiC, mem, [], 0⟩ ins hcr
          rfl rfl rfl hinsC
      have h2 : VM.InstrSafe P ⟨pc, hiP, mem, [], 0⟩ ins :=
        instrSafe_nonCallRet_congr ⟨pc, hiP, mem, stkP, rc⟩ ⟨pc, hiP, mem, [], 0⟩ ins hcr
          rfl rfl rfl hinsP
      obtain ⟨pcA, hiA', memA, hA1, hA2⟩ := stepSafeAux_nonCallRet_next pc hiC mem
        ⟨stkC, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hsC.hmem hsC.hhi (fun _ hx => by cases hx)
        (fun _ hx => by cases hx) ins hcr hinsC h1
      obtain ⟨pcB, hiB', memB, hB1, hB2⟩ := stepSafeAux_nonCallRet_next pc hiP mem
        ⟨stkP, [], rc, 0⟩ ⟨[], [], 0, 0⟩ hsP.hmem hsP.hhi (fun _ hx => by cases hx)
        (fun _ hx => by cases hx) ins hcr hinsP h2
      have hpre := stepSafeAux_nonCallRet_prefix pc hiC hiP mem hsC.hmem hsC.hhi hsP.hhi
        hbp ins hcr h1 h2
      rw [hA2, hB2] at hpre
      rw [hA1, hB1]
      dsimp only [VM.LoopOut.toStepOut]
      exact ⟨hpre.1.symm, hpre.2.1, hpre.2.2.symm, rfl, localStk, hstkEq, hstkPre⟩
    · cases ins with
      | call fnIdx argBase retBase =>
        dsimp only [VM.stepSafeAux]
        rw [VM.execCall_nil_toStepOut, VM.execCall_nil_toStepOut]
        refine ⟨rfl, ?_, rfl, rfl, ⟨pc + 1, hiC, retBase, rc⟩ :: localStk,
          by simp [hstkEq], ?_⟩
        · exact hbp.copySlice_pres (Frame.BytePrefix.refl (Frame.initRegs_lt_usize _))
            argBase 0 _ _ _ _ _ _ _ _ _
        · exact .cons rfl hbp rfl rfl hstkPre
      | ret resBase =>
        dsimp only [VM.stepSafeAux, VM.execRet]
        cases hstkPre with
        | nil => exact absurd rfl (hnotTopRet resBase hEq)
        | cons hspc hsbp hsrb hsrc hrest =>
          rename_i sa sb ra rb
          rcases sa with ⟨sapc, sahi, sarb, sarc⟩
          rcases sb with ⟨sbpc, sbhi, sbrb, sbrc⟩
          dsimp only at hspc hsbp hsrb hsrc
          subst hstkEq; subst hsrb
          dsimp only [List.cons_append, VM.LoopOut.toStepOut]
          rw [Frame.copyRetFast_eq, Frame.copyRetFast_eq]
          refine ⟨hspc, ?_, rfl, hsrc, ra, rfl, hrest⟩
          exact hbp.copySlice_pres hsbp resBase sarb _ _ _ _ _ _ _ _ _
      | _ => simp [isCallOrRet] at hcr
  exact hAux (P.code.uget pc hsC.hpc) rfl

private theorem avm_dstep_done_is_ret {P : Prog} {d : Descr} {a : AVM.State}
    {rs : List UInt64} {m : Mem 64} (hst : AVM.dstep P d a = .done rs m) :
    ∃ rb, d = .ret rb := by
  cases d with
  | ret rb => exact ⟨rb, rfl⟩
  | br cond? tgt =>
    cases cond? <;> (dsimp only [AVM.dstep] at hst; repeat (first | split at hst | cases hst))
  | _ =>
    dsimp only [AVM.dstep] at hst
    repeat (first | split at hst | cases hst)

private theorem f64PadFrame_get_eq {hi : ByteArray} {minSz : Nat} {s : Slot}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size)
    (hpadLt : (f64PadFrame hi minSz).size < USize.size)
    (hsP : Frame.SlotOk (f64PadFrame hi minSz) s) :
    Frame.get (f64PadFrame hi minSz) s hsP hpadLt = Frame.get hi s hs hhi := by
  have hbp := f64PadFrame_bytePrefix (b := hi) (minSz := minSz)
    (by rw [← f64PadFrame_size]; exact hpadLt)
  exact Frame.BytePrefix.get_eq hbp hs hsP hhi hpadLt

private theorem frame_copySlice_one_eq {src dst : ByteArray} {rb db rc : Slot}
    (hrc : rc = 1) (hsrc : Frame.SliceOk src rb rc) (hdst : Frame.SliceOk dst db rc)
    (hsrcSz : src.size < USize.size) (hdstSz : dst.size < USize.size) :
    Frame.copySlice src rb dst db rc hsrc hdst hsrcSz hdstSz =
      Frame.set dst db
        (Frame.get src rb
          (by unfold Frame.SlotOk; have := hsrc.2 0 (by rw [hrc]; decide); simpa using this) hsrcSz)
        (by unfold Frame.SlotOk; have := hdst.2 0 (by rw [hrc]; decide); simpa using this)
        hdstSz := by
  subst hrc; exact frame_copySlice_one hsrc hdst hsrcSz hdstSz

private theorem instr_sem_ret_eq {ins : Instr} {rb : Slot} (h : ins.sem = .ret rb) :
    ins = .ret rb := by
  cases ins <;> cases h; rfl

private theorem vm_float64_reach_ret_aux {P : Prog} (hwf : Prog.wf P = true)
    (baseStk : List VM.SavedFrame) :
    ∀ (k : Nat) (a : AVM.State) (c cPad : VM.State) (n : Nat) (v : UInt64),
      StateRel P a cPad → a.mem = f64EmptyMem →
      PurePrefixRel baseStk c cPad →
      VM.SafeHaltsIn P n c →
      AVM.run P k a = .done [v] f64EmptyMem →
      ∃ (m : Nat) (cRet : VM.State) (rb : Slot),
        m ≤ n ∧ VM.SafeHaltsIn P m cRet ∧
        cRet.stk = baseStk ∧ cRet.mem = c.mem ∧ cRet.retCount = 1 ∧
        ∃ (hsRet : VM.SafeStep P cRet),
          P.code.uget cRet.pc hsRet.hpc = .ret rb ∧
          (∀ (hrb : rb.toNat * 8 + 7 < cRet.hi.size), Frame.get cRet.hi rb hrb hsRet.hhi = v) ∧
          (∀ (h1 : VM.SafeHalts P c) (h2 : VM.SafeHalts P cRet),
            VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount h1 =
              VM.runSafeSlow P cRet.pc cRet.hi cRet.mem cRet.stk cRet.retCount h2) := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ h; cases h
  | succ k' ih =>
    intro a c cPad n v hrel hempty hpre hn hrun
    unfold AVM.run at hrun
    cases hst : AVM.step P a with
    | trap => rw [hst] at hrun; cases hrun
    | done rsA mA =>
      rw [hst] at hrun; injection hrun with hrs hmA; subst rsA; subst mA
      obtain ⟨hsP, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hst])
      rw [hst] at hmatch
      have hsC : VM.SafeStep P c := VM.SafeHalts.safeStep ⟨n, hn⟩
      obtain ⟨_, hapc, _, _, harc, ⟨fn, hfn, hfr, hle, hlt, hrcFn⟩, hstkA⟩ := hrel
      have ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf hfn
      obtain ⟨ins, hget, hins_wf⟩ :=
        wfRange_getElem fn.entry.toNat fn.codeLen.toNat a.pc hwfr hle hlt
      have h_ugetP : P.code.uget cPad.pc hsP.hpc = ins := by
        have := Array.getElem?_eq_some_iff.mp hget
        simpa [Array.uget, ← hapc] using this.2
      have h_ugetC : P.code.uget c.pc hsC.hpc = ins := by
        simpa [Array.uget, hpre.1] using h_ugetP
      have hretEx : ∃ rb, ins = .ret rb := by
        unfold AVM.step at hst; rw [hget] at hst; dsimp only at hst
        obtain ⟨rb, hsem⟩ := avm_dstep_done_is_ret hst
        exact ⟨rb, instr_sem_ret_eq hsem⟩
      obtain ⟨rb, rfl⟩ := hretEx
      have hstkNilA : a.stk = [] := by
        unfold AVM.step at hst; rw [hget] at hst
        dsimp only [Instr.sem, AVM.dstep] at hst
        cases h : a.stk with | nil => rfl | cons _ _ => rw [h] at hst; cases hst
      have hstkNilP : cPad.stk = [] := by
        rw [hstkNilA] at hstkA
        cases h : cPad.stk with | nil => rfl | cons _ _ => rw [h] at hstkA; exact False.elim hstkA
      have hstkBase : c.stk = baseStk := by
        rcases hpre.2.2.2.2 with ⟨loc, hloc, hbpStk⟩
        rw [hstkNilP] at hbpStk; cases hbpStk; simpa using hloc
      have haRc1 : a.retCount = 1 := by
        unfold AVM.step at hst; rw [hget] at hst
        dsimp only [Instr.sem, AVM.dstep] at hst
        rw [hstkNilA] at hst; injection hst with hread _
        cases hrcA : a.retCount with
        | zero => rw [hrcA] at hread; simp [AVM.readSlice] at hread
        | succ r =>
          cases r with
          | zero => rfl
          | succ r' => rw [hrcA] at hread; simp [AVM.readSlice] at hread
      have hcRc1 : c.retCount = 1 := by
        apply UInt16.toNat.inj; rw [hpre.2.2.2.1, ← harc, haRc1]; rfl
      have hvEq : AVM.frameGet a.frame rb = v := by
        unfold AVM.step at hst; rw [hget] at hst
        dsimp only [Instr.sem, AVM.dstep] at hst
        rw [hstkNilA, haRc1] at hst; injection hst with hread _
        simpa [AVM.readSlice, AVM.frameGet, List.getD_eq_getElem?_getD] using hread
      have hrbLt : rb.toNat < fn.numSlots.toNat := by
        simp only [Instr.wf, decide_eq_true_eq] at hins_wf; omega
      refine ⟨n, c, rb, Nat.le_refl _, hn, hstkBase, rfl, hcRc1, hsC, h_ugetC, ?_, ?_⟩
      · intro hrb
        have hbpGet := Frame.BytePrefix.get_eq hpre.2.1 hrb (hfr.slotOk hrbLt) hsC.hhi
          hfr.hi_lt_usize
        exact hbpGet.symm.trans ((hfr.get hrbLt (hfr.slotOk hrbLt) hfr.hi_lt_usize).trans hvEq)
      · intro h1 h2; exact vm_runSafeSlow_irrel P c h1 h2
    | next a1 =>
      rw [hst] at hrun
      obtain ⟨hsP, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hst])
      have hmemP := vm_step_pure_mem hrel hempty (by simp [hst]) hsP
      rw [hst] at hmatch
      cases hvmP : VM.stepSafe P cPad hsP with
      | done _ _ => rw [hvmP] at hmatch; exact False.elim hmatch
      | next cPad1 =>
        rw [hvmP] at hmatch hmemP
        have hsC : VM.SafeStep P c := VM.SafeHalts.safeStep ⟨n, hn⟩
        have hnotTop : ∀ rb, P.code.uget c.pc hsC.hpc = .ret rb → cPad.stk ≠ [] := by
          intro rb hret hnil
          have hretP : P.code.uget cPad.pc hsP.hpc = .ret rb := by
            simpa [Array.uget, hpre.1] using hret
          have haux : ∀ (i : Instr) (hi : P.code.uget cPad.pc hsP.hpc = i),
              (VM.stepSafeAux P P.fns rfl cPad.pc cPad.hi cPad.mem
                ⟨cPad.stk, [], cPad.retCount, 0⟩ hsP.hmem hsP.hhi (fun _ hx => by cases hx)
                false (fun h => Bool.noConfusion h) i (hi ▸ hsP.hins)).toStepOut = .next cPad1 := by
            intro i hi; subst hi; exact hvmP
          have hstepR := haux (.ret rb) hretP
          dsimp only [VM.stepSafeAux, VM.execRet] at hstepR
          rcases cPad with ⟨_, _, _, pstk, _⟩
          dsimp only at hnil hstepR; subst hnil; cases hstepR
        have hstepPre := vm_pure_prefix_step hpre hsC hsP hnotTop
        rw [hvmP] at hstepPre
        cases hvmC : VM.stepSafe P c hsC with
        | done _ _ => rw [hvmC] at hstepPre; exact False.elim hstepPre
        | next c1 =>
          rw [hvmC] at hstepPre
          have ha1Mem := avm_step_empty_mem_pres hempty hst
          cases n with
          | zero =>
            cases hn with
            | zero _ hd => obtain ⟨_, _, hdone⟩ := hd; cases hdone.symm.trans hvmC
          | succ n' =>
            cases hn with
            | succ _ hnext =>
              obtain ⟨m, cRet, rb, hmLe, hnRet, hstkRet, hmemRet, hrcRet, hsRet, hretOp, hval,
                hrunRet⟩ := ih a1 c1 cPad1 n' v hmatch ha1Mem hstepPre (hnext c1 hvmC) hrun
              have hc1Mem : c1.mem = c.mem := by rw [hstepPre.2.2.1, hmemP, ← hpre.2.2.1]
              exact ⟨m, cRet, rb, Nat.le_trans hmLe (Nat.le_succ _), hnRet, hstkRet,
                hmemRet.trans hc1Mem, hrcRet, hsRet, hretOp, hval, fun h1 h2 =>
                (vm_runSafeSlow_step P c c1 hsC hvmC h1 ⟨n', hnext c1 hvmC⟩).trans
                  (hrunRet ⟨n', hnext c1 hvmC⟩ h2)⟩

private theorem vm_float64_entry_reach_ret {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {op : Float64Op} {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .float64 op)
    (hhi : hi.size < USize.size) (h16 : 16 ≤ hi.size) (hrcB : bank.retCount = 1)
    {n : Nat} {s0 : VM.State}
    (hn : VM.SafeHaltsIn P n s0)
    (hpsr : PackStateRel P s0 ⟨pcByte >>> 3, hi, mem, bank⟩)
    (hpcB : pcByte = (pcByte >>> 3) * 8) :
    let a := Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hhi
    let b := Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hhi
    ∃ (m : Nat) (cRet : VM.State) (rb : Slot),
      m ≤ n ∧ VM.SafeHaltsIn P m cRet ∧
      cRet.stk = s0.stk ∧ cRet.mem = s0.mem ∧ cRet.retCount = 1 ∧
      ∃ (hsRet : VM.SafeStep P cRet),
        P.code.uget cRet.pc hsRet.hpc = .ret rb ∧
        (∀ (hrb : rb.toNat * 8 + 7 < cRet.hi.size),
          Frame.get cRet.hi rb hrb hsRet.hhi = op.eval a b) ∧
        (∀ (h1 : VM.SafeHalts P s0) (h2 : VM.SafeHalts P cRet),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount h1 =
            VM.runSafeSlow P cRet.pc cRet.hi cRet.mem cRet.stk cRet.retCount h2) := by
  dsimp only
  have hm := (checkPacked_sound hchk).1
  have hs0 : VM.SafeStep P s0 := VM.SafeHalts.safeStep ⟨n, hn⟩
  have hpcEq : pcByte >>> 3 = s0.pc := by
    unfold PackStateRel at hpsr; split at hpsr; exact hpsr.2.1; exact hpsr.1
  have hpcLt : (pcByte >>> 3).toNat < P.code.size := by rw [hpcEq]; exact hs0.hpc
  have hf' : ((pcByte >>> 3) * 8).toNat + 8 ≤ pp.words.size := by rw [← hw, ← hpcB]; exact hf
  have hOp' : @pb0 pp.words ((pcByte >>> 3) * 8) hf' = stdKernelOpcode := by
    subst hw; exact (pb0_off_eq hpcB.symm hf' hf).trans hOp
  obtain ⟨_, _, _, hword⟩ := checkPacked_stdKernel_sound hchk hpcLt hOp'
  have hkSame : (pfn23 pp.words ((pcByte >>> 3) * 8) hf' (checkMeta_words_lt hm)).toNat = kIdx := by
    subst hw; rw [← pfn23_off_eq hpcB hf hf' (checkMeta_words_lt hm)]; exact hkEq
  simp only [hkSame] at hword; rw [hdesc] at hword
  obtain ⟨hwf, hcl, hpcEnt, hcanon⟩ := checkStdKernelWord_float64 hword
  have hclP : P.closed = true := by rw [← progClosed_eq_closed P]; exact hcl
  let a := Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hhi
  let b := Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hhi
  obtain ⟨hfn, hany⟩ := checkFloat64Canon_avm_returns_any hwf hcanon a b f64EmptyMem []
  let fn := P.fns[(pp.stdKernels[kIdx]'hk).fnIdx.toNat]'hfn
  have hfnMem : fn ∈ P.fns.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hfn)
  have hfnProps : fn.retCount = 1 ∧ 0 < fn.codeLen.toNat ∧
      2 ≤ fn.numSlots.toNat ∧ fn.numSlots.toNat ≤ 11 := f64_fn_props hcanon hfn
  have hpcS0 : s0.pc.toNat = fn.entry.toNat := by rw [← hpcEq, hpcEnt]
  have hrcS0 : s0.retCount = 1 := by
    unfold PackStateRel at hpsr; split at hpsr
    · rw [← hpsr.2.2.2.1, hrcB]
    · rw [← hpsr.2.2.2.2.1, hrcB]
  have husz32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hminLt : fn.numSlots.toNat * 8 < USize.size := by have := hfnProps.2.2.2; omega
  have hpad : ∃ (hiPad : ByteArray) (hpadLt : hiPad.size < USize.size)
      (hpadGe : fn.numSlots.toNat * 8 ≤ hiPad.size),
      Frame.BytePrefix s0.hi hiPad ∧
      Frame.get hiPad 0 (by unfold Frame.SlotOk; have := hfnProps.2.2.1; change 7 < _; omega)
        hpadLt = a ∧
      Frame.get hiPad 1 (by unfold Frame.SlotOk; have := hfnProps.2.2.1; change 15 < _; omega)
        hpadLt = b := by
    unfold PackStateRel at hpsr
    split at hpsr
    · have hu : checkFnEntryUnique P (pp.stdKernels[kIdx]'hk).fnIdx.toNat fn.entry.toNat =
          true := by
        cases op with
        | add => obtain ⟨_, _, _, _, _, _, _, hu⟩ := checkF64uAddCanon_sound hcanon; exact hu
        | mul => obtain ⟨_, _, _, _, _, _, _, hu⟩ := checkF64uMulCanon_sound hcanon; exact hu
      rcases hpsr.2 with ⟨_, _, _, _, _, idx, hidx, hgeI, hltI, _, hag⟩
      have hidxEq : idx = (pp.stdKernels[kIdx]'hk).fnIdx.toNat :=
        checkFnEntryUnique_eq hu hidx (by rw [← hpcS0]; exact hgeI) (by rw [← hpcS0]; exact hltI)
      subst idx
      have hoff0 : s0.pc.toNat - fn.entry.toNat = 0 := by omega
      rw [hoff0] at hag
      have hrow0 := f64_live_args_ok hcanon hfn hpsr.1
      have hs0Ge : fn.numSlots.toNat * 8 ≤ s0.hi.size := hag.2.1
      have hs0Lt : s0.hi.size < USize.size := hs0.hhi
      have hGet := hag.2.2.2.2.2
      have h0Lt : (0 : Slot).toNat < fn.numSlots.toNat := by
        have := hfnProps.2.2.1; change 0 < _; omega
      have h1Lt : (1 : Slot).toNat < fn.numSlots.toNat := by
        have := hfnProps.2.2.1; change 1 < _; omega
      refine ⟨s0.hi, hs0Lt, hs0Ge, Frame.BytePrefix.refl hs0Lt, ?_, ?_⟩
      · exact (hGet 0 h0Lt hrow0.1 _ _ hs0Lt hhi).symm
      · exact (hGet 1 h1Lt hrow0.2 _ _ hs0Lt hhi).symm
    · have hbp : Frame.BytePrefix s0.hi hi := hpsr.2.1
      have hszPad : (f64PadFrame hi (fn.numSlots.toNat * 8)).size =
          hi.size + (fn.numSlots.toNat * 8 - hi.size) := f64PadFrame_size ..
      have hpadLt' : (f64PadFrame hi (fn.numSlots.toNat * 8)).size < USize.size := by omega
      have hpadGe' : fn.numSlots.toNat * 8 ≤ (f64PadFrame hi (fn.numSlots.toNat * 8)).size := by
        omega
      have hbpHi : Frame.BytePrefix hi (f64PadFrame hi (fn.numSlots.toNat * 8)) :=
        f64PadFrame_bytePrefix (by omega)
      have hbpS0 : Frame.BytePrefix s0.hi (f64PadFrame hi (fn.numSlots.toNat * 8)) :=
        ⟨Nat.le_trans hbp.1 hbpHi.1, hbpHi.2.1, fun i hiS hiP =>
          (hbp.2.2 i hiS (Nat.lt_of_lt_of_le hiS hbp.1)).trans
            (hbpHi.2.2 i (Nat.lt_of_lt_of_le hiS hbp.1) hiP)⟩
      refine ⟨f64PadFrame hi (fn.numSlots.toNat * 8), hpadLt', hpadGe', hbpS0, ?_, ?_⟩
      · exact f64PadFrame_get_eq (float64_slot_lt2_ok h16 0 (by decide)) hhi hpadLt' _
      · exact f64PadFrame_get_eq (float64_slot_lt2_ok h16 1 (by decide)) hhi hpadLt' _
  obtain ⟨hiPad, hpadLt, hpadGe, hbpPad, hpad0, hpad1⟩ := hpad
  let aFr : List UInt64 := List.ofFn fun i : Fin fn.numSlots.toNat =>
    Frame.get hiPad (UInt16.ofNat i.1) (by
      unfold Frame.SlotOk
      have hi16 : i.1 < 65536 := by omega
      have hto : (UInt16.ofNat i.1).toNat = i.1 := by
        rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt hi16
      rw [hto]; omega) hpadLt
  have haFrLen : aFr.length = fn.numSlots.toNat := by simp [aFr]
  have haFrGet : ∀ (j : Nat) (hj : j < fn.numSlots.toNat),
      aFr.getD j 0 = Frame.get hiPad (UInt16.ofNat j) (by
        unfold Frame.SlotOk
        have hto : (UInt16.ofNat j).toNat = j := by
          rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [hto]; omega) hpadLt := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [haFrLen]; exact hj),
      Option.getD_some]
    simp [aFr]
  have hfrPad : FrameRel fn.numSlots aFr hiPad := by
    refine ⟨haFrLen, hpadGe, hpadLt, fun s hs hok hlt => ?_⟩
    unfold AVM.frameGet
    rw [haFrGet s.toNat hs]
    have hsEq : UInt16.ofNat s.toNat = s := UInt16.ofNat_toNat
    simp only [hsEq]
  have haFr0 : aFr.getD 0 0 = a := by rw [haFrGet 0 (by omega)]; exact hpad0
  have haFr1 : aFr.getD 1 0 = b := by rw [haFrGet 1 (by omega)]; exact hpad1
  obtain ⟨k, _, hkRun⟩ := hany aFr haFrLen haFr0 haFr1
  let cPad0 : VM.State := ⟨s0.pc, hiPad, s0.mem, [], 1⟩
  have hsrPad : StateRel P ⟨fn.entry.toNat, aFr, 1, f64EmptyMem, []⟩ cPad0 :=
    ⟨hclP, hpcS0.symm, hs0.hmem, memRefines_f64Empty s0.mem, rfl,
      ⟨fn, hfnMem, hfrPad, Nat.le_refl _, by dsimp only; omega, by rw [hfnProps.1]; rfl⟩, trivial⟩
  have hpre0 : PurePrefixRel s0.stk s0 cPad0 :=
    ⟨rfl, hbpPad, rfl, hrcS0, [], rfl, .nil⟩
  exact vm_float64_reach_ret_aux hwf s0.stk k _ s0 cPad0 n (op.eval a b) hsrPad rfl hpre0 hn
    (hkRun 0)

/-- Zero-cost `Prop` derivation of `CallBank.execRet`'s top-frame safety precondition `hstk` for
any validated `.float64 op` entry (`subop = 8`, `<= std3`). Eliminates any runtime stack check in
`stepPackLimbStdK`. -/
public theorem float64_hstk {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {op : Float64Op} {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .float64 op)
    (h16 : 16 ≤ hi.size) (hrcB : bank.retCount = 1) :
    match bank.toStack with
    | [] => True
    | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount := by
  have hm := (checkPacked_sound hchk).1
  have hhs := packHaltsByte_bankSafe hm hp
  have hpcB := packHaltsByte_pcByte hm hp
  obtain ⟨pc0, n, hpc0, s0, hn, hpsr⟩ := hp
  have hpc0Eq : pcByte >>> 3 = pc0 := by
    have hpcEq : pc0 = s0.pc := by
      unfold PackStateRel at hpsr; split at hpsr; exact hpsr.2.1; exact hpsr.1
    rw [hpc0, pack_pcByte_shr3 (pc := pc0) hm
      (by rw [hpcEq]; exact (VM.SafeHalts.safeStep ⟨n, hn⟩).hpc)]
  rw [← hpc0Eq] at hpsr
  obtain ⟨_, cRet, rb, _, _, hstkRet, _, hrcRet, hsRet, hretOp, _, _⟩ :=
    vm_float64_entry_reach_ret hchk hw hf hOp hk hkEq hdesc hhs.hhi h16 hrcB hn hpsr hpcB
  have hinsRet : VM.InstrSafe P cRet (.ret rb) := hretOp ▸ hsRet.hins
  have hstkSafe := hinsRet.2
  rw [hstkRet, hrcRet] at hstkSafe
  unfold PackStateRel at hpsr
  split at hpsr
  · rcases hpsr.2 with ⟨_, _, hrcL, _, hstkL, _⟩
    have hrcS : s0.retCount = 1 := by rw [← hrcL, hrcB]
    revert hstkSafe
    generalize hstS : s0.stk = stkS at hstkL; generalize hstB : bank.toStack = stkB at hstkL
    cases hstkL with
    | nil => intro _; trivial
    | cons idx hidx _ _ _ _ hrb _ _ hrbLe hag _ =>
      intro _
      dsimp only
      refine ⟨hag.hiB_lt, ?_, fun i hiLt => ?_⟩
      · have hns : P.fns[idx].numSlots.toNat < 65536 := P.fns[idx].numSlots.toFin.isLt
        rw [hrcS] at hrbLe; rw [← hrb, hrcB]; omega
      · rw [hrcS] at hrbLe; rw [hrcB] at hiLt
        have hgeB : P.fns[idx].numSlots.toNat * 8 ≤ _ := hag.2.2.2.1
        rw [← hrb]; omega
  · have hstkP := hpsr.2.2.2.1
    revert hstkSafe
    generalize hstS : s0.stk = stkS at hstkP; generalize hstB : bank.toStack = stkB at hstkP
    cases hstkP with
    | nil => intro _; trivial
    | cons _ hsbp hsrb _ _ =>
      intro hstkSafe
      dsimp only at hstkSafe ⊢
      refine ⟨hsbp.2.1, ?_, fun i hiLt => ?_⟩
      · rw [← hsrb, hrcB]; exact hstkSafe.2.1
      · rw [hrcB] at hiLt
        rw [← hsrb]
        have := hstkSafe.2.2 i hiLt
        have := hsbp.1; omega

/-- **Unconditional Bit-Exact `PackStepSpec` for `.float64 op` (`f64u_add` / `f64u_mul`,
`subop = 8`, `<= std3`):**
Proves `PackStepSpec P pcByte hi mem bank (bankOutToByte outBank)` for BOTH `dirtyOk = true`
and `dirtyOk = false`, empty and non-empty call stacks, with zero extra preconditions beyond
`PackHaltsByte` and `checkPacked`. -/
public theorem float64_packStepSpec {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {w : ByteArray} (hw : w = pp.words)
    {op : Float64Op} {pcByte : USize} {hi mem : ByteArray} {bank : CallBank}
    (hp : PackHaltsByte P pcByte hi mem bank)
    (hf : pcByte.toNat + 8 ≤ w.size) (hOp : pb0 w hf = stdKernelOpcode)
    {kIdx : Nat} (hk : kIdx < pp.stdKernels.size)
    (hkEq : (pfn23 w pcByte hf (hw ▸ checkMeta_words_lt (checkPacked_sound hchk).1)).toNat = kIdx)
    (hdesc : (pp.stdKernels[kIdx]'hk).desc = .float64 op)
    (h16 : 16 ≤ hi.size) (hrcB : bank.retCount = 1)
    {hstk : match bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase bank.retCount}
    {outBank : BankOut}
    (hbstep : float64BankStep op hi mem bank
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hhi
      (packHaltsByte_bankSafe (checkPacked_sound hchk).1 hp).hbank hstk = some outBank) :
    PackStepSpec P pcByte hi mem bank (bankOutToByte outBank) := by
  have hm := (checkPacked_sound hchk).1
  have hhs := packHaltsByte_bankSafe hm hp
  have hpcB := packHaltsByte_pcByte hm hp
  let a := Frame.get hi 0 (float64_slot_lt2_ok h16 0 (by decide)) hhs.hhi
  let b := Frame.get hi 1 (float64_slot_lt2_ok h16 1 (by decide)) hhs.hhi
  let hi1 := Frame.set hi 0 (op.eval a b) (float64_slot_lt2_ok h16 0 (by decide)) hhs.hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hhi1 : hi1.size < USize.size := hsz1 ▸ hhs.hhi
  have hres1 : Frame.SliceOk hi1 0 bank.retCount := ⟨by rw [hrcB]; decide, fun i hilt => by
    have h1 : (1 : UInt16).toNat = 1 := rfl
    have hi0 : i = 0 := by rw [hrcB, h1] at hilt; omega
    subst hi0; rw [hsz1]; change (0 + 0) * 8 + 7 < hi.size; omega⟩
  unfold float64BankStep at hbstep
  simp only [h16, hrcB, ↓reduceDIte, Option.some.injEq] at hbstep
  intro pc0 n s0 hpc0 hn hpsr
  have hpc0Eq : pcByte >>> 3 = pc0 := by
    have hpcEq : pc0 = s0.pc := by
      unfold PackStateRel at hpsr; split at hpsr; exact hpsr.2.1; exact hpsr.1
    rw [hpc0, pack_pcByte_shr3 (pc := pc0) hm
      (by rw [hpcEq]; exact (VM.SafeHalts.safeStep ⟨n, hn⟩).hpc)]
  rw [← hpc0Eq] at hpsr
  obtain ⟨m, cRet, rb, hmLe, hnRet, hstkRet, hmemRet, hrcRet, hsRet, hretOp, hval, hrunRet⟩ :=
    vm_float64_entry_reach_ret hchk hw hf hOp hk hkEq hdesc hhs.hhi h16 hrcB hn hpsr hpcB
  have hstepRet : VM.stepSafe P cRet hsRet =
      (VM.execRet cRet.hi cRet.mem ⟨cRet.stk, [], cRet.retCount, 0⟩ rb hsRet.hhi
        (fun _ hx => by cases hx) (hretOp ▸ hsRet.hins).1 (hretOp ▸ hsRet.hins).2).toStepOut := by
    unfold VM.stepSafe
    have haux : ∀ (i : Instr) (hi : P.code.uget cRet.pc hsRet.hpc = i),
        (VM.stepSafeAux P P.fns rfl cRet.pc cRet.hi cRet.mem ⟨cRet.stk, [], cRet.retCount, 0⟩
          hsRet.hmem hsRet.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
          (P.code.uget cRet.pc hsRet.hpc) hsRet.hins).toStepOut =
        (VM.stepSafeAux P P.fns rfl cRet.pc cRet.hi cRet.mem ⟨cRet.stk, [], cRet.retCount, 0⟩
          hsRet.hmem hsRet.hhi (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h)
          i (hi ▸ hsRet.hins)).toStepOut := by intro i hi; subst hi; rfl
    rw [haux (.ret rb) hretOp]; rfl
  have hstkNilIff : bank.toStack = [] ↔ s0.stk = [] := by
    unfold PackStateRel at hpsr; split at hpsr
    · rcases hpsr.2 with ⟨_, _, _, _, hstkL, _⟩
      cases h1 : s0.stk <;> cases h2 : bank.toStack <;> rw [h1, h2] at hstkL <;>
        first | (simp; done) | (exfalso; cases hstkL)
    · have hstkP := hpsr.2.2.2.1
      cases h1 : s0.stk <;> cases h2 : bank.toStack <;> rw [h1, h2] at hstkP <;>
        first | (simp; done) | (exfalso; cases hstkP)
  cases hbstk : bank.toStack with
  | nil =>
    have hs0Nil : s0.stk = [] := hstkNilIff.mp hbstk
    have hexRet := CallBank.execRet_nil hi1 mem bank 0 hhi1 hhs.hbank hres1 hstk hbstk
    rw [hexRet] at hbstep; subst outBank
    dsimp only [bankOutToByte]
    have hread1 : Frame.readSlice hi1 0 bank.retCount hres1 hhi1 = [op.eval a b] := by
      have hr := readSlice1_eq h16 hhs.hhi (op.eval a b)
      simpa [hrcB] using hr
    have hmemEq : mem = s0.mem := by
      unfold PackStateRel at hpsr; split at hpsr; exact hpsr.2.2.1; exact hpsr.2.2.1
    refine ⟨?_, rfl⟩
    rw [hrunRet ⟨n, hn⟩ ⟨m, hnRet⟩]
    have hretDone : VM.stepSafe P ⟨cRet.pc, cRet.hi, cRet.mem, cRet.stk, cRet.retCount⟩
        (VM.SafeHalts.safeStep ⟨m, hnRet⟩) =
        .done [op.eval a b] s0.mem := by
      have hstep' : VM.stepSafe P cRet hsRet =
          .done (Frame.readSlice cRet.hi rb cRet.retCount (hretOp ▸ hsRet.hins).1 hsRet.hhi)
            cRet.mem := by
        have hstkNilC : cRet.stk = [] := hstkRet.trans hs0Nil
        rw [hstepRet]; unfold VM.execRet
        rcases cRet with ⟨_, _, _, cstk, _⟩
        dsimp only at hstkNilC ⊢; subst hstkNilC; rfl
      have hreadC : Frame.readSlice cRet.hi rb cRet.retCount (hretOp ▸ hsRet.hins).1 hsRet.hhi =
          [op.eval a b] := by
        have hrbOk : rb.toNat * 8 + 7 < cRet.hi.size := by
          have := (hretOp ▸ hsRet.hins).1.2 0 (by rw [hrcRet]; decide); simpa using this
        unfold Frame.readSlice
        conv => lhs; unfold Frame.readSliceAux
        simp only [hrcRet, show ((1 : UInt16) == 0) = false by decide, Bool.false_eq_true,
          ↓reduceDIte]
        conv => lhs; arg 2; unfold Frame.readSliceAux
        simp only [show (((1 : UInt16) - 1) == 0) = true by decide, ↓reduceDIte,
          show rb + 0 = rb by simp]
        exact congrArg (· :: []) (hval hrbOk)
      rw [hreadC, hmemRet] at hstep'; exact hstep'
    have hrunSlow : ∀ (s : VM.State) (h : VM.SafeHalts P s) (rs : List UInt64) (mem' : ByteArray),
        VM.stepSafe P s h.safeStep = .done rs mem' →
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount h = (rs, mem') := by
      intro ⟨spc, shi, smem, sstk, src⟩ h rs mem' hst
      conv => lhs; unfold VM.runSafeSlow
      split
      · next rs1 mem1 heq => cases heq.symm.trans hst; rfl
      · next _ _ _ _ _ heq => cases heq.symm.trans hst
    rw [hrunSlow cRet ⟨m, hnRet⟩ [op.eval a b] s0.mem hretDone]; exact Prod.ext hread1 hmemEq
  | cons svB restB =>
    obtain ⟨bank', hexRet, hok', hdir', hrc', hts'⟩ :=
      CallBank.execRet_cons hi1 mem bank 0 hhi1 hhs.hbank hres1 hstk hbstk
    rw [hexRet] at hbstep; subst outBank
    dsimp only [bankOutToByte]
    rcases s0 with ⟨s0_pc, s0_hi, s0_mem, s0_stk, s0_rc⟩
    revert hn hpsr hstkRet hrunRet hstkNilIff
    cases s0_stk with
    | nil => intro _ _ _ _ hstkNilIff; exact absurd (hstkNilIff.mpr rfl) (by rw [hbstk]; simp)
    | cons svC restC =>
      intro hn hpsr hstkRet hrunRet _
      have hs0Stk : (svC :: restC : List VM.SavedFrame) = svC :: restC := rfl
      have hretNext : ∃ s1 : VM.State,
          VM.stepSafe P cRet hsRet = .next s1 ∧
          s1.pc = svC.pc ∧ s1.mem = s0_mem ∧ s1.stk = restC ∧ s1.retCount = svC.retCount ∧
          ∃ (hsC : svC.hi.size < USize.size) (hrbC : Frame.SlotOk svC.hi svC.retBase),
            s1.hi = Frame.set svC.hi svC.retBase (op.eval a b) hrbC hsC := by
        have hstkC' : cRet.stk = svC :: restC := hstkRet.trans hs0Stk
        have hsvOk : svC.hi.size < USize.size ∧ Frame.SliceOk svC.hi svC.retBase cRet.retCount := by
          have := (hretOp ▸ hsRet.hins).2; rw [hstkC'] at this; exact this
        have hrbC : Frame.SlotOk svC.hi svC.retBase := by
          unfold Frame.SlotOk; have := hsvOk.2.2 0 (by rw [hrcRet]; decide); simpa using this
        have hrbSrc : rb.toNat * 8 + 7 < cRet.hi.size := by
          have := (hretOp ▸ hsRet.hins).1.2 0 (by rw [hrcRet]; decide); simpa using this
        refine ⟨⟨svC.pc, Frame.set svC.hi svC.retBase (op.eval a b) hrbC hsvOk.1,
          s0_mem, restC, svC.retCount⟩, ?_, rfl, rfl, rfl, rfl, hsvOk.1, hrbC, rfl⟩
        rw [hstepRet]
        have hcons : ∀ (stk : List VM.SavedFrame)
            (ht : match stk with
              | [] => True
              | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase cRet.retCount)
            (hs : stk = svC :: restC),
            (VM.execRet cRet.hi cRet.mem ⟨stk, [], cRet.retCount, 0⟩ rb hsRet.hhi
              (fun _ hx => by cases hx) (hretOp ▸ hsRet.hins).1 ht).toStepOut =
            .next ⟨svC.pc,
              Frame.copyRetFast cRet.hi rb svC.hi svC.retBase cRet.retCount
                (hretOp ▸ hsRet.hins).1 hsvOk.2 hsRet.hhi hsvOk.1,
              cRet.mem, restC, svC.retCount⟩ := by
          intro stk ht hs; subst hs; rfl
        rw [hcons cRet.stk (hretOp ▸ hsRet.hins).2 hstkC', Frame.copyRetFast_eq, hmemRet]
        congr 2
        rw [frame_copySlice_one_eq hrcRet _ _ hsRet.hhi hsvOk.1, hval hrbSrc]
      obtain ⟨s1, hvmStep, hs1pc, hs1mem, hs1stk, hs1rc, hsC, hrbC, hs1hi⟩ := hretNext
      have hm1 : ∃ m', m' < m ∧ VM.SafeHaltsIn P m' s1 := by
        cases hnRet with
        | zero _ hd => obtain ⟨_, _, hdone⟩ := hd; cases hdone.symm.trans hvmStep
        | succ _ hnext => exact ⟨_, Nat.lt_succ_self _, hnext s1 hvmStep⟩
      obtain ⟨m', hm'Lt, hn1⟩ := hm1
      have hsB_lt : svB.hi.size < USize.size := by rw [hbstk] at hstk; exact hstk.1
      have hrbB : Frame.SlotOk svB.hi svB.retBase := by
        unfold Frame.SlotOk; rw [hbstk] at hstk
        have := hstk.2.2 0 (by rw [hrcB]; decide); simpa using this
      have hhiB_eq : Frame.copySlice hi1 0 svB.hi svB.retBase bank.retCount hres1
          (by rw [hbstk] at hstk; exact hstk.2) hhi1 hsB_lt =
          Frame.set svB.hi svB.retBase (op.eval a b) hrbB hsB_lt := by
        rw [frame_copySlice_one_eq hrcB _ _ hhi1 hsB_lt,
          Frame.get_set_same hi 0 (op.eval a b) _ hhs.hhi]
      have hrel1 : PackStateRel P s1
          ⟨svB.pc,
            Frame.copySlice hi1 0 svB.hi svB.retBase bank.retCount hres1
              (by rw [hbstk] at hstk; exact hstk.2) hhi1 hsB_lt,
            mem, bank'⟩ := by
        rw [hhiB_eq]
        unfold PackStateRel at hpsr ⊢
        by_cases hdir : bank.dirtyOk = true
        · have hdir1 : bank'.dirtyOk = true := hdir'.trans hdir
          simp only [hdir, hdir1, ↓reduceIte] at hpsr ⊢
          refine ⟨hpsr.1, ?_⟩
          rcases hpsr.2 with ⟨_, hmemL, hrcL, _, hstkL, _⟩
          dsimp only at hmemL hrcL hstkL
          rw [hs0Stk, hbstk] at hstkL
          cases hstkL with
          | cons idx hidx k hk1 hpcL hpcEqL hrbL hrcSvL hfnRcL hrbLeL hagL hpostL hrestL =>
            have hrcS0 : s0_rc = 1 := by rw [← hrcL, hrcB]
            rw [hrcS0] at hrbLeL hpostL
            have hoffK1 : s1.pc.toNat - P.fns[idx].entry.toNat = k + 1 := by
              rw [hs1pc, hpcEqL]; omega
            refine ⟨by rw [hs1pc, hpcL], by rw [hs1mem, hmemL], by rw [hs1rc, hrc', hrcSvL],
              hok', by rw [hs1stk, hs1rc, hfnRcL, hts']; exact hrestL,
              idx, hidx, by rw [hs1pc, hpcEqL]; omega, by rw [hs1pc, hpcEqL]; omega,
              by rw [hs1rc, hfnRcL], ?_⟩
            rw [hoffK1]
            have hszA : s1.hi.size = svC.hi.size := by rw [hs1hi, Frame.set_size]
            have hszB : (Frame.set svB.hi svB.retBase (op.eval a b) hrbB hsB_lt).size =
                svB.hi.size := Frame.set_size ..
            have hgetCon : ∀ {a1 a2 : ByteArray} (he : a1 = a2) (s : Slot)
                (h1 : Frame.SlotOk a1 s) (hsz1 : a1.size < USize.size),
                Frame.get a1 s h1 hsz1 = Frame.get a2 s (he ▸ h1) (he ▸ hsz1) := by
              intro a1 a2 he _ _ _; subst he; rfl
            have hgetSlotEq : ∀ {r1 r2 : Slot} (hr : r1 = r2) (hi' : ByteArray)
                (h1 : Frame.SlotOk hi' r1) (hsz' : hi'.size < USize.size),
                Frame.get hi' r1 h1 hsz' = Frame.get hi' r2 (hr ▸ h1) hsz' := by
              intro r1 r2 hr _ _ _; subst hr; rfl
            refine ⟨hpsr.1.row_sz hidx hk1, by rw [hszA]; exact hagL.2.1,
              by rw [hszA]; exact hagL.2.2.1, by rw [hszB]; exact hagL.2.2.2.1,
              by rw [hszB]; exact hagL.2.2.2.2.1, fun s hsLt hlive hokA hokB hltA hltB => ?_⟩
            by_cases hsd : s = svC.retBase
            · have hA : Frame.get s1.hi s hokA hltA = op.eval a b := by
                rw [hgetCon hs1hi s hokA hltA, hgetSlotEq hsd _ _ _, Frame.get_set_same]
              have hB : Frame.get (Frame.set svB.hi svB.retBase (op.eval a b) hrbB hsB_lt) s
                  hokB hltB = op.eval a b := by
                rw [hgetSlotEq (hsd.trans hrbL) _ _ _, Frame.get_set_same]
              exact hB.trans hA.symm
            · have hneB : s ≠ svB.retBase := by rw [← hrbL]; exact hsd
              have hliveK : (fnLiveRow P idx k).getD s.toNat false = true :=
                hpostL s.toNat hsLt hlive (fun h => hsd (UInt16.toNat.inj (by
                  have h1 : (1 : UInt16).toNat = 1 := rfl; omega)))
              have hokAC : Frame.SlotOk svC.hi s := by
                unfold Frame.SlotOk at hokA ⊢; rw [← hszA]; exact hokA
              have hokBB : Frame.SlotOk svB.hi s := by
                unfold Frame.SlotOk at hokB ⊢; rw [← hszB]; exact hokB
              have hA : Frame.get s1.hi s hokA hltA = Frame.get svC.hi s hokAC hsC := by
                rw [hgetCon hs1hi s hokA hltA]
                exact Frame.get_set_other svC.hi svC.retBase s (op.eval a b) (Ne.symm hsd)
                  hrbC hokAC hsC
              have hB : Frame.get (Frame.set svB.hi svB.retBase (op.eval a b) hrbB hsB_lt) s
                  hokB hltB = Frame.get svB.hi s hokBB hsB_lt :=
                Frame.get_set_other svB.hi svB.retBase s (op.eval a b) (Ne.symm hneB)
                  hrbB hokBB hsB_lt
              rw [hA, hB]
              exact hagL.2.2.2.2.2 s hsLt hliveK hokAC hokBB hsC hsB_lt
        · have hdir1 : ¬ bank'.dirtyOk = true := fun h => hdir (hdir'.symm.trans h)
          simp only [hdir, hdir1] at hpsr ⊢
          rcases hpsr with ⟨_, _, hmemP, hstkP, _, _, hdirP⟩
          dsimp only at hmemP hstkP
          rw [hs0Stk, hbstk] at hstkP
          cases hstkP with
          | cons hpcP hsbpP hsrbP hrcSvP hrestP =>
            refine ⟨by rw [hs1pc, hpcP], ?_, by rw [hs1mem, hmemP],
              by rw [hs1stk, hts']; exact hrestP, by rw [hs1rc, hrc', hrcSvP], hok',
              hdir'.trans hdirP⟩
            rw [hs1hi]
            have hsetEq : ∀ {r1 r2 : Slot} (hr : r1 = r2) (h1 : Frame.SlotOk svC.hi r1),
                Frame.set svC.hi r1 (op.eval a b) h1 hsC =
                Frame.set svC.hi r2 (op.eval a b) (hr ▸ h1) hsC := fun hr _ => by subst hr; rfl
            rw [hsetEq hsrbP hrbC]
            exact hsbpP.set_pres (op.eval a b) (hsrbP ▸ hrbC) hrbB hsC hsB_lt
      refine ⟨svB.pc, m', s1, hn1, pack_pc_shl3_u svB.pc, Nat.lt_of_lt_of_le hm'Lt hmLe, hrel1,
        rfl, ?_⟩
      exact ((hrunRet ⟨n, hn⟩ ⟨m, hnRet⟩).trans
        (vm_runSafeSlow_step P cRet s1 hsRet hvmStep ⟨m, hnRet⟩ ⟨m', hn1⟩)).symm

end LeanQbe.T.FastInterp
