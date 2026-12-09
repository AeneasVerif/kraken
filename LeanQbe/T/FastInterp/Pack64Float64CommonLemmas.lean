/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64Float64

/-!
# Shared `Float64` Canonical Template Proof Helpers (`Pack64Float64CommonLemmas`)

Backend-independent `AvmReaches` / `AvmReturns` combinators, pure `UInt64` stepping lemmas,
well-formedness bounds (`prog_wf_code_lt32`, `prog_wf_fn_end_lt32`), and shared `f64u_msb64`
symbolic exactness (`f64uMsb64_avm_exact`) extracted out of `Pack64Float64LegacyLemmas` so
`Pack64Float64RB64Lemmas` has zero dependency on legacy Float64 template proofs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Pure `UInt64` & `AVM.run` Stepping Lemmas -/

public theorem f64_and_m64 (x : UInt64) : x &&& 0xffffffffffffffff = x :=
  UInt64.toNat.inj (by
    rw [UInt64.toNat_and]; change x.toNat &&& (2 ^ 64 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt])

public theorem evalCmp_0 (a b : UInt64) :
    evalCmp 0 0 a b = if (a == b) then 1 else 0 := rfl

public theorem evalCmp_1 (a b : UInt64) :
    evalCmp 1 0 a b = if (a != b) then 1 else 0 := rfl

public theorem evalCmp_2 (a b : UInt64) :
    evalCmp 2 0 a b = if (a < b) then 1 else 0 := by
  change (if decide (a < b) = true then 1 else 0) = _
  simp only [decide_eq_true_eq]

public theorem evalCmp_5 (a b : UInt64) :
    evalCmp 5 0 a b = if (b ≤ a) then 1 else 0 := by
  change (if decide (b ≤ a) = true then 1 else 0) = _
  simp only [decide_eq_true_eq]

public theorem ite01_bne0 (p : Bool) : ((if p then (1 : UInt64) else 0) != 0) = p := by
  cases p <;> decide

public theorem ite01_eq0 (p : Bool) : ((if p then (1 : UInt64) else 0) == 0) = !p := by
  cases p <;> decide

public theorem ite_prop01_bne0 (P : Prop) [Decidable P] :
    ((if P then (1 : UInt64) else 0) != 0) = decide P := by
  by_cases h : P <;> simp [h] <;> decide

public theorem ite_prop01_eq0 (P : Prop) [Decidable P] :
    ((if P then (1 : UInt64) else 0) == 0) = !(decide P) := by
  by_cases h : P <;> simp [h] <;> decide

public theorem f64_shl_mod64 (a b : UInt64) : a <<< (b % (64 : UInt8).toUInt64) = a <<< b := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_mod]
  have h64 : ((64 : UInt8).toUInt64).toNat = 64 := by decide
  rw [h64]; simp

public theorem f64_shr_mod64 (a b : UInt64) : a >>> (b % (64 : UInt8).toUInt64) = a >>> b := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, UInt64.toNat_mod]
  have h64 : ((64 : UInt8).toUInt64).toNat = 64 := by decide
  rw [h64]; simp

public theorem u32_add_toNat_lt {e t : UInt32} (h : e.toNat + t.toNat < 2 ^ 32) :
    (e + t).toNat = e.toNat + t.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

private theorem prog_wf_code_lt32 {P : Prog} (hwf : Prog.wf P = true) :
    P.code.size < 2 ^ 32 := by
  unfold Prog.wf at hwf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.2

public theorem prog_wf_fn_end_lt32 {P : Prog} {idx : Nat} (hwf : Prog.wf P = true)
    (hidx : idx < P.fns.size) :
    (P.fns[idx]'hidx).entry.toNat + (P.fns[idx]'hidx).codeLen.toNat < 2 ^ 32 := by
  have hlt := prog_wf_code_lt32 hwf
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
  have h := hwf.2 idx hidx
  simp only [decide_eq_true_eq] at h
  have := h.1.1.2
  omega

public inductive AvmReaches (P : Prog) : AVM.State → AVM.State → Prop where
  | one {s s' : AVM.State} : AVM.step P s = .next s' → AvmReaches P s s'
  | trans {s0 s1 s2 : AVM.State} : AvmReaches P s0 s1 → AvmReaches P s1 s2 → AvmReaches P s0 s2

public theorem AvmReaches.toRun {P : Prog} {s s' : AVM.State} (h : AvmReaches P s s') :
    ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) s = AVM.run P r s' := by
  induction h with
  | one hs => exact ⟨1, by omega, fun r => by rw [Nat.add_comm]; dsimp only [AVM.run]; rw [hs]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨k1, hk1, hr1⟩ := ih1
    obtain ⟨k2, hk2, hr2⟩ := ih2
    exact ⟨k1 + k2, by omega, fun r => by rw [Nat.add_assoc, hr1, hr2]⟩

@[expose] public def AvmReturns (P : Prog) (s : AVM.State) (v : UInt64) (m : Mem 64) : Prop :=
  match s.stk with
  | [] => ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) s = .done [v] m
  | sv :: rest =>
    AvmReaches P s ⟨sv.pc, AVM.writeSlice sv.frame sv.retBase.toNat [v], sv.retCount, m, rest⟩

public theorem AvmReaches.toReturns {P : Prog} {s0 s1 : AVM.State} {v : UInt64} {m : Mem 64}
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

public theorem avm_reaches_one {P : Prog} {s s' : AVM.State}
    (h : AVM.step P s = .next s') : AvmReaches P s s' :=
  .one h

public theorem avm_returns_step {P : Prog} {s0 s1 : AVM.State} {v : UInt64} {m : Mem 64}
    (hstep : AVM.step P s0 = .next s1) (hstk : s0.stk = s1.stk)
    (hrest : AvmReturns P s1 v m) : AvmReturns P s0 v m :=
  (avm_reaches_one hstep).toReturns hstk hrest

private theorem avm_dstep_call (P : Prog) (c : UInt32) (ab rb : Slot)
    (pc : Nat) (f : List UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AVM.dstep P (Instr.call c ab rb).sem ⟨pc, f, 1, m, stk⟩ =
      match P.fns[c.toNat]? with
      | none => .trap
      | some callee =>
        .next ⟨callee.entry.toNat,
          AVM.initFrame callee.numSlots.toNat (AVM.readSlice f ab.toNat callee.arity.toNat),
          callee.retCount.toNat, m, ⟨pc + 1, f, 1, rb⟩ :: stk⟩ := rfl

public theorem avm_dstep_const (P : Prog) (d : Slot) (imm : UInt64)
    (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AVM.dstep P (.const d imm) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨pc + 1, f.set d.toNat imm, rc, m, stk⟩ := rfl

public theorem avm_dstep_un (P : Prog) (op : UInt64 → UInt64) (d a : Slot)
    (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AVM.dstep P (.un op d a) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨pc + 1, f.set d.toNat (op (f.getD a.toNat 0)), rc, m, stk⟩ := rfl

public theorem avm_dstep_bin (P : Prog) (op : UInt64 → UInt64 → UInt64) (d a b : Slot)
    (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AVM.dstep P (.bin op d a b) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨pc + 1, f.set d.toNat (op (f.getD a.toNat 0) (f.getD b.toNat 0)), rc, m, stk⟩ :=
  rfl

public theorem avm_dstep_binI (P : Prog) (op : UInt64 → UInt64 → UInt64) (d a : Slot)
    (imm : UInt64) (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64)
    (stk : List AVM.SavedFrame) :
    AVM.dstep P (.binI op d a imm) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨pc + 1, f.set d.toNat (op (f.getD a.toNat 0) imm), rc, m, stk⟩ := rfl

public theorem avm_dstep_tern (P : Prog) (op : UInt64 → UInt64 → UInt64 → UInt64)
    (d c a b : Slot) (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64)
    (stk : List AVM.SavedFrame) :
    AVM.dstep P (.tern op d c a b) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨pc + 1, f.set d.toNat
        (op (f.getD c.toNat 0) (f.getD a.toNat 0) (f.getD b.toNat 0)), rc, m, stk⟩ := rfl

public theorem avm_dstep_br_none (P : Prog) (tgt : UInt32)
    (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AVM.dstep P (.br none tgt) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨tgt.toNat, f, rc, m, stk⟩ := rfl

public theorem avm_dstep_br_some (P : Prog) (c : Slot) (tgt : UInt32)
    (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AVM.dstep P (.br (some c) tgt) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨if f.getD c.toNat 0 != 0 then tgt.toNat else pc + 1, f, rc, m, stk⟩ := rfl

public theorem avm_dstep_brc (P : Prog) (p : UInt64 → UInt64 → Bool) (a b : Slot)
    (tgt : UInt32) (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64)
    (stk : List AVM.SavedFrame) :
    AVM.dstep P (.brc p a b tgt) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨if p (f.getD a.toNat 0) (f.getD b.toNat 0) then tgt.toNat else pc + 1,
        f, rc, m, stk⟩ := rfl

public theorem avm_dstep_brcI (P : Prog) (p : UInt64 → UInt64 → Bool) (a : Slot)
    (imm : UInt64) (tgt : UInt32) (pc : Nat) (f : List UInt64) (rc : Nat) (m : Mem 64)
    (stk : List AVM.SavedFrame) :
    AVM.dstep P (.brcI p a imm tgt) ⟨pc, f, rc, m, stk⟩ =
      .next ⟨if p (f.getD a.toNat 0) imm then tgt.toNat else pc + 1, f, rc, m, stk⟩ := rfl

public theorem avm_returns_ret {P : Prog} {pc : Nat} {f : List UInt64} {m : Mem 64}
    {stk : List AVM.SavedFrame} {rb : Slot} {v : UInt64}
    (hget : P.code[pc]? = some (.ret rb)) (hv : AVM.frameGet f rb = v) :
    AvmReturns P ⟨pc, f, 1, m, stk⟩ v m := by
  subst hv
  unfold AvmReturns
  cases stk with
  | nil =>
    refine ⟨1, by omega, fun r => ?_⟩
    rw [Nat.add_comm]; dsimp only [AVM.run]; unfold AVM.step; rw [hget]
    rfl
  | cons sv rest =>
    refine .one ?_
    unfold AVM.step; rw [hget]
    rfl

public theorem avm_returns_call {P : Prog} {pc : Nat} {f : List UInt64} {m : Mem 64}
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
    unfold AVM.step; rw [hget]; dsimp only; rw [avm_dstep_call, hfn]
  exact (h1.trans hcall).toReturns rfl hcont

public theorem avm_returns_at {P : Prog} {e : UInt32} {fnMap : Array UInt32} {seg : Array Instr}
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

public theorem avm_ret_at {P : Prog} {e : UInt32} {fnMap : Array UInt32} {seg : Array Instr}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) {rb : Slot}
    (hins : seg[i]'hi = .ret rb)
    {f : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {v : UInt64}
    (hv : f.getD rb.toNat 0 = v) :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ v m :=
  avm_returns_ret (by rw [hseg i hi, hins]; rfl) hv

public theorem u16_0 : (0 : Slot).toNat = 0 := rfl
public theorem u16_1 : (1 : Slot).toNat = 1 := rfl
public theorem u16_2 : (2 : Slot).toNat = 2 := rfl
public theorem u16_3 : (3 : Slot).toNat = 3 := rfl
public theorem u16_4 : (4 : Slot).toNat = 4 := rfl
public theorem u16_5 : (5 : Slot).toNat = 5 := rfl
public theorem u16_6 : (6 : Slot).toNat = 6 := rfl
public theorem u16_7 : (7 : Slot).toNat = 7 := rfl
public theorem u16_8 : (8 : Slot).toNat = 8 := rfl
public theorem u16_9 : (9 : Slot).toNat = 9 := rfl
public theorem u16_10 : (10 : Slot).toNat = 10 := rfl

public theorem u8_1 : (1 : UInt8).toUInt64 = 1 := rfl
public theorem u8_2 : (2 : UInt8).toUInt64 = 2 := rfl
public theorem u8_3 : (3 : UInt8).toUInt64 = 3 := rfl
public theorem u8_4 : (4 : UInt8).toUInt64 = 4 := rfl
public theorem u8_8 : (8 : UInt8).toUInt64 = 8 := rfl
public theorem u8_16 : (16 : UInt8).toUInt64 = 16 := rfl
public theorem u8_23 : (23 : UInt8).toUInt64 = 23 := rfl
public theorem u8_26 : (26 : UInt8).toUInt64 = 26 := rfl
public theorem u8_32 : (32 : UInt8).toUInt64 = 32 := rfl
public theorem u8_52 : (52 : UInt8).toUInt64 = 52 := rfl

public theorem array_getElem_mk {α : Type} (l : List α) (i : Nat) (h : i < (Array.mk l).size) :
    (Array.mk l)[i]'h = l[i]'h := rfl

public theorem u64_1_ne_0 : ((1 : UInt64) != 0) = true := rfl
public theorem u64_0_ne_0 : ((0 : UInt64) != 0) = false := rfl
public theorem u64_1_eq_0 : ((1 : UInt64) == 0) = false := rfl
public theorem u64_0_eq_0 : ((0 : UInt64) == 0) = true := rfl
public theorem bne_of_beq_true {a b : UInt64} (h : (a == b) = true) : (a != b) = false := by
  simp [bne, h]
public theorem bne_of_beq_false {a b : UInt64} (h : (a == b) = false) : (a != b) = true := by
  simp [bne, h]

public theorem u32_add_ofNat (e : UInt32) (n : Nat) (h : e.toNat + n < 2 ^ 32) :
    (e + OfNat.ofNat n).toNat = e.toNat + n := by
  have hn : (OfNat.ofNat n : UInt32).toNat = n := by
    change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt32.toNat_add, hn, Nat.mod_eq_of_lt h]

/-! ## 2. Shared Exact Symbolic Verification of `f64u_msb64` -/

public theorem f64uMsb64Canon_size : f64uMsb64Canon.size = 30 := rfl
public theorem f64uRoundPackCanon_size (msbSlot : UInt32) :
    (f64uRoundPackCanon msbSlot).size = 66 := rfl
public theorem f64uAddSlowCanon_size : f64uAddSlowCanon.size = 44 := rfl
public theorem f64uAddCanon0_size : f64uAddCanon0.size = 56 := rfl
public theorem f64uMulCanon0_size : f64uMulCanon0.size = 115 := rfl
public theorem f64uMsb64CanonRB64_size : f64uMsb64CanonRB64.size = 30 := rfl
public theorem f64uRoundPackCanonRB64_size (msbSlot : UInt32) :
    (f64uRoundPackCanonRB64 msbSlot).size = 65 := rfl
public theorem f64uAddSlowCanonRB64_size : f64uAddSlowCanonRB64.size = 43 := rfl
public theorem f64uAddCanon0RB64_size : f64uAddCanon0RB64.size = 53 := rfl
public theorem f64uMulCanon0RB64_size : f64uMulCanon0RB64.size = 111 := rfl

public section

syntax "f64_lt_size" : tactic
macro_rules
  | `(tactic| f64_lt_size) =>
    `(tactic| (
      try simp only [f64uMsb64Canon_size, f64uRoundPackCanon_size, f64uAddSlowCanon_size,
        f64uAddCanon0_size, f64uMulCanon0_size, f64uMsb64CanonRB64_size,
        f64uRoundPackCanonRB64_size, f64uAddSlowCanonRB64_size, f64uAddCanon0RB64_size,
        f64uMulCanon0RB64_size]
      decide))

syntax "f64_step1 " ident num : tactic
macro_rules
  | `(tactic| f64_step1 $hseg $i) =>
    `(tactic| (
      apply avm_returns_at $hseg $i (by f64_lt_size)
      { (conv => lhs; arg 2; whnf)
        (conv =>
          lhs
          first
            | rw [avm_dstep_const]
            | rw [avm_dstep_un]
            | rw [avm_dstep_bin]
            | rw [avm_dstep_binI]
            | rw [avm_dstep_tern]
          simp only [u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9, u16_10,
            u8_1, u8_2, u8_3, u8_4, u8_8, u8_16, u8_23, u8_26, u8_32, u8_52, evalCmp_0, evalCmp_1,
            evalCmp_2, evalCmp_5, ite_prop01_bne0, ite_prop01_eq0, ite01_bne0, ite01_eq0,
            decide_eq_true_eq, f64_and_m64, f64_shl_mod64, f64_shr_mod64, List.getD_cons_zero,
            List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ, Nat.add_assoc,
            Nat.reduceAdd])
        try rfl }))

syntax "f64_step " ident num+ : tactic
macro_rules
  | `(tactic| f64_step $hseg $is:num*) => do
    let tacs ← is.mapM fun i => `(tactic| f64_step1 $hseg $i)
    `(tactic| ($[$tacs];*))

syntax "f64_br " ident num ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| f64_br $hseg $i $hb [ $hs,* ]) =>
    `(tactic| (
      apply avm_returns_at $hseg $i (by f64_lt_size)
      { (conv => lhs; arg 2; whnf)
        (conv =>
          lhs
          first
            | rw [avm_dstep_br_none]
            | rw [avm_dstep_br_some]
            | rw [avm_dstep_brc]
            | rw [avm_dstep_brcI]
          simp only [u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9, u16_10,
            u64_1_ne_0, u64_0_ne_0, u64_1_eq_0, u64_0_eq_0, ite_prop01_bne0, ite_prop01_eq0,
            ite01_bne0, ite01_eq0, decide_eq_true_eq, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Nat.add_assoc,
            Nat.reduceAdd, $hs,*]
          try (
            arg 1; arg 1
            tactic =>
              apply u32_add_ofNat
              exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by f64_lt_size) _) $hb))
        try rfl }))

syntax "f64_ret " ident num : tactic
macro_rules
  | `(tactic| f64_ret $hseg $i) =>
    `(tactic| (
      apply avm_ret_at $hseg $i (by f64_lt_size) rfl
      conv =>
        lhs
        simp only [u16_0, u16_1, u16_2, u16_3, u16_4, u16_5, u16_6, u16_7, u16_8, u16_9,
          u16_10, List.getD_cons_zero, List.getD_cons_succ]
      try rfl))

end

public theorem f64uMsb64_avm_exact {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    (hseg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uMsb64CanonRB64[i]'hi)))
    (x : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat, [x, 0, 0, 0, 0], 1, m, stk⟩ (f64uMsb64 x) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  f64_step hseg 0 1 2 3 4 5
  generalize hx1 : (if 4294967296 ≤ x then x >>> 32 else x) = x1
  generalize hr1 : (if 4294967296 ≤ x then (32 : UInt64) else 0) = r1
  f64_step hseg 6 7 8 9 10
  generalize hx2 : (if 65536 ≤ x1 then x1 >>> 16 else x1) = x2
  generalize hr2 : (if 65536 ≤ x1 then r1 + 16 else r1) = r2
  f64_step hseg 11 12 13 14 15
  generalize hx3 : (if 256 ≤ x2 then x2 >>> 8 else x2) = x3
  generalize hr3 : (if 256 ≤ x2 then r2 + 8 else r2) = r3
  f64_step hseg 16 17 18 19 20
  generalize hx4 : (if 16 ≤ x3 then x3 >>> 4 else x3) = x4
  generalize hr4 : (if 16 ≤ x3 then r3 + 4 else r3) = r4
  f64_step hseg 21 22 23 24 25
  generalize hx5 : (if 4 ≤ x4 then x4 >>> 2 else x4) = x5
  generalize hr5 : (if 4 ≤ x4 then r4 + 2 else r4) = r5
  f64_step hseg 26 27 28
  f64_ret hseg 29; simp [f64uMsb64, ← hx1, ← hr1, ← hx2, ← hr2, ← hx3, ← hr3, ← hx4, ← hr4,
    ← hx5, ← hr5]

/-! ## 3. Shared Call-Site & Closure Dispatch Helpers -/

public theorem avm_call_msb64 {P : Prog} {e eMsb : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {msbInfo : FnInfo} {c : UInt32} {ab rb : Slot}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hins : seg[i]'hi = .call c ab rb)
    (hmsbFn : P.fns[(fnMap.getD c.toNat c).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ j (hj : j < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + j]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[j]'hj)))
    {f : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {res : UInt64}
    (hcont : AvmReturns P
      ⟨e.toNat + (i + 1), f.set rb.toNat (f64uMsb64 (f.getD ab.toNat 0)), 1, m, stk⟩ res m) :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ res m := by
  refine avm_returns_call (vOut := f64uMsb64 (f.getD ab.toNat 0))
    (by rw [hseg i hi, hins]; rfl) hmsbFn ?_ ?_
  · rw [hmsbMeta.1, hmsbMeta.2.1, hmsbMeta.2.2.1, hmsbMeta.2.2.2]
    simp only [AVM.initFrame, AVM.readSlice, show (1 : UInt16).toNat = 1 from rfl,
      show (5 : UInt16).toNat = 5 from rfl, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.take, List.replicate, List.cons_append, List.nil_append]
    exact f64uMsb64_avm_exact hmsbSeg (f.getD ab.toNat 0) m _
  · simpa [AVM.writeSlice, Nat.add_assoc] using hcont

private theorem avm_call2_at {P : Prog} {e eCallee : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {info : FnInfo} {c : UInt32} {ab rb : Slot} {ns : Nat}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hins : seg[i]'hi = .call c ab rb)
    (hfn : P.fns[(fnMap.getD c.toNat c).toNat]? = some info)
    (hmeta : info.entry = eCallee ∧ info.arity = 2 ∧ info.retCount = 1 ∧
      info.numSlots.toNat = ns)
    (hns : 2 ≤ ns)
    {f : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {vOut res : UInt64}
    (hcall : AvmReturns P
      ⟨eCallee.toNat,
        [f.getD ab.toNat 0, f.getD (ab.toNat + 1) 0] ++ List.replicate (ns - 2) 0,
        1, m, ⟨e.toNat + i + 1, f, 1, rb⟩ :: stk⟩ vOut m)
    (hcont : AvmReturns P ⟨e.toNat + (i + 1), f.set rb.toNat vOut, 1, m, stk⟩ res m) :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ res m := by
  refine avm_returns_call (vOut := vOut) (by rw [hseg i hi, hins]; rfl) hfn ?_ ?_
  · rw [hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2]
    unfold AVM.initFrame
    rw [show (2 : UInt16).toNat = 2 from rfl]
    have hread : AVM.readSlice f ab.toNat 2 =
        [f.getD ab.toNat 0, f.getD (ab.toNat + 1) 0] := rfl
    rw [hread, List.take_of_length_le (by simp; exact hns)]
    exact hcall
  · simpa [AVM.writeSlice, Nat.add_assoc] using hcont

private theorem avm_call2_ret {P : Prog} {e eCallee : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {info : FnInfo} {c : UInt32} {ab : Slot} {ns : Nat}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hins : seg[i]'hi = .call c ab 0)
    (hi1 : i + 1 < seg.size) (hret : seg[i + 1]'hi1 = .ret 0)
    (hfn : P.fns[(fnMap.getD c.toNat c).toNat]? = some info)
    (hmeta : info.entry = eCallee ∧ info.arity = 2 ∧ info.retCount = 1 ∧
      info.numSlots.toNat = ns)
    (hns : 2 ≤ ns)
    {x0 : UInt64} {xs : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {res : UInt64}
    (hcall : AvmReturns P
      ⟨eCallee.toNat,
        [(x0 :: xs).getD ab.toNat 0, (x0 :: xs).getD (ab.toNat + 1) 0] ++
          List.replicate (ns - 2) 0,
        1, m, ⟨e.toNat + i + 1, x0 :: xs, 1, 0⟩ :: stk⟩ res m) :
    AvmReturns P ⟨e.toNat + i, x0 :: xs, 1, m, stk⟩ res m := by
  refine avm_call2_at hseg i hi hins hfn hmeta hns hcall ?_
  rw [show (0 : Slot).toNat = 0 from rfl, List.set_cons_zero]
  exact avm_ret_at hseg (i + 1) hi1 hret rfl

public theorem avm_call2_6_ret {P : Prog} {e eCallee : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {info : FnInfo} {c : UInt32} {ab : Slot}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hins : seg[i]'hi = .call c ab 0)
    (hi1 : i + 1 < seg.size) (hret : seg[i + 1]'hi1 = .ret 0)
    (hfn : P.fns[(fnMap.getD c.toNat c).toNat]? = some info)
    (hmeta : info.entry = eCallee ∧ info.arity = 2 ∧ info.retCount = 1 ∧ info.numSlots = 6)
    {x0 : UInt64} {xs : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {res : UInt64}
    (hcall : AvmReturns P
      ⟨eCallee.toNat,
        [(x0 :: xs).getD ab.toNat 0, (x0 :: xs).getD (ab.toNat + 1) 0, 0, 0, 0, 0],
        1, m, ⟨e.toNat + i + 1, x0 :: xs, 1, 0⟩ :: stk⟩ res m) :
    AvmReturns P ⟨e.toNat + i, x0 :: xs, 1, m, stk⟩ res m :=
  avm_call2_ret hseg i hi hins hi1 hret hfn
    ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, congrArg UInt16.toNat hmeta.2.2.2⟩ (by decide) hcall

public theorem avm_call2_8_ret {P : Prog} {e eCallee : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {info : FnInfo} {c : UInt32} {ab : Slot}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hins : seg[i]'hi = .call c ab 0)
    (hi1 : i + 1 < seg.size) (hret : seg[i + 1]'hi1 = .ret 0)
    (hfn : P.fns[(fnMap.getD c.toNat c).toNat]? = some info)
    (hmeta : info.entry = eCallee ∧ info.arity = 2 ∧ info.retCount = 1 ∧ info.numSlots = 8)
    {x0 : UInt64} {xs : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {res : UInt64}
    (hcall : AvmReturns P
      ⟨eCallee.toNat,
        [(x0 :: xs).getD ab.toNat 0, (x0 :: xs).getD (ab.toNat + 1) 0, 0, 0, 0, 0, 0, 0],
        1, m, ⟨e.toNat + i + 1, x0 :: xs, 1, 0⟩ :: stk⟩ res m) :
    AvmReturns P ⟨e.toNat + i, x0 :: xs, 1, m, stk⟩ res m :=
  avm_call2_ret hseg i hi hins hi1 hret hfn
    ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, congrArg UInt16.toNat hmeta.2.2.2⟩ (by decide) hcall

public theorem fnMap_getFn {P : Prog} {fnMap : Array UInt32} {k : Nat}
    (hk : k < fnMap.size) (hfk : (fnMap[k]'hk).toNat < P.fns.size) :
    P.fns[(fnMap.getD k (UInt32.ofNat k)).toNat]? =
      some (P.fns[(fnMap[k]'hk).toNat]'hfk) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some,
    Array.getElem?_eq_getElem hfk]

public theorem fnMap_head_toNat {fnMap : Array UInt32} {fnIdx : Nat}
    (hm0 : 0 < fnMap.size) (h65 : fnIdx < 65536)
    (h0 : fnMap[0]? = some (UInt32.ofNat fnIdx)) :
    (fnMap[0]'hm0).toNat = fnIdx := by
  rw [Array.getElem?_eq_getElem hm0] at h0
  have e := Option.some.inj h0
  rw [e, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

public theorem seg_code_reloc_some {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr}
    (hle : e.toNat + seg.size ≤ P.code.size)
    (hc : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]'(by omega) = relocCallInstr e fnMap (seg[i]'hi)) :
    ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)) :=
  fun i hi => by
    rw [Array.getElem?_eq_getElem (by omega)]
    exact congrArg some (hc i hi)

public theorem list_len5_eq (f0 : List UInt64) {a b : UInt64}
    (hlen : f0.length = 5) (ha : f0.getD 0 0 = a) (hb : f0.getD 1 0 = b) :
    ∃ x2 x3 x4, f0 = [a, b, x2, x3, x4] := by
  rcases f0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb
  subst x0; subst x1; exact ⟨x2, x3, x4, rfl⟩

public theorem list_len11_eq (f0 : List UInt64) {a b : UInt64}
    (hlen : f0.length = 11) (ha : f0.getD 0 0 = a) (hb : f0.getD 1 0 = b) :
    ∃ x2 x3 x4 x5 x6 x7 x8 x9 x10, f0 = [a, b, x2, x3, x4, x5, x6, x7, x8, x9, x10] := by
  rcases f0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
    ⟨x7, _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ha hb
  subst x0; subst x1; exact ⟨x2, x3, x4, x5, x6, x7, x8, x9, x10, rfl⟩

end LeanQbe.T.FastInterp
