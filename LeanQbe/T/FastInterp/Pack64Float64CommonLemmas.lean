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

public theorem relocCallInstr_relocInstr (e d : UInt32) (fnMap : Array UInt32) (ins : Instr) :
    relocCallInstr e fnMap (relocInstr d ins) = relocCallInstr (e + d) fnMap ins := by
  cases ins <;> dsimp only [relocInstr, relocCallInstr] <;> first | rfl | rw [UInt32.add_assoc]

public theorem array_getElem_of_take_eq {α : Type} {full sub : Array α}
    (htake : full.toList.take sub.size = sub.toList)
    (i : Nat) (hi : i < sub.size) :
    ∃ hfull : i < full.size, full[i]'hfull = sub[i]'hi := by
  have hlen : (full.toList.take sub.size).length = sub.size := by
    rw [htake]; exact Array.length_toList
  have hfull : i < full.size := by
    rw [List.length_take, Array.length_toList] at hlen; omega
  refine ⟨hfull, ?_⟩
  have h1 : (full.toList.take sub.size)[i]'(by rw [hlen]; exact hi) =
      sub.toList[i]'(by rw [Array.length_toList]; exact hi) := by
    simp only [htake]
  simpa [List.getElem_take] using h1

public theorem seg_take_reloc_some {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {full sub : Array Instr}
    (hseg : ∀ i (hi : i < full.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (full[i]'hi)))
    (htake : full.toList.take sub.size = sub.toList) :
    ∀ i (hi : i < sub.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (sub[i]'hi)) :=
  fun i hi => by
    obtain ⟨hfull, heq⟩ := array_getElem_of_take_eq htake i hi
    rw [hseg i hfull, heq]

public theorem array_getElem_of_drop_eq {α : Type} {a b : Array α} {k : Nat}
    (hsz : a.size = b.size) (hdrop : a.toList.drop k = b.toList.drop k)
    (i : Nat) (hge : k ≤ i) (hi : i < b.size) :
    a[i]'(by omega) = b[i]'hi := by
  have ha : i - k < (a.toList.drop k).length := by simp [List.length_drop]; omega
  have hb : i - k < (b.toList.drop k).length := by simp [List.length_drop]; omega
  have h1 : (a.toList.drop k)[i - k]'ha = (b.toList.drop k)[i - k]'hb := by simp only [hdrop]
  simp only [List.getElem_drop, Array.getElem_toList] at h1
  have hidx : k + (i - k) = i := by omega
  simpa only [hidx] using h1

public theorem avm_returns_at_ge {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {lb : Nat}
    (hseg : ∀ i (hi : i < seg.size), lb ≤ i →
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hlb : lb ≤ i)
    {f : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame}
    {v : UInt64} {pc' : Nat} {f' : List UInt64}
    (hd : AVM.dstep P (relocCallInstr e fnMap (seg[i]'hi)).sem ⟨e.toNat + i, f, 1, m, stk⟩ =
      .next ⟨pc', f', 1, m, stk⟩)
    (hrest : AvmReturns P ⟨pc', f', 1, m, stk⟩ v m) :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ v m :=
  avm_returns_step (s1 := ⟨pc', f', 1, m, stk⟩)
    (by unfold AVM.step; rw [hseg i hi hlb]; exact hd) rfl hrest

public theorem avm_ret_at_ge {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {lb : Nat}
    (hseg : ∀ i (hi : i < seg.size), lb ≤ i →
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hlb : lb ≤ i) {rb : Slot}
    (hins : seg[i]'hi = .ret rb)
    {f : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {v : UInt64}
    (hv : f.getD rb.toNat 0 = v) :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ v m :=
  avm_returns_ret (by rw [hseg i hi hlb, hins]; rfl) hv

@[expose] public def f64uRoundPackHeadCanon (msbSlot tZ tTail : UInt32) : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 1 0 tZ, .cmpI 5 2 1 72057594037927936 0, .jnz 2 16, .cmpI 2 2 1 36028797018963968 0,
    .jeqI 2 0 tTail, .cmpI 5 2 0 2 0, .jeqI 2 0 tTail, .call msbSlot 1 2, .movI 3 55,
    .subM 2 3 2 m64, .subI 3 0 1 m64, .cmp 2 4 2 3 0, .select 2 4 2 3, .shlM 1 1 2 64 m64,
    .subM 0 0 2 m64, .jmp tTail, .call msbSlot 1 2
  ]

@[expose] public def f64uAddSlowHeadCanon (t0 t1 t7 t20 t21 : UInt32) : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 0 0 t0, .jeqI 1 0 t1, .cmp 2 3 0 1 0, .select 2 3 1 0, .select 3 3 0 1, .lshrI 1 2 52,
    .cmpI 5 0 1 2047 0, .jnz 0 t7, .andI 0 2 4503599627370495, .shlI 5 0 3 m64,
    .orI 0 0 4503599627370496, .shlI 0 0 3 m64, .cmpI 0 4 1 0 0, .select 5 4 5 0,
    .andI 0 3 4503599627370495, .shlI 0 0 3 m64, .movI 7 1, .select 1 4 7 1, .subI 3 1 1 m64,
    .cmpI 5 6 3 57 0, .jnz 6 t20, .jeqI 3 0 t21
  ]

@[expose] public def f64uAddHeadCanon (t5 t7 t10 : UInt32) : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .cmp 5 3 0 1 0, .select 2 3 0 1, .select 3 3 1 0, .lshrI 0 2 52, .lshrI 1 3 52, .jeqI 1 0 t5,
    .cmpI 5 4 0 2047 0, .jnz 4 t7, .subM 1 0 1 m64, .cmpI 5 4 1 57 0, .jnz 4 t10,
    .andI 2 2 4503599627370495, .orI 2 2 4503599627370496, .shlI 4 2 3 m64,
    .andI 2 3 4503599627370495, .orI 2 2 4503599627370496, .shlI 2 2 3 m64, .movI 3 1,
    .shlM 3 3 1 64 m64, .subI 3 3 1 m64, .and 3 2 3
  ]

@[expose] public def f64uMulHeadCanon (t0 t1 t5 t7 t25 t32 : UInt32) : Array Instr :=
  let m64 : UInt64 := 0xffffffffffffffff
  #[
    .jeqI 0 0 t0, .jeqI 1 0 t1, .lshrI 6 0 52, .lshrI 3 1 52, .cmpI 5 2 6 2047 0, .jnz 2 t5,
    .cmpI 5 2 3 2047 0, .jnz 2 t7, .andI 0 0 4503599627370495, .orI 2 0 4503599627370496,
    .cmpI 0 5 6 0 0, .select 2 5 0 2, .andI 0 1 4503599627370495, .orI 1 0 4503599627370496,
    .cmpI 0 4 3 0 0, .select 1 4 0 1, .movI 7 1, .select 0 5 7 6, .select 3 4 7 3,
    .addM 0 0 3 m64, .jeqI 5 0 27, .call 1 2 3, .movI 8 52, .subM 3 8 3 m64, .shlM 2 2 3 64 m64,
    .juge 3 0 t25, .subM 0 0 3 m64, .jeqI 4 0 34, .call 1 1 3, .movI 8 52, .subM 3 8 3 m64,
    .shlM 1 1 3 64 m64, .juge 3 0 t32, .subM 0 0 3 m64
  ]

public theorem f64uRoundPackHeadCanon_size (msbSlot tZ tTail : UInt32) :
    (f64uRoundPackHeadCanon msbSlot tZ tTail).size = 17 := rfl
public theorem f64uAddSlowHeadCanon_size (t0 t1 t7 t20 t21 : UInt32) :
    (f64uAddSlowHeadCanon t0 t1 t7 t20 t21).size = 22 := rfl
public theorem f64uAddHeadCanon_size (t5 t7 t10 : UInt32) :
    (f64uAddHeadCanon t5 t7 t10).size = 21 := rfl
public theorem f64uMulHeadCanon_size (t0 t1 t5 t7 t25 t32 : UInt32) :
    (f64uMulHeadCanon t0 t1 t5 t7 t25 t32).size = 34 := rfl

public section

syntax "f64_lt_size" : tactic
macro_rules
  | `(tactic| f64_lt_size) =>
    `(tactic| (
      try simp only [f64uMsb64Canon_size, f64uRoundPackCanon_size, f64uAddSlowCanon_size,
        f64uAddCanon0_size, f64uMulCanon0_size, f64uMsb64CanonRB64_size,
        f64uRoundPackCanonRB64_size, f64uAddSlowCanonRB64_size, f64uAddCanon0RB64_size,
        f64uMulCanon0RB64_size, f64uRoundPackHeadCanon_size, f64uAddSlowHeadCanon_size,
        f64uAddHeadCanon_size, f64uMulHeadCanon_size]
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

syntax "f64_step1_ge " ident num : tactic
macro_rules
  | `(tactic| f64_step1_ge $hseg $i) =>
    `(tactic| (
      apply avm_returns_at_ge $hseg $i (by f64_lt_size) (by decide)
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

syntax "f64_step_ge " ident num+ : tactic
macro_rules
  | `(tactic| f64_step_ge $hseg $is:num*) => do
    let tacs ← is.mapM fun i => `(tactic| f64_step1_ge $hseg $i)
    `(tactic| ($[$tacs];*))

syntax "f64_br_ge " ident num ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| f64_br_ge $hseg $i $hb [ $hs,* ]) =>
    `(tactic| (
      apply avm_returns_at_ge $hseg $i (by f64_lt_size) (by decide)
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

syntax "f64_ret_ge " ident num : tactic
macro_rules
  | `(tactic| f64_ret_ge $hseg $i) =>
    `(tactic| (
      apply avm_ret_at_ge $hseg $i (by f64_lt_size) (by decide) rfl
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

/-! ## 4. Shared Base-PC-Parameterized `Float64` Symbolic Sub-Proofs -/

public abbrev f64uRoundPackTailVal (exp sig : UInt64) : UInt64 :=
  if exp == 1 && sig < 36028797018963968 then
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
      (exp <<< 52) ||| (mn &&& 4503599627370495)

public theorem f64uRoundPack_tail_common {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    (hbd : e.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanonRB64 0).size), 26 ≤ i →
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap ((f64uRoundPackCanonRB64 0)[i]'hi)))
    (exp sig v2 v3 v4 v5 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 26, [exp, sig, v2, v3, v4, v5], 1, m, stk⟩
      (f64uRoundPackTailVal exp sig) m := by
  unfold f64uRoundPackTailVal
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
    f64_step_ge hseg 40
    by_cases hinf : 2047 ≤ exp
    · simp only [hinf, ↓reduceIte]
      f64_br_ge hseg 41 hbd [hinf]
      f64_step_ge hseg 61; f64_ret_ge hseg 62
    · simp only [hinf, ↓reduceIte]
      f64_br_ge hseg 41 hbd [hinf]
      f64_step_ge hseg 42 43 44
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h48 : ∀ (eP mP a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 48, [eP, mP, a2, a3, a4, a5], 1, m, stk⟩
            ((eP <<< 52) ||| (mP &&& 4503599627370495)) m := by
        intro eP mP a2 a3 a4 a5
        f64_step_ge hseg 48 49 50; f64_ret_ge hseg 51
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
        f64_step_ge hseg 52 53
        by_cases hov : 9007199254740992 ≤ mn + 1
        · simp only [hov, ↓reduceIte]
          f64_br_ge hseg 54 hbd [hov]
          f64_step_ge hseg 55 56 57
          by_cases hinf2 : 2047 ≤ exp + 1
          · simp only [hinf2, ↓reduceIte]
            f64_br_ge hseg 58 hbd [hinf2]
            f64_step_ge hseg 59; f64_ret_ge hseg 60
          · simp only [hinf2, ↓reduceIte]
            f64_br_ge hseg 58 hbd [hinf2]
            exact h48 _ _ _ _ _ _
        · simp only [hov, ↓reduceIte]
          f64_br_ge hseg 54 hbd [hov]
          exact h48 _ _ _ _ _ _
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        f64_br_ge hseg 45 hbd [rem, h5]
        exact h52 _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        f64_br_ge hseg 45 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · f64_br_ge hseg 46 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            f64_br_ge hseg 47 hbd [mn, hodd]
            exact h52 _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            f64_br_ge hseg 47 hbd [mn, hoddf]
            exact h48 _ _ _ _ _ _
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          f64_br_ge hseg 46 hbd [rem, bne_of_beq_false h4f]
          exact h48 _ _ _ _ _ _
  by_cases he1 : (exp == 1) = true
  · f64_br_ge hseg 26 hbd [bne_of_beq_true he1]
    f64_step_ge hseg 27
    by_cases hslt : sig < 36028797018963968
    · simp only [he1, hslt, decide_true, Bool.and_true, ↓reduceIte]
      f64_br_ge hseg 28 hbd [hslt]
      f64_step_ge hseg 29 30 31
      let rem := sig &&& 7
      let mn := sig >>> 3
      have h36 : ∀ (a1 a2 a3 a4 a5 : UInt64),
          AvmReturns P ⟨e.toNat + 36, [mn, a1, a2, a3, a4, a5], 1, m, stk⟩
            (let m1 := mn + 1
             if m1 == 4503599627370496 then 4503599627370496 else m1) m := by
        intro a1 a2 a3 a4 a5; dsimp only
        f64_step_ge hseg 36
        by_cases hcar : (mn + 1 == 4503599627370496) = true
        · simp only [hcar, ↓reduceIte]
          f64_br_ge hseg 37 hbd [bne_of_beq_true hcar]
          f64_step_ge hseg 38; f64_ret_ge hseg 39
        · have hcarf : (mn + 1 == 4503599627370496) = false := Bool.eq_false_iff.mpr hcar
          simp only [hcarf, Bool.false_eq_true, ↓reduceIte]
          f64_br_ge hseg 37 hbd [bne_of_beq_false hcarf]
          f64_ret_ge hseg 35
      by_cases h5 : 5 ≤ rem
      · simp only [rem, h5, decide_true, Bool.true_or, ↓reduceIte]
        f64_br_ge hseg 32 hbd [rem, h5]
        exact h36 _ _ _ _ _
      · have h5f : decide (5 ≤ rem) = false := decide_eq_false h5
        f64_br_ge hseg 32 hbd [rem, h5]
        by_cases h4 : (rem == 4) = true
        · f64_br_ge hseg 33 hbd [rem, bne_of_beq_true h4]
          by_cases hodd : ((mn &&& 1) != 0) = true
          · simp only [rem, mn, h5f, h4, hodd, Bool.and_true, Bool.false_or, ↓reduceIte]
            f64_br_ge hseg 34 hbd [mn, hodd]
            exact h36 _ _ _ _ _
          · have hoddf : ((mn &&& 1) != 0) = false := Bool.eq_false_iff.mpr hodd
            simp only [rem, mn, h5f, h4, hoddf, Bool.and_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte]
            f64_br_ge hseg 34 hbd [mn, hoddf]
            f64_ret_ge hseg 35
        · have h4f : (rem == 4) = false := Bool.eq_false_iff.mpr h4
          simp only [rem, h5f, h4f, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          f64_br_ge hseg 33 hbd [rem, bne_of_beq_false h4f]
          f64_ret_ge hseg 35
    · have hsltf : decide (sig < 36028797018963968) = false := decide_eq_false hslt
      simp only [he1, hsltf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      f64_br_ge hseg 28 hbd [hslt]
      exact h40 _ _ _ _
  · have he1f : (exp == 1) = false := Bool.eq_false_iff.mpr he1
    simp only [he1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    f64_br_ge hseg 26 hbd [bne_of_beq_false he1f]
    exact h40 _ _ _ _

private theorem f64uRoundPack0_shift1 :
    ∀ k : Fin 39,
      (f64uRoundPackCanon 0)[27 + k.val]'(by rw [f64uRoundPackCanon_size]; omega) =
        relocInstr 1 ((f64uRoundPackCanonRB64 0)[26 + k.val]'(by
          rw [f64uRoundPackCanonRB64_size]; omega)) := by
  decide

public theorem f64uRoundPack_tail_legacy {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32}
    (hbd : e.toNat + 66 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanon msbSlot).size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap ((f64uRoundPackCanon msbSlot)[i]'hi)))
    (exp sig v2 v3 v4 v5 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 27, [exp, sig, v2, v3, v4, v5], 1, m, stk⟩
      (f64uRoundPackTailVal exp sig) m := by
  have he1 : (e + 1).toNat = e.toNat + 1 := u32_add_ofNat e 1 (by omega)
  have hseg' : ∀ i (hi : i < (f64uRoundPackCanonRB64 0).size), 26 ≤ i →
      P.code[(e + 1).toNat + i]? =
        some (relocCallInstr (e + 1) fnMap ((f64uRoundPackCanonRB64 0)[i]'hi)) := by
    intro i hi hge
    have hi0 := hi; rw [f64uRoundPackCanonRB64_size] at hi0
    have hiL : i + 1 < (f64uRoundPackCanon msbSlot).size := by
      rw [f64uRoundPackCanon_size]; omega
    have hiL0 : i + 1 < (f64uRoundPackCanon 0).size := by
      rw [f64uRoundPackCanon_size]; omega
    have hdrop : (f64uRoundPackCanon msbSlot)[i + 1]'hiL = (f64uRoundPackCanon 0)[i + 1]'hiL0 :=
      array_getElem_of_drop_eq (a := f64uRoundPackCanon msbSlot) (b := f64uRoundPackCanon 0)
        (k := 27) rfl rfl (i + 1) (by omega) hiL0
    have hsh := f64uRoundPack0_shift1 ⟨i - 26, by omega⟩
    have hidx1 : 27 + (i - 26) = i + 1 := by omega
    have hidx2 : 26 + (i - 26) = i := by omega
    simp only [hidx1, hidx2] at hsh
    rw [he1, show e.toNat + 1 + i = e.toNat + (i + 1) by omega, hseg (i + 1) hiL, hdrop, hsh,
      relocCallInstr_relocInstr]
  simpa only [he1, Nat.add_assoc] using
    f64uRoundPack_tail_common (e := e + 1) (fnMap := fnMap) (by rw [he1]; omega) hseg'
      exp sig v2 v3 v4 v5 m stk

public theorem f64uRoundPack_tail_rb64 {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {msbSlot : UInt32}
    (hbd : e.toNat + 65 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackCanonRB64 msbSlot).size),
      P.code[e.toNat + i]? =
        some (relocCallInstr e fnMap ((f64uRoundPackCanonRB64 msbSlot)[i]'hi)))
    (exp sig v2 v3 v4 v5 : UInt64) (m : Mem 64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 26, [exp, sig, v2, v3, v4, v5], 1, m, stk⟩
      (f64uRoundPackTailVal exp sig) m := by
  refine f64uRoundPack_tail_common (fnMap := fnMap) hbd (fun i hi hge => ?_)
    exp sig v2 v3 v4 v5 m stk
  have hiM : i < (f64uRoundPackCanonRB64 msbSlot).size := by
    rw [f64uRoundPackCanonRB64_size] at hi ⊢; exact hi
  have hdrop : (f64uRoundPackCanonRB64 msbSlot)[i]'hiM = (f64uRoundPackCanonRB64 0)[i]'hi :=
    array_getElem_of_drop_eq (a := f64uRoundPackCanonRB64 msbSlot)
      (b := f64uRoundPackCanonRB64 0) (k := 26) rfl rfl i hge hi
  rw [hseg i hiM, hdrop]

public theorem f64uRoundPack_head_common {P : Prog} {e eMsb : UInt32} {fnMap : Array UInt32}
    {msbSlot tZ tTail : UInt32} {msbInfo : FnInfo}
    (hbd : e.toNat + 17 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uRoundPackHeadCanon msbSlot tZ tTail).size),
      P.code[e.toNat + i]? =
        some (relocCallInstr e fnMap ((f64uRoundPackHeadCanon msbSlot tZ tTail)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD msbSlot.toNat msbSlot).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    {exp sig : UInt64} {m : Mem 64} {stk : List AVM.SavedFrame}
    (hZero : AvmReturns P ⟨(e + tZ).toNat, [exp, 0, 0, 0, 0, 0], 1, m, stk⟩ 0 m)
    (hHi17 : ∀ msb : UInt64,
      AvmReturns P ⟨e.toNat + 17, [exp, sig, msb, 0, 0, 0], 1, m, stk⟩
        (let sh := msb - 55
         let lost := sig &&& ((1 <<< sh) - 1)
         let sticky : UInt64 := if lost != 0 then 1 else 0
         f64uRoundPackTailVal (exp + sh) ((sig >>> sh) ||| sticky)) m)
    (hTail : ∀ exp' sig' v2 v3 v4 v5 : UInt64,
      AvmReturns P ⟨(e + tTail).toNat, [exp', sig', v2, v3, v4, v5], 1, m, stk⟩
        (f64uRoundPackTailVal exp' sig') m) :
    AvmReturns P ⟨e.toNat, [exp, sig, 0, 0, 0, 0], 1, m, stk⟩ (f64uRoundPack exp sig) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uRoundPack
  by_cases hz : (sig == 0) = true
  · simp only [hz, ↓reduceIte]
    have hsig0 : sig = 0 := beq_iff_eq.mp hz
    subst hsig0
    f64_br hseg 0 hbd [hz]
    exact hZero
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
      exact hHi17 (f64uMsb64 sig)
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
          exact hTail _ _ _ _ _ _
        · have he2f : decide (2 ≤ exp) = false := decide_eq_false he2
          simp only [hlo, he2f, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          f64_br hseg 6 hbd [he2]
          simpa only [f64uRoundPackTailVal, hlo, decide_true, Bool.and_true] using
            hTail exp sig _ _ _ _
      · have hlof : decide (sig < 36028797018963968) = false := decide_eq_false hlo
        simp only [hlof, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        f64_br hseg 4 hbd [hlo]
        simpa only [f64uRoundPackTailVal, hlof, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] using hTail exp sig _ _ _ _

public theorem avm_call2_6_ret_ge {P : Prog} {e eCallee : UInt32} {fnMap : Array UInt32}
    {seg : Array Instr} {lb : Nat} {info : FnInfo} {c : UInt32} {ab : Slot}
    (hseg : ∀ i (hi : i < seg.size), lb ≤ i →
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i < seg.size) (hlb : lb ≤ i) (hins : seg[i]'hi = .call c ab 0)
    (hi1 : i + 1 < seg.size) (hret : seg[i + 1]'hi1 = .ret 0)
    (hfn : P.fns[(fnMap.getD c.toNat c).toNat]? = some info)
    (hmeta : info.entry = eCallee ∧ info.arity = 2 ∧ info.retCount = 1 ∧ info.numSlots = 6)
    {x0 : UInt64} {xs : List UInt64} {m : Mem 64} {stk : List AVM.SavedFrame} {res : UInt64}
    (hcall : AvmReturns P
      ⟨eCallee.toNat,
        [(x0 :: xs).getD ab.toNat 0, (x0 :: xs).getD (ab.toNat + 1) 0, 0, 0, 0, 0],
        1, m, ⟨e.toNat + i + 1, x0 :: xs, 1, 0⟩ :: stk⟩ res m) :
    AvmReturns P ⟨e.toNat + i, x0 :: xs, 1, m, stk⟩ res m := by
  refine avm_returns_call (vOut := res) (by rw [hseg i hi hlb, hins]; rfl) hfn ?_ ?_
  · rw [hmeta.1, hmeta.2.1, hmeta.2.2.1, hmeta.2.2.2]
    unfold AVM.initFrame
    rw [show (2 : UInt16).toNat = 2 from rfl, show (6 : UInt16).toNat = 6 from rfl]
    have hread : AVM.readSlice (x0 :: xs) ab.toNat 2 =
        [(x0 :: xs).getD ab.toNat 0, (x0 :: xs).getD (ab.toNat + 1) 0] := rfl
    rw [hread]
    exact hcall
  · have hws : AVM.writeSlice (x0 :: xs) (0 : Slot).toNat [res] = res :: xs := rfl
    rw [hws]
    simpa only [Nat.add_assoc] using
      avm_ret_at_ge (v := res) hseg (i + 1) hi1 (Nat.le_succ_of_le hlb) hret rfl

private theorem f64uAddSlow_shift1 :
    ∀ k : Fin 15,
      f64uAddSlowCanon[29 + k.val]'(by rw [f64uAddSlowCanon_size]; omega) =
        relocInstr 1 (f64uAddSlowCanonRB64[28 + k.val]'(by
          rw [f64uAddSlowCanonRB64_size]; omega)) := by
  decide

public theorem f64uAddSlow_tail_common {P : Prog} {e eRp : UInt32} {fnMap : Array UInt32}
    {rpInfo : FnInfo} {m : Mem 64}
    (hbd : e.toNat + 43 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uAddSlowCanonRB64.size), 28 ≤ i →
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uAddSlowCanonRB64[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpExact : ∀ exp sig : UInt64, ∀ stk' : List AVM.SavedFrame,
      AvmReturns P ⟨eRp.toNat, [exp, sig, 0, 0, 0, 0], 1, m, stk'⟩ (f64uRoundPack exp sig) m)
    (ea dea ma sb a2 a3 a6 a7 : UInt64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 28,
      [sb, dea, a2, a3, if (ea == 0) = true then 1 else 0, ma, a6, a7], 1, m, stk⟩
      (let sum := ma + sb
       if ea == 0 then
         if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
       else f64uRoundPack dea sum) m := by
  dsimp only
  f64_step_ge hseg 28
  by_cases hea0 : (ea == 0) = true
  · simp only [hea0, ↓reduceIte]
    f64_br_ge hseg 29 hbd [hea0]
    f64_step_ge hseg 32
    by_cases hge55 : 36028797018963968 ≤ ma + sb
    · simp only [hge55, ↓reduceIte]
      f64_br_ge hseg 33 hbd [hge55]
      f64_step_ge hseg 36
      refine avm_call2_6_ret_ge hseg 37 (by f64_lt_size) (by decide) rfl (by f64_lt_size) rfl
        hrpFn hrpMeta ?_
      simp only [u16_1, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
      exact hrpExact 1 (ma + sb) _
    · simp only [hge55, ↓reduceIte]
      f64_br_ge hseg 33 hbd [hge55]
      f64_step_ge hseg 34; f64_ret_ge hseg 35
  · have hea0f : (ea == 0) = false := Bool.eq_false_iff.mpr hea0
    simp only [hea0f, Bool.false_eq_true, ↓reduceIte]
    f64_br_ge hseg 29 hbd [hea0f]
    refine avm_call2_6_ret_ge hseg 30 (by f64_lt_size) (by decide) rfl (by f64_lt_size) rfl
      hrpFn hrpMeta ?_
    simp only [u16_1, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd]
    exact hrpExact dea (ma + sb) _

public theorem f64uAddSlow_tail_legacy {P : Prog} {e eRp : UInt32} {fnMap : Array UInt32}
    {rpInfo : FnInfo} {m : Mem 64}
    (hbd : e.toNat + 44 < 2 ^ 32)
    (hseg : ∀ i (hi : i < f64uAddSlowCanon.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (f64uAddSlowCanon[i]'hi)))
    (hrpFn : P.fns[(fnMap.getD 2 2).toNat]? = some rpInfo)
    (hrpMeta : rpInfo.entry = eRp ∧ rpInfo.arity = 2 ∧ rpInfo.retCount = 1 ∧ rpInfo.numSlots = 6)
    (hrpExact : ∀ exp sig : UInt64, ∀ stk' : List AVM.SavedFrame,
      AvmReturns P ⟨eRp.toNat, [exp, sig, 0, 0, 0, 0], 1, m, stk'⟩ (f64uRoundPack exp sig) m)
    (ea dea ma sb a2 a3 a6 a7 : UInt64) (stk : List AVM.SavedFrame) :
    AvmReturns P ⟨e.toNat + 29,
      [sb, dea, a2, a3, if (ea == 0) = true then 1 else 0, ma, a6, a7], 1, m, stk⟩
      (let sum := ma + sb
       if ea == 0 then
         if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
       else f64uRoundPack dea sum) m := by
  have he1 : (e + 1).toNat = e.toNat + 1 := u32_add_ofNat e 1 (by omega)
  have hseg' : ∀ i (hi : i < f64uAddSlowCanonRB64.size), 28 ≤ i →
      P.code[(e + 1).toNat + i]? =
        some (relocCallInstr (e + 1) fnMap (f64uAddSlowCanonRB64[i]'hi)) := by
    intro i hi hge
    have hi0 := hi; rw [f64uAddSlowCanonRB64_size] at hi0
    have hiL : i + 1 < f64uAddSlowCanon.size := by rw [f64uAddSlowCanon_size]; omega
    have hsh := f64uAddSlow_shift1 ⟨i - 28, by omega⟩
    have hidx1 : 29 + (i - 28) = i + 1 := by omega
    have hidx2 : 28 + (i - 28) = i := by omega
    simp only [hidx1, hidx2] at hsh
    rw [he1, show e.toNat + 1 + i = e.toNat + (i + 1) by omega, hseg (i + 1) hiL, hsh,
      relocCallInstr_relocInstr]
  simpa only [he1, Nat.add_assoc] using
    f64uAddSlow_tail_common (e := e + 1) (by rw [he1]; omega) hseg' hrpFn hrpMeta hrpExact
      ea dea ma sb a2 a3 a6 a7 stk

public theorem f64uAddSlow_head_common {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {t0 t1 t7 t20 t21 : UInt32}
    (_hbd : e.toNat + 22 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uAddSlowHeadCanon t0 t1 t7 t20 t21).size),
      P.code[e.toNat + i]? =
        some (relocCallInstr e fnMap ((f64uAddSlowHeadCanon t0 t1 t7 t20 t21)[i]'hi)))
    {a b : UInt64} {m : Mem 64} {stk : List AVM.SavedFrame}
    (hRet0 : AvmReturns P ⟨(e + t0).toNat, [0, b, 0, 0, 0, 0, 0, 0], 1, m, stk⟩ b m)
    (hRet1 : AvmReturns P ⟨(e + t1).toNat, [a, 0, 0, 0, 0, 0, 0, 0], 1, m, stk⟩ a m)
    (hRetInf : ∀ aa bb : UInt64,
      AvmReturns P ⟨(e + t7).toNat, [1, aa >>> 52, aa, bb, 0, 0, 0, 0], 1, m, stk⟩ aa m)
    (hRet57 : ∀ aa ea dea ma mb : UInt64,
      AvmReturns P ⟨(e + t20).toNat,
        [mb, dea, aa, dea - 1, if (ea == 0) = true then 1 else 0, ma, 1, 1], 1, m, stk⟩ aa m)
    (hTail : ∀ ea dea ma sb a2 a3 a6 a7 : UInt64,
      AvmReturns P ⟨(e + t21).toNat,
        [sb, dea, a2, a3, if (ea == 0) = true then 1 else 0, ma, a6, a7], 1, m, stk⟩
        (let sum := ma + sb
         if ea == 0 then
           if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
         else f64uRoundPack dea sum) m)
    (hShift : ∀ aa ea dea ma mb : UInt64, ((dea - 1) == 0) = false →
      AvmReturns P ⟨e.toNat + 22,
        [mb, dea, aa, dea - 1, if (ea == 0) = true then 1 else 0, ma, 0, 1], 1, m, stk⟩
        (let sh := dea - 1
         let lost := mb &&& ((1 <<< sh) - 1)
         let sticky : UInt64 := if lost != 0 then 1 else 0
         let sum := ma + ((mb >>> sh) ||| sticky)
         if ea == 0 then
           if 36028797018963968 ≤ sum then f64uRoundPack 1 sum else sum >>> 3
         else f64uRoundPack dea sum) m) :
    AvmReturns P ⟨e.toNat, [a, b, 0, 0, 0, 0, 0, 0], 1, m, stk⟩ (f64uAddSlow a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uAddSlow
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]
    have haEq : a = 0 := beq_iff_eq.mp ha0; subst haEq
    f64_br hseg 0 _hbd [ha0]; exact hRet0
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 0 _hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      have hbEq : b = 0 := beq_iff_eq.mp hb0; subst hbEq
      f64_br hseg 1 _hbd [hb0]; exact hRet1
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      f64_br hseg 1 _hbd [hb0f]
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
        f64_br hseg 7 _hbd [ea, hinf]; exact hRetInf aa bb
      · simp only [ea, hinf, ↓reduceIte]
        f64_br hseg 7 _hbd [ea, hinf]
        f64_step hseg 8 9 10 11 12 13 14 15 16 17 18 19
        generalize hma : (if (ea == 0) = true then (aa &&& 4503599627370495) <<< 3
          else ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3) = ma
        generalize hdea : (if (ea == 0) = true then (1 : UInt64) else ea) = dea
        let mb := (bb &&& 4503599627370495) <<< 3
        let sh := dea - 1
        by_cases hsh57 : 57 ≤ sh
        · simp only [sh, hsh57, ↓reduceIte]
          f64_br hseg 20 _hbd [sh, hsh57]; exact hRet57 aa ea dea ma mb
        · simp only [sh, hsh57, ↓reduceIte]
          f64_br hseg 20 _hbd [sh, hsh57]
          by_cases hsh0 : (sh == 0) = true
          · simp only [sh, hsh0, ↓reduceIte]
            f64_br hseg 21 _hbd [sh, hsh0]
            exact hTail ea dea ma mb _ _ _ _
          · have hsh0f : (sh == 0) = false := Bool.eq_false_iff.mpr hsh0
            simp only [sh, hsh0f, Bool.false_eq_true, ↓reduceIte]
            f64_br hseg 21 _hbd [sh, hsh0f]
            exact hShift aa ea dea ma mb hsh0f

public theorem f64uAdd_head_common {P : Prog} {e : UInt32} {fnMap : Array UInt32}
    {t5 t7 t10 : UInt32}
    (_hbd : e.toNat + 21 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uAddHeadCanon t5 t7 t10).size),
      P.code[e.toNat + i]? =
        some (relocCallInstr e fnMap ((f64uAddHeadCanon t5 t7 t10)[i]'hi)))
    {a b r2 r3 r4 : UInt64} {m : Mem 64} {stk : List AVM.SavedFrame}
    (hSlow5 : ∀ aa bb v0 v1 v4 : UInt64,
      AvmReturns P ⟨(e + t5).toNat, [v0, v1, aa, bb, v4], 1, m, stk⟩
        (f64uAddSlow aa bb) m)
    (hSlow7 : ∀ aa bb v0 v1 v4 : UInt64,
      AvmReturns P ⟨(e + t7).toNat, [v0, v1, aa, bb, v4], 1, m, stk⟩
        (f64uAddSlow aa bb) m)
    (hRet10 : ∀ aa bb v0 v1 v4 : UInt64,
      AvmReturns P ⟨(e + t10).toNat, [v0, v1, aa, bb, v4], 1, m, stk⟩ aa m)
    (hCont21 : ∀ aa bb : UInt64,
      let ea := aa >>> 52
      let eb := bb >>> 52
      let sh := ea - eb
      let ma := ((aa &&& 4503599627370495) ||| 4503599627370496) <<< 3
      let mb := ((bb &&& 4503599627370495) ||| 4503599627370496) <<< 3
      let lost := mb &&& ((1 <<< sh) - 1)
      AvmReturns P ⟨e.toNat + 21, [ea, sh, mb, lost, ma], 1, m, stk⟩
        (let sticky : UInt64 := if lost != 0 then 1 else 0
         let sum := ma + ((mb >>> sh) ||| sticky)
         let (sum, exp) :=
           if 72057594037927936 ≤ sum then ((sum >>> 1) ||| (sum &&& 1), ea + 1)
           else (sum, ea)
         let mn := sum >>> 3
         let inc : UInt64 := if 5 ≤ (sum &&& 7) + (mn &&& 1) then 1 else 0
         let mn := mn + inc
         let ov : UInt64 := if 9007199254740992 ≤ mn then 1 else 0
         let mn := mn >>> ov
         let exp := exp + ov
         if 2047 ≤ exp then 9218868437227405312
         else (exp <<< 52) ||| (mn &&& 4503599627370495)) m) :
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
    f64_br hseg 5 _hbd [eb, heb0]
    exact hSlow5 aa bb _ _ _
  · have heb0f : (eb == 0) = false := Bool.eq_false_iff.mpr heb0
    simp only [eb, heb0f, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 5 _hbd [eb, heb0f]
    f64_step hseg 6
    by_cases hinf : 2047 ≤ ea
    · simp only [ea, hinf, ↓reduceIte]
      f64_br hseg 7 _hbd [ea, hinf]
      exact hSlow7 aa bb _ _ _
    · simp only [ea, hinf, ↓reduceIte]
      f64_br hseg 7 _hbd [ea, hinf]
      f64_step hseg 8 9
      let sh := ea - eb
      by_cases hsh57 : 57 ≤ sh
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        f64_br hseg 10 _hbd [sh, ea, eb, hsh57]
        exact hRet10 aa bb _ _ _
      · simp only [sh, ea, eb, hsh57, ↓reduceIte]
        f64_br hseg 10 _hbd [sh, ea, eb, hsh57]
        f64_step hseg 11 12 13 14 15 16 17 18 19 20
        exact hCont21 aa bb

public theorem f64uMul_head_common {P : Prog} {e eMsb : UInt32} {fnMap : Array UInt32}
    {t0 t1 t5 t7 t25 t32 : UInt32} {msbInfo : FnInfo}
    (hbd : e.toNat + 34 < 2 ^ 32)
    (hseg : ∀ i (hi : i < (f64uMulHeadCanon t0 t1 t5 t7 t25 t32).size),
      P.code[e.toNat + i]? =
        some (relocCallInstr e fnMap ((f64uMulHeadCanon t0 t1 t5 t7 t25 t32)[i]'hi)))
    (hmsbFn : P.fns[(fnMap.getD 1 1).toNat]? = some msbInfo)
    (hmsbMeta : msbInfo.entry = eMsb ∧ msbInfo.arity = 1 ∧ msbInfo.retCount = 1 ∧
      msbInfo.numSlots = 5)
    (hmsbSeg : ∀ i (hi : i < f64uMsb64CanonRB64.size),
      P.code[eMsb.toNat + i]? = some (relocCallInstr eMsb fnMap (f64uMsb64CanonRB64[i]'hi)))
    {a b r2 r3 r4 r5 r6 r7 r8 r9 r10 : UInt64} {m : Mem 64} {stk : List AVM.SavedFrame}
    (hExit0 : ∀ f : List UInt64, f.length = 11 → AvmReturns P ⟨(e + t0).toNat, f, 1, m, stk⟩ 0 m)
    (hExit1 : ∀ f : List UInt64, f.length = 11 → AvmReturns P ⟨(e + t1).toNat, f, 1, m, stk⟩ 0 m)
    (hExit5 : ∀ f : List UInt64, f.length = 11 →
      AvmReturns P ⟨(e + t5).toNat, f, 1, m, stk⟩ 9218868437227405312 m)
    (hExit7 : ∀ f : List UInt64, f.length = 11 →
      AvmReturns P ⟨(e + t7).toNat, f, 1, m, stk⟩ 9218868437227405312 m)
    (hExit25 : ∀ f : List UInt64, f.length = 11 → AvmReturns P ⟨(e + t25).toNat, f, 1, m, stk⟩ 0 m)
    (hExit32 : ∀ f : List UInt64, f.length = 11 → AvmReturns P ⟨(e + t32).toNat, f, 1, m, stk⟩ 0 m)
    (hTail34 : ∀ expBias mb ma v3 v4 v5 v6 v8 v9 v10 : UInt64,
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
             else (exp <<< 52) ||| (mn &&& 4503599627370495)) m) :
    AvmReturns P ⟨e.toNat, [a, b, r2, r3, r4, r5, r6, r7, r8, r9, r10], 1, m, stk⟩
      (f64uMul a b) m := by
  rw [show e.toNat = e.toNat + 0 by omega]
  unfold f64uMul
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]
    f64_br hseg 0 hbd [ha0]; exact hExit0 _ rfl
  · have ha0f : (a == 0) = false := Bool.eq_false_iff.mpr ha0
    simp only [ha0f, Bool.false_eq_true, ↓reduceIte]
    f64_br hseg 0 hbd [ha0f]
    by_cases hb0 : (b == 0) = true
    · simp only [hb0, ↓reduceIte]
      f64_br hseg 1 hbd [hb0]; exact hExit1 _ rfl
    · have hb0f : (b == 0) = false := Bool.eq_false_iff.mpr hb0
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      f64_br hseg 1 hbd [hb0f]
      f64_step hseg 2 3 4
      let ea := a >>> 52
      let eb := b >>> 52
      by_cases heaI : 2047 ≤ ea
      · simp only [ea, heaI, ↓reduceIte]
        f64_br hseg 5 hbd [ea, heaI]; exact hExit5 _ rfl
      · simp only [ea, heaI, ↓reduceIte]
        f64_br hseg 5 hbd [ea, heaI]
        f64_step hseg 6
        by_cases hebI : 2047 ≤ eb
        · simp only [eb, hebI, ↓reduceIte]
          f64_br hseg 7 hbd [eb, hebI]; exact hExit7 _ rfl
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
                f64_br hseg 32 hbd [huf]; exact hExit32 _ rfl
              · simp only [huf, ↓reduceIte]
                f64_br hseg 32 hbd [huf]
                f64_step hseg 33
                exact hTail34 _ _ _ _ _ _ _ _ _ _
            · have hebzf : (eb == 0) = false := Bool.eq_false_iff.mpr hebz
              simp -zeta only [hebzf, Bool.false_eq_true, ↓reduceIte]
              f64_br hseg 27 hbd [hebzf]
              exact hTail34 _ _ _ _ _ _ _ _ _ _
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
              f64_br hseg 25 hbd [huf]; exact hExit25 _ rfl
            · simp only [huf, ↓reduceIte]
              f64_br hseg 25 hbd [huf]
              f64_step hseg 26
              exact h27 _ _ _ _ _ _ _ _
          · have heazf : (ea == 0) = false := Bool.eq_false_iff.mpr heaz
            simp only [ea, heazf, Bool.false_eq_true, ↓reduceIte]
            f64_br hseg 20 hbd [ea, heazf]
            exact h27 _ _ _ _ _ _ _ _

public theorem avm_movI10_ret {P : Prog} {e : UInt32} {fnMap : Array UInt32} {seg : Array Instr}
    (hseg : ∀ i (hi : i < seg.size),
      P.code[e.toNat + i]? = some (relocCallInstr e fnMap (seg[i]'hi)))
    (i : Nat) (hi : i + 1 < seg.size) {s : Slot} {imm : UInt64}
    (h0 : seg[i]'(Nat.lt_of_succ_lt hi) = .movI s imm) (h1 : seg[i + 1]'hi = .ret s)
    (hsLt : s.toNat < 11) {f : List UInt64} (hlen : f.length = 11)
    {m : Mem 64} {stk : List AVM.SavedFrame} :
    AvmReturns P ⟨e.toNat + i, f, 1, m, stk⟩ imm m := by
  refine avm_returns_at hseg i (Nat.lt_of_succ_lt hi)
    (pc' := e.toNat + (i + 1)) (f' := f.set s.toNat imm)
    (by rw [h0]; rfl) ?_
  refine avm_ret_at hseg (i + 1) hi h1 ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]

end LeanQbe.T.FastInterp
